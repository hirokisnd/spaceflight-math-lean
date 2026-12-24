import SpaceflightMath.BdotDecay
import SpaceflightMath.Existence

/-!
# Fast rotations lose energy whenever the field direction changes

Technical core for `SpaceflightMath.BdotInclined`.  We study the torque `k (ω × B - β) × B` with a
bounded disturbance `β`, as in `SpaceflightMath.BdotDecay`, but in a field that only has to change
its direction a little in every time window.

Idea: suppose a fast rotation loses almost no energy during one window.  Then `ω` is almost
parallel to the field, so the inertial angular velocity `Rω` moves slowly.  For a fast rotation
this is only possible if `ω × Jω` is almost zero.  So the angular momentum `RJω` is almost
parallel to the field too.  But the angular momentum is almost constant, and the field changes its
direction.
-/

open Matrix Set Filter Topology Asymptotics

namespace SpaceflightMath

/-! ### Vector algebra -/

/-- If `v` and `w` are almost parallel to `u`, they are almost parallel to each other. -/
lemma cross_transfer (u v w : Vec3) :
    ‖v ⨯₃ w‖ * (u ⬝ᵥ u) ≤ 3 * ‖u‖ * ‖v‖ * ‖u ⨯₃ w‖ + 4 * ‖u‖ * ‖u ⨯₃ v‖ * ‖w‖ := by
  have hid : (u ⬝ᵥ u) • (v ⨯₃ w) = (u ⬝ᵥ v) • (u ⨯₃ w) - (u ⨯₃ (u ⨯₃ v)) ⨯₃ w := by
    ext i
    fin_cases i <;>
      simp [dotProduct, Fin.sum_univ_three, cross_apply] <;> ring
  calc ‖v ⨯₃ w‖ * (u ⬝ᵥ u) = ‖(u ⬝ᵥ u) • (v ⨯₃ w)‖ := by
        rw [norm_smul, Real.norm_of_nonneg (dot_self_nonneg' u), mul_comm]
    _ ≤ ‖(u ⬝ᵥ v) • (u ⨯₃ w)‖ + ‖(u ⨯₃ (u ⨯₃ v)) ⨯₃ w‖ := by rw [hid]; exact norm_sub_le _ _
    _ ≤ (3 * ‖u‖ * ‖v‖) * ‖u ⨯₃ w‖ + 2 * (2 * ‖u‖ * ‖u ⨯₃ v‖) * ‖w‖ := by
        rw [norm_smul, Real.norm_eq_abs]
        refine add_le_add (by gcongr; exact abs_dot_le _ _) ((norm_cross_le _ _).trans ?_)
        gcongr
        exact norm_cross_le _ _
    _ = _ := by ring

/-- Two almost parallel vectors with almost the same product with `p` are close. -/
lemma sub_transfer (p u v : Vec3) :
    ‖v - u‖ * |p ⬝ᵥ u| ≤ 2 * ‖p‖ * ‖u ⨯₃ v‖ + |p ⬝ᵥ v - p ⬝ᵥ u| * ‖u‖ := by
  have hid : (p ⬝ᵥ u) • (v - u) = (p ⬝ᵥ v - p ⬝ᵥ u) • u - p ⨯₃ (u ⨯₃ v) := by
    ext i
    fin_cases i <;>
      simp [dotProduct, Fin.sum_univ_three, cross_apply] <;> ring
  calc ‖v - u‖ * |p ⬝ᵥ u| = ‖(p ⬝ᵥ u) • (v - u)‖ := by
        rw [norm_smul, Real.norm_eq_abs, mul_comm]
    _ ≤ ‖(p ⬝ᵥ v - p ⬝ᵥ u) • u‖ + ‖p ⨯₃ (u ⨯₃ v)‖ := by rw [hid]; exact norm_sub_le _ _
    _ ≤ _ := by
        rw [norm_smul, Real.norm_eq_abs]
        linarith [norm_cross_le p (u ⨯₃ v)]

/-- Orthogonal matrices change the maximum norm of a cross product by at most a factor 2. -/
lemma norm_cross_mulVec_le {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : Aᵀ * A = 1) (u v : Vec3) :
    ‖(A *ᵥ u) ⨯₃ (A *ᵥ v)‖ ≤ 2 * ‖u ⨯₃ v‖ := by
  have hd : ∀ u v : Vec3, (A *ᵥ u) ⬝ᵥ (A *ᵥ v) = u ⬝ᵥ v := fun u v => by
    rw [dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, hA, one_mulVec]
  have hl : ∀ u v : Vec3, (u ⨯₃ v) ⬝ᵥ (u ⨯₃ v) = (u ⬝ᵥ u) * (v ⬝ᵥ v) - (u ⬝ᵥ v) ^ 2 := by
    intro u v
    simp [dotProduct, Fin.sum_univ_three, cross_apply]
    ring
  have h1 := norm_sq_le_dot_self ((A *ᵥ u) ⨯₃ (A *ᵥ v))
  rw [hl, hd, hd, hd, ← hl] at h1
  have h2 := (le_abs_self _).trans (abs_dot_le (u ⨯₃ v) (u ⨯₃ v))
  refine le_of_sq_le_sq ?_ (by positivity)
  nlinarith [sq_nonneg ‖u ⨯₃ v‖]

/-! ### Rates of change during a fast rotation -/

variable {J : Matrix (Fin 3) (Fin 3) ℝ} {k : ℝ} {b : ℝ → Vec3}

lemma PositiveDefinite.inv_mulVec (hJ : PositiveDefinite J) (v : Vec3) :
    J⁻¹ *ᵥ (J *ᵥ v) = v := by
  have hdet : J.det ≠ 0 := by
    intro h0
    obtain ⟨x, hx, hx0⟩ := exists_mulVec_eq_zero_iff.2 h0
    have := hJ x hx
    simp [hx0] at this
  rw [mulVec_mulVec, nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hdet), one_mulVec]

/-- Bounds over a short time `h` during which `‖ω‖ ≤ W`, with a constant that does not depend on
the motion. -/
lemma fast_bounds (hJs : J.IsSymm) (hJ : PositiveDefinite J) (hk : 0 < k) {M G : ℝ}
    (hM : 0 ≤ M) (hG : 0 ≤ G) (hMb : ∀ t, 0 ≤ t → ‖b t‖ ≤ M) :
    ∃ K : ℝ, 0 < K ∧ ∀ {β ω : ℝ → Vec3} {R : ℝ → Matrix (Fin 3) (Fin 3) ℝ},
      IsDampedMotion J k b β ω R → (∀ t, 0 ≤ t → β t ⬝ᵥ β t ≤ 3 * G ^ 2) →
      ∀ {z h W : ℝ}, 0 ≤ z → 0 ≤ h → 1 ≤ W → (∀ t ∈ Icc z (z + h), ‖ω t‖ ≤ W) →
      ‖R z *ᵥ (J⁻¹ *ᵥ (ω z ⨯₃ (J *ᵥ ω z)))‖ * h ≤
          ‖R (z + h) *ᵥ ω (z + h) - R z *ᵥ ω z‖ + K * h * (W ^ 3 * h + W) ∧
        ‖R (z + h) *ᵥ (J *ᵥ ω (z + h)) - R z *ᵥ (J *ᵥ ω z)‖ ≤ K * W * h ∧
        |1 / 2 * (ω (z + h) ⬝ᵥ (J *ᵥ ω (z + h))) - 1 / 2 * (ω z ⬝ᵥ (J *ᵥ ω z))| ≤
          K * W ^ 2 * h := by
  obtain ⟨mJ, hmJ, hmJb⟩ := exists_mulVec_bound J
  obtain ⟨mI, hmI, hmIb⟩ := exists_mulVec_bound J⁻¹
  set Kt := 6 * k * M * (6 * M + 2 * G) with hKt
  have hKtn : 0 ≤ Kt := by positivity
  set Ka := mI * (2 * mJ + Kt) with hKa
  have hKan : 0 ≤ Ka := by positivity
  set K₁ := 3 * (2 * (mI * (2 * mJ)) + mI * (2 * Ka * mJ + 2 * (mJ * Ka))) with hK₁
  have hK₁n : 0 ≤ K₁ := by positivity
  set K₂ := 3 * (mI * Kt) with hK₂
  have hK₂n : 0 ≤ K₂ := by positivity
  set K₃ := 3 * k * (6 * M) ^ 2 + 3 * k * (2 * G) * (6 * M) with hK₃
  have hK₃n : 0 ≤ K₃ := by positivity
  refine ⟨K₁ + K₂ + 3 * Kt + K₃ + 1, by positivity, fun {β ω R} hm hβ {z h W} hz hh hW hω => ?_⟩
  have hW0 : 0 ≤ W := by linarith
  have hO := fun t (ht : 0 ≤ t) => hm.orthogonal_forever ht
  choose! a ha hE using hm.euler
  set S := Icc z (z + h) with hS
  have hS0 : ∀ t ∈ S, 0 ≤ t := fun t ht => hz.trans ht.1
  have hSs : S ⊆ Ici 0 := fun t ht => mem_Ici.2 (hS0 t ht)
  have hzS : z ∈ S := ⟨le_rfl, by linarith⟩
  have hzS' : z + h ∈ S := ⟨by linarith, le_rfl⟩
  have hd : ‖z + h - z‖ = h := by rw [add_sub_cancel_left, Real.norm_of_nonneg hh]
  have hR : ∀ t ∈ S, ∀ v : Vec3, ‖R t *ᵥ v‖ ≤ 3 * ‖v‖ := fun t ht v =>
    norm_mulVec_le_of_entry (entry_le_one (hO t (hS0 t ht))) v
  set τ : ℝ → Vec3 := fun t =>
    (k • (ω t ⨯₃ bodyField (R t) (b t) - β t)) ⨯₃ bodyField (R t) (b t) with hτ
  have hB : ∀ t ∈ S, ‖bodyField (R t) (b t)‖ ≤ 3 * M := fun t ht =>
    (norm_mulVec_le_of_entry (fun i l => entry_le_one (hO t (hS0 t ht)) l i) _).trans
      (by have := hMb t (hS0 t ht); gcongr)
  have hβn : ∀ t ∈ S, ‖β t‖ ≤ 2 * G := fun t ht => by
    have h1 := (norm_sq_le_dot_self (β t)).trans (hβ t (hS0 t ht))
    exact le_of_sq_le_sq (by nlinarith [sq_nonneg G]) (by positivity)
  have hx : ∀ t ∈ S, ‖ω t ⨯₃ bodyField (R t) (b t)‖ ≤ 6 * M * W := fun t ht => by
    calc _ ≤ 2 * ‖ω t‖ * ‖bodyField (R t) (b t)‖ := norm_cross_le _ _
      _ ≤ 2 * W * (3 * M) := by have := hω t ht; have := hB t ht; gcongr
      _ = _ := by ring
  have hτn : ∀ t ∈ S, ‖τ t‖ ≤ Kt * W := fun t ht => by
    have h1 : ‖ω t ⨯₃ bodyField (R t) (b t) - β t‖ ≤ (6 * M + 2 * G) * W := by
      refine (norm_sub_le _ _).trans ((add_le_add (hx t ht) (hβn t ht)).trans ?_)
      nlinarith
    calc ‖τ t‖ ≤ 2 * ‖k • (ω t ⨯₃ bodyField (R t) (b t) - β t)‖ * ‖bodyField (R t) (b t)‖ :=
          norm_cross_le _ _
      _ = 2 * (k * ‖ω t ⨯₃ bodyField (R t) (b t) - β t‖) * ‖bodyField (R t) (b t)‖ := by
          rw [norm_smul, Real.norm_of_nonneg hk.le]
      _ ≤ 2 * (k * ((6 * M + 2 * G) * W)) * (3 * M) := by have := hB t ht; gcongr
      _ = _ := by rw [hKt]; ring
  have hWW : W ≤ W ^ 2 := by nlinarith
  have hJω : ∀ t ∈ S, ‖J *ᵥ ω t‖ ≤ mJ * W := fun t ht =>
    (hmJb _).trans (by have := hω t ht; gcongr)
  have hgy : ∀ t ∈ S, ‖ω t ⨯₃ (J *ᵥ ω t)‖ ≤ 2 * mJ * W ^ 2 := fun t ht => by
    calc _ ≤ 2 * ‖ω t‖ * ‖J *ᵥ ω t‖ := norm_cross_le _ _
      _ ≤ 2 * W * (mJ * W) := by have := hω t ht; have := hJω t ht; gcongr
      _ = _ := by ring
  have haI : ∀ t ∈ S, a t = -(J⁻¹ *ᵥ (ω t ⨯₃ (J *ᵥ ω t))) + J⁻¹ *ᵥ τ t := fun t ht => by
    rw [← hJ.inv_mulVec (a t), hE t (hS0 t ht), mulVec_add, mulVec_neg]
  have han : ∀ t ∈ S, ‖a t‖ ≤ Ka * W ^ 2 := fun t ht => by
    rw [← hJ.inv_mulVec (a t), hE t (hS0 t ht)]
    refine (hmIb _).trans ?_
    rw [hKa, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hmI
    refine (norm_add_le _ _).trans ?_
    rw [norm_neg]
    have h1 := hgy t ht
    have h2 := hτn t ht
    have h3 := mul_le_mul_of_nonneg_left hWW hKtn
    show ‖_‖ + ‖τ t‖ ≤ _
    linarith
  -- the gyroscopic part of the inertial angular acceleration
  set V : ℝ → Vec3 := fun t => R t *ᵥ (J⁻¹ *ᵥ (ω t ⨯₃ (J *ᵥ ω t))) with hV
  have hVd : ∀ t ∈ S, HasDerivWithinAt V
      (R t *ᵥ (ω t ⨯₃ (J⁻¹ *ᵥ (ω t ⨯₃ (J *ᵥ ω t))) +
        J⁻¹ *ᵥ (a t ⨯₃ (J *ᵥ ω t) + ω t ⨯₃ (J *ᵥ a t)))) S t := by
    intro t ht
    have h0 := (ha t (hS0 t ht)).mono hSs
    refine (hasDerivWithinAt_matrix_mulVec
      (fun i l => (hm.attitude t (hS0 t ht) i l).mono hSs)
      (hasDerivWithinAt_mulVec J⁻¹ (hasDerivWithinAt_cross h0
        (hasDerivWithinAt_mulVec J h0)))).congr_deriv ?_
    rw [← mulVec_mulVec, skew_mulVec, ← mulVec_add]
  have hVn : ∀ t ∈ S, ‖R t *ᵥ (ω t ⨯₃ (J⁻¹ *ᵥ (ω t ⨯₃ (J *ᵥ ω t))) +
        J⁻¹ *ᵥ (a t ⨯₃ (J *ᵥ ω t) + ω t ⨯₃ (J *ᵥ a t)))‖ ≤ K₁ * W ^ 3 := by
    intro t ht
    have h1 := hω t ht
    have h2 := hgy t ht
    have h3 := han t ht
    have h4 := hJω t ht
    refine (hR t ht _).trans ?_
    rw [hK₁, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    have e1 : ‖ω t ⨯₃ (J⁻¹ *ᵥ (ω t ⨯₃ (J *ᵥ ω t)))‖ ≤ 2 * W * (mI * (2 * mJ * W ^ 2)) :=
      (norm_cross_le _ _).trans (by have := hmIb (ω t ⨯₃ (J *ᵥ ω t)); gcongr
                                    exact this.trans (by gcongr))
    have e2 : ‖a t ⨯₃ (J *ᵥ ω t)‖ ≤ 2 * (Ka * W ^ 2) * (mJ * W) :=
      (norm_cross_le _ _).trans (by gcongr)
    have e3 : ‖ω t ⨯₃ (J *ᵥ a t)‖ ≤ 2 * W * (mJ * (Ka * W ^ 2)) :=
      (norm_cross_le _ _).trans (by have := hmJb (a t); gcongr
                                    exact this.trans (by gcongr))
    have e4 : ‖J⁻¹ *ᵥ (a t ⨯₃ (J *ᵥ ω t) + ω t ⨯₃ (J *ᵥ a t))‖ ≤
        mI * (2 * (Ka * W ^ 2) * (mJ * W) + 2 * W * (mJ * (Ka * W ^ 2))) :=
      (hmIb _).trans (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add e2 e3)) hmI)
    refine (norm_add_le _ _).trans ((add_le_add e1 e4).trans (le_of_eq ?_))
    ring
  have hVl : ∀ t ∈ S, ‖V t - V z‖ ≤ K₁ * W ^ 3 * h := fun t ht => by
    refine ((convex_Icc z (z + h)).norm_image_sub_le_of_norm_hasDerivWithin_le hVd hVn
      hzS ht).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [Real.norm_of_nonneg (by linarith [ht.1])]; linarith [ht.2]
  refine ⟨?_, ?_, ?_⟩
  · -- the inertial angular velocity
    have hΩ : ∀ t ∈ S, HasDerivWithinAt (fun t => R t *ᵥ ω t + t • V z)
        (R t *ᵥ a t + V z) S t := by
      intro t ht
      have h1 := hasDerivWithinAt_matrix_mulVec
        (fun i l => (hm.attitude t (hS0 t ht) i l).mono hSs) ((ha t (hS0 t ht)).mono hSs)
      have h2 : HasDerivWithinAt (fun t : ℝ => t • V z) (V z) S t := by
        simpa using ((hasDerivAt_id t).smul_const (V z)).hasDerivWithinAt
      refine (h1.add h2).congr_deriv ?_
      rw [← mulVec_mulVec, skew_mulVec, cross_self, mulVec_zero, zero_add]
    have hΩn : ∀ t ∈ S, ‖R t *ᵥ a t + V z‖ ≤ K₁ * W ^ 3 * h + K₂ * W := by
      intro t ht
      have e : R t *ᵥ a t + V z = -(V t - V z) + R t *ᵥ (J⁻¹ *ᵥ τ t) := by
        rw [haI t ht, mulVec_add, mulVec_neg]
        simp only [hV]
        abel
      rw [e]
      refine (norm_add_le _ _).trans ?_
      rw [norm_neg]
      refine add_le_add (hVl t ht) ((hR t ht _).trans ?_)
      rw [hK₂]
      have h1 := (hmIb (τ t)).trans (mul_le_mul_of_nonneg_left (hτn t ht) hmI)
      linarith
    have h1 := (convex_Icc z (z + h)).norm_image_sub_le_of_norm_hasDerivWithin_le hΩ hΩn
      hzS hzS'
    rw [hd] at h1
    have h2 : h • V z = (R (z + h) *ᵥ ω (z + h) + (z + h) • V z - (R z *ᵥ ω z + z • V z)) -
        (R (z + h) *ᵥ ω (z + h) - R z *ᵥ ω z) := by
      rw [add_smul]; abel
    have h3 : ‖V z‖ * h = ‖h • V z‖ := by
      rw [norm_smul, Real.norm_of_nonneg hh, mul_comm]
    show ‖V z‖ * h ≤ _
    rw [h3, h2]
    refine (norm_sub_le _ _).trans ?_
    have p1 : 0 ≤ W ^ 3 * h * h := by positivity
    have p2 : 0 ≤ W * h := by positivity
    nlinarith [mul_nonneg (add_nonneg (add_nonneg hK₂n (mul_nonneg zero_le_three hKtn)) hK₃n) p1,
      mul_nonneg (add_nonneg (add_nonneg hK₁n (mul_nonneg zero_le_three hKtn)) hK₃n) p2]
  · -- the angular momentum
    have hp : ∀ t ∈ S, HasDerivWithinAt (fun t => R t *ᵥ (J *ᵥ ω t)) (R t *ᵥ τ t) S t := by
      intro t ht
      refine (hasDerivWithinAt_matrix_mulVec
        (fun i l => (hm.attitude t (hS0 t ht) i l).mono hSs)
        (hasDerivWithinAt_mulVec J ((ha t (hS0 t ht)).mono hSs))).congr_deriv ?_
      rw [hE t (hS0 t ht), ← mulVec_mulVec, skew_mulVec, ← mulVec_add]
      congr 1
      abel
    have h1 := (convex_Icc z (z + h)).norm_image_sub_le_of_norm_hasDerivWithin_le hp
      (fun t ht => (hR t ht _).trans (mul_le_mul_of_nonneg_left (hτn t ht) (by norm_num)))
      hzS hzS'
    rw [hd] at h1
    refine h1.trans ?_
    have p2 : 0 ≤ W * h := by positivity
    nlinarith [mul_nonneg (add_nonneg (add_nonneg hK₁n hK₂n) hK₃n) p2]
  · -- the energy
    have he := (convex_Icc z (z + h)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun t => 1 / 2 * (ω t ⬝ᵥ (J *ᵥ ω t))) (C := K₃ * W ^ 2)
      (fun t ht => (hm.hasDeriv_energy hJs (hS0 t ht)).mono hSs) (fun t ht => ?_) hzS hzS'
    · rw [hd, Real.norm_eq_abs] at he
      refine he.trans ?_
      have p2 : 0 ≤ W ^ 2 * h := by positivity
      nlinarith [mul_nonneg (add_nonneg (add_nonneg hK₁n hK₂n) (mul_nonneg zero_le_three hKtn)) p2]
    · have h1 := hx t ht
      have h2 := hβn t ht
      rw [Real.norm_eq_abs]
      set x := ω t ⨯₃ bodyField (R t) (b t)
      have e1 : |x ⬝ᵥ x| ≤ 3 * (6 * M * W) * (6 * M * W) := (abs_dot_le _ _).trans (by gcongr)
      have e2 : |β t ⬝ᵥ x| ≤ 3 * (2 * G) * (6 * M * W) := (abs_dot_le _ _).trans (by gcongr)
      calc |-k * (x ⬝ᵥ x) + k * (β t ⬝ᵥ x)| ≤ k * |x ⬝ᵥ x| + k * |β t ⬝ᵥ x| := by
            refine (abs_add_le _ _).trans (le_of_eq ?_)
            rw [abs_mul, abs_mul, abs_neg, abs_of_pos hk]
        _ ≤ k * (3 * (6 * M * W) * (6 * M * W)) + k * (3 * (2 * G) * (6 * M * W)) := by gcongr
        _ ≤ K₃ * W ^ 2 := by
            rw [hK₃]
            have := mul_le_mul_of_nonneg_left hWW (show 0 ≤ 3 * k * (2 * G) * (6 * M) by positivity)
            nlinarith

/-- Near every time of a window there is a time at which the dissipation is small, and it is
also small a time `h` later. -/
lemma IsDampedMotion.exists_small {β ω : ℝ → Vec3} {R : ℝ → Matrix (Fin 3) (Fin 3) ℝ}
    (hm : IsDampedMotion J k b β ω R) (hJs : J.IsSymm) (hk : 0 < k) {G : ℝ}
    (hβ : ∀ t, 0 ≤ t → β t ⬝ᵥ β t ≤ 3 * G ^ 2) {s r e δ h : ℝ} (hs : 0 ≤ s) (hsr : s ≤ r)
    (hδ : 0 < δ) (hh : 0 ≤ h) (hre : r + δ + h ≤ e) :
    ∃ z ∈ Ioo r (r + δ),
      ‖ω z ⨯₃ bodyField (R z) (b z)‖ ^ 2 + ‖ω (z + h) ⨯₃ bodyField (R (z + h)) (b (z + h))‖ ^ 2 ≤
        2 / k * (2 * (1 / 2 * (ω s ⬝ᵥ (J *ᵥ ω s)) - 1 / 2 * (ω e ⬝ᵥ (J *ᵥ ω e)) +
          3 * k / 2 * G ^ 2 * (e - s)) / δ + 3 * k * G ^ 2) := by
  set E : ℝ → ℝ := fun t => 1 / 2 * (ω t ⬝ᵥ (J *ᵥ ω t)) with hEdef
  set E' : ℝ → ℝ := fun t => -k * ((ω t ⨯₃ bodyField (R t) (b t)) ⬝ᵥ
    (ω t ⨯₃ bodyField (R t) (b t))) + k * (β t ⬝ᵥ (ω t ⨯₃ bodyField (R t) (b t))) with hE'
  have hr : 0 ≤ r := hs.trans hsr
  have hd : ∀ t, 0 < t → HasDerivAt E (E' t) t := fun t ht =>
    (hm.hasDeriv_energy hJs ht.le).hasDerivAt (Ici_mem_nhds ht)
  have hc : ContinuousOn E (Ici 0) := fun t ht =>
    (hm.hasDeriv_energy hJs ht).continuousWithinAt
  have hgrow : ∀ {t u}, 0 ≤ t → t ≤ u → E u ≤ E t + 3 * k / 2 * G ^ 2 * (u - t) :=
    fun ht htu => hm.energy_growth hJs hk.le hβ ht htu
  obtain ⟨z, hz, hzd⟩ := exists_hasDerivAt_eq_slope (fun t => E t + E (t + h))
    (fun t => E' t + E' (t + h)) (show r < r + δ by linarith)
    ((hc.mono (show Icc r (r + δ) ⊆ Ici 0 from fun t ht => hr.trans ht.1)).add
      (hc.comp (by fun_prop) (show MapsTo (fun t => t + h) (Icc r (r + δ)) (Ici 0) from
        fun t ht => add_nonneg (hr.trans ht.1) hh)))
    (fun t ht => (hd t (lt_of_le_of_lt hr ht.1)).add
      ((hd (t + h) (by linarith [ht.1])).comp_add_const t h))
  refine ⟨z, hz, ?_⟩
  have hz0 : 0 ≤ z := hr.trans hz.1.le
  have h1 := damped_rate_le hk.le (x := ω z ⨯₃ bodyField (R z) (b z)) (hβ z hz0)
  have h2 := damped_rate_le hk.le (x := ω (z + h) ⨯₃ bodyField (R (z + h)) (b (z + h)))
    (hβ (z + h) (by linarith))
  have h3 := norm_sq_le_dot_self (ω z ⨯₃ bodyField (R z) (b z))
  have h4 := norm_sq_le_dot_self (ω (z + h) ⨯₃ bodyField (R (z + h)) (b (z + h)))
  set γ := 3 * k / 2 * G ^ 2 with hγ
  have hγn : 0 ≤ γ := by positivity
  set Δ := E s - E e + γ * (e - s) with hΔ
  have g1 := hgrow hs hsr
  have g2 := hgrow (show 0 ≤ r + δ by linarith) (show r + δ ≤ e by linarith)
  have g3 := hgrow hs (show s ≤ r + h by linarith)
  have g4 := hgrow (show 0 ≤ r + δ + h by linarith) hre
  have h5 : -(2 * Δ / δ) ≤ E' z + E' (z + h) := by
    rw [hzd, add_sub_cancel_left, ← neg_div]
    refine div_le_div_of_nonneg_right ?_ hδ.le
    rw [hΔ]
    have k1 : 0 ≤ γ * δ := by positivity
    linarith
  have h6 : k / 2 * (‖ω z ⨯₃ bodyField (R z) (b z)‖ ^ 2 +
      ‖ω (z + h) ⨯₃ bodyField (R (z + h)) (b (z + h))‖ ^ 2) ≤ 2 * Δ / δ + 3 * k * G ^ 2 := by
    have k1 := mul_le_mul_of_nonneg_left (add_le_add h3 h4) (show 0 ≤ k / 2 by positivity)
    simp only [hE'] at h5
    linarith
  calc _ = 2 / k * (k / 2 * (‖ω z ⨯₃ bodyField (R z) (b z)‖ ^ 2 +
      ‖ω (z + h) ⨯₃ bodyField (R (z + h)) (b (z + h))‖ ^ 2)) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left h6 (by positivity)

end SpaceflightMath

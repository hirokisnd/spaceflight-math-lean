import SpaceflightMath.DetumblingStatement
import SpaceflightMath.Conventions

/-!
# Magnetic detumbling stops every tumble

`detumbling_converges`: under the law `m = k (ω × B)` the angular velocity of every motion tends
to zero, for every inertia matrix, if the magnetic field sweeps.

That a dipole field on a circular polar orbit sweeps is proved in `SpaceflightMath.PolarOrbit`.

Idea: the kinetic energy decreases at the rate `k |ω × B|²`, so `ω × B → 0`.  Then the torque
tends to zero, so the angular momentum is almost constant in inertial space during each window.
At a time in the window at which the field is orthogonal to the momentum, the velocity is almost
parallel to the field and hence almost orthogonal to the momentum, so the energy is small.
-/

open Matrix Set Filter Topology

namespace SpaceflightMath

lemma hasDerivWithinAt_cross {u v : ℝ → Vec3} {u' v' : Vec3} {s : Set ℝ} {t : ℝ}
    (hu : HasDerivWithinAt u u' s t) (hv : HasDerivWithinAt v v' s t) :
    HasDerivWithinAt (fun t => u t ⨯₃ v t) (u' ⨯₃ v t + u t ⨯₃ v') s t := by
  have hu := hasDerivWithinAt_pi.1 hu
  have hv := hasDerivWithinAt_pi.1 hv
  rw [hasDerivWithinAt_pi]
  have key : ∀ i j l m, HasDerivWithinAt (fun t => u t i * v t j - u t l * v t m)
      (u' i * v t j + u t i * v' j - (u' l * v t m + u t l * v' m)) s t :=
    fun i j l m => ((hu i).mul (hv j)).sub ((hu l).mul (hv m))
  intro i
  simp only [cross_apply]
  fin_cases i
  · refine (key 1 2 2 1).congr_deriv ?_
    simp; ring
  · refine (key 2 0 0 2).congr_deriv ?_
    simp; ring
  · refine (key 0 1 1 0).congr_deriv ?_
    simp; ring

/-- Product rule for a matrix, given entry by entry, times a vector. -/
lemma hasDerivWithinAt_matrix_mulVec {A : ℝ → Matrix (Fin 3) (Fin 3) ℝ}
    {A' : Matrix (Fin 3) (Fin 3) ℝ} {u : ℝ → Vec3} {u' : Vec3} {s : Set ℝ} {t : ℝ}
    (hA : ∀ i l, HasDerivWithinAt (fun t => A t i l) (A' i l) s t)
    (hu : HasDerivWithinAt u u' s t) :
    HasDerivWithinAt (fun t => A t *ᵥ u t) (A' *ᵥ u t + A t *ᵥ u') s t := by
  rw [hasDerivWithinAt_pi]
  intro i
  exact hasDerivWithinAt_dot (u := fun t => A t i) (hasDerivWithinAt_pi.2 (hA i)) hu

lemma skew_transpose (x : Vec3) : (skew x)ᵀ = -skew x := by
  ext i l
  fin_cases i <;> fin_cases l <;> simp [skew]

lemma dot_self_nonneg' (x : Vec3) : 0 ≤ x ⬝ᵥ x := by
  simp only [dotProduct, Fin.sum_univ_three]
  nlinarith [mul_self_nonneg (x 0), mul_self_nonneg (x 1), mul_self_nonneg (x 2)]

lemma norm_sq_le_dot_self (x : Vec3) : ‖x‖ ^ 2 ≤ x ⬝ᵥ x := by
  have h : ‖x‖ ≤ Real.sqrt (x ⬝ᵥ x) := by
    rw [pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
    intro i
    refine Real.abs_le_sqrt ?_
    have := Finset.single_le_sum (f := fun i => x i * x i)
      (fun i _ => mul_self_nonneg _) (Finset.mem_univ i)
    simpa [dotProduct, sq] using this
  calc ‖x‖ ^ 2 ≤ Real.sqrt (x ⬝ᵥ x) ^ 2 := by gcongr
    _ = x ⬝ᵥ x := Real.sq_sqrt (dot_self_nonneg' x)

/-- Lagrange's identity. -/
lemma lagrange_identity (w B y : Vec3) :
    (B ⬝ᵥ B) * (w ⬝ᵥ y) = (w ⬝ᵥ B) * (B ⬝ᵥ y) + (w ⨯₃ B) ⬝ᵥ (y ⨯₃ B) := by
  simp [dotProduct, Fin.sum_univ_three, cross_apply]
  ring

lemma norm_mulVec_le_of_entry {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : ∀ i l, |A i l| ≤ 1)
    (v : Vec3) : ‖A *ᵥ v‖ ≤ 3 * ‖v‖ := by
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  have h1 : ‖A i‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).2 fun l => hA i l
  calc ‖(A *ᵥ v) i‖ = |A i ⬝ᵥ v| := rfl
    _ ≤ 3 * ‖A i‖ * ‖v‖ := abs_dot_le _ _
    _ ≤ 3 * 1 * ‖v‖ := by gcongr
    _ = 3 * ‖v‖ := by ring

section
variable {J : Matrix (Fin 3) (Fin 3) ℝ} {k : ℝ} {b : ℝ → Vec3} {ω : ℝ → Vec3}
  {R : ℝ → Matrix (Fin 3) (Fin 3) ℝ}

/-- Orthogonality is preserved by `R' = c R [ω]ₓ`. -/
lemma orthogonal_of_kinematics {c : ℝ → ℝ}
    (hR : ∀ t, 0 ≤ t → ∀ i l,
      HasDerivWithinAt (fun s => R s i l) (c t * (R t * skew (ω t)) i l) (Ici 0) t)
    (h0 : R 0 * (R 0)ᵀ = 1) {t : ℝ} (ht : 0 ≤ t) : R t * (R t)ᵀ = 1 := by
  ext i l
  have hd : ∀ t, 0 ≤ t → HasDerivWithinAt (fun s => R s i ⬝ᵥ R s l) 0 (Ici 0) t := by
    intro t ht
    have := hasDerivWithinAt_dot (u := fun s => R s i) (v := fun s => R s l)
      (hasDerivWithinAt_pi.2 (hR t ht i)) (hasDerivWithinAt_pi.2 (hR t ht l))
    refine this.congr_deriv ?_
    simp [Matrix.mul_apply, dotProduct, Fin.sum_univ_three, skew]
    ring
  have h1 := lipschitz_of_deriv_bound (C := 0) hd (by simp) t ht 0 le_rfl
  simp only [zero_mul, abs_nonpos_iff, sub_eq_zero] at h1
  rw [← h0]
  exact h1

lemma entry_le_one {A : Matrix (Fin 3) (Fin 3) ℝ} (h : A * Aᵀ = 1) (i l : Fin 3) :
    |A i l| ≤ 1 := by
  have h1 : A i ⬝ᵥ A i = 1 := by
    have := congrFun (congrFun h i) i
    simpa [Matrix.mul_apply, dotProduct] using this
  have h2 : ‖A i‖ ≤ 1 := by nlinarith [norm_sq_le_dot_self (A i), norm_nonneg (A i)]
  exact (norm_le_pi_norm (A i) l).trans h2

theorem IsDetumblingMotion.orthogonal_forever (h : IsDetumblingMotion J k b ω R) {t : ℝ}
    (ht : 0 ≤ t) : R t * (R t)ᵀ = 1 :=
  orthogonal_of_kinematics (c := fun _ => 1) (by simpa using h.attitude) h.orthogonal ht

/-- Derivative of the rotational energy when the vector field is run at speed `c`. -/
lemma hasDeriv_kinetic_aux (hJ : J.IsSymm) {t c : ℝ} {a B : Vec3} {s : Set ℝ}
    (ha : HasDerivWithinAt ω (c • a) s t)
    (hE : J *ᵥ a = -(ω t ⨯₃ (J *ᵥ ω t)) + dipoleCommand k (ω t) B ⨯₃ B) :
    HasDerivWithinAt (fun t => 1 / 2 * (ω t ⬝ᵥ (J *ᵥ ω t)))
      (c * -(k * ((ω t ⨯₃ B) ⬝ᵥ (ω t ⨯₃ B)))) s t := by
  refine ((hasDerivWithinAt_dot ha (hasDerivWithinAt_mulVec J ha)).const_mul
    (1 / 2)).congr_deriv ?_
  have hsymm : (c • a) ⬝ᵥ (J *ᵥ ω t) = c * (ω t ⬝ᵥ (J *ᵥ a)) := by
    rw [smul_dotProduct, smul_eq_mul, dotProduct_mulVec, ← mulVec_transpose, hJ.eq,
      dotProduct_comm]
  rw [hsymm, mulVec_smul, dotProduct_smul, hE]
  simp [dipoleCommand, dotProduct, Fin.sum_univ_three, cross_apply]
  ring

theorem IsDetumblingMotion.hasDeriv_kinetic (h : IsDetumblingMotion J k b ω R)
    (hJ : J.IsSymm) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun t => 1 / 2 * (ω t ⬝ᵥ (J *ᵥ ω t)))
      (-(k * ((ω t ⨯₃ bodyField (R t) (b t)) ⬝ᵥ (ω t ⨯₃ bodyField (R t) (b t)))))
      (Ici 0) t := by
  obtain ⟨a, ha, hE⟩ := h.euler t ht
  simpa using hasDeriv_kinetic_aux (c := 1) hJ (by simpa using ha) hE

/-- The rotational energy `½ ω ⬝ J ω` never increases. This needs no condition on the field. -/
theorem IsDetumblingMotion.kinetic_antitone (h : IsDetumblingMotion J k b ω R)
    (hJ : J.IsSymm) (hk : 0 ≤ k) :
    AntitoneOn (fun t => 1 / 2 * (ω t ⬝ᵥ (J *ᵥ ω t))) (Ici 0) := by
  refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0)
    (fun t ht => (h.hasDeriv_kinetic hJ ht).continuousWithinAt)
    (f' := fun t => -(k * ((ω t ⨯₃ bodyField (R t) (b t)) ⬝ᵥ
      (ω t ⨯₃ bodyField (R t) (b t))))) ?_ ?_
  · intro t ht
    rw [interior_Ici] at ht ⊢
    exact (h.hasDeriv_kinetic hJ (le_of_lt ht)).mono Ioi_subset_Ici_self
  · intro t _
    exact neg_nonpos.2 (mul_nonneg hk (dot_self_nonneg' _))

/-- **Magnetic detumbling stops every tumble.**

Let a rigid spacecraft with any symmetric positive definite inertia matrix `J` use the magnetic
dipole `m = k (ω × B)` with `k > 0`, in a sweeping magnetic field.  Then the angular velocity of
*every* motion tends to zero, from any initial attitude and any initial angular velocity. -/
theorem detumbling_converges (hJsymm : J.IsSymm) (hJ : PositiveDefinite J) (hk : 0 < k)
    (hb : IsSweepingField b) (h : IsDetumblingMotion J k b ω R) :
    Tendsto ω atTop (𝓝 0) := by
  obtain ⟨j, hj, hjb⟩ := hJ.exists_lower_bound
  obtain ⟨mJ, hmJ, hmJb⟩ := exists_mulVec_bound J
  obtain ⟨b', C₀, hb'⟩ := hb.smooth
  obtain ⟨M₀, hM₀⟩ := hb.bounded
  obtain ⟨c, hc, hcb⟩ := hb.nonvanishing
  obtain ⟨T, hT, hsweep⟩ := hb.sweeps
  obtain ⟨C, hC, hCb⟩ : ∃ C, 0 ≤ C ∧ ∀ t, 0 ≤ t → ‖b' t‖ ≤ C :=
    ⟨|C₀|, abs_nonneg _, fun t ht => (hb' t ht).2.trans (le_abs_self _)⟩
  obtain ⟨M, hM, hMb⟩ : ∃ M, 0 ≤ M ∧ ∀ t, 0 ≤ t → ‖b t‖ ≤ M :=
    ⟨|M₀|, abs_nonneg _, fun t ht => (hM₀ t ht).trans (le_abs_self _)⟩
  -- the rotation matrix
  have hO := fun t (ht : 0 ≤ t) => h.orthogonal_forever ht
  have hRb : ∀ t, 0 ≤ t → ∀ v, ‖R t *ᵥ v‖ ≤ 3 * ‖v‖ := fun t ht =>
    norm_mulVec_le_of_entry (entry_le_one (hO t ht))
  have hRtb : ∀ t, 0 ≤ t → ∀ v, ‖(R t)ᵀ *ᵥ v‖ ≤ 3 * ‖v‖ := fun t ht =>
    norm_mulVec_le_of_entry fun i l => entry_le_one (hO t ht) l i
  -- the field in body coordinates
  set B : ℝ → Vec3 := fun t => bodyField (R t) (b t) with hBdef
  have hBb : ∀ t, 0 ≤ t → ‖B t‖ ≤ 3 * M := fun t ht =>
    (hRtb t ht _).trans (by have := hMb t ht; gcongr)
  have hBB : ∀ t, 0 ≤ t → B t ⬝ᵥ B t = b t ⬝ᵥ b t := fun t ht => by
    simp only [hBdef, bodyField]
    rw [dotProduct_mulVec, vecMul_transpose, mulVec_mulVec, hO t ht, one_mulVec]
  have hB' : ∀ t, 0 ≤ t →
      HasDerivWithinAt B (-(ω t ⨯₃ B t) + (R t)ᵀ *ᵥ b' t) (Ici 0) t := by
    intro t ht
    have := hasDerivWithinAt_matrix_mulVec (A := fun t => (R t)ᵀ) (A' := (R t * skew (ω t))ᵀ)
      (fun i l => h.attitude t ht l i) (hb' t ht).1
    refine this.congr_deriv ?_
    rw [transpose_mul, skew_transpose, ← mulVec_mulVec, neg_mulVec, skew_mulVec]
    rfl
  -- the angular velocity is bounded
  set V : ℝ → ℝ := fun t => 1 / 2 * (ω t ⬝ᵥ (J *ᵥ ω t)) with hV
  have hanti : AntitoneOn V (Ici 0) := h.kinetic_antitone hJsymm hk.le
  have hVlow : ∀ t, j / 2 * ‖ω t‖ ^ 2 ≤ V t := fun t => by
    have h1 := hjb (ω t)
    simp only [hV]; linarith
  have hVnn : ∀ t, 0 ≤ V t := fun t => le_trans (by positivity) (hVlow t)
  obtain ⟨w, hw, hωb⟩ : ∃ w, 0 ≤ w ∧ ∀ t, 0 ≤ t → ‖ω t‖ ≤ w := by
    refine ⟨2 * V 0 / j + 1, by have := hVnn 0; positivity, fun t ht => ?_⟩
    have h1 := (hVlow t).trans (hanti (mem_Ici.2 le_rfl) (mem_Ici.2 ht) ht)
    have h2 : ‖ω t‖ ^ 2 ≤ 2 * V 0 / j := by
      rw [le_div_iff₀ hj]; linarith
    nlinarith [sq_nonneg (‖ω t‖ - 1), norm_nonneg (ω t)]
  -- the vector `x = ω × B`, which carries torque and dissipation
  set x : ℝ → Vec3 := fun t => ω t ⨯₃ B t with hx
  obtain ⟨X, hX, hxb⟩ : ∃ X, 0 ≤ X ∧ ∀ t, 0 ≤ t → ‖x t‖ ≤ X :=
    ⟨2 * w * (3 * M), by positivity, fun t ht => (norm_cross_le _ _).trans (by
      have h1 := hωb t ht
      have h2 := hBb t ht
      gcongr)⟩
  have hτb : ∀ t, 0 ≤ t → ‖(k • x t) ⨯₃ B t‖ ≤ 6 * k * M * ‖x t‖ := by
    intro t ht
    have h2 := hBb t ht
    calc ‖(k • x t) ⨯₃ B t‖ ≤ 2 * ‖k • x t‖ * ‖B t‖ := norm_cross_le _ _
      _ = 2 * (k * ‖x t‖) * ‖B t‖ := by rw [norm_smul, Real.norm_of_nonneg hk.le]
      _ ≤ 2 * (k * ‖x t‖) * (3 * M) := by gcongr
      _ = 6 * k * M * ‖x t‖ := by ring
  -- the angular acceleration is bounded
  choose! a ha hE using h.euler
  have hE : ∀ t, 0 ≤ t → J *ᵥ a t = -(ω t ⨯₃ (J *ᵥ ω t)) + (k • x t) ⨯₃ B t := hE
  obtain ⟨A, hA, hab⟩ : ∃ A, 0 ≤ A ∧ ∀ t, 0 ≤ t → ‖a t‖ ≤ A := by
    refine ⟨3 * (2 * w * (mJ * w) + 6 * k * M * X) / j, by positivity, fun t ht => ?_⟩
    have hJa : ‖J *ᵥ a t‖ ≤ 2 * w * (mJ * w) + 6 * k * M * X := by
      rw [hE t ht]
      have hωt := hωb t ht
      have b1 : ‖ω t ⨯₃ (J *ᵥ ω t)‖ ≤ 2 * w * (mJ * w) :=
        (norm_cross_le _ _).trans (by
          have := hmJb (ω t)
          gcongr
          exact this.trans (by gcongr))
      refine (norm_add_le _ _).trans (add_le_add (by rwa [norm_neg]) ?_)
      exact (hτb t ht).trans (by have := hxb t ht; gcongr)
    have h1 := hjb (a t)
    have h2 := (le_abs_self _).trans (abs_dot_le (a t) (J *ᵥ a t))
    rw [le_div_iff₀ hj]
    rcases (norm_nonneg (a t)).eq_or_lt with h0 | h0
    · rw [← h0]; simp; positivity
    · have h3 : j * ‖a t‖ ≤ 3 * ‖J *ᵥ a t‖ := by
        by_contra hcon
        have := mul_lt_mul_of_pos_right (not_le.1 hcon) h0
        nlinarith
      linarith
  -- the energy converges, so `x → 0`
  obtain ⟨L, hL⟩ : ∃ L, Tendsto V atTop (𝓝 L) := by
    have hanti' : Antitone fun t => V (max 0 t) := fun s t hst =>
      hanti (mem_Ici.2 (le_max_left _ _)) (mem_Ici.2 (le_max_left _ _)) (max_le_max le_rfl hst)
    have hbdd : BddBelow (range fun t => V (max 0 t)) :=
      ⟨0, by rintro _ ⟨t, rfl⟩; exact hVnn _⟩
    refine ⟨_, (tendsto_atTop_ciInf hanti' hbdd).congr' ?_⟩
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    rw [max_eq_right ht]
  have hxx : Tendsto (fun t => -k * (x t ⬝ᵥ x t)) atTop (𝓝 0) := by
    set X' := 2 * A * (3 * M) + 2 * w * (X + 3 * C) with hX'
    refine barbalat (g₁ := fun _ => 0) (f := V) (C := k * (3 * X' * X + 3 * X * X'))
      (fun t ht => (h.hasDeriv_kinetic hJsymm ht).congr_deriv (by
        show -(k * (x t ⬝ᵥ x t)) = 0 + -k * (x t ⬝ᵥ x t)
        ring)) hL tendsto_const_nhds ?_
    refine lipschitz_of_deriv_bound (fun t ht =>
      (hasDerivWithinAt_dot (hasDerivWithinAt_cross (ha t ht) (hB' t ht))
        (hasDerivWithinAt_cross (ha t ht) (hB' t ht))).const_mul (-k)) ?_
    intro t ht
    have hωt := hωb t ht
    have hat := hab t ht
    have hBt := hBb t ht
    have hxt := hxb t ht
    have hCt := hCb t ht
    have b0 : ‖-(ω t ⨯₃ B t) + (R t)ᵀ *ᵥ b' t‖ ≤ X + 3 * C := by
      refine (norm_add_le _ _).trans (add_le_add (by rw [norm_neg]; exact hxt) ?_)
      exact (hRtb t ht _).trans (by gcongr)
    have b1 : ‖a t ⨯₃ B t + ω t ⨯₃ (-(ω t ⨯₃ B t) + (R t)ᵀ *ᵥ b' t)‖ ≤ X' := by
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · exact (norm_cross_le _ _).trans (by gcongr)
      · exact (norm_cross_le _ _).trans (by gcongr)
    rw [abs_mul, abs_neg, abs_of_pos hk]
    refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add ?_ ?_)) hk.le
    · exact (abs_dot_le _ _).trans (by gcongr)
    · exact (abs_dot_le _ _).trans (by gcongr)
  have hxlim : Tendsto (fun t => ‖x t‖) atTop (𝓝 0) := by
    have hsq : Tendsto (fun t => ‖x t‖ ^ 2) atTop (𝓝 0) := by
      have hup : Tendsto (fun t => x t ⬝ᵥ x t) atTop (𝓝 0) := by
        have := hxx.const_mul (-(1 / k))
        rw [mul_zero] at this
        refine this.congr fun t => ?_
        field_simp
      exact squeeze_zero (fun t => by positivity) (fun t => norm_sq_le_dot_self _) hup
    simpa [Real.sqrt_sq (norm_nonneg _)] using hsq.sqrt
  -- the angular momentum in inertial coordinates
  set p : ℝ → Vec3 := fun t => R t *ᵥ (J *ᵥ ω t) with hp
  have hp' : ∀ t, 0 ≤ t → HasDerivWithinAt p (R t *ᵥ ((k • x t) ⨯₃ B t)) (Ici 0) t := by
    intro t ht
    refine (hasDerivWithinAt_matrix_mulVec (h.attitude t ht)
      (hasDerivWithinAt_mulVec J (ha t ht))).congr_deriv ?_
    rw [hE t ht, ← mulVec_mulVec, skew_mulVec, ← mulVec_add]
    congr 1
    abel
  -- the energy is small somewhere in every late window
  set N : ℝ := 3 * w * (3 * M) * (3 * M * (3 * (6 * k * M) * T)) +
    3 * (2 * (mJ * w) * (3 * M)) with hN
  have hNnn : 0 ≤ N := by positivity
  have hsmall : ∀ d, 0 ≤ d → ∀ s, 0 ≤ s → (∀ t, s ≤ t → ‖x t‖ ≤ d) →
      ∀ t, s + T ≤ t → c * (2 * V t) ≤ N * d := by
    intro d hd s hs hxd
    obtain ⟨r, hr, hr0⟩ := hsweep s hs (p s)
    have hr0' : 0 ≤ r := hs.trans hr.1
    have hdrift : ‖p r - p s‖ ≤ 3 * (6 * k * M) * T * d := by
      have h1 := (convex_Ici s).norm_image_sub_le_of_norm_hasDerivWithin_le
        (C := 3 * (6 * k * M * d))
        (fun t (ht : t ∈ Ici s) => (hp' t (hs.trans ht)).mono (Ici_subset_Ici.2 hs))
        (fun t (ht : t ∈ Ici s) => (hRb t (hs.trans ht) _).trans (by
          have h2 := hτb t (hs.trans ht)
          have h3 := hxd t ht
          gcongr
          exact h2.trans (by gcongr)))
        (mem_Ici.2 le_rfl) (mem_Ici.2 hr.1)
      refine h1.trans ?_
      have h4 : ‖r - s‖ ≤ T := by
        rw [Real.norm_of_nonneg (by linarith [hr.1])]; linarith [hr.2]
      calc 3 * (6 * k * M * d) * ‖r - s‖ ≤ 3 * (6 * k * M * d) * T := by gcongr
        _ = 3 * (6 * k * M) * T * d := by ring
    have hωr := hωb r hr0'
    have hBr := hBb r hr0'
    have hbr := hMb r hr0'
    have hxr := hxd r hr.1
    have hJr : ‖J *ᵥ ω r‖ ≤ mJ * w := (hmJb _).trans (by gcongr)
    have e1 : B r ⬝ᵥ (J *ᵥ ω r) = b r ⬝ᵥ (p r - p s) := by
      rw [dotProduct_sub, hr0, sub_zero]
      simp only [hBdef, bodyField, hp]
      rw [mulVec_transpose, ← dotProduct_mulVec]
    have e2 : |ω r ⬝ᵥ B r| ≤ 3 * w * (3 * M) := (abs_dot_le _ _).trans (by gcongr)
    have e3 : |B r ⬝ᵥ (J *ᵥ ω r)| ≤ 3 * M * (3 * (6 * k * M) * T * d) := by
      rw [e1]; exact (abs_dot_le _ _).trans (by gcongr)
    have e4 : |x r ⬝ᵥ ((J *ᵥ ω r) ⨯₃ B r)| ≤ 3 * d * (2 * (mJ * w) * (3 * M)) := by
      have : ‖(J *ᵥ ω r) ⨯₃ B r‖ ≤ 2 * (mJ * w) * (3 * M) :=
        (norm_cross_le _ _).trans (by gcongr)
      exact (abs_dot_le _ _).trans (by gcongr)
    have hid := lagrange_identity (ω r) (B r) (J *ᵥ ω r)
    have hle : (B r ⬝ᵥ B r) * (ω r ⬝ᵥ (J *ᵥ ω r)) ≤ N * d := by
      rw [hid]
      calc _ ≤ |ω r ⬝ᵥ B r| * |B r ⬝ᵥ (J *ᵥ ω r)| + |x r ⬝ᵥ ((J *ᵥ ω r) ⨯₃ B r)| := by
            rw [← abs_mul]
            exact add_le_add (le_abs_self _) (le_abs_self _)
        _ ≤ 3 * w * (3 * M) * (3 * M * (3 * (6 * k * M) * T * d)) +
            3 * d * (2 * (mJ * w) * (3 * M)) := by gcongr
        _ = N * d := by rw [hN]; ring
    have hVr : c * (2 * V r) ≤ N * d := by
      have h5 : 2 * V r = ω r ⬝ᵥ (J *ᵥ ω r) := by simp only [hV]; ring
      rw [h5]
      refine le_trans (mul_le_mul_of_nonneg_right ?_ ?_) hle
      · rw [hBB r hr0']; exact hcb r hr0'
      · rw [← h5]; linarith [hVnn r]
    intro t ht
    have hrt : r ≤ t := hr.2.trans ht
    have := hanti (mem_Ici.2 hr0') (mem_Ici.2 (hr0'.trans hrt)) hrt
    exact le_trans (by gcongr) hVr
  -- conclusion
  have hVlim : Tendsto V atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro e he
    set d := c * e / (N + 1) with hd
    have hdpos : 0 < d := by positivity
    obtain ⟨s, hs⟩ := (Metric.tendsto_atTop.1 hxlim) d hdpos
    refine ⟨max 0 s + T, fun t ht => ?_⟩
    have h1 := hsmall d hdpos.le (max 0 s) (le_max_left _ _) (fun t ht => by
      have := hs t ((le_max_right _ _).trans ht)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at this
      exact this.le) t ht
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hVnn t)]
    have h2 : N * d ≤ c * e := by
      rw [hd, mul_div_assoc', div_le_iff₀ (by positivity)]
      nlinarith [mul_pos hc he]
    have h3 : 2 * V t ≤ e := le_of_mul_le_mul_left (h1.trans h2) hc
    linarith
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hsq : Tendsto (fun t => ‖ω t‖ ^ 2) atTop (𝓝 0) := by
    have hup : Tendsto (fun t => 2 / j * V t) atTop (𝓝 0) := by
      simpa using hVlim.const_mul (2 / j)
    refine squeeze_zero (fun t => by positivity) (fun t => ?_) hup
    have := hVlow t
    rw [div_mul_eq_mul_div, le_div_iff₀ hj]
    linarith
  simpa [Real.sqrt_sq (norm_nonneg _)] using hsq.sqrt

end

end SpaceflightMath

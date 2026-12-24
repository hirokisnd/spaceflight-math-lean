import SpaceflightMath.Statement

/-!
# Global convergence of quaternion feedback attitude control

`attitude_control_converges`: every motion of the closed loop comes to rest at the target
attitude, whatever the initial attitude and tumbling rate, for every inertia matrix.
-/

open Matrix Set Filter Topology

namespace SpaceflightMath

/-! ### A Barbalat-type lemma -/

/-- If `f` converges, `f' = g₁ + g₂`, `g₁ → 0` and `g₂` is Lipschitz, then `g₂ → 0`. -/
lemma barbalat {f g₁ g₂ : ℝ → ℝ} {L C : ℝ}
    (hf : ∀ t, 0 ≤ t → HasDerivWithinAt f (g₁ t + g₂ t) (Ici 0) t)
    (hL : Tendsto f atTop (𝓝 L)) (h₁ : Tendsto g₁ atTop (𝓝 0))
    (h₂ : ∀ s, 0 ≤ s → ∀ t, 0 ≤ t → |g₂ s - g₂ t| ≤ C * |s - t|) :
    Tendsto g₂ atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro e he
  have hK : 0 < |C| + 1 := by positivity
  set K := |C| + 1 with hKdef
  set h := e / (4 * K) with hh
  have hpos : 0 < h := by positivity
  have hKh : K * h = e / 4 := by rw [hh]; field_simp
  obtain ⟨T₁, hT₁⟩ := (Metric.tendsto_atTop.1 hL) (e * h / 8) (by positivity)
  obtain ⟨T₂, hT₂⟩ := (Metric.tendsto_atTop.1 h₁) (e / 4) (by positivity)
  refine ⟨max 0 (max T₁ T₂), fun t ht => ?_⟩
  have ht0 : 0 ≤ t := le_trans (le_max_left _ _) ht
  have ht1 : T₁ ≤ t := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) ht
  have ht2 : T₂ ≤ t := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) ht
  obtain ⟨c, hc, hcd⟩ := exists_hasDerivAt_eq_slope f (fun s => g₁ s + g₂ s)
    (show t < t + h by linarith)
    (fun s hs => ((hf s (ht0.trans hs.1)).continuousWithinAt).mono
      (fun x hx => ht0.trans hx.1))
    (fun s hs => (hf s (ht0.trans hs.1.le)).hasDerivAt
      (Ici_mem_nhds (lt_of_le_of_lt ht0 hs.1)))
  have hfa := hT₁ t ht1
  have hfb := hT₁ (t + h) (by linarith)
  have hg := hT₂ c (ht2.trans hc.1.le)
  have hl := h₂ c (ht0.trans hc.1.le) t ht0
  rw [Real.dist_eq] at hfa hfb hg ⊢
  have hslope : g₁ c + g₂ c = (f (t + h) - f t) / h := by
    simpa using hcd
  have hs2 : (g₁ c + g₂ c) * h = f (t + h) - f t := by
    rw [hslope]; field_simp
  rw [abs_lt] at hfa hfb hg
  have hct : |c - t| ≤ h := by
    rw [abs_le]; constructor <;> linarith [hc.1, hc.2]
  have hl' : |g₂ c - g₂ t| ≤ e / 4 := by
    calc |g₂ c - g₂ t| ≤ C * |c - t| := hl
      _ ≤ K * |c - t| := by
          apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
          rw [hKdef]; linarith [le_abs_self C]
      _ ≤ K * h := mul_le_mul_of_nonneg_left hct hK.le
      _ = e / 4 := hKh
  have hb1 : g₁ c + g₂ c < e / 4 := by
    by_contra hcon
    have := mul_le_mul_of_nonneg_right (not_lt.1 hcon) hpos.le
    linarith [hfa.1, hfb.2]
  have hb2 : -(e / 4) < g₁ c + g₂ c := by
    by_contra hcon
    have := mul_le_mul_of_nonneg_right (not_lt.1 hcon) hpos.le
    linarith [hfa.2, hfb.1]
  rw [abs_le] at hl'
  rw [abs_lt]
  constructor <;> linarith [hg.1, hg.2, hl'.1, hl'.2]

/-- A bound on the derivative gives a Lipschitz bound on `[0, ∞)`. -/
lemma lipschitz_of_deriv_bound {g g' : ℝ → ℝ} {C : ℝ}
    (hg : ∀ t, 0 ≤ t → HasDerivWithinAt g (g' t) (Ici 0) t)
    (hb : ∀ t, 0 ≤ t → |g' t| ≤ C) :
    ∀ s, 0 ≤ s → ∀ t, 0 ≤ t → |g s - g t| ≤ C * |s - t| := by
  intro s hs t ht
  have := (convex_Ici (0 : ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun x hx => hg x hx) (fun x hx => by simpa using hb x hx)
    (show t ∈ Ici (0 : ℝ) from ht) (show s ∈ Ici (0 : ℝ) from hs)
  simpa using this

/-! ### Linear algebra in `ℝ³` with the sup norm -/

lemma abs_dot_le (x y : Vec3) : |x ⬝ᵥ y| ≤ 3 * ‖x‖ * ‖y‖ := by
  have hx := fun i => norm_le_pi_norm x i
  have hy := fun i => norm_le_pi_norm y i
  simp only [Real.norm_eq_abs] at hx hy
  have h : ∀ i, |x i * y i| ≤ ‖x‖ * ‖y‖ := fun i => by
    rw [abs_mul]; exact mul_le_mul (hx i) (hy i) (abs_nonneg _) (norm_nonneg _)
  simp only [dotProduct, Fin.sum_univ_three]
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  rw [abs_le] at *
  constructor <;> linarith [h0.1, h0.2, h1.1, h1.2, h2.1, h2.2]

lemma norm_cross_le (x y : Vec3) : ‖x ⨯₃ y‖ ≤ 2 * ‖x‖ * ‖y‖ := by
  have hx := fun i => norm_le_pi_norm x i
  have hy := fun i => norm_le_pi_norm y i
  simp only [Real.norm_eq_abs] at hx hy
  have h : ∀ i j, |x i * y j| ≤ ‖x‖ * ‖y‖ := fun i j => by
    rw [abs_mul]; exact mul_le_mul (hx i) (hy j) (abs_nonneg _) (norm_nonneg _)
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  have key : ∀ i j k l, |x i * y j - x k * y l| ≤ 2 * ‖x‖ * ‖y‖ := fun i j k l => by
    have h1 := h i j
    have h2 := h k l
    rw [abs_le] at *
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  rw [Real.norm_eq_abs, cross_apply]
  fin_cases i
  · exact key 1 2 2 1
  · exact key 2 0 0 2
  · exact key 0 1 1 0

/-- Every matrix is bounded. -/
lemma exists_mulVec_bound (M : Matrix (Fin 3) (Fin 3) ℝ) :
    ∃ m, 0 ≤ m ∧ ∀ x : Vec3, ‖M *ᵥ x‖ ≤ m * ‖x‖ := by
  refine ⟨3 * ∑ i, ‖M i‖, by positivity, fun x => ?_⟩
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  have h1 := abs_dot_le (M i) x
  have h2 : ‖M i‖ ≤ ∑ i, ‖M i‖ :=
    Finset.single_le_sum (f := fun i => ‖M i‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ i)
  calc ‖(M *ᵥ x) i‖ = |M i ⬝ᵥ x| := rfl
    _ ≤ 3 * ‖M i‖ * ‖x‖ := h1
    _ ≤ 3 * (∑ i, ‖M i‖) * ‖x‖ := by gcongr

/-- A positive definite matrix is uniformly positive definite. -/
lemma PositiveDefinite.exists_lower_bound {M : Matrix (Fin 3) (Fin 3) ℝ}
    (hM : PositiveDefinite M) :
    ∃ c, 0 < c ∧ ∀ x : Vec3, c * ‖x‖ ^ 2 ≤ x ⬝ᵥ (M *ᵥ x) := by
  have hcont : Continuous fun x : Vec3 => x ⬝ᵥ (M *ᵥ x) := by
    simp only [dotProduct, mulVec]; fun_prop
  have hne : (Metric.sphere (0 : Vec3) 1).Nonempty := ⟨fun _ => 1, by simp⟩
  obtain ⟨u, hu, hmin⟩ := (isCompact_sphere (0 : Vec3) 1).exists_isMinOn hne hcont.continuousOn
  have hu1 : ‖u‖ = 1 := by simpa using hu
  have hu0 : u ≠ 0 := by rintro rfl; simp at hu1
  refine ⟨_, hM u hu0, fun x => ?_⟩
  by_cases hx : x = 0
  · simp [hx]
  have hxn : 0 < ‖x‖ := norm_pos_iff.2 hx
  have hmem : (‖x‖⁻¹ • x) ∈ Metric.sphere (0 : Vec3) 1 := by
    simp [norm_smul, hxn.ne']
  have h := hmin hmem
  have h' : u ⬝ᵥ (M *ᵥ u) ≤ ‖x‖⁻¹ * (‖x‖⁻¹ * (x ⬝ᵥ (M *ᵥ x))) := by
    simpa [mulVec_smul, smul_dotProduct, dotProduct_smul] using h
  calc u ⬝ᵥ (M *ᵥ u) * ‖x‖ ^ 2
      ≤ ‖x‖⁻¹ * (‖x‖⁻¹ * (x ⬝ᵥ (M *ᵥ x))) * ‖x‖ ^ 2 := by gcongr
    _ = x ⬝ᵥ (M *ᵥ x) := by field_simp

/-! ### Derivatives of dot products -/

lemma hasDerivWithinAt_dot {u v : ℝ → Vec3} {u' v' : Vec3} {s : Set ℝ} {t : ℝ}
    (hu : HasDerivWithinAt u u' s t) (hv : HasDerivWithinAt v v' s t) :
    HasDerivWithinAt (fun t => u t ⬝ᵥ v t) (u' ⬝ᵥ v t + u t ⬝ᵥ v') s t := by
  have hu := hasDerivWithinAt_pi.1 hu
  have hv := hasDerivWithinAt_pi.1 hv
  have := ((hu 0).mul (hv 0)).add (((hu 1).mul (hv 1)).add ((hu 2).mul (hv 2)))
  refine (this.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun x => ?_) ?_ <;>
    simp [dotProduct, Fin.sum_univ_three] <;> ring

lemma hasDerivWithinAt_mulVec (M : Matrix (Fin 3) (Fin 3) ℝ) {u : ℝ → Vec3} {u' : Vec3}
    {s : Set ℝ} {t : ℝ} (hu : HasDerivWithinAt u u' s t) :
    HasDerivWithinAt (fun t => M *ᵥ u t) (M *ᵥ u') s t := by
  rw [hasDerivWithinAt_pi]
  intro i
  have := hasDerivWithinAt_dot (hasDerivWithinAt_const t s (M i)) hu
  simpa [mulVec] using this

/-! ### The closed loop -/

section
variable {J D : Matrix (Fin 3) (Fin 3) ℝ} {k : ℝ} {ω : ℝ → Vec3} {η : ℝ → ℝ} {ε : ℝ → Vec3}

/-- The Lyapunov function: spring energy plus rotational kinetic energy. -/
noncomputable def energy (J : Matrix (Fin 3) (Fin 3) ℝ) (k : ℝ) (ω : Vec3) (η : ℝ) (ε : Vec3) :
    ℝ :=
  k * (ε ⬝ᵥ ε + (1 - η) * (1 - η)) + 1 / 2 * (ω ⬝ᵥ (J *ᵥ ω))

/-- Derivative of the energy when the closed-loop vector field is run at speed `c`.
(The case `c = 1` is the closed loop itself; general `c` is used to prove existence.) -/
lemma hasDeriv_energy_aux (hJ : J.IsSymm) {t c : ℝ} {a : Vec3} {s : Set ℝ}
    (ha : HasDerivWithinAt ω (c • a) s t)
    (hE : J *ᵥ a = -(ω t ⨯₃ (J *ᵥ ω t)) + controlTorque k D (ε t) (ω t))
    (hη : HasDerivWithinAt η (c * (-(1 / 2) * (ε t ⬝ᵥ ω t))) s t)
    (hε : HasDerivWithinAt ε (c • ((1 / 2 : ℝ) • (η t • ω t + ε t ⨯₃ ω t))) s t) :
    HasDerivWithinAt (fun t => energy J k (ω t) (η t) (ε t)) (c * -(ω t ⬝ᵥ (D *ᵥ ω t))) s t := by
  have h1 := hasDerivWithinAt_dot hε hε
  have h2 := (hasDerivWithinAt_const t s (1 : ℝ)).sub hη
  have h3 := hasDerivWithinAt_dot ha (hasDerivWithinAt_mulVec J ha)
  refine (((h1.add (h2.mul h2)).const_mul k).add (h3.const_mul (1 / 2))).congr_deriv ?_
  have hsymm : (c • a) ⬝ᵥ (J *ᵥ ω t) = c * (ω t ⬝ᵥ (J *ᵥ a)) := by
    rw [smul_dotProduct, smul_eq_mul, dotProduct_mulVec, ← mulVec_transpose, hJ.eq,
      dotProduct_comm]
  rw [hsymm, mulVec_smul, dotProduct_smul, hE]
  simp only [controlTorque, dotProduct, Fin.sum_univ_three, cross_apply, Pi.add_apply,
    Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
  simp
  ring

/-- The quaternion norm is constant when the closed-loop vector field is run at speed `c`. -/
lemma hasDeriv_unit_aux {t c : ℝ} {s : Set ℝ}
    (hη : HasDerivWithinAt η (c * (-(1 / 2) * (ε t ⬝ᵥ ω t))) s t)
    (hε : HasDerivWithinAt ε (c • ((1 / 2 : ℝ) • (η t • ω t + ε t ⨯₃ ω t))) s t) :
    HasDerivWithinAt (fun t => η t * η t + ε t ⬝ᵥ ε t) 0 s t := by
  refine ((hη.mul hη).add (hasDerivWithinAt_dot hε hε)).congr_deriv ?_
  simp only [dotProduct, Fin.sum_univ_three, cross_apply, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul]
  simp
  ring

/-- The quaternion stays a unit quaternion. -/
theorem IsControlledMotion.unit_forever (h : IsControlledMotion J D k ω η ε) {t : ℝ}
    (ht : 0 ≤ t) : η t ^ 2 + ε t ⬝ᵥ ε t = 1 := by
  have := lipschitz_of_deriv_bound (C := 0) (g' := fun _ => 0)
    (fun t ht => hasDeriv_unit_aux (c := 1) (by simpa using h.scalar t ht)
      (by simpa using h.vector t ht)) (by simp) t ht 0 le_rfl
  have h0 := h.unit
  simp only [zero_mul, abs_nonpos_iff] at this
  nlinarith

theorem IsControlledMotion.hasDeriv_energy (h : IsControlledMotion J D k ω η ε)
    (hJ : J.IsSymm) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun t => energy J k (ω t) (η t) (ε t)) (-(ω t ⬝ᵥ (D *ᵥ ω t)))
      (Ici 0) t := by
  obtain ⟨a, ha, hE⟩ := h.euler t ht
  simpa using hasDeriv_energy_aux (c := 1) hJ (by simpa using ha) hE
    (by simpa using h.scalar t ht) (by simpa using h.vector t ht)

/-- The energy never increases. In particular the tumbling rate stays bounded during the whole
manoeuvre: `½ ω(t) ⬝ J ω(t)` never exceeds the initial energy. -/
theorem IsControlledMotion.energy_antitone (h : IsControlledMotion J D k ω η ε)
    (hJ : J.IsSymm) (hD : PositiveDefinite D) :
    AntitoneOn (fun t => energy J k (ω t) (η t) (ε t)) (Ici 0) := by
  refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0)
    (fun t ht => (h.hasDeriv_energy hJ ht).continuousWithinAt)
    (f' := fun t => -(ω t ⬝ᵥ (D *ᵥ ω t))) ?_ ?_
  · intro t ht
    rw [interior_Ici] at ht ⊢
    exact (h.hasDeriv_energy hJ (le_of_lt ht)).mono Ioi_subset_Ici_self
  · intro t _
    by_cases h0 : ω t = 0
    · simp [h0]
    · exact neg_nonpos.2 (hD _ h0).le

/-- **Global convergence of quaternion feedback attitude control.**

Let a rigid spacecraft with any symmetric positive definite inertia matrix `J` be controlled by
the torque `u = -k ε - D ω` with `k > 0` and `D` positive definite.  Then *every* motion of the
closed loop, from any initial attitude and any initial angular velocity, comes to rest
(`ω → 0`) at the target attitude (its rotation matrix tends to the identity). -/
theorem attitude_control_converges
    (hJsymm : J.IsSymm) (hJ : PositiveDefinite J) (hk : 0 < k) (hD : PositiveDefinite D)
    (h : IsControlledMotion J D k ω η ε) :
    Tendsto ω atTop (𝓝 0) ∧
      Tendsto (fun t => rotationMatrix (η t) (ε t)) atTop (𝓝 1) := by
  classical
  -- constants
  obtain ⟨j, hj, hjb⟩ := hJ.exists_lower_bound
  obtain ⟨d, hd, hdb⟩ := hD.exists_lower_bound
  obtain ⟨mJ, hmJ, hmJb⟩ := exists_mulVec_bound J
  obtain ⟨mD, hmD, hmDb⟩ := exists_mulVec_bound D
  -- the quaternion is bounded
  have hdotnn : ∀ x : Vec3, 0 ≤ x ⬝ᵥ x := fun x => by
    simp only [dotProduct, Fin.sum_univ_three]; nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)]
  have hη : ∀ t, 0 ≤ t → |η t| ≤ 1 := fun t ht => by
    have := h.unit_forever ht
    rw [abs_le]; constructor <;> nlinarith [hdotnn (ε t)]
  have hε : ∀ t, 0 ≤ t → ‖ε t‖ ≤ 1 := fun t ht => by
    have := h.unit_forever ht
    rw [pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    have hi : ε t i ^ 2 ≤ ε t ⬝ᵥ ε t := by
      have := Finset.single_le_sum (f := fun i => ε t i * ε t i)
        (fun i _ => mul_self_nonneg _) (Finset.mem_univ i)
      simpa [dotProduct, sq] using this
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> nlinarith [sq_nonneg (η t)]
  -- the angular velocity is bounded
  set V : ℝ → ℝ := fun t => energy J k (ω t) (η t) (ε t) with hV
  have hanti : AntitoneOn V (Ici 0) := h.energy_antitone hJsymm hD
  have hVlow : ∀ t, j / 2 * ‖ω t‖ ^ 2 ≤ V t := fun t => by
    have h1 := hjb (ω t)
    have h2 : 0 ≤ k * (ε t ⬝ᵥ ε t + (1 - η t) * (1 - η t)) :=
      mul_nonneg hk.le (add_nonneg (hdotnn _) (mul_self_nonneg _))
    simp only [hV, energy]; linarith
  obtain ⟨w, hw, hωb⟩ : ∃ w, 0 ≤ w ∧ ∀ t, 0 ≤ t → ‖ω t‖ ≤ w := by
    refine ⟨2 * V 0 / j + 1, ?_, fun t ht => ?_⟩
    · have : 0 ≤ V 0 := le_trans (by positivity) (hVlow 0)
      positivity
    · have h1 := (hVlow t).trans (hanti (show (0 : ℝ) ∈ Ici 0 from mem_Ici.2 le_rfl) ht ht)
      have h2 : ‖ω t‖ ^ 2 ≤ 2 * V 0 / j := by
        rw [le_div_iff₀ hj]; linarith
      nlinarith [sq_nonneg (‖ω t‖ - 1), norm_nonneg (ω t)]
  -- the angular acceleration is bounded
  choose! a ha hE using h.euler
  obtain ⟨A, hA, hab⟩ : ∃ A, 0 ≤ A ∧ ∀ t, 0 ≤ t → ‖a t‖ ≤ A := by
    refine ⟨3 * (2 * w * (mJ * w) + (k + mD * w)) / j, by positivity, fun t ht => ?_⟩
    have hJa : ‖J *ᵥ a t‖ ≤ 2 * w * (mJ * w) + (k + mD * w) := by
      rw [hE t ht, controlTorque]
      have hωt := hωb t ht
      have hεt := hε t ht
      have b1 : ‖ω t ⨯₃ (J *ᵥ ω t)‖ ≤ 2 * w * (mJ * w) :=
        (norm_cross_le _ _).trans (by
          have := hmJb (ω t)
          gcongr
          exact this.trans (by gcongr))
      have b2 : ‖k • ε t‖ ≤ k := by
        rw [norm_smul, Real.norm_of_nonneg hk.le]; nlinarith
      have b3 : ‖D *ᵥ ω t‖ ≤ mD * w := (hmDb _).trans (by gcongr)
      refine (norm_add_le _ _).trans (add_le_add (by rwa [norm_neg]) ?_)
      exact (norm_sub_le _ _).trans (add_le_add (by rwa [norm_neg]) b3)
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
  -- the energy converges
  obtain ⟨L, hL⟩ : ∃ L, Tendsto V atTop (𝓝 L) := by
    have hanti' : Antitone fun t => V (max 0 t) := fun s t hst =>
      hanti (mem_Ici.2 (le_max_left _ _)) (mem_Ici.2 (le_max_left _ _)) (max_le_max le_rfl hst)
    have hbdd : BddBelow (range fun t => V (max 0 t)) :=
      ⟨0, by rintro _ ⟨t, rfl⟩; exact le_trans (by positivity) (hVlow _)⟩
    refine ⟨_, (tendsto_atTop_ciInf hanti' hbdd).congr' ?_⟩
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    rw [max_eq_right ht]
  -- hence the dissipated power tends to zero
  have hW : Tendsto (fun t => -(ω t ⬝ᵥ (D *ᵥ ω t))) atTop (𝓝 0) := by
    refine barbalat (g₁ := fun _ => 0) (f := V) (C := 3 * A * (mD * w) + 3 * w * (mD * A))
      (fun t ht => by simpa using h.hasDeriv_energy hJsymm ht) hL tendsto_const_nhds ?_
    refine lipschitz_of_deriv_bound
      (fun t ht => (hasDerivWithinAt_dot (ha t ht) (hasDerivWithinAt_mulVec D (ha t ht))).neg) ?_
    intro t ht
    rw [abs_neg]
    have hωt := hωb t ht
    have hat := hab t ht
    have b1 : ‖D *ᵥ ω t‖ ≤ mD * w := (hmDb _).trans (by gcongr)
    have b2 : ‖D *ᵥ a t‖ ≤ mD * A := (hmDb _).trans (by gcongr)
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · exact (abs_dot_le _ _).trans (by gcongr)
    · exact (abs_dot_le _ _).trans (by gcongr)
  -- so the angular velocity tends to zero
  have hω : Tendsto ω atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hsq : Tendsto (fun t => ‖ω t‖ ^ 2) atTop (𝓝 0) := by
      have hup : Tendsto (fun t => -(1 / d) * -(ω t ⬝ᵥ (D *ᵥ ω t))) atTop (𝓝 0) := by
        simpa using hW.const_mul (-(1 / d))
      refine squeeze_zero (fun t => by positivity) (fun t => ?_) hup
      have := hdb (ω t)
      rw [neg_mul_neg, one_div, inv_mul_eq_div, le_div_iff₀ hd]
      linarith
    have := hsq.sqrt
    simpa [Real.sqrt_sq (norm_nonneg _)] using this
  -- the momentum tends to zero and its derivative is `(terms → 0) - k ε`, so `ε → 0`
  have hJω : Tendsto (fun t => J *ᵥ ω t) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun t => hmJb (ω t)) ?_
    simpa using (tendsto_zero_iff_norm_tendsto_zero.1 hω).const_mul mJ
  have hDω : Tendsto (fun t => D *ᵥ ω t) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun t => hmDb (ω t)) ?_
    simpa using (tendsto_zero_iff_norm_tendsto_zero.1 hω).const_mul mD
  have hcr : Tendsto (fun t => ω t ⨯₃ (J *ᵥ ω t)) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun t => norm_cross_le _ _) ?_
    simpa using ((tendsto_zero_iff_norm_tendsto_zero.1 hω).const_mul 2).mul
      (tendsto_zero_iff_norm_tendsto_zero.1 hJω)
  have hεlim : Tendsto ε atTop (𝓝 0) := by
    rw [tendsto_pi_nhds]
    intro i
    have hrest : Tendsto (fun t => (-(ω t ⨯₃ (J *ᵥ ω t)) - D *ᵥ ω t) i) atTop (𝓝 0) := by
      have := tendsto_pi_nhds.1 (hcr.neg.sub hDω) i
      simpa using this
    have hB : Tendsto (fun t => -k * ε t i) atTop (𝓝 0) := by
      refine barbalat (f := fun t => (J *ᵥ ω t) i) (L := 0) (C := k * (1 / 2 * (w + 2 * w)))
        (g₁ := fun t => (-(ω t ⨯₃ (J *ᵥ ω t)) - D *ᵥ ω t) i) ?_ ?_ hrest ?_
      · intro t ht
        have := hasDerivWithinAt_pi.1 (hasDerivWithinAt_mulVec J (ha t ht)) i
        refine this.congr_deriv ?_
        rw [hE t ht]
        simp [controlTorque]
        ring
      · simpa using tendsto_pi_nhds.1 hJω i
      · refine lipschitz_of_deriv_bound
          (fun t ht => (hasDerivWithinAt_pi.1 (h.vector t ht) i).const_mul (-k)) ?_
        intro t ht
        have hωt := hωb t ht
        have hb : ‖(1 / 2 : ℝ) • (η t • ω t + ε t ⨯₃ ω t)‖ ≤ 1 / 2 * (w + 2 * w) := by
          rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
          have b1 : ‖η t • ω t‖ ≤ w := by
            rw [norm_smul, Real.norm_eq_abs]
            calc |η t| * ‖ω t‖ ≤ 1 * w := by gcongr; exact hη t ht
              _ = w := one_mul w
          have b2 : ‖ε t ⨯₃ ω t‖ ≤ 2 * w := by
            calc ‖ε t ⨯₃ ω t‖ ≤ 2 * ‖ε t‖ * ‖ω t‖ := norm_cross_le _ _
              _ ≤ 2 * 1 * w := by gcongr; exact hε t ht
              _ = 2 * w := by ring
          have := (norm_add_le (η t • ω t) (ε t ⨯₃ ω t)).trans (add_le_add b1 b2)
          linarith
        have hi := (norm_le_pi_norm ((1 / 2 : ℝ) • (η t • ω t + ε t ⨯₃ ω t)) i).trans hb
        rw [abs_mul, abs_neg, abs_of_pos hk]
        exact mul_le_mul_of_nonneg_left hi hk.le
    have := hB.const_mul (-(1 / k))
    rw [mul_zero] at this
    refine this.congr fun t => ?_
    field_simp
  -- the rotation matrix tends to the identity
  refine ⟨hω, ?_⟩
  have hdot : Tendsto (fun t => ε t ⬝ᵥ ε t) atTop (𝓝 0) := by
    have hc : Continuous fun x : Vec3 => x ⬝ᵥ x := by
      simp only [dotProduct]; fun_prop
    simpa [Function.comp_def] using (hc.tendsto 0).comp hεlim
  have hskew : ∀ i l, Tendsto (fun t => 2 * η t * skew (ε t) i l)
      atTop (𝓝 0) := by
    intro i l
    have hS : Tendsto (fun t => skew (ε t) i l) atTop (𝓝 0) := by
      have hi := tendsto_pi_nhds.1 hεlim
      have hn := fun i => (hi i).neg
      simp only [Pi.zero_apply, neg_zero] at hi hn
      fin_cases i <;> fin_cases l <;>
        first
          | exact tendsto_const_nhds
          | exact hi _
          | exact hn _
    refine squeeze_zero_norm' ?_ (by simpa using hS.norm.const_mul 2)
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    rw [norm_mul, norm_mul, Real.norm_eq_abs (η t), Real.norm_of_nonneg zero_le_two]
    have := hη t ht
    exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
  have hηsq : Tendsto (fun t => η t ^ 2 - ε t ⬝ᵥ ε t) atTop (𝓝 1) := by
    have h1 : Tendsto (fun t => 1 - 2 * (ε t ⬝ᵥ ε t)) atTop (𝓝 1) := by
      simpa using (hdot.const_mul 2).const_sub 1
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    linarith [h.unit_forever ht]
  have hprod : ∀ i l, Tendsto (fun t => 2 * (ε t i * ε t l)) atTop (𝓝 0) := by
    intro i l
    simpa using ((tendsto_pi_nhds.1 hεlim i).mul (tendsto_pi_nhds.1 hεlim l)).const_mul 2
  refine tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun l => ?_
  have := ((hηsq.mul_const ((1 : Matrix (Fin 3) (Fin 3) ℝ) i l)).add (hprod i l)).add (hskew i l)
  rw [one_mul, add_zero, add_zero] at this
  refine this.congr fun t => ?_
  simp only [rotationMatrix, Matrix.add_apply, Matrix.smul_apply, vecMulVec_apply, smul_eq_mul]

end

end SpaceflightMath

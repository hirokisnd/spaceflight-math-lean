import SpaceflightMath.GravityGradient
import SpaceflightMath.DetumblingExistence

/-!
# Existence of gravity-gradient motions

`exists_gravity_gradient_motion`: from every initial angular velocity and every initial rotation
there is a motion defined for all `t ≥ 0`.  The method is the one of `SpaceflightMath.Existence`,
with the position on the orbit as an additional state variable.
-/

open Matrix Set Filter Topology Metric
open scoped NNReal

namespace SpaceflightMath

/-- Angular velocity, attitude matrix and position on the orbit. -/
abbrev OrbitState := Vec3 × (Fin 3 → Fin 3 → ℝ) × Vec3

/-- The equations of motion as a vector field. -/
noncomputable def gravityField (J : Matrix (Fin 3) (Fin 3) ℝ) (n : ℝ) (y : OrbitState) :
    OrbitState :=
  (J⁻¹ *ᵥ (-(y.1 ⨯₃ (J *ᵥ y.1)) +
      gravityGradientTorque J n (bodyField (Matrix.of y.2.1) y.2.2)),
    fun i l => (Matrix.of y.2.1 * skew y.1) i l, n • (orbitNormal ⨯₃ y.2.2))

lemma contDiff_gravityField (J : Matrix (Fin 3) (Fin 3) ℝ) (n : ℝ) :
    ContDiff ℝ 1 (gravityField J n) := by
  have h1 : ∀ i, ContDiff ℝ 1 fun y : OrbitState => y.1 i := fun i => by fun_prop
  have h2 : ∀ i l, ContDiff ℝ 1 fun y : OrbitState => y.2.1 i l := fun i l => by fun_prop
  have h3 : ∀ i, ContDiff ℝ 1 fun y : OrbitState => y.2.2 i := fun i => by fun_prop
  have hcross : ∀ {u v : OrbitState → Vec3}, (∀ i, ContDiff ℝ 1 fun y => u y i) →
      (∀ i, ContDiff ℝ 1 fun y => v y i) → ∀ i, ContDiff ℝ 1 fun y => (u y ⨯₃ v y) i := by
    intro u v hu hv i
    simp only [cross_apply]
    fin_cases i
    · exact ((hu 1).mul (hv 2)).sub ((hu 2).mul (hv 1))
    · exact ((hu 2).mul (hv 0)).sub ((hu 0).mul (hv 2))
    · exact ((hu 0).mul (hv 1)).sub ((hu 1).mul (hv 0))
  have hmul : ∀ (M : Matrix (Fin 3) (Fin 3) ℝ) {u : OrbitState → Vec3},
      (∀ i, ContDiff ℝ 1 fun y => u y i) → ∀ i, ContDiff ℝ 1 fun y => (M *ᵥ u y) i := by
    intro M u hu i
    simp only [mulVec, dotProduct]
    exact ContDiff.sum fun l _ => contDiff_const.mul (hu l)
  have hB : ∀ i, ContDiff ℝ 1 fun y : OrbitState => bodyField (Matrix.of y.2.1) y.2.2 i := by
    intro i
    simp only [bodyField, mulVec, dotProduct, transpose_apply, of_apply]
    exact ContDiff.sum fun l _ => (h2 l i).mul (h3 l)
  refine ContDiff.prodMk (contDiff_pi.2 (hmul _ fun i => ?_)) (ContDiff.prodMk
    (contDiff_pi.2 fun i => contDiff_pi.2 fun l => ?_) (contDiff_pi.2 fun i => ?_))
  · refine (hcross h1 (hmul J h1) i).neg.add ?_
    simp only [gravityGradientTorque, Pi.smul_apply, smul_eq_mul]
    exact contDiff_const.mul (hcross hB (hmul J hB) i)
  · simp only [Matrix.mul_apply, of_apply]
    refine ContDiff.sum fun m _ => (h2 i m).mul ?_
    fin_cases m <;> fin_cases l <;>
      first
        | exact contDiff_const
        | exact h1 _
        | exact (h1 _).neg
  · simp only [Pi.smul_apply, smul_eq_mul]
    exact contDiff_const.mul (hcross (u := fun _ => orbitNormal) (fun _ => contDiff_const) h3 i)

/-- **Existence for all times.** From every initial angular velocity `ω₀` and every initial
rotation `R₀` there is a gravity-gradient motion defined for all `t ≥ 0`. -/
theorem exists_gravity_gradient_motion {I₁ I₂ I₃ : ℝ} (n : ℝ) (h1 : 0 < I₁) (h2 : 0 < I₂)
    (h3 : 0 < I₃) (ω₀ : Vec3) (R₀ : Matrix (Fin 3) (Fin 3) ℝ) (h₀ : R₀ * R₀ᵀ = 1)
    (hdet : R₀.det = 1) :
    ∃ (ω : ℝ → Vec3) (R : ℝ → Matrix (Fin 3) (Fin 3) ℝ),
      IsGravityGradientMotion I₁ I₂ I₃ n ω R ∧ ω 0 = ω₀ ∧ R 0 = R₀ := by
  set J : Matrix (Fin 3) (Fin 3) ℝ := diagonal ![I₁, I₂, I₃] with hJdef
  have hJ : PositiveDefinite J := by
    intro x hx
    have e : x ⬝ᵥ (J *ᵥ x) = I₁ * x 0 ^ 2 + I₂ * x 1 ^ 2 + I₃ * x 2 ^ 2 := by
      simp [hJdef, mulVec_diagonal, dotProduct, Fin.sum_univ_three]; ring
    rw [e]
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hx
    have hi' : 0 < x i ^ 2 := by have : x i ≠ 0 := hi; positivity
    fin_cases i
    · have : 0 < I₁ * x 0 ^ 2 := mul_pos h1 hi'
      positivity
    · have : 0 < I₂ * x 1 ^ 2 := mul_pos h2 hi'
      positivity
    · have : 0 < I₃ * x 2 ^ 2 := mul_pos h3 hi'
      positivity
  -- bounds
  set E₀ := excessEnergy I₁ I₂ I₃ n (ω₀ - n • bodyField R₀ orbitNormal)
    (bodyField R₀ ![1, 0, 0]) (bodyField R₀ orbitNormal) with hE₀
  set P := 3 / 2 * n ^ 2 * (|I₂ - I₁| + |I₃ - I₁|) + 1 / 2 * n ^ 2 * (|I₃ - I₁| + |I₃ - I₂|)
    with hP
  have hPn : 0 ≤ P := by positivity
  set m := min I₁ (min I₂ I₃) with hm
  have hm0 : 0 < m := by positivity
  have m1 : m ≤ I₁ := min_le_left _ _
  have m2 : m ≤ I₂ := (min_le_right _ _).trans (min_le_left _ _)
  have m3 : m ≤ I₃ := (min_le_right _ _).trans (min_le_right _ _)
  set ρ := 2 * (|E₀| + P) / m + 2 + |n| with hρ
  have hρ0 : 0 < ρ := by positivity
  -- the cut-off equation
  let χ : ContDiffBump (0 : OrbitState) := ⟨ρ, ρ + 1, hρ0, by linarith⟩
  have hHc : ContDiff ℝ 1 (fun y => χ y • gravityField J n y) :=
    χ.contDiff.smul (contDiff_gravityField J n)
  have hHs : HasCompactSupport (fun y => χ y • gravityField J n y) :=
    χ.hasCompactSupport.smul_right
  obtain ⟨K, hK⟩ := hHc.lipschitzWith_of_hasCompactSupport hHs one_ne_zero
  obtain ⟨M, hM⟩ := hHs.exists_bound_of_continuous hHc.continuous
  obtain ⟨α, hα0, hα⟩ := exists_global_solution (M := ⟨|M|, abs_nonneg M⟩) hK
    (fun x => (hM x).trans (le_abs_self M)) (ω₀, fun i l => R₀ i l, ![1, 0, 0])
  set ω : ℝ → Vec3 := fun t => (α t).1 with hωdef
  set R : ℝ → Matrix (Fin 3) (Fin 3) ℝ := fun t => Matrix.of (α t).2.1 with hRdef
  set u : ℝ → Vec3 := fun t => (α t).2.2 with hudef
  set c : ℝ → ℝ := fun t => χ (α t) with hcdef
  have hω0 : ω 0 = ω₀ := by simp [hωdef, hα0]
  have hR0 : R 0 = R₀ := by ext i l; simp [hRdef, hα0]
  have hu0 : u 0 = ![1, 0, 0] := by simp [hudef, hα0]
  have d1 : ∀ t, 0 ≤ t → HasDerivWithinAt ω (c t • (gravityField J n (α t)).1) (Ici 0) t :=
    fun t ht => (hα t ht).fst
  have d2 : ∀ t, 0 ≤ t → ∀ i l,
      HasDerivWithinAt (fun s => R s i l) (c t * (R t * skew (ω t)) i l) (Ici 0) t :=
    fun t ht i l => hasDerivWithinAt_pi.1 (hasDerivWithinAt_pi.1 (hα t ht).snd.fst i) l
  have d3 : ∀ t, 0 ≤ t → HasDerivWithinAt u (c t • (n • (orbitNormal ⨯₃ u t))) (Ici 0) t :=
    fun t ht => (hα t ht).snd.snd
  have hE : ∀ t, J *ᵥ (gravityField J n (α t)).1 = -(ω t ⨯₃ (J *ᵥ ω t)) +
      gravityGradientTorque J n (bodyField (R t) (u t)) := fun t => hJ.mulVec_inv _
  have hO : ∀ t, 0 ≤ t → R t * (R t)ᵀ = 1 := fun t ht =>
    orthogonal_of_kinematics d2 (by rw [hR0]; exact h₀) ht
  have hD : ∀ t, 0 ≤ t → (R t).det = 1 := fun t ht => by
    rw [det_of_kinematics d2 ht, hR0, hdet]
  have const_of : ∀ {f : ℝ → ℝ}, (∀ t, 0 ≤ t → HasDerivWithinAt f 0 (Ici 0) t) →
      ∀ t, 0 ≤ t → f t = f 0 := fun {f} hf t ht => by
    have := abs_sub_le_of_deriv_le hf (fun t _ => hasDerivWithinAt_const t (Ici 0) (0 : ℝ))
      (fun t _ => by simp) le_rfl ht
    simpa [sub_eq_zero] using this
  have huu : ∀ t, 0 ≤ t → u t ⬝ᵥ u t = 1 := fun t ht => by
    rw [const_of (f := fun t => u t ⬝ᵥ u t) (fun t ht => ?_) t ht, hu0]
    · simp [dotProduct, Fin.sum_univ_three]
    · refine (hasDerivWithinAt_dot (d3 t ht) (d3 t ht)).congr_deriv ?_
      simp [dotProduct, Fin.sum_univ_three, cross_apply, orbitNormal]
      ring
  -- the directions in body coordinates
  set r : ℝ → Vec3 := fun t => bodyField (R t) (u t) with hr
  set o : ℝ → Vec3 := fun t => bodyField (R t) orbitNormal with ho
  set w : ℝ → Vec3 := fun t => ω t - n • o t with hw
  have hr1 : ∀ t ∈ Ici (0 : ℝ), r t ⬝ᵥ r t = 1 := fun t ht => by
    rw [hr]; simp only; rw [bodyField_dot_self (hO t ht), huu t ht]
  have ho1 : ∀ t ∈ Ici (0 : ℝ), o t ⬝ᵥ o t = 1 := fun t ht => by
    rw [ho]; simp only; rw [bodyField_dot_self (hO t ht), orbitNormal_dot_self]
  have hbf : ∀ t, 0 ≤ t → ∀ {v : ℝ → Vec3} {v' : Vec3}, HasDerivWithinAt v v' (Ici 0) t →
      HasDerivWithinAt (fun s => bodyField (R s) (v s))
        (bodyField (R t) v' - (c t • ω t) ⨯₃ bodyField (R t) (v t)) (Ici 0) t :=
    fun t ht {v v'} hv => hasDerivWithinAt_bodyField (ω := fun s => c s • ω s) (fun i l => by
      refine (d2 t ht i l).congr_deriv ?_
      have : skew (c t • ω t) = c t • skew (ω t) := by
        ext i l
        fin_cases i <;> fin_cases l <;> simp [skew]
      rw [this, Matrix.mul_smul]; rfl) hv
  have dr : ∀ t, 0 ≤ t → HasDerivWithinAt r (c t • -(w t ⨯₃ r t)) (Ici 0) t := fun t ht => by
    refine (hbf t ht (d3 t ht)).congr_deriv ?_
    have e : bodyField (R t) (c t • (n • (orbitNormal ⨯₃ u t))) =
        c t • (n • (o t ⨯₃ r t)) := by
      rw [ho, hr]; simp only
      rw [← bodyField_cross (hO t ht) (hD t ht)]
      simp only [bodyField, mulVec_smul]
    rw [e]
    simp only [hw, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, hr, smul_neg,
      smul_sub]
    abel
  have dO : ∀ t, 0 ≤ t → HasDerivWithinAt o (c t • -(w t ⨯₃ o t)) (Ici 0) t := fun t ht => by
    refine (hbf t ht (hasDerivWithinAt_const t (Ici 0) orbitNormal)).congr_deriv ?_
    have e : bodyField (R t) (0 : Vec3) = 0 := mulVec_zero _
    rw [e]
    simp only [hw, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, ho, smul_neg,
      cross_self, smul_zero, sub_zero, zero_sub]
  have hen : ∀ t, 0 ≤ t → excessEnergy I₁ I₂ I₃ n (w t) (r t) (o t) = E₀ := fun t ht => by
    rw [const_of (f := fun t => excessEnergy I₁ I₂ I₃ n (w t) (r t) (o t)) (fun t ht =>
      hasDeriv_excess_aux (d1 t ht) (fun _ => rfl) (hE t) (dr t ht) (dO t ht) hr1 ho1
        (mem_Ici.2 ht)) t ht, hE₀]
    simp only [hw, hr, ho, hω0, hR0, hu0]
  have hcomp : ∀ {v : Vec3}, v ⬝ᵥ v = 1 → ‖v‖ ≤ 1 := fun {v} hv => by
    have := norm_sq_le_dot_self v
    rw [hv] at this
    exact le_of_sq_le_sq (by linarith) zero_le_one
  have hsq1 : ∀ {v : Vec3}, v ⬝ᵥ v = 1 → ∀ i, v i ^ 2 ≤ 1 := fun {v} hv i => by
    have h4 : |v i| ≤ 1 := (norm_le_pi_norm v i).trans (hcomp hv)
    rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) h4
  have hwb : ∀ t, 0 ≤ t → ‖w t‖ ^ 2 ≤ 2 * (|E₀| + P) / m := fun t ht => by
    have h4 := hen t ht
    rw [excessEnergy] at h4
    have low : ∀ {a x : ℝ}, x ^ 2 ≤ 1 → -|a| ≤ a * x ^ 2 := fun {a x} hx => by
      have k1 := neg_abs_le (a * x ^ 2)
      rw [abs_mul, abs_of_nonneg (sq_nonneg x)] at k1
      have k2 := mul_le_mul_of_nonneg_left hx (abs_nonneg a)
      linarith
    have q1 := mul_le_mul_of_nonneg_left (add_le_add (low (a := I₂ - I₁) (hsq1 (hr1 t ht) 1))
      (low (a := I₃ - I₁) (hsq1 (hr1 t ht) 2))) (show 0 ≤ 3 / 2 * n ^ 2 by positivity)
    have q2 := mul_le_mul_of_nonneg_left (add_le_add (low (a := I₃ - I₁) (hsq1 (ho1 t ht) 0))
      (low (a := I₃ - I₂) (hsq1 (ho1 t ht) 1))) (show 0 ≤ 1 / 2 * n ^ 2 by positivity)
    have q3 : I₁ * w t 0 ^ 2 + I₂ * w t 1 ^ 2 + I₃ * w t 2 ^ 2 ≤ 2 * (|E₀| + P) := by
      have := le_abs_self E₀
      rw [hP]; linarith
    have q4 : m * (w t ⬝ᵥ w t) ≤ 2 * (|E₀| + P) := by
      simp only [dotProduct, Fin.sum_univ_three]
      have k1 := mul_le_mul_of_nonneg_right m1 (sq_nonneg (w t 0))
      have k2 := mul_le_mul_of_nonneg_right m2 (sq_nonneg (w t 1))
      have k3 := mul_le_mul_of_nonneg_right m3 (sq_nonneg (w t 2))
      linarith
    refine (norm_sq_le_dot_self _).trans ?_
    rw [le_div_iff₀ hm0]; linarith
  -- the cutoff is never active
  have hc1 : ∀ t, 0 ≤ t → c t = 1 := by
    intro t ht
    refine χ.one_of_mem_closedBall ?_
    rw [mem_closedBall_zero_iff]
    show ‖α t‖ ≤ ρ
    have hq : 0 ≤ 2 * (|E₀| + P) / m := by positivity
    have hnn := abs_nonneg n
    have b1 : ‖ω t‖ ≤ ρ := by
      have k1 : ω t = w t + n • o t := by simp only [hw]; abel
      have k2 : ‖n • o t‖ ≤ |n| := by
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_of_le_one_right hnn (hcomp (ho1 t ht))
      have k3 := hwb t ht
      rw [k1]
      refine (norm_add_le _ _).trans ?_
      rw [hρ]; nlinarith [sq_nonneg (‖w t‖ - 1)]
    have b2 : ‖(α t).2.1‖ ≤ ρ := by
      refine le_trans ?_ (show (1 : ℝ) ≤ ρ by rw [hρ]; linarith)
      rw [pi_norm_le_iff_of_nonneg zero_le_one]
      intro i
      rw [pi_norm_le_iff_of_nonneg zero_le_one]
      exact fun l => entry_le_one (hO t ht) i l
    have b3 : ‖(α t).2.2‖ ≤ ρ :=
      (hcomp (huu t ht)).trans (by rw [hρ]; linarith)
    exact max_le b1 (max_le b2 b3)
  -- the additional variable is the position on the orbit
  have hu : ∀ t, 0 ≤ t → u t = orbitRadial n t := by
    intro t ht
    have h4 : u t ⬝ᵥ orbitRadial n t = 1 := by
      rw [const_of (f := fun t => u t ⬝ᵥ orbitRadial n t) (fun t ht => ?_) t ht, hu0]
      · simp [orbitRadial, dotProduct, Fin.sum_univ_three]
      · refine (hasDerivWithinAt_dot (d3 t ht)
          (hasDerivAt_orbitRadial n t).hasDerivWithinAt).congr_deriv ?_
        rw [hc1 t ht]
        simp [dotProduct, Fin.sum_univ_three, cross_apply, orbitNormal]
        ring
    have h5 : (u t - orbitRadial n t) ⬝ᵥ (u t - orbitRadial n t) = 0 := by
      rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, huu t ht, orbitRadial_dot_self,
        dotProduct_comm (orbitRadial n t), h4]
      ring
    have h6 := norm_sq_le_dot_self (u t - orbitRadial n t)
    rw [h5] at h6
    have h7 : ‖u t - orbitRadial n t‖ = 0 := by nlinarith [norm_nonneg (u t - orbitRadial n t)]
    exact sub_eq_zero.1 (norm_eq_zero.1 h7)
  refine ⟨ω, R, ⟨fun t ht => ⟨(gravityField J n (α t)).1, ?_, ?_⟩, fun t ht i l => ?_, ?_, ?_⟩,
    hω0, hR0⟩
  · simpa [hc1 t ht] using d1 t ht
  · rw [← hu t ht]; exact hE t
  · simpa [hc1 t ht] using d2 t ht i l
  · rw [hR0]; exact h₀
  · rw [hR0]; exact hdet

end SpaceflightMath

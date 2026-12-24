import SpaceflightMath.Detumbling
import SpaceflightMath.Existence

/-!
# Existence of the detumbling motion for all times

`exists_detumbling_motion`: from every initial angular velocity and every initial orthogonal
matrix there is a motion under the magnetic detumbling law, defined for all `t ≥ 0`.
The method is the one of `SpaceflightMath.Existence`.
-/

open Matrix Set Filter Topology Metric
open scoped NNReal

namespace SpaceflightMath

/-- State space: angular velocity and the nine entries of the attitude matrix. -/
abbrev TumbleState := Vec3 × (Fin 3 → Fin 3 → ℝ)

/-- The closed-loop vector field, as a function of the inertial field value and the state. -/
noncomputable def detumblingField (J : Matrix (Fin 3) (Fin 3) ℝ) (k : ℝ)
    (y : Vec3 × TumbleState) : TumbleState :=
  (J⁻¹ *ᵥ (-(y.2.1 ⨯₃ (J *ᵥ y.2.1)) +
      dipoleCommand k y.2.1 (bodyField (Matrix.of y.2.2) y.1) ⨯₃
        bodyField (Matrix.of y.2.2) y.1),
    fun i l => (Matrix.of y.2.2 * skew y.2.1) i l)

lemma contDiff_detumblingField (J : Matrix (Fin 3) (Fin 3) ℝ) (k : ℝ) :
    ContDiff ℝ 1 (detumblingField J k) := by
  have h1 : ∀ i, ContDiff ℝ 1 fun y : Vec3 × TumbleState => y.1 i := fun i => by fun_prop
  have h2 : ∀ i, ContDiff ℝ 1 fun y : Vec3 × TumbleState => y.2.1 i := fun i => by fun_prop
  have h3 : ∀ i l, ContDiff ℝ 1 fun y : Vec3 × TumbleState => y.2.2 i l :=
    fun i l => by fun_prop
  -- cross products and matrix products of smooth vectors are smooth
  have hcross : ∀ {u v : Vec3 × TumbleState → Vec3}, (∀ i, ContDiff ℝ 1 fun y => u y i) →
      (∀ i, ContDiff ℝ 1 fun y => v y i) → ∀ i, ContDiff ℝ 1 fun y => (u y ⨯₃ v y) i := by
    intro u v hu hv i
    simp only [cross_apply]
    fin_cases i
    · exact ((hu 1).mul (hv 2)).sub ((hu 2).mul (hv 1))
    · exact ((hu 2).mul (hv 0)).sub ((hu 0).mul (hv 2))
    · exact ((hu 0).mul (hv 1)).sub ((hu 1).mul (hv 0))
  have hmul : ∀ (M : Matrix (Fin 3) (Fin 3) ℝ) {u : Vec3 × TumbleState → Vec3},
      (∀ i, ContDiff ℝ 1 fun y => u y i) → ∀ i, ContDiff ℝ 1 fun y => (M *ᵥ u y) i := by
    intro M u hu i
    simp only [mulVec, dotProduct]
    exact ContDiff.sum fun l _ => contDiff_const.mul (hu l)
  have hB : ∀ i, ContDiff ℝ 1 fun y : Vec3 × TumbleState =>
      bodyField (Matrix.of y.2.2) y.1 i := by
    intro i
    simp only [bodyField, mulVec, dotProduct, transpose_apply, of_apply]
    exact ContDiff.sum fun l _ => (h3 l i).mul (h1 l)
  refine ContDiff.prodMk (contDiff_pi.2 (hmul _ fun i => ?_))
    (contDiff_pi.2 fun i => contDiff_pi.2 fun l => ?_)
  · have e1 := hcross h2 (hmul J h2) i
    have e2 := hcross (u := fun y => dipoleCommand k y.2.1 (bodyField (Matrix.of y.2.2) y.1))
      (fun i => by
        simp only [dipoleCommand, Pi.smul_apply, smul_eq_mul]
        exact contDiff_const.mul (hcross h2 hB i)) hB i
    exact e1.neg.add e2
  · simp only [Matrix.mul_apply, of_apply]
    refine ContDiff.sum fun m _ => (h3 i m).mul ?_
    fin_cases m <;> fin_cases l <;>
      first
        | exact contDiff_const
        | exact h2 _
        | exact (h2 _).neg

/-- Existence for all times in any continuous and bounded field. -/
theorem exists_detumbling_motion_of_bounded {J : Matrix (Fin 3) (Fin 3) ℝ} {k : ℝ} {b : ℝ → Vec3}
    (hJsymm : J.IsSymm) (hJ : PositiveDefinite J) (hk : 0 ≤ k)
    (hbc : ContinuousOn b (Ici 0)) {M₀ : ℝ} (hM₀ : ∀ t, 0 ≤ t → ‖b t‖ ≤ M₀)
    (ω₀ : Vec3) (R₀ : Matrix (Fin 3) (Fin 3) ℝ) (h₀ : R₀ * R₀ᵀ = 1) :
    ∃ (ω : ℝ → Vec3) (R : ℝ → Matrix (Fin 3) (Fin 3) ℝ),
      IsDetumblingMotion J k b ω R ∧ ω 0 = ω₀ ∧ R 0 = R₀ := by
  obtain ⟨j, hj, hjb⟩ := hJ.exists_lower_bound
  set V₀ := 1 / 2 * (ω₀ ⬝ᵥ (J *ᵥ ω₀)) with hV₀
  have hVlow : ∀ w : Vec3, j / 2 * ‖w‖ ^ 2 ≤ 1 / 2 * (w ⬝ᵥ (J *ᵥ w)) := fun w => by
    have h1 := hjb w
    linarith
  have hV₀nn : 0 ≤ V₀ := le_trans (by positivity) (hVlow ω₀)
  set ρ : ℝ := 2 * V₀ / j + 2 + |M₀| with hρ
  have hρpos : 0 < ρ := by positivity
  let χ : ContDiffBump (0 : Vec3 × TumbleState) := ⟨ρ, ρ + 1, hρpos, by linarith⟩
  let H : Vec3 × TumbleState → TumbleState := fun y => χ y • detumblingField J k y
  have hHc : ContDiff ℝ 1 H := χ.contDiff.smul (contDiff_detumblingField J k)
  have hHs : HasCompactSupport H := χ.hasCompactSupport.smul_right
  obtain ⟨K, hK⟩ := hHc.lipschitzWith_of_hasCompactSupport hHs one_ne_zero
  obtain ⟨M, hM⟩ := hHs.exists_bound_of_continuous hHc.continuous
  obtain ⟨α, hα0, hα⟩ := exists_global_solution_time (G := fun t x => H (b t, x)) (K := K * 1)
    (M := ⟨|M|, abs_nonneg M⟩) (fun t => hK.comp (LipschitzWith.prodMk_left (b t)))
    (fun x => hHc.continuous.comp_continuousOn (hbc.prodMk continuousOn_const))
    (fun t x => (hM _).trans (le_abs_self M)) (ω₀, fun i l => R₀ i l)
  set ω : ℝ → Vec3 := fun t => (α t).1 with hωdef
  set R : ℝ → Matrix (Fin 3) (Fin 3) ℝ := fun t => Matrix.of (α t).2 with hRdef
  set c : ℝ → ℝ := fun t => χ (b t, α t) with hcdef
  have hω0 : ω 0 = ω₀ := by simp [hωdef, hα0]
  have hR0 : R 0 = R₀ := by ext i l; simp [hRdef, hα0]
  have h1 : ∀ t, 0 ≤ t → HasDerivWithinAt ω (c t • (detumblingField J k (b t, α t)).1)
      (Ici 0) t := fun t ht => (hα t ht).fst
  have h2 : ∀ t, 0 ≤ t → ∀ i l,
      HasDerivWithinAt (fun s => R s i l) (c t * (R t * skew (ω t)) i l) (Ici 0) t :=
    fun t ht i l => hasDerivWithinAt_pi.1 (hasDerivWithinAt_pi.1 (hα t ht).snd i) l
  have hE : ∀ t, J *ᵥ (detumblingField J k (b t, α t)).1 = -(ω t ⨯₃ (J *ᵥ ω t)) +
      dipoleCommand k (ω t) (bodyField (R t) (b t)) ⨯₃ bodyField (R t) (b t) :=
    fun t => hJ.mulVec_inv _
  have hO : ∀ t, 0 ≤ t → R t * (R t)ᵀ = 1 := fun t ht =>
    orthogonal_of_kinematics h2 (by rw [hR0]; exact h₀) ht
  -- the energy does not increase
  have hen : ∀ t, 0 ≤ t → 1 / 2 * (ω t ⬝ᵥ (J *ᵥ ω t)) ≤ V₀ := by
    have hder := fun t ht => hasDeriv_kinetic_aux hJsymm (h1 t ht) (hE t)
    have hanti : AntitoneOn (fun t => 1 / 2 * (ω t ⬝ᵥ (J *ᵥ ω t))) (Ici 0) := by
      refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0)
        (fun t ht => (hder t ht).continuousWithinAt)
        (f' := fun t => c t * -(k * ((ω t ⨯₃ bodyField (R t) (b t)) ⬝ᵥ
          (ω t ⨯₃ bodyField (R t) (b t))))) ?_ ?_
      · intro t ht
        rw [interior_Ici] at ht ⊢
        exact (hder t (le_of_lt ht)).mono Ioi_subset_Ici_self
      · intro t _
        exact mul_nonpos_of_nonneg_of_nonpos χ.nonneg
          (neg_nonpos.2 (mul_nonneg hk (dot_self_nonneg' _)))
    intro t ht
    have := hanti (mem_Ici.2 le_rfl) (mem_Ici.2 ht) ht
    simp only [hω0] at this
    exact this
  -- hence the cutoff is never active
  have hc1 : ∀ t, 0 ≤ t → c t = 1 := by
    intro t ht
    refine χ.one_of_mem_closedBall ?_
    rw [mem_closedBall_zero_iff]
    show ‖(b t, α t)‖ ≤ ρ
    have hq : 0 ≤ 2 * V₀ / j := by positivity
    have hM₀' := abs_nonneg M₀
    have b0 : ‖b t‖ ≤ ρ := (hM₀ t ht).trans ((le_abs_self _).trans (by rw [hρ]; linarith))
    have b1 : ‖ω t‖ ≤ ρ := by
      have h := (hVlow (ω t)).trans (hen t ht)
      have h' : ‖ω t‖ ^ 2 ≤ 2 * V₀ / j := by rw [le_div_iff₀ hj]; linarith
      rw [hρ]; nlinarith [sq_nonneg (‖ω t‖ - 1)]
    have b2 : ‖(α t).2‖ ≤ ρ := by
      refine le_trans ?_ (show (1 : ℝ) ≤ ρ by rw [hρ]; linarith)
      rw [pi_norm_le_iff_of_nonneg zero_le_one]
      intro i
      rw [pi_norm_le_iff_of_nonneg zero_le_one]
      exact fun l => entry_le_one (hO t ht) i l
    exact max_le b0 (max_le b1 b2)
  refine ⟨ω, R, ⟨fun t ht => ⟨_, ?_, hE t⟩, fun t ht i l => ?_, ?_⟩, hω0, hR0⟩
  · simpa [hc1 t ht] using h1 t ht
  · simpa [hc1 t ht] using h2 t ht i l
  · rw [hR0]; exact h₀

/-- **Existence for all times.** From every initial angular velocity `ω₀` and every initial
orthogonal matrix `R₀` there is a detumbling motion defined for all `t ≥ 0`. -/
theorem exists_detumbling_motion {J : Matrix (Fin 3) (Fin 3) ℝ} {k : ℝ} {b : ℝ → Vec3}
    (hJsymm : J.IsSymm) (hJ : PositiveDefinite J) (hk : 0 ≤ k) (hb : IsSweepingField b)
    (ω₀ : Vec3) (R₀ : Matrix (Fin 3) (Fin 3) ℝ) (h₀ : R₀ * R₀ᵀ = 1) :
    ∃ (ω : ℝ → Vec3) (R : ℝ → Matrix (Fin 3) (Fin 3) ℝ),
      IsDetumblingMotion J k b ω R ∧ ω 0 = ω₀ ∧ R 0 = R₀ := by
  obtain ⟨b', C, hb'⟩ := hb.smooth
  obtain ⟨M₀, hM₀⟩ := hb.bounded
  exact exists_detumbling_motion_of_bounded hJsymm hJ hk
    (fun t ht => (hb' t ht).1.continuousWithinAt) hM₀ ω₀ R₀ h₀

end SpaceflightMath

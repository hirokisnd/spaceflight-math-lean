import SpaceflightMath.Bdot
import SpaceflightMath.BdotExistence
import SpaceflightMath.FastDecay
import SpaceflightMath.InclinedOrbit

/-!
# The B-dot law on inclined orbits

`bdot_residual_bound_turning`: under the B-dot law, in every field whose direction keeps changing,
the angular velocity decays exponentially down to a bound that does not depend on the initial
state.

`bdot_residual_bound_inclined`: this holds in a dipole field on every circular orbit that is not
equatorial.

`bdot_never_stops_inclined`: on these orbits the rotation never stops.  With orbital rate `n` and
inclination `i`, it keeps coming back above every value smaller than
`9 sin² i / (2 + 3 sin² i) * n`.  For polar orbits this is `1.8 n` (`bdot_never_stops_polar`).
-/

open Matrix Set Filter Topology

namespace SpaceflightMath

variable {J : Matrix (Fin 3) (Fin 3) ℝ} {k : ℝ} {b : ℝ → Vec3} {ω : ℝ → Vec3}
  {R : ℝ → Matrix (Fin 3) (Fin 3) ℝ}

/-- **The rotation that remains under the B-dot law, in every turning field.** The constants `C`
and `ρ` do not depend on the motion. -/
theorem bdot_residual_bound_turning (hJs : J.IsSymm) (hJ : PositiveDefinite J) (hk : 0 < k)
    (hb : IsTurningField b) :
    ∃ C ρ : ℝ, 0 < C ∧ 0 < ρ ∧ ∀ {ω : ℝ → Vec3} {R : ℝ → Matrix (Fin 3) (Fin 3) ℝ},
      IsBdotMotion J k b ω R →
      ∀ t, 0 ≤ t → ‖ω t‖ ^ 2 ≤ C * (Real.exp (-ρ * t) * ‖ω 0‖ ^ 2 + 1) := by
  obtain ⟨b', D, hb'⟩ := hb.smooth
  obtain ⟨M, hM⟩ := hb.bounded
  obtain ⟨c, hc, hcb⟩ := hb.nonvanishing
  obtain ⟨T, κ, hT, hκ, hturn⟩ := hb.turns
  have hD0 : 0 ≤ D := (norm_nonneg _).trans (hb' 0 le_rfl).2
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 le_rfl)
  obtain ⟨C, ρ, hC, hρ, h⟩ :=
    exists_decay_of_turning hJs hJ hk hM0 hc hD0 hD0 hT hκ hb' hM hcb hturn
  refine ⟨C, ρ, hC, hρ, fun {ω R} hm => ?_⟩
  have hd := hm.isDampedMotion fun t ht => (hb' t ht).1
  refine h hd fun t ht => ?_
  have h1 := pow_le_pow_left₀ (norm_nonneg _) (hb' t ht).2 2
  rw [bodyField_dot_self (hd.orthogonal_forever ht)]
  refine (le_abs_self _).trans ((abs_dot_le _ _).trans ?_)
  linarith

/-! ### The dipole field on an inclined orbit -/

/-- The time derivative of `dipoleField μ n i`. -/
noncomputable def dipoleRate (μ n i t : ℝ) : Vec3 :=
  ![μ * (3 / 2 * Real.sin i) * (Real.cos (2 * n * t) * (2 * n)),
    μ * (3 / 2 * Real.sin i * Real.cos i) * (Real.sin (2 * n * t) * (2 * n)),
    μ * (3 / 2 * Real.sin i ^ 2) * (Real.sin (2 * n * t) * (2 * n))]

lemma hasDerivAt_dipoleField (μ n i t : ℝ) :
    HasDerivAt (dipoleField μ n i) (dipoleRate μ n i t) t := by
  have hφ : HasDerivAt (fun t => 2 * n * t) (2 * n) t := by
    simpa using (hasDerivAt_id t).const_mul (2 * n)
  rw [funext (dipoleField_eq μ n i), hasDerivAt_pi]
  intro l
  fin_cases l
  · exact hφ.sin.const_mul _
  · refine ((hφ.cos.const_sub 1).const_mul (μ * (3 / 2 * Real.sin i * Real.cos i))).congr_deriv ?_
    simp [dipoleRate]
  · refine ((((hφ.cos.const_sub 1).const_mul (3 / 2 * Real.sin i ^ 2)).sub_const 1).const_mul
      μ).congr_deriv ?_
    simp [dipoleRate]
    ring

lemma continuous_dipoleRate (μ n i : ℝ) : Continuous (dipoleRate μ n i) := by
  refine continuous_pi fun l => ?_
  unfold dipoleRate
  fin_cases l
  · show Continuous fun t => μ * (3 / 2 * Real.sin i) * (Real.cos (2 * n * t) * (2 * n))
    fun_prop
  · show Continuous fun t =>
      μ * (3 / 2 * Real.sin i * Real.cos i) * (Real.sin (2 * n * t) * (2 * n))
    fun_prop
  · show Continuous fun t => μ * (3 / 2 * Real.sin i ^ 2) * (Real.sin (2 * n * t) * (2 * n))
    fun_prop

lemma norm_dipoleRate_le (μ n i t : ℝ) : ‖dipoleRate μ n i t‖ ≤ 3 * |μ| * |n| := by
  have s1 := Real.abs_sin_le_one i
  have c1 := Real.abs_cos_le_one i
  have s2 := Real.abs_sin_le_one (2 * n * t)
  have c2 := Real.abs_cos_le_one (2 * n * t)
  have key : ∀ x y : ℝ, |x| ≤ 1 → |y| ≤ 1 →
      |μ * (3 / 2 * x) * (y * (2 * n))| ≤ 3 * |μ| * |n| := fun x y hx hy => by
    have e : μ * (3 / 2 * x) * (y * (2 * n)) = 3 * (μ * n) * (x * y) := by ring
    rw [e, abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos (show (0 : ℝ) < 3 by norm_num)]
    calc 3 * (|μ| * |n|) * (|x| * |y|) ≤ 3 * (|μ| * |n|) * (1 * 1) := by gcongr
      _ = _ := by ring
  have hprod : ∀ x y : ℝ, |x| ≤ 1 → |y| ≤ 1 → |x * y| ≤ 1 := fun x y hx hy => by
    rw [abs_mul]
    calc |x| * |y| ≤ 1 * 1 := by gcongr
      _ = 1 := one_mul 1
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro l
  fin_cases l
  · exact key _ _ s1 c2
  · have := key _ _ (hprod _ _ s1 c1) s2
    rwa [← mul_assoc (3 / 2 : ℝ)] at this
  · have := key _ _ (hprod _ _ s1 s1) s2
    rwa [← pow_two] at this

/-- Every phase occurs in every half period of the orbit. -/
lemma exists_phase {n : ℝ} (hn : 0 < n) (s a : ℝ) :
    ∃ t ∈ Icc s (s + Real.pi / n), ∃ m : ℤ, 2 * n * t = a + m * (2 * Real.pi) := by
  have hpi := Real.pi_pos
  set m : ℤ := ⌈(2 * n * s - a) / (2 * Real.pi)⌉ with hm
  have h1 : 2 * n * s - a ≤ m * (2 * Real.pi) := by
    have := Int.le_ceil ((2 * n * s - a) / (2 * Real.pi))
    rwa [div_le_iff₀ (by positivity)] at this
  have h2 : m * (2 * Real.pi) < 2 * n * s - a + 2 * Real.pi := by
    have h3 := Int.ceil_lt_add_one ((2 * n * s - a) / (2 * Real.pi))
    have h4 := mul_lt_mul_of_pos_right h3 (show 0 < 2 * Real.pi by positivity)
    rwa [add_mul, div_mul_cancel₀ _ (by positivity), one_mul] at h4
  refine ⟨(a + m * (2 * Real.pi)) / (2 * n), ⟨?_, ?_⟩, m, by field_simp⟩
  · rw [le_div_iff₀ (by positivity)]; linarith
  · rw [div_le_iff₀ (by positivity)]
    have e : (s + Real.pi / n) * (2 * n) = 2 * n * s + 2 * Real.pi := by field_simp
    rw [e]; linarith

/-- The dipole field turns on every circular orbit that is not equatorial. -/
theorem isTurningField_dipole {μ n i : ℝ} (hμ : μ ≠ 0) (hn : 0 < n) (hi : Real.sin i ≠ 0) :
    IsTurningField (dipoleField μ n i) := by
  refine ⟨⟨dipoleRate μ n i, 3 * |μ| * |n|, fun t _ =>
      ⟨(hasDerivAt_dipoleField μ n i t).hasDerivWithinAt, norm_dipoleRate_le μ n i t⟩⟩,
    ⟨2 * |μ|, fun t _ => norm_dipoleField_le μ n i t⟩,
    ⟨μ ^ 2, by positivity, fun t _ => ?_⟩,
    ⟨Real.pi / n, |μ * (μ * (3 / 2 * Real.sin i))|, by positivity, by positivity,
      fun s _ => ?_⟩⟩
  · rw [dipoleField_dot_self]
    have h1 := Real.cos_le_one (2 * n * t)
    have h2 : 0 ≤ μ ^ 2 * (3 / 2 * Real.sin i ^ 2) := by positivity
    nlinarith
  · obtain ⟨t₁, ht₁, m₁, h₁⟩ := exists_phase hn s 0
    obtain ⟨t₂, ht₂, m₂, h₂⟩ := exists_phase hn s (Real.pi / 2)
    refine ⟨t₁, ht₁, t₂, ht₂, ?_⟩
    have e1 : dipoleField μ n i t₁ = ![0, 0, -μ] := by
      rw [dipoleField_eq, h₁, Real.sin_add_int_mul_two_pi, Real.cos_add_int_mul_two_pi]
      simp
    have e2 : dipoleField μ n i t₂ 0 = μ * (3 / 2 * Real.sin i) := by
      rw [dipoleField_eq, h₂, Real.sin_add_int_mul_two_pi]
      simp
    have e3 : (dipoleField μ n i t₁ ⨯₃ dipoleField μ n i t₂) 1 =
        -(μ * (μ * (3 / 2 * Real.sin i))) := by
      rw [← e2, e1]
      simp [cross_apply]
    calc |μ * (μ * (3 / 2 * Real.sin i))| =
          ‖(dipoleField μ n i t₁ ⨯₃ dipoleField μ n i t₂) 1‖ := by
          rw [e3, Real.norm_eq_abs, abs_neg]
      _ ≤ _ := norm_le_pi_norm _ 1

/-- **Inclined orbit, upper bound.** On every circular orbit that is not equatorial, in a dipole
field, there is a bound `Ω`, the same for all initial states, below which the angular velocity
eventually stays. -/
theorem bdot_residual_bound_inclined (hJs : J.IsSymm) (hJ : PositiveDefinite J) (hk : 0 < k)
    {μ n i : ℝ} (hμ : μ ≠ 0) (hn : 0 < n) (hi : Real.sin i ≠ 0) :
    ∃ Ω : ℝ, ∀ {ω : ℝ → Vec3} {R : ℝ → Matrix (Fin 3) (Fin 3) ℝ},
      IsBdotMotion J k (dipoleField μ n i) ω R → ∀ᶠ t in atTop, ‖ω t‖ ≤ Ω := by
  obtain ⟨C, ρ, hC, hρ, h⟩ :=
    bdot_residual_bound_turning hJs hJ hk (isTurningField_dipole hμ hn hi)
  refine ⟨Real.sqrt (C * (1 + 1)), fun {ω R} hm => ?_⟩
  have h1 : Tendsto (fun t => Real.exp (-ρ * t) * ‖ω 0‖ ^ 2) atTop (𝓝 0) := by
    have : Tendsto (fun t => Real.exp (-ρ * t)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos hρ))
    simpa using this.mul_const (‖ω 0‖ ^ 2)
  filter_upwards [h1.eventually_le_const one_pos, eventually_ge_atTop 0] with t h2 h3
  refine Real.le_sqrt_of_sq_le ((h hm t h3).trans ?_)
  gcongr

/-- Motions under the B-dot law exist on every circular orbit in a dipole field. -/
theorem exists_bdot_motion_dipole {J : Matrix (Fin 3) (Fin 3) ℝ} {k : ℝ} (μ n i : ℝ)
    (hJsymm : J.IsSymm) (hJ : PositiveDefinite J) (hk : 0 ≤ k)
    (ω₀ : Vec3) (R₀ : Matrix (Fin 3) (Fin 3) ℝ) (h₀ : R₀ * R₀ᵀ = 1) :
    ∃ (ω : ℝ → Vec3) (R : ℝ → Matrix (Fin 3) (Fin 3) ℝ),
      IsBdotMotion J k (dipoleField μ n i) ω R ∧ ω 0 = ω₀ ∧ R 0 = R₀ :=
  exists_bdot_motion hJsymm hJ hk
    (fun t _ => (hasDerivAt_dipoleField μ n i t).hasDerivWithinAt)
    (continuous_dipoleRate μ n i).continuousOn (fun t _ => norm_dipoleField_le μ n i t)
    (fun t _ => norm_dipoleRate_le μ n i t) ω₀ R₀ h₀

/-! ### Lower bound -/

/-- Cauchy-Schwarz inequality for the components orthogonal to `b`. -/
lemma orthogonal_part_le (u v b : Vec3) :
    ((b ⬝ᵥ b) * (u ⬝ᵥ v) - (u ⬝ᵥ b) * (b ⬝ᵥ v)) ^ 2 ≤
      (b ⬝ᵥ b) ^ 2 * ((u ⬝ᵥ u) * (v ⬝ᵥ v)) := by
  have hl : ∀ u v : Vec3, (u ⨯₃ v) ⬝ᵥ (u ⨯₃ v) = (u ⬝ᵥ u) * (v ⬝ᵥ v) - (u ⬝ᵥ v) ^ 2 := by
    intro u v
    simp [dotProduct, Fin.sum_univ_three, cross_apply]
    ring
  have h0 : (b ⨯₃ u) ⬝ᵥ (b ⨯₃ v) = (b ⬝ᵥ b) * (u ⬝ᵥ v) - (u ⬝ᵥ b) * (b ⬝ᵥ v) := by
    simp [dotProduct, Fin.sum_univ_three, cross_apply]
    ring
  have h1 := dot_self_nonneg' ((b ⨯₃ u) ⨯₃ (b ⨯₃ v))
  rw [hl, h0, hl, hl] at h1
  have hb := dot_self_nonneg' b
  have hu := dot_self_nonneg' u
  have hv := dot_self_nonneg' v
  have h2 : ((b ⬝ᵥ b) * (u ⬝ᵥ u) - (b ⬝ᵥ u) ^ 2) * ((b ⬝ᵥ b) * (v ⬝ᵥ v) - (b ⬝ᵥ v) ^ 2) ≤
      ((b ⬝ᵥ b) * (u ⬝ᵥ u)) * ((b ⬝ᵥ b) * (v ⬝ᵥ v)) := by
    refine mul_le_mul (by linarith [sq_nonneg (b ⬝ᵥ u)]) (by linarith [sq_nonneg (b ⬝ᵥ v)])
      ?_ (by positivity)
    rw [← hl]; exact dot_self_nonneg' _
  calc _ ≤ ((b ⬝ᵥ b) * (u ⬝ᵥ u)) * ((b ⬝ᵥ b) * (v ⬝ᵥ v)) := by linarith
    _ = _ := by ring

/-- **Inclined orbit, lower bound.** On a circular orbit with inclination `i` and angular rate `n`
in a dipole field, the B-dot law never brings the spacecraft to rest: after every time `s` the
Euclidean length of the angular velocity is again at least `ν`, for every
`ν < 9 sin² i / (2 + 3 sin² i) * n`. -/
theorem bdot_never_stops_inclined (hk : 0 < k) {μ n i ν : ℝ} (hμ : μ ≠ 0) (hn : 0 < n)
    (hν : 0 ≤ ν) (hνn : ν * (2 + 3 * Real.sin i ^ 2) < 9 * Real.sin i ^ 2 * n)
    (h : IsBdotMotion J k (dipoleField μ n i) ω R) (s : ℝ) :
    ∃ t, s ≤ t ∧ 0 ≤ t ∧ ν ^ 2 ≤ ω t ⬝ᵥ ω t := by
  by_contra hcon
  push Not at hcon
  set b := dipoleField μ n i with hb
  have hd := h.isDampedMotion (b' := dipoleRate μ n i)
    fun t _ => (hasDerivAt_dipoleField μ n i t).hasDerivWithinAt
  have hO := fun t (ht : 0 ≤ t) => hd.orthogonal_forever ht
  have hO' : ∀ t, 0 ≤ t → (R t)ᵀ * R t = 1 := fun t ht => mul_eq_one_comm.1 (hO t ht)
  choose! a ha hE using hd.euler
  set d := (R 0).det with hddef
  have hd2 : d * d = 1 := by
    have := congrArg det (hO 0 le_rfl)
    rwa [det_mul, det_transpose, det_one] at this
  have hd1 : |d| = 1 := by
    have : |d| * |d| = 1 := by rw [← abs_mul, hd2, abs_one]
    nlinarith [abs_nonneg d]
  set Si := Real.sin i with hSi
  set Ci := Real.cos i with hCi
  have hSC : Si ^ 2 + Ci ^ 2 = 1 := Real.sin_sq_add_cos_sq i
  -- the unit normal of the orbit plane
  set e : Vec3 := ![0, Si, -Ci] with he
  have hee : e ⬝ᵥ e = 1 := by
    simp [he, dotProduct, Fin.sum_univ_three]
    linarith
  have hen : ‖e‖ ≤ 1 := by
    have := norm_sq_le_dot_self e
    rw [hee] at this
    exact le_of_sq_le_sq (by linarith) zero_le_one
  -- the momentum component along the normal
  set g : ℝ → ℝ := fun t => d * ((R t *ᵥ (J *ᵥ ω t)) ⬝ᵥ e) with hg
  set g' : ℝ → ℝ := fun t => k * (-(d * ((b t ⬝ᵥ b t) * ((R t *ᵥ ω t) ⬝ᵥ e) -
    ((R t *ᵥ ω t) ⬝ᵥ b t) * (b t ⬝ᵥ e))) - (dipoleRate μ n i t ⨯₃ b t) ⬝ᵥ e) with hg'
  have hgd : ∀ t, 0 ≤ t → HasDerivWithinAt g (g' t) (Ici 0) t := by
    intro t ht
    refine ((hasDerivWithinAt_dot (hasDerivWithinAt_matrix_mulVec (h.attitude t ht)
      (hasDerivWithinAt_mulVec J (ha t ht))) (hasDerivWithinAt_const t (Ici 0) e)).const_mul
        d).congr_deriv ?_
    have hRB : R t *ᵥ bodyField (R t) (b t) = b t := by
      rw [bodyField, mulVec_mulVec, hO t ht, one_mulVec]
    have e0 : ω t ⬝ᵥ bodyField (R t) (b t) = (R t *ᵥ ω t) ⬝ᵥ b t := by
      rw [bodyField, dotProduct_mulVec, vecMul_transpose]
    have e1 : (k • (ω t ⨯₃ bodyField (R t) (b t) - bodyField (R t) (dipoleRate μ n i t))) ⨯₃
        bodyField (R t) (b t) =
        k • ((ω t ⬝ᵥ bodyField (R t) (b t)) • bodyField (R t) (b t) -
          (bodyField (R t) (b t) ⬝ᵥ bodyField (R t) (b t)) • ω t -
          bodyField (R t) (dipoleRate μ n i t) ⨯₃ bodyField (R t) (b t)) := by
      generalize bodyField (R t) (b t) = B
      generalize bodyField (R t) (dipoleRate μ n i t) = v
      ext l
      fin_cases l <;>
        simp [dotProduct, Fin.sum_univ_three, cross_apply, vecHead, vecTail] <;> ring
    rw [dotProduct_zero, add_zero, hE t ht, ← mulVec_mulVec, skew_mulVec, ← mulVec_add,
      ← add_assoc, add_neg_cancel, zero_add, e1, e0, mulVec_smul, mulVec_sub, mulVec_sub,
      mulVec_smul, mulVec_smul, hRB, mulVec_bodyField_cross, bodyField_dot_self (hO t ht),
      det_of_kinematics (c := fun _ => 1) (by simpa using h.attitude) ht, ← hddef]
    simp only [smul_dotProduct, sub_dotProduct, smul_eq_mul, hg']
    linear_combination (-k * ((dipoleRate μ n i t ⨯₃ b t) ⬝ᵥ e)) * hd2
  -- a comparison function
  set κ := k * μ ^ 2 * (9 / 2 * n * Si ^ 2 - ν * (1 + 3 / 2 * Si ^ 2)) with hκ
  have hκpos : 0 < κ := by
    have : 0 < 9 / 2 * n * Si ^ 2 - ν * (1 + 3 / 2 * Si ^ 2) := by linarith
    positivity
  set A := k * μ ^ 2 * (3 / 2 * Si ^ 2 * (n - ν)) / (2 * n) with hA
  have hΦ : ∀ t, HasDerivAt (fun t => -κ * t + A * Real.sin (2 * n * t))
      (-κ + A * (Real.cos (2 * n * t) * (2 * n))) t := fun t => by
    have h1 : HasDerivAt (fun t => 2 * n * t) (2 * n) t := by
      simpa using (hasDerivAt_id t).const_mul (2 * n)
    have h2 : HasDerivAt (fun t => -κ * t) (-κ) t := by
      simpa using (hasDerivAt_id t).const_mul (-κ)
    exact h2.add (h1.sin.const_mul A)
  have hle : ∀ t, 0 ≤ t → s ≤ t → g' t ≤ -κ + A * (Real.cos (2 * n * t) * (2 * n)) := by
    intro t ht hst
    set S := Real.sin (2 * n * t) with hS
    set Co := Real.cos (2 * n * t) with hCo
    have hsc : S ^ 2 + Co ^ 2 = 1 := Real.sin_sq_add_cos_sq _
    have e1 : b t ⬝ᵥ b t = μ ^ 2 * (1 + 3 / 2 * Si ^ 2) - μ ^ 2 * (3 / 2 * Si ^ 2) * Co :=
      dipoleField_dot_self μ n i t
    have e2 : (dipoleRate μ n i t ⨯₃ b t) ⬝ᵥ e = 3 * n * μ ^ 2 * Si ^ 2 * (3 / 2 - Co / 2) := by
      rw [hb, dipoleField_eq, dipoleRate, he]
      simp [cross_apply, dotProduct, Fin.sum_univ_three]
      rw [← hS, ← hCo, ← hSi, ← hCi]
      linear_combination (9 / 2 * n * μ ^ 2 * Si ^ 2) * ((S ^ 2 + Co ^ 2 - Co) * hSC + hsc)
    have h2 : (R t *ᵥ ω t) ⬝ᵥ (R t *ᵥ ω t) = ω t ⬝ᵥ ω t := by
      rw [dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, hO' t ht, one_mulVec]
    have hbn := dot_self_nonneg' (b t)
    have e3 : |(b t ⬝ᵥ b t) * ((R t *ᵥ ω t) ⬝ᵥ e) - ((R t *ᵥ ω t) ⬝ᵥ b t) * (b t ⬝ᵥ e)| ≤
        (b t ⬝ᵥ b t) * ν := by
      refine abs_le_of_sq_le_sq ?_ (mul_nonneg hbn hν)
      refine (orthogonal_part_le _ _ _).trans ?_
      rw [h2, hee, mul_one, mul_pow]
      exact mul_le_mul_of_nonneg_left (hcon t hst ht).le (sq_nonneg _)
    have e4 := neg_abs_le (d * ((b t ⬝ᵥ b t) * ((R t *ᵥ ω t) ⬝ᵥ e) -
      ((R t *ᵥ ω t) ⬝ᵥ b t) * (b t ⬝ᵥ e)))
    rw [abs_mul, hd1, one_mul] at e4
    have e5 : g' t ≤ k * ((b t ⬝ᵥ b t) * ν - 3 * n * μ ^ 2 * Si ^ 2 * (3 / 2 - Co / 2)) := by
      simp only [hg']
      rw [e2]
      refine mul_le_mul_of_nonneg_left ?_ hk.le
      linarith
    refine e5.trans (le_of_eq ?_)
    rw [e1, hκ, hA]
    field_simp
    ring
  -- the momentum component decreases without bound
  obtain ⟨mJ, hmJ, hmJb⟩ := exists_mulVec_bound J
  have hbd : ∀ t, 0 ≤ t → s ≤ t → |g t| ≤ 9 * (mJ * ν) := by
    intro t ht hst
    have h1 : ‖ω t‖ ≤ ν := by
      have := (norm_sq_le_dot_self (ω t)).trans (hcon t hst ht).le
      exact le_of_sq_le_sq this hν
    have h2 : ‖R t *ᵥ (J *ᵥ ω t)‖ ≤ 3 * (mJ * ν) :=
      (norm_mulVec_le_of_entry (entry_le_one (hO t ht)) _).trans
        (mul_le_mul_of_nonneg_left ((hmJb (ω t)).trans (by gcongr)) (by norm_num))
    calc |g t| = |d| * |(R t *ᵥ (J *ᵥ ω t)) ⬝ᵥ e| := abs_mul _ _
      _ ≤ 3 * (3 * (mJ * ν)) * 1 := by
          rw [hd1, one_mul]
          exact (abs_dot_le _ _).trans (by gcongr)
      _ = _ := by ring
  set s₀ := max s 0 with hs₀
  have hs0 : 0 ≤ s₀ := le_max_right _ _
  have hss : s ≤ s₀ := le_max_left _ _
  have hG := fun t (ht : 0 ≤ t) => (hgd t ht).sub ((hΦ t).hasDerivWithinAt (s := Ici 0))
  have hanti := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici s₀)
    (fun t ht => ((hG t (hs0.trans ht)).continuousWithinAt).mono (Ici_subset_Ici.2 hs0))
    (fun t ht => by
      rw [interior_Ici] at ht ⊢
      exact (hG t (hs0.trans (le_of_lt ht))).mono
        (Ioi_subset_Ici_self.trans (Ici_subset_Ici.2 hs0)))
    (fun t ht => by
      rw [interior_Ici] at ht
      have := hle t (hs0.trans (le_of_lt ht)) (hss.trans (le_of_lt ht))
      linarith)
  set t₁ := s₀ + (18 * (mJ * ν) + 2 * |A| + 1) / κ with ht₁
  have hst₁ : s₀ ≤ t₁ := by
    rw [ht₁]; linarith [show 0 ≤ (18 * (mJ * ν) + 2 * |A| + 1) / κ by positivity]
  have hfin := hanti (mem_Ici.2 le_rfl) (mem_Ici.2 hst₁) hst₁
  simp only [Pi.sub_apply] at hfin
  have e : κ * (t₁ - s₀) = 18 * (mJ * ν) + 2 * |A| + 1 := by rw [ht₁]; field_simp; ring
  have b1 := (abs_le.1 (hbd s₀ hs0 hss)).2
  have b2 := (abs_le.1 (hbd t₁ (hs0.trans hst₁) (hss.trans hst₁))).1
  have hsin : ∀ x, |A * Real.sin x| ≤ |A| := fun x => by
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg A) (Real.abs_sin_le_one x)
  have b3 := (abs_le.1 (hsin (2 * n * s₀))).1
  have b4 := (abs_le.1 (hsin (2 * n * t₁))).2
  linarith

/-- **Polar orbit, lower bound.** On a circular polar orbit the angular velocity keeps coming back
above every `ν` smaller than `1.8` times the orbital rate. -/
theorem bdot_never_stops_polar (hk : 0 < k) {μ n ν : ℝ} (hμ : μ ≠ 0) (hν : 0 ≤ ν)
    (hνn : ν < 9 / 5 * n) (h : IsBdotMotion J k (polarDipoleField μ n) ω R) (s : ℝ) :
    ∃ t, s ≤ t ∧ 0 ≤ t ∧ ν ^ 2 ≤ ω t ⬝ᵥ ω t := by
  have h' : IsBdotMotion J k (dipoleField μ n (Real.pi / 2)) ω R := by
    rwa [funext (dipoleField_polar μ n)]
  refine bdot_never_stops_inclined hk hμ (by linarith) hν ?_ h' s
  rw [Real.sin_pi_div_two]; linarith

end SpaceflightMath

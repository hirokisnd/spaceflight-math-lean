import SpaceflightMath.Detumbling
import SpaceflightMath.BdotStatement

/-!
# The dipole field on a circular polar orbit

`isSweepingField_polarDipole`: this field satisfies the conditions of `detumbling_converges`.

`detumbling_converges_polar_orbit`: hence magnetic detumbling works on every circular polar orbit
in a dipole field.
-/

open Matrix Set Filter Topology

namespace SpaceflightMath

/-- The time derivative of `polarDipoleField μ n`. -/
noncomputable def polarDipoleRate (μ n t : ℝ) : Vec3 :=
  ![μ * (3 * n * (Real.cos (n * t) * Real.cos (n * t) - Real.sin (n * t) * Real.sin (n * t))), 0,
    μ * (6 * n * (Real.sin (n * t) * Real.cos (n * t)))]

lemma polarDipoleField_eq (μ n t : ℝ) :
    polarDipoleField μ n t = ![μ * (3 * Real.sin (n * t) * Real.cos (n * t)), 0,
      μ * (3 * Real.sin (n * t) * Real.sin (n * t) - 1)] := by
  ext i
  fin_cases i <;> simp [polarDipoleField]

lemma hasDerivAt_polarDipoleField (μ n t : ℝ) :
    HasDerivAt (polarDipoleField μ n) (polarDipoleRate μ n t) t := by
  have hnt : ∀ t : ℝ, HasDerivAt (fun t => n * t) n t := fun t => by
    simpa using (hasDerivAt_id t).const_mul n
  have hs : ∀ t : ℝ, HasDerivAt (fun t => Real.sin (n * t)) (Real.cos (n * t) * n) t :=
    fun t => (hnt t).sin
  have hco : ∀ t : ℝ, HasDerivAt (fun t => Real.cos (n * t)) (-Real.sin (n * t) * n) t :=
    fun t => (hnt t).cos
  have hform := polarDipoleField_eq μ n
  rw [funext hform, hasDerivAt_pi]
  intro i
  fin_cases i
  · refine ((((hs t).const_mul 3).mul (hco t)).const_mul μ).congr_deriv ?_
    simp [polarDipoleRate]
    left
    ring
  · exact hasDerivAt_const _ _
  · refine (((((hs t).const_mul 3).mul (hs t)).sub_const 1).const_mul
      μ).congr_deriv ?_
    simp [polarDipoleRate]
    left
    ring

/-- The field of a dipole on a circular polar orbit satisfies all the conditions, with explicit
constants. -/
theorem sweepsWith_polarDipole (μ : ℝ) {n : ℝ} (hn : 0 < n) :
    SweepsWith (|μ| * 4) (μ ^ 2) (|μ| * (6 * n)) (2 * Real.pi / n) (polarDipoleField μ n) := by
  have hs1 : ∀ t : ℝ, |Real.sin (n * t)| ≤ 1 := fun t => Real.abs_sin_le_one _
  have hc1 : ∀ t : ℝ, |Real.cos (n * t)| ≤ 1 := fun t => Real.abs_cos_le_one _
  have hform := polarDipoleField_eq μ n
  have hprod : ∀ p q : ℝ, |p| ≤ 1 → |q| ≤ 1 → |p * q| ≤ 1 := fun p q hp hq => by
    rw [abs_mul]
    exact by
      calc |p| * |q| ≤ 1 * 1 := by gcongr
        _ = 1 := one_mul 1
  refine ⟨⟨polarDipoleRate μ n, fun t _ =>
      ⟨(hasDerivAt_polarDipoleField μ n t).hasDerivWithinAt, ?_⟩⟩,
    fun t _ => ?_, fun t _ => ?_, fun s _ h => ?_⟩
  · have p1 := abs_le.1 (hprod _ _ (hc1 t) (hc1 t))
    have p2 := abs_le.1 (hprod _ _ (hs1 t) (hs1 t))
    have p3 := abs_le.1 (hprod _ _ (hs1 t) (hc1 t))
    rw [polarDipoleRate, pi_norm_le_iff_of_nonneg (by positivity)]
    intro i
    fin_cases i
    · show |μ * _| ≤ _
      rw [abs_mul]
      refine mul_le_mul_of_nonneg_left (abs_le.2 ⟨?_, ?_⟩) (abs_nonneg _) <;> nlinarith
    · simp; positivity
    · show |μ * _| ≤ _
      rw [abs_mul]
      refine mul_le_mul_of_nonneg_left (abs_le.2 ⟨?_, ?_⟩) (abs_nonneg _) <;> nlinarith
  · have p2 := abs_le.1 (hprod _ _ (hs1 t) (hs1 t))
    have p3 := abs_le.1 (hprod _ _ (hs1 t) (hc1 t))
    have hss := mul_self_nonneg (Real.sin (n * t))
    rw [hform, pi_norm_le_iff_of_nonneg (by positivity)]
    intro i
    fin_cases i
    · show |μ * _| ≤ _
      rw [abs_mul]
      refine mul_le_mul_of_nonneg_left (abs_le.2 ⟨?_, ?_⟩) (abs_nonneg _) <;> nlinarith
    · simp
    · show |μ * _| ≤ _
      rw [abs_mul]
      refine mul_le_mul_of_nonneg_left (abs_le.2 ⟨?_, ?_⟩) (abs_nonneg _) <;> nlinarith
  · have hsc := Real.sin_sq_add_cos_sq (n * t)
    rw [hform]
    simp only [dotProduct, Fin.sum_univ_three]
    simp
    have : μ * (3 * Real.sin (n * t) * Real.cos (n * t)) *
        (μ * (3 * Real.sin (n * t) * Real.cos (n * t))) +
        μ * (3 * Real.sin (n * t) * Real.sin (n * t) - 1) *
        (μ * (3 * Real.sin (n * t) * Real.sin (n * t) - 1)) =
        μ ^ 2 + 3 * (μ * Real.sin (n * t)) ^ 2 := by
      linear_combination (9 * μ ^ 2 * Real.sin (n * t) ^ 2) * hsc
    rw [this]
    nlinarith [sq_nonneg (μ * Real.sin (n * t))]
  · -- at the equator crossing and at the pole the third component has opposite signs
    set f : ℝ → ℝ := fun t => polarDipoleField μ n t ⬝ᵥ h with hf
    have hfeq : ∀ t, f t = μ * (3 * Real.sin (n * t) * Real.cos (n * t)) * h 0 +
        μ * (3 * Real.sin (n * t) * Real.sin (n * t) - 1) * h 2 := by
      intro t
      simp only [hf, hform, dotProduct, Fin.sum_univ_three]
      simp
    have hfc : Continuous f := by
      rw [funext hfeq]; fun_prop
    have hpi := Real.pi_pos
    -- an equator crossing `q / n` in the first half of the window, `q ∈ π ℤ`
    set m : ℤ := ⌈n * s / Real.pi⌉ with hm
    set t₁ := m * Real.pi / n with ht₁
    set t₂ := (m * Real.pi + Real.pi / 2) / n with ht₂
    have hm1 : n * s ≤ m * Real.pi := by
      have := Int.le_ceil (n * s / Real.pi)
      rwa [div_le_iff₀ hpi] at this
    have hm2 : m * Real.pi < n * s + Real.pi := by
      have := Int.ceil_lt_add_one (n * s / Real.pi)
      have := mul_lt_mul_of_pos_right this hpi
      rwa [add_mul, div_mul_cancel₀ _ hpi.ne', one_mul] at this
    have hst₁ : s ≤ t₁ := by rw [ht₁, le_div_iff₀ hn]; linarith
    have ht₁₂ : t₁ ≤ t₂ := by rw [ht₁, ht₂]; gcongr; linarith
    have ht₂T : t₂ ≤ s + 2 * Real.pi / n := by
      rw [ht₂, div_le_iff₀ hn, add_mul, div_mul_cancel₀ _ hn.ne']; linarith
    have e1 : n * t₁ = m * Real.pi := by rw [ht₁]; field_simp
    have e2 : n * t₂ = m * Real.pi + Real.pi / 2 := by rw [ht₂]; field_simp
    have f1 : f t₁ = -(μ * h 2) := by
      rw [hfeq, e1, Real.sin_int_mul_pi]; ring
    have f2 : f t₂ = 2 * (μ * h 2) := by
      have hsin : Real.sin (m * Real.pi) = 0 := Real.sin_int_mul_pi m
      have hcos := Real.sin_sq_add_cos_sq (m * Real.pi)
      rw [hfeq, e2, Real.sin_add_pi_div_two, Real.cos_add_pi_div_two, hsin]
      rw [hsin] at hcos
      linear_combination (3 * μ * h 2) * hcos
    have h0 : (0 : ℝ) ∈ uIcc (f t₁) (f t₂) := by
      rw [f1, f2, mem_uIcc]
      rcases le_total 0 (μ * h 2) with h' | h'
      · left; constructor <;> linarith
      · right; constructor <;> linarith
    obtain ⟨t, ht, ht0⟩ := intermediate_value_uIcc hfc.continuousOn h0
    rw [uIcc_of_le ht₁₂] at ht
    exact ⟨t, ⟨hst₁.trans ht.1, ht.2.trans ht₂T⟩, ht0⟩

lemma SweepsWith.isSweepingField {M c D T : ℝ} {b : ℝ → Vec3} (h : SweepsWith M c D T b)
    (hc : 0 < c) (hT : 0 ≤ T) : IsSweepingField b := by
  obtain ⟨b', hb'⟩ := h.rate
  exact ⟨⟨b', D, hb'⟩, ⟨M, h.bounded⟩, ⟨c, hc, h.nonvanishing⟩, ⟨T, hT, h.sweeps⟩⟩

/-- The field of a dipole on a circular polar orbit satisfies all the conditions. -/
theorem isSweepingField_polarDipole {μ n : ℝ} (hμ : μ ≠ 0) (hn : 0 < n) :
    IsSweepingField (polarDipoleField μ n) :=
  (sweepsWith_polarDipole μ hn).isSweepingField (by positivity) (by positivity)

/-- **Detumbling on a polar orbit.** In the dipole field on a circular polar orbit the angular
velocity of every motion under `m = k (ω × B)` tends to zero. -/
theorem detumbling_converges_polar_orbit {J : Matrix (Fin 3) (Fin 3) ℝ} {k μ n : ℝ}
    {ω : ℝ → Vec3} {R : ℝ → Matrix (Fin 3) (Fin 3) ℝ}
    (hJsymm : J.IsSymm) (hJ : PositiveDefinite J) (hk : 0 < k) (hμ : μ ≠ 0) (hn : 0 < n)
    (h : IsDetumblingMotion J k (polarDipoleField μ n) ω R) :
    Tendsto ω atTop (𝓝 0) :=
  detumbling_converges hJsymm hJ hk (isSweepingField_polarDipole hμ hn) h

end SpaceflightMath

import SpaceflightMath.BdotDecay
import SpaceflightMath.PolarOrbit

/-!
# The B-dot law: how much rotation remains

`bdot_residual_bound`: under the B-dot law `m = -k B'` in a sweeping field, the angular velocity
decays exponentially, whatever its initial value, down to a bound proportional to the rate of
change of the field.  The constants do not depend on the initial state.

`detumbling_exponential`: under the law `m = k (ω × B)` the decay is exponential down to zero.

`bdot_residual_bound_polar` and `bdot_never_stops_polar`: on a polar orbit with angular rate `n`
the remaining rotation is eventually below a bound that does not depend on the initial state, but
it keeps coming back above every value smaller than `3 n / 2`.
-/

open Matrix Set Filter Topology

namespace SpaceflightMath

variable {J : Matrix (Fin 3) (Fin 3) ℝ} {k : ℝ} {b b' : ℝ → Vec3} {ω : ℝ → Vec3}
  {R : ℝ → Matrix (Fin 3) (Fin 3) ℝ}

/-- The field in body coordinates changes at the rate `Rᵀ b' - ω × B`. -/
lemma hasDerivWithinAt_bodyField {t : ℝ} {v : Vec3} {s : Set ℝ}
    (hR : ∀ i l, HasDerivWithinAt (fun s => R s i l) ((R t * skew (ω t)) i l) s t)
    (hb : HasDerivWithinAt b v s t) :
    HasDerivWithinAt (fun s => bodyField (R s) (b s))
      (bodyField (R t) v - ω t ⨯₃ bodyField (R t) (b t)) s t := by
  refine (hasDerivWithinAt_matrix_mulVec (A := fun s => (R s)ᵀ)
    (A' := (R t * skew (ω t))ᵀ) (fun i l => hR l i) hb).congr_deriv ?_
  rw [transpose_mul, skew_transpose, neg_mul, neg_mulVec, ← mulVec_mulVec, skew_mulVec]
  simp only [bodyField]
  abel

/-- Rotations preserve the Euclidean length. -/
lemma bodyField_dot_self {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : A * Aᵀ = 1) (v : Vec3) :
    bodyField A v ⬝ᵥ bodyField A v = v ⬝ᵥ v := by
  simp only [bodyField]
  rw [dotProduct_mulVec, vecMul_transpose, mulVec_mulVec, hA, one_mulVec]

/-- The B-dot law is the law `m = k (ω × B)` disturbed by `β = Rᵀ b'`. -/
lemma IsBdotMotion.isDampedMotion (h : IsBdotMotion J k b ω R)
    (hb : ∀ t, 0 ≤ t → HasDerivWithinAt b (b' t) (Ici 0) t) :
    IsDampedMotion J k b (fun t => bodyField (R t) (b' t)) ω R := by
  refine ⟨fun t ht => ?_, h.attitude, h.orthogonal⟩
  obtain ⟨a, B', ha, hB', hE⟩ := h.euler t ht
  refine ⟨a, ha, ?_⟩
  have e := (uniqueDiffOn_Ici (0 : ℝ) t ht).eq_deriv _ hB'
    (hasDerivWithinAt_bodyField (h.attitude t ht) (hb t ht))
  rw [hE, e, ← smul_neg, neg_sub]

lemma IsDetumblingMotion.isDampedMotion (h : IsDetumblingMotion J k b ω R) :
    IsDampedMotion J k b (fun _ => 0) ω R := by
  refine ⟨fun t ht => ?_, h.attitude, h.orthogonal⟩
  obtain ⟨a, ha, hE⟩ := h.euler t ht
  exact ⟨a, ha, by simpa [dipoleCommand] using hE⟩

/-- **Exponential detumbling.** Under the law `m = k (ω × B)` the angular velocity decays
exponentially.  The constants `C` and `ρ` depend only on the inertia matrix, the gain and the
constants of the field, not on the motion. -/
theorem detumbling_exponential (hJs : J.IsSymm) (hJ : PositiveDefinite J) (hk : 0 < k)
    {M c D T : ℝ} (hM : 0 ≤ M) (hc : 0 < c) (hD : 0 ≤ D) (hT : 0 ≤ T) :
    ∃ C ρ : ℝ, 0 < C ∧ 0 < ρ ∧ ∀ {b ω : ℝ → Vec3} {R : ℝ → Matrix (Fin 3) (Fin 3) ℝ},
      SweepsWith M c D T b → IsDetumblingMotion J k b ω R →
      ∀ t, 0 ≤ t → ‖ω t‖ ^ 2 ≤ C * Real.exp (-ρ * t) * ‖ω 0‖ ^ 2 := by
  obtain ⟨C, ρ, hC, hρ, h⟩ := exists_decay hJs hJ hk hM hc hD hT
  refine ⟨C, ρ, hC, hρ, fun hb hm t ht => ?_⟩
  have := h hb le_rfl (by simp) hm.isDampedMotion t ht
  simpa [mul_assoc] using this

/-- **The rotation that remains under the B-dot law.** The constants `C` and `ρ` depend only on
the inertia matrix, the gain and the constants of the field, not on the motion.  `D` is the bound
for the rate of change of the field in inertial space. -/
theorem bdot_residual_bound (hJs : J.IsSymm) (hJ : PositiveDefinite J) (hk : 0 < k)
    {M c D T : ℝ} (hM : 0 ≤ M) (hc : 0 < c) (hD : 0 ≤ D) (hT : 0 ≤ T) :
    ∃ C ρ : ℝ, 0 < C ∧ 0 < ρ ∧ ∀ {b ω : ℝ → Vec3} {R : ℝ → Matrix (Fin 3) (Fin 3) ℝ},
      SweepsWith M c D T b → IsBdotMotion J k b ω R →
      ∀ t, 0 ≤ t → ‖ω t‖ ^ 2 ≤ C * (Real.exp (-ρ * t) * ‖ω 0‖ ^ 2 + D ^ 2) := by
  obtain ⟨C, ρ, hC, hρ, h⟩ := exists_decay hJs hJ hk hM hc hD hT
  refine ⟨C, ρ, hC, hρ, fun {b ω R} hb hm => ?_⟩
  obtain ⟨b', hb'⟩ := hb.rate
  have hd := hm.isDampedMotion fun t ht => (hb' t ht).1
  refine h hb hD (fun t ht => ?_) hd
  have h1 := pow_le_pow_left₀ (norm_nonneg _) (hb' t ht).2 2
  rw [bodyField_dot_self (hd.orthogonal_forever ht)]
  refine (le_abs_self _).trans ((abs_dot_le _ _).trans ?_)
  linarith

/-- **Polar orbit, upper bound.** On a circular polar orbit in a dipole field there is a bound
`Ω`, the same for all initial states, below which the angular velocity eventually stays. -/
theorem bdot_residual_bound_polar (hJs : J.IsSymm) (hJ : PositiveDefinite J) (hk : 0 < k)
    {μ n : ℝ} (hμ : μ ≠ 0) (hn : 0 < n) :
    ∃ Ω : ℝ, ∀ {ω : ℝ → Vec3} {R : ℝ → Matrix (Fin 3) (Fin 3) ℝ},
      IsBdotMotion J k (polarDipoleField μ n) ω R → ∀ᶠ t in atTop, ‖ω t‖ ≤ Ω := by
  obtain ⟨C, ρ, hC, hρ, h⟩ := bdot_residual_bound hJs hJ hk (M := |μ| * 4) (c := μ ^ 2)
    (D := |μ| * (6 * n)) (T := 2 * Real.pi / n) (by positivity) (by positivity) (by positivity)
    (by positivity)
  refine ⟨Real.sqrt (C * (1 + (|μ| * (6 * n)) ^ 2)), fun {ω R} hm => ?_⟩
  have h1 : Tendsto (fun t => Real.exp (-ρ * t) * ‖ω 0‖ ^ 2) atTop (𝓝 0) := by
    have : Tendsto (fun t => Real.exp (-ρ * t)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos hρ))
    simpa using this.mul_const (‖ω 0‖ ^ 2)
  filter_upwards [h1.eventually_le_const one_pos, eventually_ge_atTop 0] with t h2 h3
  refine Real.le_sqrt_of_sq_le ((h (sweepsWith_polarDipole μ hn) hm t h3).trans ?_)
  gcongr

/-- The determinant of the attitude matrix is constant. -/
lemma det_of_kinematics
    (hR : ∀ t, 0 ≤ t → ∀ i l,
      HasDerivWithinAt (fun s => R s i l) ((R t * skew (ω t)) i l) (Ici 0) t) {t : ℝ}
    (ht : 0 ≤ t) : (R t).det = (R 0).det := by
  have hd : ∀ t, 0 ≤ t → HasDerivWithinAt (fun s => (R s).det) 0 (Ici 0) t := by
    intro t ht
    have h := hR t ht
    simp only [det_fin_three]
    refine (((((((h 0 0).mul (h 1 1)).mul (h 2 2)).sub (((h 0 0).mul (h 1 2)).mul (h 2 1))).sub
      (((h 0 1).mul (h 1 0)).mul (h 2 2))).add (((h 0 1).mul (h 1 2)).mul (h 2 0))).add
      (((h 0 2).mul (h 1 0)).mul (h 2 1))).sub (((h 0 2).mul (h 1 1)).mul (h 2 0))
      |>.congr_deriv ?_
    simp [Matrix.mul_apply, Fin.sum_univ_three, skew]
    ring
  have := abs_sub_le_of_deriv_le hd (fun t _ => hasDerivWithinAt_const t (Ici 0) (0 : ℝ))
    (fun t _ => by simp) le_rfl ht
  simpa [sub_eq_zero] using this

/-- `A (Aᵀ u × Aᵀ v) = det A • (u × v)`. -/
lemma mulVec_bodyField_cross (A : Matrix (Fin 3) (Fin 3) ℝ) (u v : Vec3) :
    A *ᵥ (bodyField A u ⨯₃ bodyField A v) = A.det • (u ⨯₃ v) := by
  have key : ∀ (N : Matrix (Fin 3) (Fin 3) ℝ) (u v : Vec3),
      Nᵀ *ᵥ ((N *ᵥ u) ⨯₃ (N *ᵥ v)) = N.det • (u ⨯₃ v) := by
    intro N u v
    rw [det_fin_three]
    ext i
    fin_cases i <;>
      simp [mulVec, dotProduct, Fin.sum_univ_three, cross_apply] <;> ring
  have := key Aᵀ u v
  rwa [transpose_transpose, det_transpose] at this

/-- **Polar orbit, lower bound.** On a circular polar orbit in a dipole field the B-dot law never
brings the spacecraft to rest: after every time `s` the Euclidean length of the angular velocity
is again at least `ν`, for every `ν` below one and a half times the orbital rate. -/
theorem bdot_never_stops_polar (hk : 0 < k) {μ n ν : ℝ} (hμ : μ ≠ 0) (hν : 0 ≤ ν)
    (hνn : ν < 3 / 2 * n) (h : IsBdotMotion J k (polarDipoleField μ n) ω R) (s : ℝ) :
    ∃ t, s ≤ t ∧ 0 ≤ t ∧ ν ^ 2 ≤ ω t ⬝ᵥ ω t := by
  by_contra hcon
  push Not at hcon
  set b := polarDipoleField μ n with hb
  have hn : 0 < n := by linarith
  have hd := h.isDampedMotion (b' := polarDipoleRate μ n)
    fun t _ => (hasDerivAt_polarDipoleField μ n t).hasDerivWithinAt
  have hO := fun t (ht : 0 ≤ t) => hd.orthogonal_forever ht
  have hO' : ∀ t, 0 ≤ t → (R t)ᵀ * R t = 1 := fun t ht => mul_eq_one_comm.1 (hO t ht)
  choose! a ha hE using hd.euler
  set d := (R 0).det with hddef
  have hd2 : d * d = 1 := by
    have := congrArg det (hO 0 le_rfl)
    rwa [det_mul, det_transpose, det_one] at this
  -- the momentum component along the normal of the orbit plane
  set g : ℝ → ℝ := fun t => d * (R t *ᵥ (J *ᵥ ω t)) 1 with hg
  set g' : ℝ → ℝ := fun t => -k * (d * ((b t ⬝ᵥ b t) * (R t *ᵥ ω t) 1) +
    (polarDipoleRate μ n t ⨯₃ b t) 1) with hg'
  have hgd : ∀ t, 0 ≤ t → HasDerivWithinAt g (g' t) (Ici 0) t := by
    intro t ht
    refine ((hasDerivWithinAt_pi.1 (hasDerivWithinAt_matrix_mulVec (h.attitude t ht)
      (hasDerivWithinAt_mulVec J (ha t ht))) 1).const_mul d).congr_deriv ?_
    have hRB : R t *ᵥ bodyField (R t) (b t) = b t := by
      rw [bodyField, mulVec_mulVec, hO t ht, one_mulVec]
    have e1 : (k • (ω t ⨯₃ bodyField (R t) (b t) - bodyField (R t) (polarDipoleRate μ n t))) ⨯₃
        bodyField (R t) (b t) =
        k • ((ω t ⬝ᵥ bodyField (R t) (b t)) • bodyField (R t) (b t) -
          (bodyField (R t) (b t) ⬝ᵥ bodyField (R t) (b t)) • ω t -
          bodyField (R t) (polarDipoleRate μ n t) ⨯₃ bodyField (R t) (b t)) := by
      generalize bodyField (R t) (b t) = B
      generalize bodyField (R t) (polarDipoleRate μ n t) = v
      ext i
      fin_cases i <;>
        simp [dotProduct, Fin.sum_univ_three, cross_apply, vecHead, vecTail] <;> ring
    have e2 : b t 1 = 0 := by rw [hb, polarDipoleField_eq]; simp
    rw [hE t ht, ← mulVec_mulVec, skew_mulVec, ← mulVec_add, ← add_assoc, add_neg_cancel,
      zero_add, e1, mulVec_smul, mulVec_sub, mulVec_sub, mulVec_smul, mulVec_smul, hRB,
      mulVec_bodyField_cross, bodyField_dot_self (hO t ht),
      det_of_kinematics h.attitude ht, ← hddef]
    simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, e2, hg']
    linear_combination (-k * (polarDipoleRate μ n t ⨯₃ b t) 1) * hd2
  have hsmall : ∀ t, 0 ≤ t → s ≤ t → g' t ≤ -(k * μ ^ 2 * (3 * n - 2 * ν)) := by
    intro t ht hst
    set S := Real.sin (n * t) with hS
    set Co := Real.cos (n * t) with hCo
    have hSC : S ^ 2 + Co ^ 2 = 1 := Real.sin_sq_add_cos_sq _
    have e1 : b t ⬝ᵥ b t = μ ^ 2 * (1 + 3 * S ^ 2) := by
      rw [hb, polarDipoleField_eq]
      simp [dotProduct, Fin.sum_univ_three]
      rw [← hS, ← hCo]
      linear_combination (9 * μ ^ 2 * S ^ 2) * hSC
    have e2 : (polarDipoleRate μ n t ⨯₃ b t) 1 = μ ^ 2 * n * (3 + 3 * S ^ 2) := by
      rw [hb, polarDipoleField_eq, polarDipoleRate]
      simp [cross_apply]
      rw [← hS, ← hCo]
      linear_combination (3 * μ ^ 2 * n * (1 + 3 * S ^ 2)) * hSC
    have e3 : |d * (R t *ᵥ ω t) 1| ≤ ν := by
      refine abs_le_of_sq_le_sq ?_ hν
      have h1 : (R t *ᵥ ω t) 1 ^ 2 ≤ (R t *ᵥ ω t) ⬝ᵥ (R t *ᵥ ω t) := by
        simp only [dotProduct, Fin.sum_univ_three]
        nlinarith [mul_self_nonneg ((R t *ᵥ ω t) 0), mul_self_nonneg ((R t *ᵥ ω t) 2)]
      have h2 : (R t *ᵥ ω t) ⬝ᵥ (R t *ᵥ ω t) = ω t ⬝ᵥ ω t := by
        rw [dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, hO' t ht, one_mulVec]
      calc (d * (R t *ᵥ ω t) 1) ^ 2 = (d * d) * (R t *ᵥ ω t) 1 ^ 2 := by ring
        _ ≤ ν ^ 2 := by rw [hd2, one_mul]; linarith [hcon t hst ht]
    have h1 : 0 ≤ S ^ 2 := sq_nonneg _
    have h2 : S ^ 2 ≤ 1 := by nlinarith [sq_nonneg Co]
    have h3 := (abs_le.1 e3).1
    have h4 : 3 * n - 2 * ν ≤ (1 + 3 * S ^ 2) * (d * (R t *ᵥ ω t) 1) + n * (3 + 3 * S ^ 2) := by
      nlinarith [mul_nonneg h1 hn.le, mul_nonneg h1 hν]
    have h5 : g' t = -(k * μ ^ 2 * ((1 + 3 * S ^ 2) * (d * (R t *ᵥ ω t) 1) +
        n * (3 + 3 * S ^ 2))) := by
      simp only [hg']; rw [e1, e2]; ring
    rw [h5]
    have : 0 ≤ k * μ ^ 2 := by positivity
    exact neg_le_neg (mul_le_mul_of_nonneg_left h4 this)
  -- it decreases without bound
  obtain ⟨mJ, hmJ, hmJb⟩ := exists_mulVec_bound J
  have hbd : ∀ t, 0 ≤ t → s ≤ t → |g t| ≤ 3 * (mJ * ν) := by
    intro t ht hst
    have h1 : ‖ω t‖ ≤ ν := by
      have := (norm_sq_le_dot_self (ω t)).trans (hcon t hst ht).le
      exact le_of_sq_le_sq this hν
    have h2 : ‖R t *ᵥ (J *ᵥ ω t)‖ ≤ 3 * (mJ * ν) :=
      (norm_mulVec_le_of_entry (entry_le_one (hO t ht)) _).trans
        (by have := hmJb (ω t); gcongr; exact this.trans (by gcongr))
    have h3 : |d| = 1 := by
      have : |d| * |d| = 1 := by rw [← abs_mul, hd2, abs_one]
      nlinarith [abs_nonneg d]
    calc |g t| = |d| * |(R t *ᵥ (J *ᵥ ω t)) 1| := abs_mul _ _
      _ ≤ 3 * (mJ * ν) := by rw [h3, one_mul]; exact (norm_le_pi_norm _ 1).trans h2
  set κ := k * μ ^ 2 * (3 * n - 2 * ν) with hκ
  have hκpos : 0 < κ := by
    have : 0 < 3 * n - 2 * ν := by linarith
    positivity
  set s₀ := max s 0 with hs₀
  have hs0 : 0 ≤ s₀ := le_max_right _ _
  have hss : s ≤ s₀ := le_max_left _ _
  set t₁ := s₀ + (6 * (mJ * ν) + 1) / κ with ht₁
  have hst₁ : s₀ ≤ t₁ := by rw [ht₁]; linarith [show 0 ≤ (6 * (mJ * ν) + 1) / κ by positivity]
  have hle := (convex_Icc s₀ t₁).image_sub_le_mul_sub_of_deriv_le (f := g) (C := -κ)
    (fun t ht => ((hgd t (hs0.trans ht.1)).continuousWithinAt).mono
      (fun y hy => mem_Ici.2 (hs0.trans hy.1)))
    (fun t ht => by
      rw [interior_Icc] at ht
      exact ((hgd t (hs0.trans ht.1.le)).hasDerivAt
        (Ici_mem_nhds (lt_of_le_of_lt hs0 ht.1))).differentiableAt.differentiableWithinAt)
    (fun t ht => by
      rw [interior_Icc] at ht
      rw [((hgd t (hs0.trans ht.1.le)).hasDerivAt
        (Ici_mem_nhds (lt_of_le_of_lt hs0 ht.1))).deriv]
      exact hsmall t (hs0.trans ht.1.le) (hss.trans ht.1.le))
    s₀ ⟨le_rfl, hst₁⟩ t₁ ⟨hst₁, le_rfl⟩ hst₁
  have e : κ * (t₁ - s₀) = 6 * (mJ * ν) + 1 := by rw [ht₁]; field_simp; ring
  have b1 := (abs_le.1 (hbd s₀ hs0 hss)).2
  have b2 := (abs_le.1 (hbd t₁ (hs0.trans hst₁) (hss.trans hst₁))).1
  linarith

end SpaceflightMath

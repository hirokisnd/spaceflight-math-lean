import SpaceflightMath.BdotDecay
import SpaceflightMath.PolarOrbit

/-!
# The B-dot law: how much rotation remains

`bdot_residual_bound`: under the B-dot law `m = -k B'` in a sweeping field, the angular velocity
decays exponentially, whatever its initial value, down to a bound proportional to the rate of
change of the field.  The constants do not depend on the initial state.

`detumbling_exponential`: under the law `m = k (ω × B)` the decay is exponential down to zero.

`bdot_residual_bound_polar`: on a polar orbit the remaining rotation is eventually below a bound
that does not depend on the initial state.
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

/-- The determinant of the attitude matrix is constant, also when the kinematics are run at
speed `c`. -/
lemma det_of_kinematics {c : ℝ → ℝ}
    (hR : ∀ t, 0 ≤ t → ∀ i l,
      HasDerivWithinAt (fun s => R s i l) (c t * (R t * skew (ω t)) i l) (Ici 0) t) {t : ℝ}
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

end SpaceflightMath

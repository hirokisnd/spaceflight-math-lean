import SpaceflightMath.InclinedOrbitStatement
import SpaceflightMath.LimitMotion
import SpaceflightMath.FreeRotation
import SpaceflightMath.PolarOrbit

/-!
# Magnetic detumbling on inclined orbits

`detumbling_converges_inclined_orbit`: on a circular orbit in a dipole field, with any inclination
except the equatorial ones, every tumble stops.

`detumbling_fails_equatorial_orbit`: on an equatorial orbit there is a motion that never slows
down.  So the condition on the inclination cannot be dropped.
-/

open Matrix Set Filter Topology

namespace SpaceflightMath

/-! ### Principal axes -/

/-- A symmetric positive definite matrix is diagonal in suitable orthonormal axes. -/
lemma exists_principal_axes {J : Matrix (Fin 3) (Fin 3) ℝ} (hJs : J.IsSymm)
    (hJ : PositiveDefinite J) :
    ∃ (Q : Matrix (Fin 3) (Fin 3) ℝ) (d : Fin 3 → ℝ), Q * Qᵀ = 1 ∧ Qᵀ * Q = 1 ∧
      (∀ i, 0 < d i) ∧ Qᵀ * J = diagonal d * Qᵀ := by
  have hH : J.IsHermitian := by
    rw [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial]; exact hJs
  set U : Matrix (Fin 3) (Fin 3) ℝ :=
    hH.eigenvectorUnitary.1 with hU
  have h1 : U * Uᵀ = 1 := by
    have := Unitary.mul_star_self_of_mem hH.eigenvectorUnitary.2
    rwa [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] at this
  have h2 : Uᵀ * U = 1 := mul_eq_one_comm.1 h1
  have h3 : J = U * diagonal hH.eigenvalues * Uᵀ := by
    have := hH.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply, star_eq_conjTranspose,
      conjTranspose_eq_transpose_of_trivial] at this
    exact this
  have h4 : Uᵀ * J = diagonal hH.eigenvalues * Uᵀ := by
    conv_lhs => rw [h3]
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, h2, Matrix.one_mul]
  refine ⟨U, hH.eigenvalues, h1, h2, fun i => ?_, h4⟩
  -- positivity: evaluate the quadratic form on the `i`-th axis
  set x : Vec3 := U *ᵥ Pi.single i 1 with hx
  have hx1 : Uᵀ *ᵥ x = Pi.single i 1 := by rw [hx, mulVec_mulVec, h2, one_mulVec]
  have hx0 : x ≠ 0 := by
    intro h0
    rw [h0, mulVec_zero] at hx1
    have := congrFun hx1 i
    simp at this
  have h5 := hJ x hx0
  have h6 : x ⬝ᵥ (J *ᵥ x) = hH.eigenvalues i := by
    calc x ⬝ᵥ (J *ᵥ x) = (U *ᵥ Pi.single i 1) ⬝ᵥ (J *ᵥ x) := by rw [← hx]
      _ = Pi.single i 1 ⬝ᵥ (Uᵀ *ᵥ (J *ᵥ x)) := by
          rw [dotProduct_mulVec (Pi.single i 1), vecMul_transpose]
      _ = Pi.single i 1 ⬝ᵥ (diagonal hH.eigenvalues *ᵥ Pi.single i 1) := by
          rw [mulVec_mulVec, h4, ← mulVec_mulVec, hx1]
      _ = hH.eigenvalues i := by simp
  rwa [h6] at h5

/-- `Mᵀ (M u × M v) = det M (u × v)`. -/
lemma transpose_mulVec_cross (M : Matrix (Fin 3) (Fin 3) ℝ) (u v : Vec3) :
    Mᵀ *ᵥ ((M *ᵥ u) ⨯₃ (M *ᵥ v)) = M.det • (u ⨯₃ v) := by
  rw [det_fin_three]
  ext i
  fin_cases i <;>
    simp [mulVec, dotProduct, Fin.sum_univ_three, cross_apply] <;> ring

/-! ### The field -/

lemma dipoleField_eq (μ n i t : ℝ) :
    dipoleField μ n i t =
      ![μ * (3 / 2 * Real.sin i) * Real.sin (2 * n * t),
        μ * (3 / 2 * Real.sin i * Real.cos i) * (1 - Real.cos (2 * n * t)),
        μ * (3 / 2 * Real.sin i ^ 2 * (1 - Real.cos (2 * n * t)) - 1)] := by
  have e : 2 * n * t = 2 * (n * t) := by ring
  have hs := Real.sin_sq_add_cos_sq (n * t)
  rw [e, Real.sin_two_mul, Real.cos_two_mul]
  ext l
  fin_cases l
  · simp [dipoleField, orbitDirection, dotProduct, Fin.sum_univ_three]
    ring
  · simp [dipoleField, orbitDirection, dotProduct, Fin.sum_univ_three]
    linear_combination (3 * μ * Real.sin i * Real.cos i) * hs
  · simp [dipoleField, orbitDirection, dotProduct, Fin.sum_univ_three]
    left
    linear_combination (3 * Real.sin i ^ 2) * hs

/-- For the inclination `π / 2` this is the polar field of `SpaceflightMath.PolarOrbit`. -/
theorem dipoleField_polar (μ n t : ℝ) :
    dipoleField μ n (Real.pi / 2) t = polarDipoleField μ n t := by
  ext l
  fin_cases l <;>
    simp [dipoleField, orbitDirection, polarDipoleField, dotProduct, Fin.sum_univ_three]

lemma dipoleField_dot_self (μ n i t : ℝ) :
    dipoleField μ n i t ⬝ᵥ dipoleField μ n i t =
      μ ^ 2 * (1 + 3 / 2 * Real.sin i ^ 2) -
        μ ^ 2 * (3 / 2 * Real.sin i ^ 2) * Real.cos (2 * n * t) := by
  have hs := Real.sin_sq_add_cos_sq (2 * n * t)
  have hi := Real.sin_sq_add_cos_sq i
  rw [dipoleField_eq]
  simp [dotProduct, Fin.sum_univ_three]
  linear_combination (9 / 4 * μ ^ 2 * Real.sin i ^ 2) * hs +
    (9 / 4 * μ ^ 2 * Real.sin i ^ 2 * (1 - Real.cos (2 * n * t)) ^ 2) * hi

lemma continuous_dipoleField (μ n i : ℝ) : Continuous (dipoleField μ n i) := by
  rw [funext (dipoleField_eq μ n i)]
  refine continuous_pi fun l => ?_
  fin_cases l
  · show Continuous fun t => μ * (3 / 2 * Real.sin i) * Real.sin (2 * n * t)
    fun_prop
  · show Continuous fun t =>
      μ * (3 / 2 * Real.sin i * Real.cos i) * (1 - Real.cos (2 * n * t))
    fun_prop
  · show Continuous fun t => μ * (3 / 2 * Real.sin i ^ 2 * (1 - Real.cos (2 * n * t)) - 1)
    fun_prop

lemma dipoleField_periodic (μ i : ℝ) {n : ℝ} (hn : 0 < n) (t : ℝ) :
    dipoleField μ n i (t + Real.pi / n) = dipoleField μ n i t := by
  have e : 2 * n * (t + Real.pi / n) = 2 * n * t + 2 * Real.pi := by field_simp
  rw [dipoleField_eq, dipoleField_eq, e, Real.sin_add_two_pi, Real.cos_add_two_pi]

lemma norm_dipoleField_le (μ n i t : ℝ) : ‖dipoleField μ n i t‖ ≤ 2 * |μ| := by
  have h1 := norm_sq_le_dot_self (dipoleField μ n i t)
  rw [dipoleField_dot_self] at h1
  have h2 := Real.neg_one_le_cos (2 * n * t)
  have h3 : Real.sin i ^ 2 ≤ 1 := Real.sin_sq_le_one i
  have h4 : ‖dipoleField μ n i t‖ ^ 2 ≤ (2 * |μ|) ^ 2 := by
    rw [mul_pow, sq_abs]
    have h5 : 0 ≤ μ ^ 2 * Real.sin i ^ 2 := by positivity
    have h6 : μ ^ 2 * Real.sin i ^ 2 ≤ μ ^ 2 := by nlinarith [sq_nonneg μ]
    nlinarith
  exact le_of_sq_le_sq h4 (by positivity)

/-! ### Main theorem -/

/-- A motion with constant nonzero energy is impossible in the field of an inclined orbit. -/
lemma no_constant_energy_motion {J : Matrix (Fin 3) (Fin 3) ℝ} {k μ n i L : ℝ}
    {ω : ℝ → Vec3} {R : ℝ → Matrix (Fin 3) (Fin 3) ℝ}
    (hJs : J.IsSymm) (hJ : PositiveDefinite J) (hk : 0 < k) (hμ : μ ≠ 0) (hn : 0 < n)
    (hi : Real.sin i ≠ 0) (hL : 0 < L)
    (h : IsDetumblingMotion J k (dipoleField μ n i) ω R)
    (hE : ∀ t, 0 ≤ t → 1 / 2 * (ω t ⬝ᵥ (J *ᵥ ω t)) = L) : False := by
  set B : ℝ → Vec3 := fun t => bodyField (R t) (dipoleField μ n i t) with hB
  -- no dissipation, so the angular velocity is parallel to the field
  have hx : ∀ t, 0 ≤ t → ω t ⨯₃ B t = 0 := by
    intro t ht
    have h1 := h.hasDeriv_kinetic hJs ht
    have h2 : HasDerivWithinAt (fun t => 1 / 2 * (ω t ⬝ᵥ (J *ᵥ ω t))) 0 (Ici 0) t :=
      (hasDerivWithinAt_const t (Ici 0) L).congr hE (hE t ht)
    have h3 := (uniqueDiffOn_Ici (0 : ℝ) t ht).eq_deriv _ h1 h2
    have h4 : (ω t ⨯₃ B t) ⬝ᵥ (ω t ⨯₃ B t) = 0 := by
      have h5 : k * ((ω t ⨯₃ B t) ⬝ᵥ (ω t ⨯₃ B t)) = 0 := neg_eq_zero.1 h3
      exact (mul_eq_zero.1 h5).resolve_left hk.ne'
    have h6 := norm_sq_le_dot_self (ω t ⨯₃ B t)
    rw [h4] at h6
    exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h6 (sq_nonneg _)))
  -- hence there is no torque
  choose! a ha hEu using h.euler
  have hEu : ∀ t, 0 ≤ t → J *ᵥ a t = -(ω t ⨯₃ (J *ᵥ ω t)) := by
    intro t ht
    have h1 : J *ᵥ a t = -(ω t ⨯₃ (J *ᵥ ω t)) + (k • (ω t ⨯₃ B t)) ⨯₃ B t := hEu t ht
    rw [h1, hx t ht]; simp
  -- and the angular momentum is constant in inertial coordinates
  set p : ℝ → Vec3 := fun t => R t *ᵥ (J *ᵥ ω t) with hp
  have hpc : ∀ t, 0 ≤ t → p t = p 0 := by
    intro t ht
    ext l
    refine const_of_deriv_zero (f := fun t => p t l) (fun t ht => ?_) t ht
    refine (hasDerivWithinAt_pi.1 (hasDerivWithinAt_matrix_mulVec (h.attitude t ht)
      (hasDerivWithinAt_mulVec J (ha t ht))) l).congr_deriv ?_
    rw [hEu t ht, ← mulVec_mulVec, skew_mulVec, ← mulVec_add]
    simp
  -- the relation between speed and field
  have hO := fun t (ht : 0 ≤ t) => h.orthogonal_forever ht
  have hrel : ∀ t, 0 ≤ t → (ω t ⬝ᵥ ω t) * (dipoleField μ n i t ⬝ᵥ p 0) ^ 2 =
      4 * L ^ 2 * (dipoleField μ n i t ⬝ᵥ dipoleField μ n i t) := by
    intro t ht
    have hBB : B t ⬝ᵥ B t = dipoleField μ n i t ⬝ᵥ dipoleField μ n i t := by
      simp only [hB, bodyField]
      rw [dotProduct_mulVec, vecMul_transpose, mulVec_mulVec, hO t ht, one_mulVec]
    have hBJ : B t ⬝ᵥ (J *ᵥ ω t) = dipoleField μ n i t ⬝ᵥ p 0 := by
      rw [← hpc t ht]
      simp only [hB, bodyField, hp]
      rw [mulVec_transpose, ← dotProduct_mulVec]
    have l1 := lagrange_identity (ω t) (B t) (J *ᵥ ω t)
    have l2 := lagrange_identity (ω t) (B t) (ω t)
    rw [hx t ht, zero_dotProduct, add_zero, hBB] at l1 l2
    rw [hBJ] at l1
    rw [dotProduct_comm (B t) (ω t)] at l2
    have hE' : ω t ⬝ᵥ (J *ᵥ ω t) = 2 * L := by linarith [hE t ht]
    rw [hE'] at l1
    set P := dipoleField μ n i t ⬝ᵥ dipoleField μ n i t with hP
    have hP0 : P ≠ 0 := by
      have hc := Real.cos_le_one (2 * n * t)
      have h5 : 0 < μ ^ 2 := by positivity
      have h6 : 0 ≤ μ ^ 2 * (3 / 2 * Real.sin i ^ 2) := by positivity
      rw [hP, dipoleField_dot_self]
      nlinarith
    refine mul_left_cancel₀ hP0 ?_
    linear_combination (dipoleField μ n i t ⬝ᵥ p 0) ^ 2 * l2 -
      (P * (2 * L) + ω t ⬝ᵥ B t * (dipoleField μ n i t ⬝ᵥ p 0)) * l1
  -- pass to principal axes
  obtain ⟨Q, d, hQ1, hQ2, hd, hQJ⟩ := exists_principal_axes hJs hJ
  set y : ℝ → Vec3 := fun t => Qᵀ *ᵥ ω t with hy
  have hωy : ∀ t, ω t = Q *ᵥ y t := fun t => by
    simp only [hy]; rw [mulVec_mulVec, hQ1, one_mulVec]
  have hdiag : ∀ v : Vec3, Qᵀ *ᵥ (J *ᵥ v) = fun l => d l * (Qᵀ *ᵥ v) l := fun v => by
    rw [mulVec_mulVec, hQJ, ← mulVec_mulVec]
    ext l
    rw [mulVec_diagonal]
  have hJy : ∀ t, J *ᵥ ω t = Q *ᵥ (fun l => d l * y t l) := fun t => by
    rw [← hdiag, mulVec_mulVec, hQ1, one_mulVec]
  have hdet : Q.det ≠ 0 := by
    intro h0
    have := congrArg Matrix.det hQ1
    rw [det_mul, h0, zero_mul, det_one] at this
    exact zero_ne_one this
  have hdot : ∀ u v : Vec3, (Q *ᵥ u) ⬝ᵥ (Q *ᵥ v) = u ⬝ᵥ v := fun u v => by
    rw [dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, hQ2, one_mulVec]
  have hy' : ∀ t, 0 ≤ t → HasDerivWithinAt y (Qᵀ *ᵥ a t) (Ici 0) t := fun t ht =>
    hasDerivWithinAt_mulVec Qᵀ (ha t ht)
  have hcomp : ∀ t, 0 ≤ t → ∀ l, d l * (Qᵀ *ᵥ a t) l =
      -(Q.det * (y t ⨯₃ fun l => d l * y t l) l) := by
    intro t ht l
    have h1 := congrFun (hdiag (a t)) l
    rw [hEu t ht, hJy t, hωy t, mulVec_neg, transpose_mulVec_cross] at h1
    simpa using h1.symm
  have dpos := hd
  refine no_free_rotation_along_field (d₀ := d 0) (d₁ := d 1) (d₂ := d 2) (δ := Q.det) (L := L)
    (ν := 2 * n) (α := μ ^ 2 * (1 + 3 / 2 * Real.sin i ^ 2))
    (β := μ ^ 2 * (3 / 2 * Real.sin i ^ 2))
    (A := μ * (3 / 2 * Real.sin i * Real.cos i) * p 0 1 +
      μ * (3 / 2 * Real.sin i ^ 2 - 1) * p 0 2)
    (B := -(μ * (3 / 2 * Real.sin i * Real.cos i) * p 0 1 +
      μ * (3 / 2 * Real.sin i ^ 2) * p 0 2))
    (S := μ * (3 / 2 * Real.sin i) * p 0 0)
    (a₀ := fun t => y t 0) (a₁ := fun t => y t 1) (a₂ := fun t => y t 2)
    (hd 0) (hd 1) (hd 2) hdet hL (by positivity) (by positivity) ?_ ?_ ?_ ?_ ?_
  · intro t ht
    refine (hasDerivWithinAt_pi.1 (hy' t ht) 0).congr_deriv ?_
    have h1 := hcomp t ht 0
    have hd0 := (hd 0).ne'
    simp [cross_apply] at h1 ⊢
    field_simp
    linear_combination h1
  · intro t ht
    refine (hasDerivWithinAt_pi.1 (hy' t ht) 1).congr_deriv ?_
    have h1 := hcomp t ht 1
    have hd1 := (hd 1).ne'
    simp [cross_apply] at h1 ⊢
    field_simp
    linear_combination h1
  · intro t ht
    refine (hasDerivWithinAt_pi.1 (hy' t ht) 2).congr_deriv ?_
    have h1 := hcomp t ht 2
    have hd2 := (hd 2).ne'
    simp [cross_apply] at h1 ⊢
    field_simp
    linear_combination h1
  · intro t ht
    have h1 := hE t ht
    rw [hJy t] at h1
    nth_rewrite 1 [hωy t] at h1
    rw [hdot] at h1
    simp only [dotProduct, Fin.sum_univ_three] at h1
    linear_combination 2 * h1
  · intro t ht
    have h1 := hrel t ht
    rw [hωy t, hdot, dipoleField_dot_self] at h1
    have h2 : dipoleField μ n i t ⬝ᵥ p 0 =
        μ * (3 / 2 * Real.sin i * Real.cos i) * p 0 1 + μ * (3 / 2 * Real.sin i ^ 2 - 1) * p 0 2 +
        -(μ * (3 / 2 * Real.sin i * Real.cos i) * p 0 1 +
          μ * (3 / 2 * Real.sin i ^ 2) * p 0 2) * Real.cos (2 * n * t) +
        μ * (3 / 2 * Real.sin i) * p 0 0 * Real.sin (2 * n * t) := by
      rw [dipoleField_eq]
      simp only [dotProduct, Fin.sum_univ_three]
      simp
      ring
    rw [h2] at h1
    simp only [dotProduct, Fin.sum_univ_three] at h1
    linear_combination h1

/-- **Detumbling on inclined orbits.** In the dipole field on a circular orbit whose inclination
`i` satisfies `sin i ≠ 0`, that is, on every circular orbit that is not equatorial, the angular
velocity of every motion under `m = k (ω × B)` tends to zero.  This holds for every symmetric
positive definite inertia matrix, every initial attitude and every initial angular velocity. -/
theorem detumbling_converges_inclined_orbit {J : Matrix (Fin 3) (Fin 3) ℝ} {k μ n i : ℝ}
    {ω : ℝ → Vec3} {R : ℝ → Matrix (Fin 3) (Fin 3) ℝ}
    (hJsymm : J.IsSymm) (hJ : PositiveDefinite J) (hk : 0 < k) (hμ : μ ≠ 0) (hn : 0 < n)
    (hi : Real.sin i ≠ 0) (h : IsDetumblingMotion J k (dipoleField μ n i) ω R) :
    Tendsto ω atTop (𝓝 0) := by
  obtain ⟨j, hj, hjb⟩ := hJ.exists_lower_bound
  obtain ⟨L, hL0, hL⟩ := h.exists_energy_limit hJsymm hJ hk.le
  have hL0' : L = 0 := by
    by_contra hne
    obtain ⟨ω', R', h', hE'⟩ := exists_limit_motion hJsymm hJ hk.le
      (continuous_dipoleField μ n i).continuousOn (fun t _ => norm_dipoleField_le μ n i t)
      (div_pos Real.pi_pos hn) (fun t _ => dipoleField_periodic μ i hn t) h hL
    exact no_constant_energy_motion hJsymm hJ hk hμ hn hi (lt_of_le_of_ne hL0 (Ne.symm hne))
      h' hE'
  rw [hL0'] at hL
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hsq : Tendsto (fun t => ‖ω t‖ ^ 2) atTop (𝓝 0) := by
    have hup : Tendsto (fun t => 2 / j * (1 / 2 * (ω t ⬝ᵥ (J *ᵥ ω t)))) atTop (𝓝 0) := by
      simpa using hL.const_mul (2 / j)
    refine squeeze_zero (fun t => by positivity) (fun t => ?_) hup
    have := hjb (ω t)
    rw [div_mul_eq_mul_div, le_div_iff₀ hj]
    linarith
  simpa [Real.sqrt_sq (norm_nonneg _)] using hsq.sqrt

/-- From every initial state there is a detumbling motion on every circular orbit. -/
theorem exists_detumbling_motion_dipole {J : Matrix (Fin 3) (Fin 3) ℝ} {k : ℝ} (μ n i : ℝ)
    (hJsymm : J.IsSymm) (hJ : PositiveDefinite J) (hk : 0 ≤ k)
    (ω₀ : Vec3) (R₀ : Matrix (Fin 3) (Fin 3) ℝ) (h₀ : R₀ * R₀ᵀ = 1) :
    ∃ (ω : ℝ → Vec3) (R : ℝ → Matrix (Fin 3) (Fin 3) ℝ),
      IsDetumblingMotion J k (dipoleField μ n i) ω R ∧ ω 0 = ω₀ ∧ R 0 = R₀ :=
  exists_detumbling_motion_of_bounded hJsymm hJ hk (continuous_dipoleField μ n i).continuousOn
    (fun t _ => norm_dipoleField_le μ n i t) ω₀ R₀ h₀

/-- **The equatorial orbit is a true exception.** For the inclination zero the field is constant,
and a spacecraft with inertia matrix `1` that spins about the field axis never slows down. -/
theorem detumbling_fails_equatorial_orbit (k μ n : ℝ) :
    ∃ (ω : ℝ → Vec3) (R : ℝ → Matrix (Fin 3) (Fin 3) ℝ),
      IsDetumblingMotion 1 k (dipoleField μ n 0) ω R ∧ ¬ Tendsto ω atTop (𝓝 0) := by
  have hb : ∀ t, dipoleField μ n 0 t = ![0, 0, -μ] := by
    intro t
    rw [dipoleField_eq]
    ext l
    fin_cases l <;> simp
  refine ⟨fun _ => ![0, 0, 1],
    fun t => !![Real.cos t, -Real.sin t, 0; Real.sin t, Real.cos t, 0; 0, 0, 1],
    ⟨fun t _ => ⟨0, hasDerivWithinAt_const _ _ _, ?_⟩, fun t _ i l => ?_, ?_⟩, fun hlim => ?_⟩
  · rw [hb]
    ext l
    fin_cases l <;>
      simp [bodyField, dipoleCommand, cross_apply, mulVec, dotProduct]
  · have hc := (Real.hasDerivAt_cos t).hasDerivWithinAt (s := Ici 0)
    have hs := (Real.hasDerivAt_sin t).hasDerivWithinAt (s := Ici 0)
    fin_cases i <;> fin_cases l <;>
      simp [Matrix.mul_apply, Fin.sum_univ_three, skew] <;>
      first
        | exact hs
        | exact hc
        | exact hs.neg
        | exact hasDerivWithinAt_const _ _ _
  · ext i l
    fin_cases i <;> fin_cases l <;> simp [Matrix.mul_apply, Fin.sum_univ_three]
  · have h1 := tendsto_pi_nhds.1 hlim 2
    have h2 := tendsto_nhds_unique h1 (tendsto_const_nhds (x := (1 : ℝ)))
    simp at h2

end SpaceflightMath

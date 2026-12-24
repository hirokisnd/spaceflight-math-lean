import SpaceflightMath.Conventions

/-!
# A free rotation cannot follow a rotating field

`no_free_rotation_along_field`: a rigid body that rotates without torque and with nonzero energy
cannot keep its angular velocity `a` (in principal axes, moments of inertia `d`) such that
`|a|² q² = 4 L² P`, where `q = A + B cos νt + C sin νt`, `P = α - β cos νt` and `β ≠ 0`.
This is the relation which holds when the angular velocity stays parallel to a dipole field on
an inclined circular orbit.

Method: by Euler's equations the squares `aᵢ²` are affine functions of `u = |a|²` and `(u')²` is
a constant times their product.  Inserting `u = 4 L² P / q²` gives an identity between polynomials
in `w = exp (iνt)`, valid on an arc of the unit circle and hence for all complex `w`.  Its lowest
coefficients at `w = 0` are contradictory.
-/

open Matrix Set Filter Topology
open Polynomial (C X)

namespace SpaceflightMath

/-! ### Polynomial identities on an arc of the unit circle -/

lemma eq_zero_of_arc {f : ℂ → ℂ} {F : Polynomial ℂ} (hF : ∀ w, F.eval w = f w)
    (h : ∀ z : ℝ, z ∈ Icc (0 : ℝ) 1 → f (Real.cos z + Real.sin z * Complex.I) = 0) :
    ∀ w, f w = 0 := by
  have hinj : InjOn (fun z : ℝ => (Real.cos z + Real.sin z * Complex.I : ℂ)) (Icc 0 1) := by
    intro x hx y hy hxy
    have hre := congrArg Complex.re hxy
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_im, mul_zero, zero_mul, sub_zero, add_zero] at hre
    have hpi := Real.pi_gt_three
    exact Real.injOn_cos ⟨hx.1, by linarith [hx.2]⟩ ⟨hy.1, by linarith [hy.2]⟩ hre
  have hinf : (Set.Icc (0 : ℝ) 1).Infinite := Icc_infinite one_pos
  have hF0 : F = 0 := by
    refine Polynomial.eq_zero_of_infinite_isRoot F ((hinf.image hinj).mono ?_)
    rintro _ ⟨z, hz, rfl⟩
    show F.eval _ = 0
    rw [hF]; exact h z hz
  intro w
  rw [← hF, hF0, Polynomial.eval_zero]

lemma cancel_at_zero {G : ℂ → ℂ} (hG : Continuous G) (n : ℕ) (h : ∀ w, w ^ n * G w = 0) :
    G 0 = 0 := by
  have : G = fun _ => 0 := by
    refine hG.ext_on (dense_compl_singleton (0 : ℂ)) continuous_const fun w hw => ?_
    exact (mul_eq_zero.1 (h w)).resolve_left (pow_ne_zero n hw)
  rw [this]

/-- `2 w (A + B cos z + S sin z)` for `w = exp (iz)`. -/
noncomputable def lift (A B S : ℝ) (w : ℂ) : ℂ :=
  2 * A * w + B * (w ^ 2 + 1) - S * Complex.I * (w ^ 2 - 1)

lemma lift_eq (A B S z : ℝ) :
    lift A B S (Real.cos z + Real.sin z * Complex.I) =
      2 * (Real.cos z + Real.sin z * Complex.I) *
        ((A + B * Real.cos z + S * Real.sin z : ℝ) : ℂ) := by
  have h : ((Real.sin z : ℝ) : ℂ) ^ 2 + ((Real.cos z : ℝ) : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.sin_sq_add_cos_sq z
  have hI := Complex.I_sq
  simp only [lift]
  push_cast at h ⊢
  linear_combination (-(B : ℂ) - S * Complex.I) * h +
    ((B : ℂ) * Complex.sin z ^ 2 - 2 * S * Complex.sin z * Complex.cos z -
      S * Complex.I * Complex.sin z ^ 2) * hI

lemma continuous_lift (A B S : ℝ) : Continuous (lift A B S) := by
  unfold lift; fun_prop

/-- The polynomial behind `lift`. -/
noncomputable def liftPoly (A B S : ℝ) : Polynomial ℂ :=
  C (2 * A : ℂ) * X + C (B : ℂ) * (X ^ 2 + 1) - C (S * Complex.I : ℂ) * (X ^ 2 - 1)

lemma eval_liftPoly (A B S : ℝ) (w : ℂ) : (liftPoly A B S).eval w = lift A B S w := by
  simp [liftPoly, lift]

lemma lift_zero (A B S : ℝ) : lift A B S 0 = B + S * Complex.I := by
  simp [lift]

lemma lift_zero_eq_zero {A B S : ℝ} (h : lift A B S 0 = 0) : B = 0 ∧ S = 0 := by
  rw [lift_zero] at h
  have h1 := congrArg Complex.re h
  have h2 := congrArg Complex.im h
  simp at h1 h2
  exact ⟨h1, h2⟩

/-- Constant `|a|²` is impossible. -/
lemma no_constant_speed {u₀ g α β A B S : ℝ} (hg : g ≠ 0) (hβ : β ≠ 0) (hu : u₀ ≠ 0)
    (h : ∀ z ∈ Icc (0 : ℝ) 1, u₀ * (A + B * Real.cos z + S * Real.sin z) ^ 2 =
      g * (α - β * Real.cos z)) : False := by
  have key : ∀ w, u₀ * lift A B S w ^ 2 - 2 * w * g * lift α (-β) 0 w = 0 := by
    refine eq_zero_of_arc (F := C (u₀ : ℂ) * liftPoly A B S ^ 2 -
      C 2 * X * C (g : ℂ) * liftPoly α (-β) 0) (fun w => ?_) fun z hz => ?_
    · simp [eval_liftPoly]
    · have h1 : (u₀ * (A + B * Real.cos z + S * Real.sin z : ℝ) ^ 2 : ℂ) =
          g * (α + -β * Real.cos z + 0 * Real.sin z : ℝ) := by
        have := h z hz
        rw [show α + -β * Real.cos z + 0 * Real.sin z = α - β * Real.cos z by ring]
        exact_mod_cast this
      rw [lift_eq, lift_eq]
      linear_combination (2 * (Real.cos z + Real.sin z * Complex.I : ℂ)) ^ 2 * h1
  have hu' : (u₀ : ℂ) ≠ 0 := by exact_mod_cast hu
  have hg' : (g : ℂ) ≠ 0 := by exact_mod_cast hg
  have h0 : lift A B S 0 = 0 := by
    have := key 0
    simpa [hu'] using this
  obtain ⟨rfl, rfl⟩ := lift_zero_eq_zero h0
  have h1 := cancel_at_zero (G := fun w => u₀ * 4 * A ^ 2 * w - 2 * g * lift α (-β) 0 w)
    (by have := continuous_lift α (-β) 0; fun_prop) 1 (fun w => by
      have := key w
      simp only [lift] at this ⊢
      push_cast at this ⊢
      linear_combination this)
  have h2 : lift α (-β) 0 0 = 0 := by simpa [hg'] using h1
  exact hβ (by simpa using (lift_zero_eq_zero h2).1)

/-- The real identity on an arc gives a polynomial identity for all complex `w`. -/
lemma lifted_identity {K M g e₀ e₁ e₂ f₀ f₁ f₂ α β A B S : ℝ}
  (h : ∀ z ∈ Icc (0 : ℝ) 1,
      let q := A + B * Real.cos z + S * Real.sin z
      let P := α - β * Real.cos z
      K * ((e₀ * q ^ 2 + g * f₀ * P) * (e₁ * q ^ 2 + g * f₁ * P) * (e₂ * q ^ 2 + g * f₂ * P)) =
        M * (β * Real.sin z * q - 2 * P * (S * Real.cos z - B * Real.sin z)) ^ 2) (w : ℂ) :
    K * ((e₀ * lift A B S w ^ 2 + g * f₀ * lift α (-β) 0 w * (2 * w)) *
      (e₁ * lift A B S w ^ 2 + g * f₁ * lift α (-β) 0 w * (2 * w)) * (e₂ * lift A B S w ^ 2 + g * f₂ * lift α (-β) 0 w * (2 * w))) -
      M * (lift 0 0 β w * lift A B S w - 2 * lift α (-β) 0 w * lift 0 S (-B) w) ^ 2 * (2 * w) ^ 2 = 0 := by
  revert w
  refine eq_zero_of_arc (F :=
    C (K : ℂ) * ((C (e₀ : ℂ) * liftPoly A B S ^ 2 +
        C (g : ℂ) * C (f₀ : ℂ) * liftPoly α (-β) 0 * (C 2 * X)) *
      (C (e₁ : ℂ) * liftPoly A B S ^ 2 +
        C (g : ℂ) * C (f₁ : ℂ) * liftPoly α (-β) 0 * (C 2 * X)) *
      (C (e₂ : ℂ) * liftPoly A B S ^ 2 +
        C (g : ℂ) * C (f₂ : ℂ) * liftPoly α (-β) 0 * (C 2 * X))) -
    C (M : ℂ) * (liftPoly 0 0 β * liftPoly A B S -
      C 2 * liftPoly α (-β) 0 * liftPoly 0 S (-B)) ^ 2 * (C 2 * X) ^ 2)
    (fun w => ?_) fun z hz => ?_
  · simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_add,
      Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X, eval_liftPoly]
  · have h1 := h z hz
    simp only at h1
    have h2 : (K : ℂ) * ((e₀ * (A + B * Real.cos z + S * Real.sin z : ℝ) ^ 2 +
        g * f₀ * (α + -β * Real.cos z + 0 * Real.sin z : ℝ)) *
        (e₁ * (A + B * Real.cos z + S * Real.sin z : ℝ) ^ 2 +
        g * f₁ * (α + -β * Real.cos z + 0 * Real.sin z : ℝ)) *
        (e₂ * (A + B * Real.cos z + S * Real.sin z : ℝ) ^ 2 +
        g * f₂ * (α + -β * Real.cos z + 0 * Real.sin z : ℝ))) =
        M * ((0 + 0 * Real.cos z + β * Real.sin z : ℝ) *
          (A + B * Real.cos z + S * Real.sin z : ℝ) -
        2 * (α + -β * Real.cos z + 0 * Real.sin z : ℝ) *
          (0 + S * Real.cos z + -B * Real.sin z : ℝ)) ^ 2 := by
      rw [show α + -β * Real.cos z + 0 * Real.sin z = α - β * Real.cos z by ring,
        show 0 + 0 * Real.cos z + β * Real.sin z = β * Real.sin z by ring,
        show 0 + S * Real.cos z + -B * Real.sin z = S * Real.cos z - B * Real.sin z by ring]
      exact_mod_cast h1
    simp only [lift_eq]
    linear_combination (2 * (Real.cos z + Real.sin z * Complex.I : ℂ)) ^ 6 * h2

set_option maxHeartbeats 2000000 in
-- large polynomial identities
/-- Comparison of the lowest coefficients. -/
lemma two_vanish_aux {K M g e₀ e₁ e₂ f₀ f₁ f₂ A : ℝ} {P Q P' Q' : ℂ → ℂ}
    (hK : K ≠ 0) (hg : g ≠ 0) (hf₀ : f₀ ≠ 0) (hf₁ : f₁ ≠ 0) (hf₂ : f₂ ≠ 0) (hP0 : P 0 ≠ 0)
    (cP : Continuous P) (cQ : Continuous Q) (cP' : Continuous P') (cQ' : Continuous Q')
    (hz : Q 0 = 0 → (∀ w, Q w = 2 * A * w) ∧ ∀ w, Q' w = 0)
    (key : ∀ w, K * ((e₀ * Q w ^ 2 + g * f₀ * P w * (2 * w)) *
      (e₁ * Q w ^ 2 + g * f₁ * P w * (2 * w)) * (e₂ * Q w ^ 2 + g * f₂ * P w * (2 * w))) -
      M * (P' w * Q w - 2 * P w * Q' w) ^ 2 * (2 * w) ^ 2 = 0) :
    (e₀ = 0 ∧ e₁ = 0) ∨ (e₁ = 0 ∧ e₂ = 0) ∨ (e₀ = 0 ∧ e₂ = 0) := by
  have hK' : (K : ℂ) ≠ 0 := by exact_mod_cast hK
  have hg' : (g : ℂ) ≠ 0 := by exact_mod_cast hg
  have hf₀' : (f₀ : ℂ) ≠ 0 := by exact_mod_cast hf₀
  have hf₁' : (f₁ : ℂ) ≠ 0 := by exact_mod_cast hf₁
  have hf₂' : (f₂ : ℂ) ≠ 0 := by exact_mod_cast hf₂
  by_cases hQ0 : Q 0 = 0
  · exfalso
    obtain ⟨hQw, hQw'⟩ := hz hQ0
    have := cancel_at_zero (G := fun w => K * ((e₀ * 4 * A ^ 2 * w + g * f₀ * P w * 2) *
        (e₁ * 4 * A ^ 2 * w + g * f₁ * P w * 2) * (e₂ * 4 * A ^ 2 * w + g * f₂ * P w * 2)) -
        M * 16 * A ^ 2 * P' w ^ 2 * w) (by fun_prop) 3 (fun w => by
      have := key w
      rw [hQw, hQw'] at this
      linear_combination this)
    simp [hK', hg', hf₀', hf₁', hf₂', hP0] at this
  · have h0 : e₀ = 0 ∨ e₁ = 0 ∨ e₂ = 0 := by
      have := key 0
      simp [hK', hQ0] at this
      tauto
    -- if one constant vanishes, the next coefficient makes a second one vanish
    have second : ∀ {f x y f' f'' : ℝ}, (f : ℂ) ≠ 0 →
        (∀ w, K * ((g * f * P w * (2 * w)) * (x * Q w ^ 2 + g * f' * P w * (2 * w)) *
          (y * Q w ^ 2 + g * f'' * P w * (2 * w))) -
          M * (P' w * Q w - 2 * P w * Q' w) ^ 2 * (2 * w) ^ 2 = 0) → x = 0 ∨ y = 0 := by
      intro f x y f' f'' hf hw
      have := cancel_at_zero (G := fun w => K * ((g * f * P w * 2) *
          (x * Q w ^ 2 + g * f' * P w * (2 * w)) * (y * Q w ^ 2 + g * f'' * P w * (2 * w))) -
          M * (P' w * Q w - 2 * P w * Q' w) ^ 2 * 4 * w) (by fun_prop) 1 (fun w => by
        linear_combination hw w)
      simpa [hK', hg', hf, hP0, hQ0] using this
    rcases h0 with h0 | h0 | h0
    · rcases second (x := e₁) (y := e₂) (f' := f₁) (f'' := f₂) hf₀' (fun w => by
        have := key w
        rw [h0] at this
        push_cast at this
        linear_combination this) with h1 | h1
      · exact Or.inl ⟨h0, h1⟩
      · exact Or.inr (Or.inr ⟨h0, h1⟩)
    · rcases second (x := e₀) (y := e₂) (f' := f₀) (f'' := f₂) hf₁' (fun w => by
        have := key w
        rw [h0] at this
        push_cast at this
        linear_combination this) with h1 | h1
      · exact Or.inl ⟨h1, h0⟩
      · exact Or.inr (Or.inl ⟨h0, h1⟩)
    · rcases second (x := e₀) (y := e₁) (f' := f₀) (f'' := f₁) hf₂' (fun w => by
        have := key w
        rw [h0] at this
        push_cast at this
        linear_combination this) with h1 | h1
      · exact Or.inr (Or.inr ⟨h1, h0⟩)
      · exact Or.inr (Or.inl ⟨h1, h0⟩)

/-- The identity for distinct moments of inertia forces two of the constants `eᵢ` to vanish. -/
lemma two_vanish {K M g e₀ e₁ e₂ f₀ f₁ f₂ α β A B S : ℝ} (hK : K ≠ 0) (hg : g ≠ 0) (hβ : β ≠ 0)
    (hf₀ : f₀ ≠ 0) (hf₁ : f₁ ≠ 0) (hf₂ : f₂ ≠ 0)
    (h : ∀ z ∈ Icc (0 : ℝ) 1,
      let q := A + B * Real.cos z + S * Real.sin z
      let P := α - β * Real.cos z
      K * ((e₀ * q ^ 2 + g * f₀ * P) * (e₁ * q ^ 2 + g * f₁ * P) * (e₂ * q ^ 2 + g * f₂ * P)) =
        M * (β * Real.sin z * q - 2 * P * (S * Real.cos z - B * Real.sin z)) ^ 2) :
    (e₀ = 0 ∧ e₁ = 0) ∨ (e₁ = 0 ∧ e₂ = 0) ∨ (e₀ = 0 ∧ e₂ = 0) := by
  refine two_vanish_aux (A := A) (P := lift α (-β) 0) (Q := lift A B S) (P' := lift 0 0 β)
    (Q' := lift 0 S (-B)) hK hg hf₀ hf₁ hf₂
    (fun h0 => hβ (by simpa using (lift_zero_eq_zero h0).1)) (continuous_lift _ _ _)
    (continuous_lift _ _ _) (continuous_lift _ _ _) (continuous_lift _ _ _) (fun h0 => ?_)
    (lifted_identity h)
  obtain ⟨hB, hS⟩ := lift_zero_eq_zero h0
  exact ⟨fun w => by simp [lift, hB, hS], fun w => by simp [lift, hB, hS]⟩

/-! ### Euler's equations in principal axes -/

/-- A function with vanishing derivative on `[0, ∞)` is constant. -/
lemma const_of_deriv_zero {f : ℝ → ℝ} (h : ∀ t, 0 ≤ t → HasDerivWithinAt f 0 (Ici 0) t) :
    ∀ t, 0 ≤ t → f t = f 0 := by
  intro t ht
  have := lipschitz_of_deriv_bound (C := 0) h (by simp) t ht 0 le_rfl
  simpa [sub_eq_zero] using this

set_option maxHeartbeats 2000000 in
-- large polynomial identities
/-- A torque-free rotation with nonzero energy `L` cannot satisfy the relation `hrel`, which holds
when the angular velocity is parallel to a dipole field on an inclined orbit. Here `aᵢ` are the
components of the angular velocity in principal axes and `dᵢ` the moments of inertia. -/
theorem no_free_rotation_along_field {d₀ d₁ d₂ δ L ν α β A B S : ℝ} {a₀ a₁ a₂ : ℝ → ℝ}
    (h₀ : 0 < d₀) (h₁ : 0 < d₁) (h₂ : 0 < d₂) (hδ : δ ≠ 0) (hL : 0 < L) (hν : 0 < ν) (hβ : β ≠ 0)
    (e₀ : ∀ t, 0 ≤ t →
      HasDerivWithinAt a₀ (δ * (d₁ - d₂) / d₀ * (a₁ t * a₂ t)) (Ici 0) t)
    (e₁ : ∀ t, 0 ≤ t →
      HasDerivWithinAt a₁ (δ * (d₂ - d₀) / d₁ * (a₂ t * a₀ t)) (Ici 0) t)
    (e₂ : ∀ t, 0 ≤ t →
      HasDerivWithinAt a₂ (δ * (d₀ - d₁) / d₂ * (a₀ t * a₁ t)) (Ici 0) t)
    (hE : ∀ t, 0 ≤ t → d₀ * a₀ t ^ 2 + d₁ * a₁ t ^ 2 + d₂ * a₂ t ^ 2 = 2 * L)
    (hrel : ∀ t, 0 ≤ t → (a₀ t ^ 2 + a₁ t ^ 2 + a₂ t ^ 2) *
      (A + B * Real.cos (ν * t) + S * Real.sin (ν * t)) ^ 2 =
        4 * L ^ 2 * (α - β * Real.cos (ν * t))) : False := by
  have hg : (4 * L ^ 2 : ℝ) ≠ 0 := by positivity
  set u : ℝ → ℝ := fun t => a₀ t ^ 2 + a₁ t ^ 2 + a₂ t ^ 2 with hu
  -- `|J ω|²` is constant
  have hH : ∀ t, 0 ≤ t → d₀ ^ 2 * a₀ t ^ 2 + d₁ ^ 2 * a₁ t ^ 2 + d₂ ^ 2 * a₂ t ^ 2 =
      d₀ ^ 2 * a₀ 0 ^ 2 + d₁ ^ 2 * a₁ 0 ^ 2 + d₂ ^ 2 * a₂ 0 ^ 2 := by
    refine const_of_deriv_zero fun t ht => ?_
    refine (((((e₀ t ht).pow 2).const_mul (d₀ ^ 2)).add
      (((e₁ t ht).pow 2).const_mul (d₁ ^ 2))).add
      (((e₂ t ht).pow 2).const_mul (d₂ ^ 2))).congr_deriv ?_
    norm_num
    field_simp
    ring
  set H := d₀ ^ 2 * a₀ 0 ^ 2 + d₁ ^ 2 * a₁ 0 ^ 2 + d₂ ^ 2 * a₂ 0 ^ 2 with hHdef
  have hupos : 0 < u 0 := by
    by_contra hcon
    have h3 := hE 0 le_rfl
    have p0 := sq_nonneg (a₀ 0)
    have p1 := sq_nonneg (a₁ 0)
    have p2 := sq_nonneg (a₂ 0)
    have h4 : a₀ 0 ^ 2 + a₁ 0 ^ 2 + a₂ 0 ^ 2 ≤ 0 := not_lt.1 hcon
    have q0 : a₀ 0 ^ 2 = 0 := by linarith
    have q1 : a₁ 0 ^ 2 = 0 := by linarith
    have q2 : a₂ 0 ^ 2 = 0 := by linarith
    rw [q0, q1, q2] at h3
    linarith
  -- constant speed is excluded
  have hconst : (∀ t, 0 ≤ t → u t = u 0) → False := by
    intro hc
    refine no_constant_speed (u₀ := u 0) (g := 4 * L ^ 2) (α := α) (A := A) (B := B) (S := S)
      hg hβ hupos.ne' fun z hz => ?_
    have hz' : 0 ≤ z / ν := div_nonneg hz.1 hν.le
    have := hrel (z / ν) hz'
    rw [mul_div_cancel₀ _ hν.ne'] at this
    rw [← hc _ hz']
    exact this
  have hu' : ∀ t, 0 ≤ t → HasDerivWithinAt u (-(2 * δ * ((d₀ - d₁) * (d₁ - d₂) * (d₂ - d₀)) /
      (d₀ * d₁ * d₂)) * (a₀ t * a₁ t * a₂ t)) (Ici 0) t := by
    intro t ht
    refine ((((e₀ t ht).pow 2).add ((e₁ t ht).pow 2)).add ((e₂ t ht).pow 2)).congr_deriv ?_
    norm_num
    field_simp
    ring
  by_cases hdist : (d₀ - d₁) * (d₁ - d₂) * (d₂ - d₀) = 0
  · refine hconst (const_of_deriv_zero fun t ht => (hu' t ht).congr_deriv ?_)
    rw [hdist]; simp
  · -- distinct moments of inertia
    have n01 : d₀ - d₁ ≠ 0 := fun h => hdist (by rw [h]; ring)
    have n12 : d₁ - d₂ ≠ 0 := fun h => hdist (by rw [h]; ring)
    have n20 : d₂ - d₀ ≠ 0 := fun h => hdist (by rw [h]; ring)
    set κ := 2 * δ * ((d₀ - d₁) * (d₁ - d₂) * (d₂ - d₀)) / (d₀ * d₁ * d₂) with hκ
    have hκ0 : κ ≠ 0 := by
      rw [hκ]
      exact div_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hδ) hdist) (by positivity)
    set D₀ := -((d₀ - d₁) * (d₂ - d₀)) with hD₀
    set D₁ := -((d₀ - d₁) * (d₁ - d₂)) with hD₁
    set D₂ := -((d₂ - d₀) * (d₁ - d₂)) with hD₂
    have nD₀ : D₀ ≠ 0 := neg_ne_zero.2 (mul_ne_zero n01 n20)
    have nD₁ : D₁ ≠ 0 := neg_ne_zero.2 (mul_ne_zero n01 n12)
    have nD₂ : D₂ ≠ 0 := neg_ne_zero.2 (mul_ne_zero n20 n12)
    have s₀ : ∀ t, 0 ≤ t → a₀ t ^ 2 =
        (H - (d₁ + d₂) * (2 * L)) / D₀ + d₁ * d₂ / D₀ * u t := fun t ht => by
      rw [← hH t ht, ← hE t ht, hu]; field_simp; rw [hD₀]; ring
    have s₁ : ∀ t, 0 ≤ t → a₁ t ^ 2 =
        (H - (d₂ + d₀) * (2 * L)) / D₁ + d₂ * d₀ / D₁ * u t := fun t ht => by
      rw [← hH t ht, ← hE t ht, hu]; field_simp; rw [hD₁]; ring
    have s₂ : ∀ t, 0 ≤ t → a₂ t ^ 2 =
        (H - (d₀ + d₁) * (2 * L)) / D₂ + d₀ * d₁ / D₂ * u t := fun t ht => by
      rw [← hH t ht, ← hE t ht, hu]; field_simp; rw [hD₂]; ring
    have htwo := two_vanish (K := κ ^ 2) (M := 16 * L ^ 4 * ν ^ 2) (g := 4 * L ^ 2)
      (e₀ := (H - (d₁ + d₂) * (2 * L)) / D₀) (e₁ := (H - (d₂ + d₀) * (2 * L)) / D₁)
      (e₂ := (H - (d₀ + d₁) * (2 * L)) / D₂) (f₀ := d₁ * d₂ / D₀) (f₁ := d₂ * d₀ / D₁)
      (f₂ := d₀ * d₁ / D₂) (α := α) (β := β) (A := A) (B := B) (S := S)
      (pow_ne_zero 2 hκ0) hg hβ (div_ne_zero (by positivity) nD₀)
      (div_ne_zero (by positivity) nD₁) (div_ne_zero (by positivity) nD₂) (by
      intro z hz q P
      have hz' : 0 ≤ z / ν := div_nonneg hz.1 hν.le
      set t := z / ν with ht
      have hνt : ν * t = z := mul_div_cancel₀ _ hν.ne'
      have hr : u t * q ^ 2 = 4 * L ^ 2 * P := by
        have := hrel t hz'
        rwa [hνt] at this
      -- differentiate the relation
      have dlin : HasDerivWithinAt (fun t => ν * t) ν (Ici 0) t := by
        simpa using ((hasDerivAt_id t).const_mul ν).hasDerivWithinAt
      have dc := dlin.cos
      have ds := dlin.sin
      rw [hνt] at dc ds
      have dL := (hu' t hz').mul ((((dc.const_mul B).const_add A).add (ds.const_mul S)).pow 2)
      have dR := ((dc.const_mul β).const_sub α).const_mul (4 * L ^ 2)
      have hd := (uniqueDiffOn_Ici (0 : ℝ) t hz').eq_deriv _ dL
        (dR.congr (fun s hs => hrel s hs) (hrel t hz'))
      simp only [Pi.add_apply, Pi.pow_apply, hνt] at hd
      norm_num at hd
      set Pr := a₀ t * a₁ t * a₂ t with hPr
      have hd2 : -κ * Pr * q ^ 3 = 4 * L ^ 2 * ν *
          (β * Real.sin z * q - 2 * P * (S * Real.cos z - B * Real.sin z)) := by
        linear_combination q * hd - 2 * ν * (S * Real.cos z - B * Real.sin z) * hr
      have p₀ := s₀ t hz'
      have p₁ := s₁ t hz'
      have p₂ := s₂ t hz'
      have m₀ : a₀ t ^ 2 * q ^ 2 = (H - (d₁ + d₂) * (2 * L)) / D₀ * q ^ 2 +
          4 * L ^ 2 * (d₁ * d₂ / D₀) * P := by
        rw [p₀]; linear_combination d₁ * d₂ / D₀ * hr
      have m₁ : a₁ t ^ 2 * q ^ 2 = (H - (d₂ + d₀) * (2 * L)) / D₁ * q ^ 2 +
          4 * L ^ 2 * (d₂ * d₀ / D₁) * P := by
        rw [p₁]; linear_combination d₂ * d₀ / D₁ * hr
      have m₂ : a₂ t ^ 2 * q ^ 2 = (H - (d₀ + d₁) * (2 * L)) / D₂ * q ^ 2 +
          4 * L ^ 2 * (d₀ * d₁ / D₂) * P := by
        rw [p₂]; linear_combination d₀ * d₁ / D₂ * hr
      rw [← m₀, ← m₁, ← m₂]
      calc κ ^ 2 * (a₀ t ^ 2 * q ^ 2 * (a₁ t ^ 2 * q ^ 2) * (a₂ t ^ 2 * q ^ 2))
          = (-κ * Pr * q ^ 3) ^ 2 := by rw [hPr]; ring
        _ = _ := by rw [hd2]; ring)
    have hL2 : (2 * L) ≠ 0 := by positivity
    simp only [div_eq_zero_iff, nD₀, nD₁, nD₂, or_false] at htwo
    rcases htwo with ⟨x, y⟩ | ⟨x, y⟩ | ⟨x, y⟩
    · exact n01 (by
        have : (d₀ - d₁) * (2 * L) = 0 := by linear_combination x - y
        exact (mul_eq_zero.1 this).resolve_right hL2)
    · exact n12 (by
        have : (d₁ - d₂) * (2 * L) = 0 := by linear_combination x - y
        exact (mul_eq_zero.1 this).resolve_right hL2)
    · exact n20 (by
        have : (d₂ - d₀) * (2 * L) = 0 := by linear_combination y - x
        exact (mul_eq_zero.1 this).resolve_right hL2)

end SpaceflightMath

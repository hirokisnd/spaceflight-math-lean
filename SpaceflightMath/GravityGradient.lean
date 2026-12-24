import SpaceflightMath.GravityGradientStatement
import SpaceflightMath.Bdot

/-!
# Gravity-gradient stabilisation

A spacecraft on a circular orbit whose axis of smallest inertia points to the planet and whose
axis of largest inertia is normal to the orbit keeps this attitude without any control.

* `IsGravityGradientMotion.excess_conserved`: the excess energy is constant.
* `gravity_gradient_bounds`: explicit bounds of the oscillation for all times.
* `gravity_gradient_no_flip`: a spacecraft with little excess energy never turns over.
* `gravity_gradient_stable`: Lyapunov stability of the full nonlinear motion.
* `gravity_gradient_unstable`: if the inertia about the radial axis is larger than the one about
  the flight direction, there are motions that start arbitrarily close to rest and turn over.

Existence of the motions is proved in `SpaceflightMath.GravityGradientExistence`.
-/

open Matrix Set Filter Topology

namespace SpaceflightMath

variable {I₁ I₂ I₃ n : ℝ} {ω : ℝ → Vec3} {R : ℝ → Matrix (Fin 3) (Fin 3) ℝ}

/-! ### Conservation of the excess energy -/

/-- The excess energy is constant along the equations of motion, also when they are run at
speed `c`. -/
lemma hasDeriv_excess_aux {w r o : ℝ → Vec3} {a : Vec3} {c t : ℝ} {s : Set ℝ}
    (ha : HasDerivWithinAt ω (c • a) s t) (hw : ∀ t, w t = ω t - n • o t)
    (hE : diagonal ![I₁, I₂, I₃] *ᵥ a = -(ω t ⨯₃ (diagonal ![I₁, I₂, I₃] *ᵥ ω t)) +
      gravityGradientTorque (diagonal ![I₁, I₂, I₃]) n (r t))
    (hr : HasDerivWithinAt r (c • -(w t ⨯₃ r t)) s t)
    (ho : HasDerivWithinAt o (c • -(w t ⨯₃ o t)) s t)
    (hr1 : ∀ t ∈ s, r t ⬝ᵥ r t = 1) (ho1 : ∀ t ∈ s, o t ⬝ᵥ o t = 1) (ht : t ∈ s) :
    HasDerivWithinAt (fun t => excessEnergy I₁ I₂ I₃ n (w t) (r t) (o t)) 0 s t := by
  have hwd : HasDerivWithinAt w (c • a - n • (c • -(w t ⨯₃ o t))) s t :=
    (ha.sub (ho.const_smul n)).congr_of_eventuallyEq
      (Eventually.of_forall fun u => hw u) (hw t)
  have w' := hasDerivWithinAt_pi.1 hwd
  have r' := hasDerivWithinAt_pi.1 hr
  have o' := hasDerivWithinAt_pi.1 ho
  -- a form of the energy without the constraints
  set F : ℝ → ℝ := fun t => 1 / 2 * (I₁ * w t 0 ^ 2 + I₂ * w t 1 ^ 2 + I₃ * w t 2 ^ 2) +
    3 / 2 * n ^ 2 * (I₁ * r t 0 ^ 2 + I₂ * r t 1 ^ 2 + I₃ * r t 2 ^ 2 - I₁) +
    1 / 2 * n ^ 2 * (I₃ - (I₁ * o t 0 ^ 2 + I₂ * o t 1 ^ 2 + I₃ * o t 2 ^ 2)) with hF
  have heq : ∀ t ∈ s, excessEnergy I₁ I₂ I₃ n (w t) (r t) (o t) = F t := by
    intro t ht
    have h1 := hr1 t ht
    have h2 := ho1 t ht
    simp only [dotProduct, Fin.sum_univ_three] at h1 h2
    simp only [hF, excessEnergy]
    linear_combination (-(3 / 2) * n ^ 2 * I₁) * h1 + (1 / 2 * n ^ 2 * I₃) * h2
  refine HasDerivWithinAt.congr (f := F) ?_ heq (heq t ht)
  refine ((((((w' 0).pow 2).const_mul I₁).add (((w' 1).pow 2).const_mul I₂)).add
    (((w' 2).pow 2).const_mul I₃)).const_mul (1 / 2)).add
    (((((((r' 0).pow 2).const_mul I₁).add (((r' 1).pow 2).const_mul I₂)).add
    (((r' 2).pow 2).const_mul I₃)).sub_const I₁).const_mul (3 / 2 * n ^ 2)) |>.add
    ((((((o' 0).pow 2).const_mul I₁).add (((o' 1).pow 2).const_mul I₂)).add
    (((o' 2).pow 2).const_mul I₃)).const_sub I₃ |>.const_mul (1 / 2 * n ^ 2)) |>.congr_deriv ?_
  have e0 := congrFun hE 0
  have e1 := congrFun hE 1
  have e2 := congrFun hE 2
  have w0 := congrFun (hw t) 0
  have w1 := congrFun (hw t) 1
  have w2 := congrFun (hw t) 2
  simp [gravityGradientTorque, mulVec_diagonal, cross_apply] at e0 e1 e2 w0 w1 w2
  have g0 : ω t 0 = w t 0 + n * o t 0 := by linarith
  have g1 : ω t 1 = w t 1 + n * o t 1 := by linarith
  have g2 : ω t 2 = w t 2 + n * o t 2 := by linarith
  simp only [g0, g1, g2] at e0 e1 e2
  simp [cross_apply]
  linear_combination (c * w t 0) * e0 + (c * w t 1) * e1 + (c * w t 2) * e2

/-- Proper rotations commute with the cross product. -/
lemma bodyField_cross {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : A * Aᵀ = 1) (hd : A.det = 1)
    (u v : Vec3) : bodyField A (u ⨯₃ v) = bodyField A u ⨯₃ bodyField A v := by
  have h := congrArg (fun x => Aᵀ *ᵥ x) (mulVec_bodyField_cross A u v)
  simp only [hd, one_smul, mulVec_mulVec, mul_eq_one_comm.1 hA, one_mulVec] at h
  exact h.symm

lemma hasDerivAt_orbitRadial (n t : ℝ) :
    HasDerivAt (orbitRadial n) (n • (orbitNormal ⨯₃ orbitRadial n t)) t := by
  have h1 : HasDerivAt (fun t => n * t) n t := by simpa using (hasDerivAt_id t).const_mul n
  rw [hasDerivAt_pi]
  intro l
  fin_cases l
  · refine h1.cos.congr_deriv ?_
    simp [orbitNormal, orbitRadial, cross_apply]; ring
  · refine h1.sin.congr_deriv ?_
    simp [orbitNormal, orbitRadial, cross_apply]; ring
  · refine (hasDerivAt_const t (0 : ℝ)).congr_deriv ?_
    simp [orbitNormal, orbitRadial, cross_apply]

lemma orbitRadial_dot_self (n t : ℝ) : orbitRadial n t ⬝ᵥ orbitRadial n t = 1 := by
  simp [orbitRadial, dotProduct, Fin.sum_univ_three]
  linarith [Real.sin_sq_add_cos_sq (n * t)]

lemma orbitNormal_dot_self : orbitNormal ⬝ᵥ orbitNormal = 1 := by
  simp [orbitNormal, dotProduct, Fin.sum_univ_three]

namespace IsGravityGradientMotion

variable (h : IsGravityGradientMotion I₁ I₂ I₃ n ω R)
include h

theorem orthogonal_forever {t : ℝ} (ht : 0 ≤ t) : R t * (R t)ᵀ = 1 :=
  orthogonal_of_kinematics (c := fun _ => 1) (by simpa using h.attitude) h.orthogonal ht

theorem det_forever {t : ℝ} (ht : 0 ≤ t) : (R t).det = 1 := by
  rw [det_of_kinematics (c := fun _ => 1) (by simpa using h.attitude) ht, h.proper]

lemma radial_unit {t : ℝ} (ht : 0 ≤ t) : bodyRadial R n t ⬝ᵥ bodyRadial R n t = 1 := by
  rw [bodyRadial, bodyField_dot_self (h.orthogonal_forever ht), orbitRadial_dot_self]

lemma normal_unit {t : ℝ} (ht : 0 ≤ t) : bodyNormal R t ⬝ᵥ bodyNormal R t = 1 := by
  rw [bodyNormal, bodyField_dot_self (h.orthogonal_forever ht), orbitNormal_dot_self]

lemma hasDeriv_radial {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (bodyRadial R n) (-(relativeRate n ω R t ⨯₃ bodyRadial R n t)) (Ici 0) t := by
  refine (hasDerivWithinAt_bodyField (h.attitude t ht)
    (hasDerivAt_orbitRadial n t).hasDerivWithinAt).congr_deriv ?_
  have e : bodyField (R t) (n • (orbitNormal ⨯₃ orbitRadial n t)) =
      n • (bodyNormal R t ⨯₃ bodyRadial R n t) := by
    rw [bodyNormal, bodyRadial,
      ← bodyField_cross (h.orthogonal_forever ht) (h.det_forever ht)]
    simp only [bodyField, mulVec_smul]
  rw [e]
  simp only [relativeRate, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
    bodyRadial]
  abel

lemma hasDeriv_normal {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (bodyNormal R) (-(relativeRate n ω R t ⨯₃ bodyNormal R t)) (Ici 0) t := by
  refine (hasDerivWithinAt_bodyField (h.attitude t ht)
    (hasDerivWithinAt_const t (Ici 0) orbitNormal)).congr_deriv ?_
  have e : bodyField (R t) (0 : Vec3) = 0 := mulVec_zero _
  rw [e]
  simp only [relativeRate, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
    cross_self, smul_zero, sub_zero, zero_sub, bodyNormal]

/-- **Conservation law.** The excess energy is constant. -/
theorem excess_conserved {t : ℝ} (ht : 0 ≤ t) :
    excessEnergy I₁ I₂ I₃ n (relativeRate n ω R t) (bodyRadial R n t) (bodyNormal R t) =
      excessEnergy I₁ I₂ I₃ n (relativeRate n ω R 0) (bodyRadial R n 0) (bodyNormal R 0) := by
  have hd : ∀ t, 0 ≤ t → HasDerivWithinAt (fun t => excessEnergy I₁ I₂ I₃ n
      (relativeRate n ω R t) (bodyRadial R n t) (bodyNormal R t)) 0 (Ici 0) t := by
    intro t ht
    obtain ⟨a, ha, hE⟩ := h.euler t ht
    exact hasDeriv_excess_aux (c := 1) (by simpa using ha) (fun _ => rfl) hE
      (by simpa using h.hasDeriv_radial ht) (by simpa using h.hasDeriv_normal ht)
      (fun t ht => h.radial_unit ht) (fun t ht => h.normal_unit ht) (mem_Ici.2 ht)
  have := abs_sub_le_of_deriv_le hd (fun t _ => hasDerivWithinAt_const t (Ici 0) (0 : ℝ))
    (fun t _ => by simp) le_rfl ht
  simpa [sub_eq_zero] using this

end IsGravityGradientMotion

/-! ### Stability -/

/-- **Explicit bounds.** Let `I₁ < I₂ < I₃`, where the first axis is close to radial and the third
one close to the orbit normal.  With the initial excess energy `E`, all deviations stay below
explicit bounds for all times. -/
theorem gravity_gradient_bounds (h1 : 0 < I₁) (h12 : I₁ < I₂) (h23 : I₂ < I₃) (hn : 0 < n)
    (h : IsGravityGradientMotion I₁ I₂ I₃ n ω R) {E : ℝ}
    (hE : excessEnergy I₁ I₂ I₃ n (relativeRate n ω R 0) (bodyRadial R n 0) (bodyNormal R 0) = E)
    {t : ℝ} (ht : 0 ≤ t) :
    bodyRadial R n t 1 ^ 2 ≤ 2 * E / (3 * n ^ 2 * (I₂ - I₁)) ∧
    bodyRadial R n t 2 ^ 2 ≤ 2 * E / (3 * n ^ 2 * (I₃ - I₁)) ∧
    bodyNormal R t 0 ^ 2 ≤ 2 * E / (n ^ 2 * (I₃ - I₁)) ∧
    bodyNormal R t 1 ^ 2 ≤ 2 * E / (n ^ 2 * (I₃ - I₂)) ∧
    relativeRate n ω R t 0 ^ 2 ≤ 2 * E / I₁ ∧
    relativeRate n ω R t 1 ^ 2 ≤ 2 * E / I₂ ∧
    relativeRate n ω R t 2 ^ 2 ≤ 2 * E / I₃ := by
  have hc := h.excess_conserved ht
  rw [hE, excessEnergy] at hc
  have a21 : 0 < I₂ - I₁ := by linarith
  have a31 : 0 < I₃ - I₁ := by linarith
  have a32 : 0 < I₃ - I₂ := by linarith
  have h2 : 0 < I₂ := by linarith
  have h3 : 0 < I₃ := by linarith
  have p1 : 0 ≤ I₁ * relativeRate n ω R t 0 ^ 2 := by positivity
  have p2 : 0 ≤ I₂ * relativeRate n ω R t 1 ^ 2 := by positivity
  have p3 : 0 ≤ I₃ * relativeRate n ω R t 2 ^ 2 := by positivity
  have p4 : 0 ≤ n ^ 2 * ((I₂ - I₁) * bodyRadial R n t 1 ^ 2) := by positivity
  have p5 : 0 ≤ n ^ 2 * ((I₃ - I₁) * bodyRadial R n t 2 ^ 2) := by positivity
  have p6 : 0 ≤ n ^ 2 * ((I₃ - I₁) * bodyNormal R t 0 ^ 2) := by positivity
  have p7 : 0 ≤ n ^ 2 * ((I₃ - I₂) * bodyNormal R t 1 ^ 2) := by positivity
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [le_div_iff₀ (by positivity)] <;> linarith

/-- A continuous function without zeros keeps its sign. -/
lemma pos_of_ne_zero {f : ℝ → ℝ} (hf : ContinuousOn f (Ici 0)) (h0 : 0 < f 0)
    (hne : ∀ t, 0 ≤ t → f t ≠ 0) {t : ℝ} (ht : 0 ≤ t) : 0 < f t := by
  by_contra hcon
  obtain ⟨s, hs, hs0⟩ := isPreconnected_Ici.intermediate_value (mem_Ici.2 ht)
    (mem_Ici.2 (le_refl (0 : ℝ))) hf ⟨not_lt.1 hcon, h0.le⟩
  exact hne s hs hs0

/-- **No turning over.** If the excess energy is below the two thresholds, the first axis always
points to the same side (away from the planet), and the third axis always points to the same side
of the orbit plane. -/
theorem gravity_gradient_no_flip (h1 : 0 < I₁) (h12 : I₁ < I₂) (h23 : I₂ < I₃) (hn : 0 < n)
    (h : IsGravityGradientMotion I₁ I₂ I₃ n ω R) {E : ℝ}
    (hE : excessEnergy I₁ I₂ I₃ n (relativeRate n ω R 0) (bodyRadial R n 0) (bodyNormal R 0) = E) :
    (E < 3 / 2 * n ^ 2 * (I₂ - I₁) → 0 < bodyRadial R n 0 0 →
      ∀ t, 0 ≤ t → 0 < bodyRadial R n t 0) ∧
    (E < 1 / 2 * n ^ 2 * (I₃ - I₂) → 0 < bodyNormal R 0 2 →
      ∀ t, 0 ≤ t → 0 < bodyNormal R t 2) := by
  have a21 : 0 < I₂ - I₁ := by linarith
  have a31 : 0 < I₃ - I₁ := by linarith
  have a32 : 0 < I₃ - I₂ := by linarith
  have h2 : 0 < I₂ := by linarith
  have h3 : 0 < I₃ := by linarith
  have key : ∀ t, 0 ≤ t →
      3 / 2 * n ^ 2 * ((I₂ - I₁) * bodyRadial R n t 1 ^ 2 + (I₃ - I₁) * bodyRadial R n t 2 ^ 2) +
      1 / 2 * n ^ 2 * ((I₃ - I₁) * bodyNormal R t 0 ^ 2 + (I₃ - I₂) * bodyNormal R t 1 ^ 2)
        ≤ E := by
    intro t ht
    have hc := h.excess_conserved ht
    rw [hE, excessEnergy] at hc
    have : 0 ≤ 1 / 2 * (I₁ * relativeRate n ω R t 0 ^ 2 + I₂ * relativeRate n ω R t 1 ^ 2 +
      I₃ * relativeRate n ω R t 2 ^ 2) := by positivity
    linarith
  constructor
  · intro hlt h0
    refine fun t ht => pos_of_ne_zero (f := fun t => bodyRadial R n t 0)
      (fun t ht => (hasDerivWithinAt_pi.1 (h.hasDeriv_radial ht) 0).continuousWithinAt) h0
      (fun t ht hz => ?_) ht
    have hu := h.radial_unit ht
    have hk := key t ht
    simp only [dotProduct, Fin.sum_univ_three] at hu
    rw [hz] at hu
    have p1 : 0 ≤ n ^ 2 * ((I₃ - I₁) * bodyNormal R t 0 ^ 2 + (I₃ - I₂) * bodyNormal R t 1 ^ 2) :=
      by positivity
    have p2 : 0 ≤ n ^ 2 * ((I₃ - I₂) * bodyRadial R n t 2 ^ 2) := by positivity
    have e : bodyRadial R n t 1 ^ 2 = 1 - bodyRadial R n t 2 ^ 2 := by linarith
    rw [e] at hk
    linarith
  · intro hlt h0
    refine fun t ht => pos_of_ne_zero (f := fun t => bodyNormal R t 2)
      (fun t ht => (hasDerivWithinAt_pi.1 (h.hasDeriv_normal ht) 2).continuousWithinAt) h0
      (fun t ht hz => ?_) ht
    have hu := h.normal_unit ht
    have hk := key t ht
    simp only [dotProduct, Fin.sum_univ_three] at hu
    rw [hz] at hu
    have p1 : 0 ≤ n ^ 2 * ((I₂ - I₁) * bodyRadial R n t 1 ^ 2 +
      (I₃ - I₁) * bodyRadial R n t 2 ^ 2) := by positivity
    have p2 : 0 ≤ n ^ 2 * ((I₂ - I₁) * bodyNormal R t 0 ^ 2) := by positivity
    have e : bodyNormal R t 1 ^ 2 = 1 - bodyNormal R t 0 ^ 2 := by linarith
    rw [e] at hk
    linarith

/-- If a unit vector has a positive component and the two others are at most `η ≤ 1 / 2`, that
component is at least `1 - η`. -/
lemma unit_close {x y z η : ℝ} (hu : x * x + y * y + z * z = 1) (hx : 0 < x) (hη : 0 ≤ η)
    (hη2 : η ≤ 1 / 2) (hy : |y| ≤ η) (hz : |z| ≤ η) : |x - 1| ≤ η := by
  have h1 : y * y ≤ η * η := by rw [← abs_mul_abs_self]; gcongr
  have h2 : z * z ≤ η * η := by rw [← abs_mul_abs_self z]; gcongr
  rw [abs_le]
  constructor <;> nlinarith

/-- **Stability.** Let `I₁ < I₂ < I₃`.  A spacecraft that starts close to the attitude in which the
axis of smallest inertia is radial and the axis of largest inertia is normal to the orbit, and
almost at rest in the orbiting frame, stays close to this state for all times. -/
theorem gravity_gradient_stable (h1 : 0 < I₁) (h12 : I₁ < I₂) (h23 : I₂ < I₃) (hn : 0 < n)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ {ω : ℝ → Vec3} {R : ℝ → Matrix (Fin 3) (Fin 3) ℝ},
      IsGravityGradientMotion I₁ I₂ I₃ n ω R →
      ‖relativeRate n ω R 0‖ ≤ δ → ‖bodyRadial R n 0 - ![1, 0, 0]‖ ≤ δ →
      ‖bodyNormal R 0 - ![0, 0, 1]‖ ≤ δ →
      ∀ t, 0 ≤ t → ‖relativeRate n ω R t‖ ≤ ε ∧ ‖bodyRadial R n t - ![1, 0, 0]‖ ≤ ε ∧
        ‖bodyNormal R t - ![0, 0, 1]‖ ≤ ε := by
  have a21 : 0 < I₂ - I₁ := by linarith
  have a31 : 0 < I₃ - I₁ := by linarith
  have a32 : 0 < I₃ - I₂ := by linarith
  have h2 : 0 < I₂ := by linarith
  have h3 : 0 < I₃ := by linarith
  -- a common lower bound of all coefficients, and a common upper bound
  obtain ⟨m, hm, m1, m2, m3⟩ : ∃ m > 0, m ≤ I₁ ∧ m ≤ n ^ 2 * (I₂ - I₁) ∧ m ≤ n ^ 2 * (I₃ - I₂) :=
    ⟨min I₁ (min (n ^ 2 * (I₂ - I₁)) (n ^ 2 * (I₃ - I₂))), by positivity, min_le_left _ _,
      (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
  set K := 3 * I₃ + 8 * n ^ 2 * I₃ with hK
  have hKpos : 0 < K := by positivity
  set η := min ε (1 / 2) with hη
  have hη0 : 0 < η := by positivity
  have hηε : η ≤ ε := min_le_left _ _
  have hη2 : η ≤ 1 / 2 := min_le_right _ _
  set δ := min (1 / 2) (η * Real.sqrt (m / (2 * K))) with hδ
  have hδ0 : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 / 2 := min_le_left _ _
  have hδK : 2 * (K * δ ^ 2) ≤ m * η ^ 2 := by
    have h4 : δ ^ 2 ≤ η ^ 2 * (m / (2 * K)) := by
      calc δ ^ 2 ≤ (η * Real.sqrt (m / (2 * K))) ^ 2 :=
            pow_le_pow_left₀ hδ0.le (min_le_right _ _) 2
        _ = _ := by rw [mul_pow, Real.sq_sqrt (by positivity)]
    calc 2 * (K * δ ^ 2) ≤ 2 * (K * (η ^ 2 * (m / (2 * K)))) := by gcongr
      _ = m * η ^ 2 := by field_simp
  refine ⟨δ, hδ0, fun {ω R} h hw hr ho t ht => ?_⟩
  have comp : ∀ {v : Vec3} {d : ℝ}, ‖v‖ ≤ d → ∀ i, |v i| ≤ d := fun hv i =>
    (norm_le_pi_norm _ i).trans hv
  have sqc : ∀ {x d : ℝ}, |x| ≤ d → x ^ 2 ≤ d ^ 2 := fun hx => by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hx 2
  have r0 := comp hr 0
  have r1 := comp hr 1
  have r2 := comp hr 2
  have o0 := comp ho 0
  have o1 := comp ho 1
  have o2 := comp ho 2
  simp at r0 r1 r2 o0 o1 o2
  have hr0 : 0 < bodyRadial R n 0 0 := by linarith [(abs_le.1 r0).1]
  have ho0 : 0 < bodyNormal R 0 2 := by linarith [(abs_le.1 o2).1]
  -- the initial energy is small
  set E := excessEnergy I₁ I₂ I₃ n (relativeRate n ω R 0) (bodyRadial R n 0) (bodyNormal R 0)
    with hE
  have hEK : E ≤ K * δ ^ 2 := by
    have q0 := mul_le_mul_of_nonneg_left (sqc (comp hw 0)) h1.le
    have q1 := mul_le_mul_of_nonneg_left (sqc (comp hw 1)) h2.le
    have q2 := mul_le_mul_of_nonneg_left (sqc (comp hw 2)) h3.le
    have q3 := mul_le_mul_of_nonneg_left (sqc r1) (show 0 ≤ n ^ 2 * (I₂ - I₁) by positivity)
    have q4 := mul_le_mul_of_nonneg_left (sqc r2) (show 0 ≤ n ^ 2 * (I₃ - I₁) by positivity)
    have q5 := mul_le_mul_of_nonneg_left (sqc o0) (show 0 ≤ n ^ 2 * (I₃ - I₁) by positivity)
    have q6 := mul_le_mul_of_nonneg_left (sqc o1) (show 0 ≤ n ^ 2 * (I₃ - I₂) by positivity)
    have s1 : 0 ≤ I₁ * δ ^ 2 := by positivity
    have s2 : 0 ≤ (I₃ - I₂) * δ ^ 2 := by positivity
    have s2' : 0 ≤ (I₃ - I₁) * δ ^ 2 := by positivity
    have s3 : 0 ≤ n ^ 2 * ((I₃ - I₂) * δ ^ 2) := by positivity
    have s4 : 0 ≤ n ^ 2 * (I₁ * δ ^ 2) := by positivity
    have s5 : 0 ≤ n ^ 2 * (I₂ * δ ^ 2) := by positivity
    have s6 : 0 ≤ n ^ 2 * (I₃ * δ ^ 2) := by positivity
    have s7 : 0 ≤ I₃ * δ ^ 2 := by positivity
    rw [hE, excessEnergy, hK]
    linarith
  have hE2 : 2 * E ≤ m * η ^ 2 := by linarith
  have hη4 : η ^ 2 ≤ 1 / 4 := by nlinarith
  have hflip := gravity_gradient_no_flip h1 h12 h23 hn h hE.symm
  have hmη : m * η ^ 2 ≤ m * (1 / 4) := by gcongr
  have rpos := hflip.1 (by linarith) hr0 t ht
  have opos := hflip.2 (by linarith) ho0 t ht
  -- every component is small
  have hsmall : ∀ {x c : ℝ}, m ≤ c → c * x ^ 2 ≤ 2 * E → |x| ≤ η := by
    intro x c hc hx
    have h4 : m * x ^ 2 ≤ m * η ^ 2 := by
      have := mul_le_mul_of_nonneg_right hc (sq_nonneg x)
      linarith
    exact abs_le_of_sq_le_sq (le_of_mul_le_mul_left h4 hm) hη0.le
  obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := gravity_gradient_bounds h1 h12 h23 hn h hE.symm ht
  rw [le_div_iff₀ (by positivity), mul_comm] at b1 b2 b3 b4 b5 b6 b7
  have m31 : m ≤ n ^ 2 * (I₃ - I₁) := by nlinarith [show 0 ≤ n ^ 2 * (I₃ - I₂) by positivity]
  have m0 : 0 ≤ n ^ 2 * (I₂ - I₁) := by positivity
  have m0' : 0 ≤ n ^ 2 * (I₃ - I₁) := by positivity
  have c1 := hsmall (by linarith) b1
  have c2 := hsmall (by linarith) b2
  have c3 := hsmall m31 b3
  have c4 := hsmall m3 b4
  have c5 := hsmall m1 b5
  have c6 := hsmall (by linarith) b6
  have c7 := hsmall (by linarith) b7
  have ur := h.radial_unit ht
  have uo := h.normal_unit ht
  simp only [dotProduct, Fin.sum_univ_three] at ur uo
  have c8 := unit_close ur rpos hη0.le hη2 c1 c2
  have c9 := unit_close (show _ = (1 : ℝ) by linarith) opos hη0.le hη2 c3 c4
  refine ⟨?_, ?_, ?_⟩ <;> rw [pi_norm_le_iff_of_nonneg hε.le] <;> intro i <;>
    fin_cases i <;> simp <;> refine le_trans ?_ hηε <;> assumption

/-! ### Instability -/

/-- **The condition is needed.** If the inertia about the radial axis is larger than the one about
the flight direction, there are motions that start as close as desired to the rest state, and later
come as close as desired to the state that is turned over by half a turn. -/
theorem gravity_gradient_unstable (h21 : I₂ < I₁) (h3 : 0 < I₃) (hn : 0 < n) {δ : ℝ}
    (hδ : 0 < δ) :
    ∃ (ω : ℝ → Vec3) (R : ℝ → Matrix (Fin 3) (Fin 3) ℝ), IsGravityGradientMotion I₁ I₂ I₃ n ω R ∧
      ‖relativeRate n ω R 0‖ ≤ δ ∧ ‖bodyRadial R n 0 - ![1, 0, 0]‖ ≤ δ ∧
      bodyNormal R 0 = ![0, 0, 1] ∧
      Tendsto (fun t => bodyRadial R n t) atTop (𝓝 ![-1, 0, 0]) := by
  set l := Real.sqrt (3 * n ^ 2 * (I₁ - I₂) / I₃) with hl
  have a12 : 0 < I₁ - I₂ := by linarith
  have hl0 : 0 < l := Real.sqrt_pos.2 (by positivity)
  have hl2 : I₃ * l ^ 2 = 3 * n ^ 2 * (I₁ - I₂) := by
    rw [hl, Real.sq_sqrt (by positivity)]; field_simp
  -- the angle `θ` out of the radial direction satisfies `sin θ = S`, `cos θ = C`
  set S : ℝ → ℝ := fun x => (Real.cosh x)⁻¹ with hS
  set C : ℝ → ℝ := fun x => -(Real.sinh x * (Real.cosh x)⁻¹) with hC
  have hch : ∀ x, 0 < Real.cosh x := Real.cosh_pos
  have hSC : ∀ x, C x ^ 2 + S x ^ 2 = 1 := fun x => by
    have h1 := Real.cosh_sq x
    have h2 := (hch x).ne'
    simp only [hS, hC]
    field_simp
    linarith
  have hS0 : ∀ x, 0 < S x := fun x => inv_pos.2 (hch x)
  have hSd : ∀ x, HasDerivAt S (S x * C x) x := fun x => by
    refine ((Real.hasDerivAt_cosh x).inv (hch x).ne').congr_deriv ?_
    simp only [hS, hC]; field_simp
  have hCd : ∀ x, HasDerivAt C (-(S x) ^ 2) x := fun x => by
    refine ((Real.hasDerivAt_sinh x).mul ((Real.hasDerivAt_cosh x).inv
      (hch x).ne')).neg.congr_deriv ?_
    have h1 := Real.cosh_sq x
    have h2 := (hch x).ne'
    simp only [hS, Pi.inv_apply]; field_simp
    linarith
  have hSle : ∀ x, 0 < |x| → S x ≤ 2 / |x| := fun x hx => by
    have h1 : |x| / 2 ≤ Real.cosh x := by
      rw [← Real.cosh_abs, Real.cosh_eq]
      linarith [Real.add_one_le_exp |x|, Real.exp_pos (-|x|)]
    simp only [hS]
    rw [← inv_div]
    exact inv_anti₀ (by positivity) h1
  have hS1 : ∀ x, S x ≤ 1 := fun x => by nlinarith [hSC x, sq_nonneg (C x), hS0 x]
  -- start long before the turn
  set m := min δ (δ / l) with hm
  have hm0 : 0 < m := by positivity
  set x₀ := 2 / m with hx₀
  have hx0 : 0 < x₀ := by positivity
  have hSx : S (-x₀) ≤ m := by
    refine (hSle (-x₀) (by rw [abs_neg, abs_of_pos hx0]; exact hx0)).trans (le_of_eq ?_)
    rw [abs_neg, abs_of_pos hx0, hx₀]; field_simp
  have hCx : 0 < C (-x₀) := by
    simp only [hC, Real.sinh_neg, neg_mul, neg_neg]
    exact mul_pos (Real.sinh_pos_iff.2 hx0) (inv_pos.2 (hch _))
  set σ : ℝ → ℝ := fun t => l * t - x₀ with hσ
  have hσd : ∀ t, HasDerivAt σ l t := fun t => by
    exact (((hasDerivAt_id t).const_mul l).sub_const x₀).congr_deriv (mul_one l)
  have dS : ∀ t, HasDerivAt (fun t => S (σ t)) (S (σ t) * C (σ t) * l) t := fun t =>
    (hSd (σ t)).comp t (hσd t)
  have dC : ∀ t, HasDerivAt (fun t => C (σ t)) (-(S (σ t)) ^ 2 * l) t := fun t =>
    (hCd (σ t)).comp t (hσd t)
  have hφ : ∀ t : ℝ, HasDerivAt (fun t => n * t) n t := fun t => by
    simpa using (hasDerivAt_id t).const_mul n
  have dc : ∀ t, HasDerivAt (fun t => Real.cos (n * t)) (-Real.sin (n * t) * n) t :=
    fun t => (hφ t).cos
  have ds : ∀ t, HasDerivAt (fun t => Real.sin (n * t)) (Real.cos (n * t) * n) t :=
    fun t => (hφ t).sin
  set c : ℝ → ℝ := fun t => Real.cos (n * t) with hc
  set s : ℝ → ℝ := fun t => Real.sin (n * t) with hs
  have hsc : ∀ t, s t ^ 2 + c t ^ 2 = 1 := fun t => Real.sin_sq_add_cos_sq _
  set ω : ℝ → Vec3 := fun t => ![0, 0, n + l * S (σ t)] with hω
  set R : ℝ → Matrix (Fin 3) (Fin 3) ℝ := fun t =>
    !![c t * C (σ t) - s t * S (σ t), -(c t * S (σ t) + s t * C (σ t)), 0;
      c t * S (σ t) + s t * C (σ t), c t * C (σ t) - s t * S (σ t), 0; 0, 0, 1] with hR
  have hrad : ∀ t, bodyRadial R n t = ![C (σ t), -S (σ t), 0] := fun t => by
    have h1 := hsc t
    ext i
    fin_cases i
    · simp [bodyRadial, bodyField, orbitRadial, hR, mulVec, dotProduct, Fin.sum_univ_three]
      linear_combination C (σ t) * h1
    · simp [bodyRadial, bodyField, orbitRadial, hR, mulVec, dotProduct, Fin.sum_univ_three]
      linear_combination (-S (σ t)) * h1
    · simp [bodyRadial, bodyField, orbitRadial, hR, mulVec, dotProduct, Fin.sum_univ_three]
  have hnor : ∀ t, bodyNormal R t = ![0, 0, 1] := fun t => by
    ext i
    fin_cases i <;>
      simp [bodyNormal, bodyField, orbitNormal, hR, mulVec, dotProduct, Fin.sum_univ_three]
  have hrel : relativeRate n ω R 0 = ![0, 0, l * S (σ 0)] := by
    rw [relativeRate, hnor]
    ext i
    fin_cases i <;> simp [hω]
  have hσ0 : σ 0 = -x₀ := by simp [hσ]
  have hmδ : m ≤ δ := min_le_left _ _
  have hmδ' : l * m ≤ δ := by
    calc l * m ≤ l * (δ / l) := mul_le_mul_of_nonneg_left (min_le_right _ _) hl0.le
      _ = δ := by field_simp
  have hC1 : ∀ x, 0 < C x → |C x - 1| ≤ S x := fun x hx => by
    have h1 := hSC x
    have h2 := hS0 x
    have h3 := hS1 x
    rw [abs_le]; constructor <;> nlinarith
  refine ⟨ω, R, ⟨fun t _ => ⟨![0, 0, l * (S (σ t) * C (σ t) * l)], ?_, ?_⟩, fun t _ i j => ?_,
    ?_, ?_⟩, ?_, ?_, hnor 0, ?_⟩
  · refine HasDerivAt.hasDerivWithinAt (hasDerivAt_pi.2 fun i => ?_)
    fin_cases i
    · exact hasDerivAt_const t (0 : ℝ)
    · exact hasDerivAt_const t (0 : ℝ)
    · exact ((dS t).const_mul l).const_add n
  · rw [show bodyField (R t) (orbitRadial n t) = _ from hrad t]
    ext i
    fin_cases i
    · simp [gravityGradientTorque, mulVec_diagonal, cross_apply, hω]
    · simp [gravityGradientTorque, mulVec_diagonal, cross_apply, hω]
    · simp [gravityGradientTorque, mulVec_diagonal, cross_apply, hω]
      linear_combination (S (σ t) * C (σ t)) * hl2
  · refine HasDerivAt.hasDerivWithinAt ?_
    have d1 := ((dc t).mul (dC t)).sub ((ds t).mul (dS t))
    have d2 := ((dc t).mul (dS t)).add ((ds t).mul (dC t))
    fin_cases i <;> fin_cases j
    · refine d1.congr_deriv ?_
      simp [hR, hω, skew, Matrix.mul_apply, Fin.sum_univ_three]; ring
    · refine d2.neg.congr_deriv ?_
      simp [hR, hω, skew, Matrix.mul_apply, Fin.sum_univ_three]; ring
    · refine (hasDerivAt_const t (0 : ℝ)).congr_deriv ?_
      simp [hR, hω, skew, Matrix.mul_apply, Fin.sum_univ_three]
    · refine d2.congr_deriv ?_
      simp [hR, hω, skew, Matrix.mul_apply, Fin.sum_univ_three]; ring
    · refine d1.congr_deriv ?_
      simp [hR, hω, skew, Matrix.mul_apply, Fin.sum_univ_three]; ring
    · refine (hasDerivAt_const t (0 : ℝ)).congr_deriv ?_
      simp [hR, hω, skew, Matrix.mul_apply, Fin.sum_univ_three]
    · refine (hasDerivAt_const t (0 : ℝ)).congr_deriv ?_
      simp [hR, hω, skew, Matrix.mul_apply, Fin.sum_univ_three]
    · refine (hasDerivAt_const t (0 : ℝ)).congr_deriv ?_
      simp [hR, hω, skew, Matrix.mul_apply, Fin.sum_univ_three]
    · refine (hasDerivAt_const t (1 : ℝ)).congr_deriv ?_
      simp [hR, hω, skew, Matrix.mul_apply, Fin.sum_univ_three]
  · have h1 := hSC (σ 0)
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_three]
    fin_cases i <;> fin_cases j <;> simp [hR, hc, hs] <;> linarith
  · have h1 := hSC (σ 0)
    rw [det_fin_three]
    simp [hR, hc, hs]
    linarith
  · rw [hrel, hσ0, pi_norm_le_iff_of_nonneg hδ.le]
    have h1 := mul_le_mul_of_nonneg_left hSx hl0.le
    have h2 : 0 ≤ l * S (-x₀) := (mul_pos hl0 (hS0 _)).le
    intro i
    fin_cases i
    · simpa using hδ.le
    · simpa using hδ.le
    · show |l * S (-x₀)| ≤ δ
      rw [abs_of_nonneg h2]; linarith
  · rw [hrad, hσ0, pi_norm_le_iff_of_nonneg hδ.le]
    intro i
    fin_cases i
    · show |C (-x₀) - 1| ≤ δ
      exact (hC1 _ hCx).trans (hSx.trans hmδ)
    · show |-S (-x₀) - 0| ≤ δ
      rw [sub_zero, abs_neg, abs_of_pos (hS0 _)]
      exact hSx.trans hmδ
    · simpa using hδ.le
  · have hσt : Tendsto σ atTop atTop :=
      tendsto_atTop_add_const_right _ _ (tendsto_id.const_mul_atTop hl0)
    have lS' : Tendsto S atTop (𝓝 0) := by
      refine squeeze_zero' (Eventually.of_forall fun x => (hS0 x).le) ?_
        (tendsto_const_nhds.div_atTop tendsto_id : Tendsto (fun x : ℝ => 2 / x) atTop (𝓝 0))
      filter_upwards [eventually_gt_atTop 0] with x hx
      have := hSle x (abs_pos.2 hx.ne')
      rwa [abs_of_pos hx] at this
    have lS : Tendsto (fun t => S (σ t)) atTop (𝓝 0) := lS'.comp hσt
    have lC : Tendsto (fun t => C (σ t)) atTop (𝓝 (-1)) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero' (Eventually.of_forall fun x => norm_nonneg _) ?_ lS
      filter_upwards [hσt.eventually_gt_atTop 0] with t ht
      have h1 : C (σ t) < 0 := by
        simp only [hC]
        exact neg_neg_of_pos (mul_pos (Real.sinh_pos_iff.2 ht) (inv_pos.2 (hch _)))
      have h2 := hSC (σ t)
      have h3 := hS0 (σ t)
      have h4 := hS1 (σ t)
      rw [Real.norm_eq_abs, abs_le]; constructor <;> nlinarith
    rw [funext hrad, tendsto_pi_nhds]
    intro i
    fin_cases i
    · exact lC
    · simpa using lS.neg
    · exact tendsto_const_nhds

end SpaceflightMath

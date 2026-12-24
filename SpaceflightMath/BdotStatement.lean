import SpaceflightMath.InclinedOrbitStatement

/-!
# The B-dot law: definitions

This file, together with `SpaceflightMath.DetumblingStatement`, contains everything a human has to
read in order to know what the theorems in `SpaceflightMath.Bdot`, `SpaceflightMath.BdotInclined`
and `SpaceflightMath.BdotExistence` say.
-/

open Matrix Set

namespace SpaceflightMath

/-- `(ω, R)` is a motion, for all times `t ≥ 0`, of a rigid body with inertia matrix `J` under the
B-dot law: the magnetic dipole is `m = -k B'`, where `B'` is the time derivative of the magnetic
field `B = Rᵀ b` seen in body coordinates, and the only torque is `m × B`. -/
structure IsBdotMotion (J : Matrix (Fin 3) (Fin 3) ℝ) (k : ℝ) (b : ℝ → Vec3)
    (ω : ℝ → Vec3) (R : ℝ → Matrix (Fin 3) (Fin 3) ℝ) : Prop where
  /-- Euler's equation `J ω' = -ω × J ω + (-k B') × B`. -/
  euler : ∀ t, 0 ≤ t → ∃ ω' B' : Vec3, HasDerivWithinAt ω ω' (Ici 0) t ∧
    HasDerivWithinAt (fun s => bodyField (R s) (b s)) B' (Ici 0) t ∧
    J *ᵥ ω' = -(ω t ⨯₃ (J *ᵥ ω t)) + (-(k • B')) ⨯₃ bodyField (R t) (b t)
  /-- Attitude kinematics `R' = R [ω]ₓ`, entry by entry. -/
  attitude : ∀ t, 0 ≤ t → ∀ i l,
    HasDerivWithinAt (fun s => R s i l) ((R t * skew (ω t)) i l) (Ici 0) t
  /-- At time zero `R` is orthogonal. -/
  orthogonal : R 0 * (R 0)ᵀ = 1

/-- A sweeping field with explicit constants: strength at most `M` and at least `√c`, rate of
change at most `D`, and within every time window of length `T` the field crosses every plane
through the origin.  (`‖v‖` is the largest absolute value of the components of `v`.) -/
structure SweepsWith (M c D T : ℝ) (b : ℝ → Vec3) : Prop where
  /-- The rate of change is at most `D`. -/
  rate : ∃ b' : ℝ → Vec3, ∀ t, 0 ≤ t → HasDerivWithinAt b (b' t) (Ici 0) t ∧ ‖b' t‖ ≤ D
  /-- The strength is at most `M`. -/
  bounded : ∀ t, 0 ≤ t → ‖b t‖ ≤ M
  /-- The strength is at least `√c`. -/
  nonvanishing : ∀ t, 0 ≤ t → c ≤ b t ⬝ᵥ b t
  /-- The field crosses every plane in every window of length `T`. -/
  sweeps : ∀ s, 0 ≤ s → ∀ h : Vec3, ∃ t ∈ Icc s (s + T), b t ⬝ᵥ h = 0

/-- A field whose direction keeps changing: it is differentiable with bounded derivative, bounded,
bounded away from zero, and in every time window of some fixed length `T` there are two times at
which its values have a cross product of size at least `κ > 0`.  This is weaker than sweeping. -/
structure IsTurningField (b : ℝ → Vec3) : Prop where
  /-- The field is differentiable with bounded derivative. -/
  smooth : ∃ (b' : ℝ → Vec3) (D : ℝ),
    ∀ t, 0 ≤ t → HasDerivWithinAt b (b' t) (Ici 0) t ∧ ‖b' t‖ ≤ D
  /-- The field strength is bounded. -/
  bounded : ∃ M, ∀ t, 0 ≤ t → ‖b t‖ ≤ M
  /-- The field strength is bounded away from zero. -/
  nonvanishing : ∃ c, 0 < c ∧ ∀ t, 0 ≤ t → c ≤ b t ⬝ᵥ b t
  /-- The direction changes in every window. -/
  turns : ∃ T κ, 0 ≤ T ∧ 0 < κ ∧ ∀ s, 0 ≤ s →
    ∃ t₁ ∈ Icc s (s + T), ∃ t₂ ∈ Icc s (s + T), κ ≤ ‖b t₁ ⨯₃ b t₂‖

end SpaceflightMath

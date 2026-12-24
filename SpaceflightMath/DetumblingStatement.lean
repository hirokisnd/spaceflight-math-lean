import SpaceflightMath.Statement

/-!
# Magnetic detumbling of a rigid spacecraft: definitions

This file contains everything a human has to read, in addition to `SpaceflightMath.Statement`,
in order to know what the theorems in `SpaceflightMath.Detumbling` say.  There are no proofs here.

The magnetic field along the orbit is a given function `b` of time, in inertial coordinates.
The attitude is the rotation matrix `R` from body to inertial coordinates.
-/

open Matrix Set

namespace SpaceflightMath

/-- The magnetic field `b` seen in body coordinates. -/
def bodyField (R : Matrix (Fin 3) (Fin 3) ℝ) (b : Vec3) : Vec3 := Rᵀ *ᵥ b

/-- The magnetic dipole moment commanded by the detumbling law, `m = k (ω × B)`.

In the body frame the field changes at the rate `B' = Rᵀ b' - ω × B`.  The B-dot law `m = -k B'`
therefore equals this law when the change `b'` of the field in inertial space is neglected. -/
def dipoleCommand (k : ℝ) (ω B : Vec3) : Vec3 := k • (ω ⨯₃ B)

/-- `(ω, R)` is a motion, for all times `t ≥ 0`, of a rigid body with inertia matrix `J` whose
only torque is `m × B`, the torque of the magnetic field on the commanded dipole. -/
structure IsDetumblingMotion (J : Matrix (Fin 3) (Fin 3) ℝ) (k : ℝ) (b : ℝ → Vec3)
    (ω : ℝ → Vec3) (R : ℝ → Matrix (Fin 3) (Fin 3) ℝ) : Prop where
  /-- Euler's equation `J ω' = -ω × J ω + m × B`. -/
  euler : ∀ t, 0 ≤ t → ∃ ω' : Vec3, HasDerivWithinAt ω ω' (Ici 0) t ∧
    J *ᵥ ω' = -(ω t ⨯₃ (J *ᵥ ω t)) +
      dipoleCommand k (ω t) (bodyField (R t) (b t)) ⨯₃ bodyField (R t) (b t)
  /-- Attitude kinematics `R' = R [ω]ₓ`, entry by entry. -/
  attitude : ∀ t, 0 ≤ t → ∀ i l,
    HasDerivWithinAt (fun s => R s i l) ((R t * skew (ω t)) i l) (Ici 0) t
  /-- At time zero `R` is orthogonal. -/
  orthogonal : R 0 * (R 0)ᵀ = 1

/-- Conditions on the magnetic field along the orbit. -/
structure IsSweepingField (b : ℝ → Vec3) : Prop where
  /-- The field is differentiable with bounded derivative. -/
  smooth : ∃ (b' : ℝ → Vec3) (C : ℝ),
    ∀ t, 0 ≤ t → HasDerivWithinAt b (b' t) (Ici 0) t ∧ ‖b' t‖ ≤ C
  /-- The field strength is bounded. -/
  bounded : ∃ C, ∀ t, 0 ≤ t → ‖b t‖ ≤ C
  /-- The field strength is bounded away from zero. -/
  nonvanishing : ∃ c, 0 < c ∧ ∀ t, 0 ≤ t → c ≤ b t ⬝ᵥ b t
  /-- The field direction keeps moving: for some `T`, within every time window of length `T` it
  crosses every plane through the origin. -/
  sweeps : ∃ T, 0 ≤ T ∧ ∀ s, 0 ≤ s → ∀ h : Vec3, ∃ t ∈ Icc s (s + T), b t ⬝ᵥ h = 0

/-- The field of a magnetic dipole along the third axis, on a circular orbit through the poles
with angular rate `n`: `μ (3 (d ⬝ r) r - d)` with `d = (0, 0, 1)` and
`r = (cos (n t), 0, sin (n t))`. The constant `μ` contains the orbit radius. -/
noncomputable def polarDipoleField (μ n t : ℝ) : Vec3 :=
  μ • ((3 * Real.sin (n * t)) • ![Real.cos (n * t), 0, Real.sin (n * t)] - ![0, 0, 1])

end SpaceflightMath

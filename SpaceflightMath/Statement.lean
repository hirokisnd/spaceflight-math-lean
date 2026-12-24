import Mathlib

/-!
# Quaternion attitude control of a rigid spacecraft: definitions

This file contains everything a human has to read in order to know what the theorems in
`SpaceflightMath.AttitudeControl` say.  There are no proofs here.

All vectors are expressed in the body frame.  The attitude error with respect to a fixed target
attitude is the unit quaternion with scalar part `η` and vector part `ε`.
-/

open Matrix Set

namespace SpaceflightMath

/-- Vectors in `ℝ³`, in body coordinates. -/
abbrev Vec3 := Fin 3 → ℝ

/-- `x ⬝ M x > 0` for every nonzero `x`.  (Symmetry is not part of this definition.) -/
def PositiveDefinite (M : Matrix (Fin 3) (Fin 3) ℝ) : Prop :=
  ∀ x : Vec3, x ≠ 0 → 0 < x ⬝ᵥ (M *ᵥ x)

/-- The feedback torque `u = -k ε - D ω`: a spring on the quaternion vector part plus damping on
the angular velocity.  The inertia matrix does not appear in it. -/
def controlTorque (k : ℝ) (D : Matrix (Fin 3) (Fin 3) ℝ) (ε ω : Vec3) : Vec3 :=
  -(k • ε) - D *ᵥ ω

/-- `(ω, η, ε)` is a motion, for all times `t ≥ 0`, of a rigid body with inertia matrix `J`
under the feedback torque `controlTorque k D`. -/
structure IsControlledMotion (J D : Matrix (Fin 3) (Fin 3) ℝ) (k : ℝ)
    (ω : ℝ → Vec3) (η : ℝ → ℝ) (ε : ℝ → Vec3) : Prop where
  /-- Euler's equation `J ω' = -ω × J ω + u`. -/
  euler : ∀ t, 0 ≤ t → ∃ ω' : Vec3, HasDerivWithinAt ω ω' (Ici 0) t ∧
    J *ᵥ ω' = -(ω t ⨯₃ (J *ᵥ ω t)) + controlTorque k D (ε t) (ω t)
  /-- Quaternion kinematics, scalar part: `η' = -½ ε ⬝ ω`. -/
  scalar : ∀ t, 0 ≤ t → HasDerivWithinAt η (-(1 / 2) * (ε t ⬝ᵥ ω t)) (Ici 0) t
  /-- Quaternion kinematics, vector part: `ε' = ½ (η ω + ε × ω)`. -/
  vector : ∀ t, 0 ≤ t →
    HasDerivWithinAt ε ((1 / 2 : ℝ) • (η t • ω t + ε t ⨯₃ ω t)) (Ici 0) t
  /-- At time zero the attitude is a unit quaternion. -/
  unit : η 0 ^ 2 + ε 0 ⬝ᵥ ε 0 = 1

/-- The matrix of `v ↦ x × v`. -/
def skew (x : Vec3) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![0, -x 2, x 1; x 2, 0, -x 0; -x 1, x 0, 0]

/-- The rotation matrix (body to target frame) of the quaternion `(η, ε)`:
`(η² - ε⬝ε) I + 2 ε εᵀ + 2 η [ε]ₓ`. -/
def rotationMatrix (η : ℝ) (ε : Vec3) : Matrix (Fin 3) (Fin 3) ℝ :=
  (η ^ 2 - ε ⬝ᵥ ε) • (1 : Matrix (Fin 3) (Fin 3) ℝ) + (2 : ℝ) • vecMulVec ε ε +
    (2 * η) • skew ε

end SpaceflightMath

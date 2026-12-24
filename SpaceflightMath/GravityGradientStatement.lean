import SpaceflightMath.DetumblingStatement

/-!
# Gravity-gradient attitude motion: definitions

A rigid spacecraft on a circular orbit feels a small torque, because gravity is stronger on the
side that is closer to the planet.  This file, together with `SpaceflightMath.Statement` and the
definition of `bodyField` in `SpaceflightMath.DetumblingStatement`, contains everything a human has
to read in order to know what the theorems in `SpaceflightMath.GravityGradient` say.

The body axes are the principal axes of inertia, with moments of inertia `I₁, I₂, I₃`.
The orbit lies in the plane of the first two inertial axes and has the angular rate `n`.
-/

open Matrix Set

namespace SpaceflightMath

/-- The unit vector from the planet to the spacecraft, in inertial coordinates. -/
noncomputable def orbitRadial (n t : ℝ) : Vec3 := ![Real.cos (n * t), Real.sin (n * t), 0]

/-- The unit normal of the orbit plane, in inertial coordinates. -/
def orbitNormal : Vec3 := ![0, 0, 1]

/-- The gravity-gradient torque `3 n² r × J r` in body coordinates, where `r` is the unit vector
from the planet to the spacecraft in body coordinates. -/
def gravityGradientTorque (J : Matrix (Fin 3) (Fin 3) ℝ) (n : ℝ) (r : Vec3) : Vec3 :=
  (3 * n ^ 2) • (r ⨯₃ (J *ᵥ r))

/-- `(ω, R)` is a motion, for all times `t ≥ 0`, of a rigid body with principal moments of inertia
`I₁, I₂, I₃` on a circular orbit, whose only torque is the gravity-gradient torque.  `ω` is the
angular velocity in body coordinates, `R` the rotation from body to inertial coordinates. -/
structure IsGravityGradientMotion (I₁ I₂ I₃ n : ℝ)
    (ω : ℝ → Vec3) (R : ℝ → Matrix (Fin 3) (Fin 3) ℝ) : Prop where
  /-- Euler's equation `J ω' = -ω × J ω + 3 n² r × J r`. -/
  euler : ∀ t, 0 ≤ t → ∃ ω' : Vec3, HasDerivWithinAt ω ω' (Ici 0) t ∧
    diagonal ![I₁, I₂, I₃] *ᵥ ω' = -(ω t ⨯₃ (diagonal ![I₁, I₂, I₃] *ᵥ ω t)) +
      gravityGradientTorque (diagonal ![I₁, I₂, I₃]) n (bodyField (R t) (orbitRadial n t))
  /-- Attitude kinematics `R' = R [ω]ₓ`, entry by entry. -/
  attitude : ∀ t, 0 ≤ t → ∀ i l,
    HasDerivWithinAt (fun s => R s i l) ((R t * skew (ω t)) i l) (Ici 0) t
  /-- At time zero `R` is orthogonal. -/
  orthogonal : R 0 * (R 0)ᵀ = 1
  /-- At time zero `R` is a rotation, not a reflection. -/
  proper : (R 0).det = 1

/-- The radial direction in body coordinates. -/
noncomputable def bodyRadial (R : ℝ → Matrix (Fin 3) (Fin 3) ℝ) (n t : ℝ) : Vec3 :=
  bodyField (R t) (orbitRadial n t)

/-- The orbit normal in body coordinates. -/
def bodyNormal (R : ℝ → Matrix (Fin 3) (Fin 3) ℝ) (t : ℝ) : Vec3 := bodyField (R t) orbitNormal

/-- The angular velocity relative to the frame that rotates with the orbit, in body
coordinates. -/
def relativeRate (n : ℝ) (ω : ℝ → Vec3) (R : ℝ → Matrix (Fin 3) (Fin 3) ℝ) (t : ℝ) : Vec3 :=
  ω t - n • bodyNormal R t

/-- The excess energy, as a function of the relative angular velocity `w`, the radial direction
`r` and the orbit normal `o` in body coordinates.  It is zero when the first axis is radial, the
third axis is normal to the orbit, and the spacecraft rests in the orbiting frame. -/
noncomputable def excessEnergy (I₁ I₂ I₃ n : ℝ) (w r o : Vec3) : ℝ :=
  1 / 2 * (I₁ * w 0 ^ 2 + I₂ * w 1 ^ 2 + I₃ * w 2 ^ 2) +
    3 / 2 * n ^ 2 * ((I₂ - I₁) * r 1 ^ 2 + (I₃ - I₁) * r 2 ^ 2) +
    1 / 2 * n ^ 2 * ((I₃ - I₁) * o 0 ^ 2 + (I₃ - I₂) * o 1 ^ 2)

end SpaceflightMath

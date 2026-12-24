import SpaceflightMath.DetumblingStatement

/-!
# The dipole field on an inclined circular orbit: definition

This file, together with `SpaceflightMath.DetumblingStatement`, contains everything a human has to
read in order to know what the theorems in `SpaceflightMath.InclinedOrbit` say.
-/

open Matrix

namespace SpaceflightMath

/-- The position on the unit circle of an orbit with inclination `i` at the angle `θ` from the
ascending node: `(cos θ, sin θ cos i, sin θ sin i)`.  The third axis is the dipole axis. -/
noncomputable def orbitDirection (i θ : ℝ) : Vec3 :=
  ![Real.cos θ, Real.sin θ * Real.cos i, Real.sin θ * Real.sin i]

/-- The field `μ (3 (d ⬝ r) r - d)` of a magnetic dipole along the axis `d = (0, 0, 1)`, on a
circular orbit with inclination `i` and angular rate `n`, where `r = orbitDirection i (n t)`.
The constant `μ` contains the orbit radius. -/
noncomputable def dipoleField (μ n i t : ℝ) : Vec3 :=
  let d : Vec3 := ![0, 0, 1]
  let r := orbitDirection i (n * t)
  μ • ((3 * (d ⬝ᵥ r)) • r - d)

end SpaceflightMath

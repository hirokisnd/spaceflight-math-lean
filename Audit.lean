import SpaceflightMath

/-!
Fails to compile if a theorem listed here uses `sorry` or any axiom other than the three standard
ones. Run with `lake env lean Audit.lean`.
-/

/-- info: 'SpaceflightMath.attitude_control_converges' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SpaceflightMath.attitude_control_converges

/-- info: 'SpaceflightMath.exists_controlled_motion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SpaceflightMath.exists_controlled_motion

/-- info: 'SpaceflightMath.IsControlledMotion.energy_antitone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SpaceflightMath.IsControlledMotion.energy_antitone

/-- info: 'SpaceflightMath.IsControlledMotion.unit_forever' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SpaceflightMath.IsControlledMotion.unit_forever

/-- info: 'SpaceflightMath.IsControlledMotion.hasDeriv_rotationMatrix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SpaceflightMath.IsControlledMotion.hasDeriv_rotationMatrix

/-- info: 'SpaceflightMath.rotationMatrix_mul_transpose' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SpaceflightMath.rotationMatrix_mul_transpose

/-- info: 'SpaceflightMath.det_rotationMatrix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SpaceflightMath.det_rotationMatrix

/-- info: 'SpaceflightMath.skew_mulVec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SpaceflightMath.skew_mulVec

/-- info: 'SpaceflightMath.barbalat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SpaceflightMath.barbalat

/-- info: 'SpaceflightMath.exists_global_solution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SpaceflightMath.exists_global_solution

/-- info: 'SpaceflightMath.detumbling_converges' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SpaceflightMath.detumbling_converges

/-- info: 'SpaceflightMath.isSweepingField_polarDipole' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SpaceflightMath.isSweepingField_polarDipole

/-- info: 'SpaceflightMath.detumbling_converges_polar_orbit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SpaceflightMath.detumbling_converges_polar_orbit

/-- info: 'SpaceflightMath.exists_detumbling_motion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SpaceflightMath.exists_detumbling_motion

/-- info: 'SpaceflightMath.IsDetumblingMotion.kinetic_antitone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SpaceflightMath.IsDetumblingMotion.kinetic_antitone

/-- info: 'SpaceflightMath.IsDetumblingMotion.orthogonal_forever' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SpaceflightMath.IsDetumblingMotion.orthogonal_forever

/-- info: 'SpaceflightMath.exists_global_solution_time' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SpaceflightMath.exists_global_solution_time

/-- info: 'SpaceflightMath.detumbling_converges_inclined_orbit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SpaceflightMath.detumbling_converges_inclined_orbit

/-- info: 'SpaceflightMath.exists_detumbling_motion_dipole' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SpaceflightMath.exists_detumbling_motion_dipole

/-- info: 'SpaceflightMath.detumbling_fails_equatorial_orbit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SpaceflightMath.detumbling_fails_equatorial_orbit

/-- info: 'SpaceflightMath.dipoleField_polar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SpaceflightMath.dipoleField_polar

/-- info: 'SpaceflightMath.exists_limit_motion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SpaceflightMath.exists_limit_motion

/-- info: 'SpaceflightMath.no_free_rotation_along_field' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SpaceflightMath.no_free_rotation_along_field

/-- info: 'SpaceflightMath.bdot_residual_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SpaceflightMath.bdot_residual_bound

/-- info: 'SpaceflightMath.bdot_residual_bound_polar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SpaceflightMath.bdot_residual_bound_polar

/-- info: 'SpaceflightMath.bdot_never_stops_polar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SpaceflightMath.bdot_never_stops_polar

/-- info: 'SpaceflightMath.detumbling_exponential' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SpaceflightMath.detumbling_exponential

/-- info: 'SpaceflightMath.exists_bdot_motion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SpaceflightMath.exists_bdot_motion

/-- info: 'SpaceflightMath.exists_bdot_motion_polar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SpaceflightMath.exists_bdot_motion_polar

/-- info: 'SpaceflightMath.sweepsWith_polarDipole' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SpaceflightMath.sweepsWith_polarDipole

/-- info: 'SpaceflightMath.exists_decay' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SpaceflightMath.exists_decay

/-- info: 'SpaceflightMath.exists_global_of_forall_nat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SpaceflightMath.exists_global_of_forall_nat

/-- info: 'SpaceflightMath.bdot_residual_bound_turning' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SpaceflightMath.bdot_residual_bound_turning

/-- info: 'SpaceflightMath.bdot_residual_bound_inclined' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SpaceflightMath.bdot_residual_bound_inclined

/-- info: 'SpaceflightMath.bdot_never_stops_inclined' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SpaceflightMath.bdot_never_stops_inclined

/-- info: 'SpaceflightMath.exists_bdot_motion_dipole' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SpaceflightMath.exists_bdot_motion_dipole

/-- info: 'SpaceflightMath.isTurningField_dipole' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SpaceflightMath.isTurningField_dipole

/-- info: 'SpaceflightMath.exists_fast_decay' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SpaceflightMath.exists_fast_decay

/-- info: 'SpaceflightMath.gravity_gradient_stable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SpaceflightMath.gravity_gradient_stable

/-- info: 'SpaceflightMath.gravity_gradient_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SpaceflightMath.gravity_gradient_bounds

/-- info: 'SpaceflightMath.gravity_gradient_no_flip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SpaceflightMath.gravity_gradient_no_flip

/-- info: 'SpaceflightMath.gravity_gradient_unstable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SpaceflightMath.gravity_gradient_unstable

/-- info: 'SpaceflightMath.exists_gravity_gradient_motion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SpaceflightMath.exists_gravity_gradient_motion

/-- info: 'SpaceflightMath.IsGravityGradientMotion.excess_conserved' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SpaceflightMath.IsGravityGradientMotion.excess_conserved

import SpaceflightMath.AttitudeControl

/-!
# Checks of the sign conventions

These theorems guard against a wrong sign or factor in `SpaceflightMath.Statement`.
They are not used in the convergence proof.
-/

open Matrix Set

namespace SpaceflightMath

/-- `skew x` is the matrix of the cross product with `x`. -/
theorem skew_mulVec (x v : Vec3) : skew x *ᵥ v = x ⨯₃ v := by
  ext i
  fin_cases i <;>
    simp [skew, cross_apply, mulVec, dotProduct, Fin.sum_univ_three] <;> ring

/-- Entries of the rotation matrix. -/
lemma rotationMatrix_apply (η : ℝ) (ε : Vec3) (i l : Fin 3) :
    rotationMatrix η ε i l = (η ^ 2 - (ε 0 * ε 0 + ε 1 * ε 1 + ε 2 * ε 2)) *
      (1 : Matrix (Fin 3) (Fin 3) ℝ) i l + 2 * (ε i * ε l) + 2 * η * skew ε i l := by
  simp only [rotationMatrix, Matrix.add_apply, Matrix.smul_apply, vecMulVec_apply, smul_eq_mul,
    dotProduct, Fin.sum_univ_three]

/-- The rotation matrix of a unit quaternion is orthogonal. -/
theorem rotationMatrix_mul_transpose {η : ℝ} {ε : Vec3} (h : η ^ 2 + ε ⬝ᵥ ε = 1) :
    rotationMatrix η ε * (rotationMatrix η ε)ᵀ = 1 := by
  simp only [dotProduct, Fin.sum_univ_three] at h
  ext i l
  rw [Matrix.mul_apply, Fin.sum_univ_three]
  simp only [transpose_apply, rotationMatrix_apply]
  fin_cases i <;> fin_cases l <;> simp [skew, Matrix.one_apply] <;>
    first
      | (ring; done)
      | linear_combination (η ^ 2 + (ε 0 * ε 0 + ε 1 * ε 1 + ε 2 * ε 2) + 1) * h

/-- The rotation matrix of a unit quaternion has determinant one. -/
theorem det_rotationMatrix {η : ℝ} {ε : Vec3} (h : η ^ 2 + ε ⬝ᵥ ε = 1) :
    (rotationMatrix η ε).det = 1 := by
  simp only [dotProduct, Fin.sum_univ_three] at h
  set n := η ^ 2 + (ε 0 * ε 0 + ε 1 * ε 1 + ε 2 * ε 2) with hn
  have : (rotationMatrix η ε).det = n ^ 3 := by
    rw [hn, det_fin_three]
    simp only [rotationMatrix_apply]
    simp [skew]
    ring
  rw [this, h, one_pow]

/-- The quaternion kinematics used in `IsControlledMotion` say exactly that `ω` is the angular
velocity in body coordinates: `R' = R [ω]ₓ`. -/
theorem IsControlledMotion.hasDeriv_rotationMatrix {J D : Matrix (Fin 3) (Fin 3) ℝ} {k : ℝ}
    {ω : ℝ → Vec3} {η : ℝ → ℝ} {ε : ℝ → Vec3} (h : IsControlledMotion J D k ω η ε)
    {t : ℝ} (ht : 0 ≤ t) (i l : Fin 3) :
    HasDerivWithinAt (fun t => rotationMatrix (η t) (ε t) i l)
      ((rotationMatrix (η t) (ε t) * skew (ω t)) i l) (Ici 0) t := by
  have hs := h.scalar t ht
  have hv := hasDerivWithinAt_pi.1 (h.vector t ht)
  have hskew : HasDerivWithinAt (fun t => skew (ε t) i l)
      (skew ((1 / 2 : ℝ) • (η t • ω t + ε t ⨯₃ ω t)) i l) (Ici 0) t := by
    fin_cases i <;> fin_cases l <;>
      first
        | exact hasDerivWithinAt_const _ _ _
        | exact hv _
        | exact (hv _).neg
  have hd := (((hs.mul hs).sub (hasDerivWithinAt_dot (h.vector t ht) (h.vector t ht))).mul_const
    ((1 : Matrix (Fin 3) (Fin 3) ℝ) i l)).add
    ((((hv i).mul (hv l)).const_mul 2).add ((hs.const_mul 2).mul hskew))
  have hfun : (fun t => rotationMatrix (η t) (ε t) i l) = fun t =>
      (η t * η t - ε t ⬝ᵥ ε t) * (1 : Matrix (Fin 3) (Fin 3) ℝ) i l + (2 * (ε t i * ε t l) +
        2 * η t * skew (ε t) i l) := by
    funext x
    rw [rotationMatrix_apply]
    simp only [dotProduct, Fin.sum_univ_three]
    ring
  rw [hfun]
  refine hd.congr_deriv ?_
  rw [Matrix.mul_apply, Fin.sum_univ_three]
  simp only [rotationMatrix_apply]
  fin_cases i <;> fin_cases l <;>
    simp [skew, Matrix.one_apply, dotProduct, Fin.sum_univ_three, cross_apply, vecHead, vecTail] <;> ring

end SpaceflightMath

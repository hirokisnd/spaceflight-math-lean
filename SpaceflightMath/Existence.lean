import SpaceflightMath.AttitudeControl

/-!
# Existence of the controlled motion for all times

`exists_controlled_motion`: from every initial angular velocity and every initial unit quaternion
there is a motion of the closed loop defined for all `t ≥ 0`.  So the hypothesis of
`attitude_control_converges` is never vacuous.

Method: multiply the vector field by a smooth cutoff `χ`.  The result is bounded and globally
Lipschitz, so solutions exist on every `[0, n]`.  The cutoff only changes the speed along
trajectories, so the energy still decreases and the quaternion norm is still conserved.  Hence the
solution never leaves the region where `χ = 1`.
-/

open Matrix Set Filter Topology Metric
open scoped NNReal

namespace SpaceflightMath

/-- A bounded, time-dependent vector field that is Lipschitz in the state, uniformly in time, and
continuous in time has solutions on `[0, ∞)`. -/
theorem exists_global_solution_time {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {G : ℝ → E → E} {K M : ℝ≥0}
    (hG : ∀ t, LipschitzWith K (G t)) (hc : ∀ x, ContinuousOn (fun t => G t x) (Ici 0))
    (hM : ∀ t x, ‖G t x‖ ≤ M) (x₀ : E) :
    ∃ α : ℝ → E, α 0 = x₀ ∧ ∀ t, 0 ≤ t → HasDerivWithinAt α (G t (α t)) (Ici 0) t := by
  have hloc : ∀ n : ℕ, ∃ α : ℝ → E, α 0 = x₀ ∧
      ∀ t ∈ Icc (0 : ℝ) n, HasDerivWithinAt α (G t (α t)) (Icc 0 (n : ℝ)) t := by
    intro n
    have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) n := ⟨le_rfl, n.cast_nonneg⟩
    have hP : IsPicardLindelof G (⟨0, h0⟩ : Icc (0 : ℝ) n) x₀ (M * n) 0 M K :=
      { lipschitzOnWith := fun t _ => (hG t).lipschitzOnWith
        continuousOn := fun x _ => (hc x).mono Icc_subset_Ici_self
        norm_le := fun t _ x _ => hM t x
        mul_max_le := by simp }
    exact hP.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  choose α hα0 hα using hloc
  -- solutions agree on common intervals
  have hagree : ∀ m n : ℕ, m ≤ n → EqOn (α m) (α n) (Icc 0 (m : ℝ)) := by
    intro m n hmn
    have hmn' : (m : ℝ) ≤ n := by exact_mod_cast hmn
    have key : ∀ p : ℕ, m ≤ p → ∀ t ∈ Ico (0 : ℝ) m,
        HasDerivWithinAt (α p) (G t (α p t)) (Ici t) t := by
      intro p hp t ht
      have hp' : (m : ℝ) ≤ p := by exact_mod_cast hp
      refine (hα p t ⟨ht.1, ht.2.le.trans hp'⟩).mono_of_mem_nhdsWithin ?_
      refine mem_of_superset (Icc_mem_nhdsGE (ht.2.trans_le hp')) (Icc_subset_Icc_left ht.1)
    refine ODE_solution_unique_of_mem_Icc_right (v := G) (s := fun _ => univ) (K := K)
      (fun t _ => (hG t).lipschitzOnWith) ?_ (key m le_rfl) (fun _ _ => mem_univ _) ?_ (key n hmn)
      (fun _ _ => mem_univ _) (by rw [hα0, hα0])
    · exact fun t ht => (hα m t ht).continuousWithinAt
    · exact fun t ht => ((hα n t ⟨ht.1, ht.2.trans hmn'⟩).continuousWithinAt).mono
        (Icc_subset_Icc_right hmn')
  refine ⟨fun t => α ⌈t⌉₊ t, by simp [hα0], fun t ht => ?_⟩
  have hceil : ∀ N : ℕ, ∀ s ∈ Icc (0 : ℝ) N, α ⌈s⌉₊ s = α N s := fun N s hs =>
    hagree _ _ (Nat.ceil_le.2 hs.2) ⟨hs.1, Nat.le_ceil s⟩
  set N := ⌈t⌉₊ + 1 with hN
  have htN : t < N := by
    rw [hN]; push_cast; linarith [Nat.le_ceil t]
  have hmem : Icc (0 : ℝ) N ∈ 𝓝[Ici 0] t := by
    have : Iio (N : ℝ) ∈ 𝓝 t := Iio_mem_nhds htN
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds this] with s h1 h2
    exact ⟨h1, le_of_lt h2⟩
  have hd := (hα N t ⟨ht, htN.le⟩).mono_of_mem_nhdsWithin hmem
  rw [← hceil N t ⟨ht, htN.le⟩] at hd
  refine hd.congr_of_eventuallyEq ?_ (hceil N t ⟨ht, htN.le⟩)
  filter_upwards [hmem] with s hs using hceil N s hs

/-- A bounded, globally Lipschitz autonomous vector field has solutions on `[0, ∞)`. -/
theorem exists_global_solution {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {G : E → E} {K M : ℝ≥0} (hG : LipschitzWith K G) (hM : ∀ x, ‖G x‖ ≤ M)
    (x₀ : E) :
    ∃ α : ℝ → E, α 0 = x₀ ∧ ∀ t, 0 ≤ t → HasDerivWithinAt α (G (α t)) (Ici 0) t :=
  exists_global_solution_time (G := fun _ => G) (fun _ => hG) (fun _ => continuousOn_const)
    (fun _ => hM) x₀

/-- State space: angular velocity, scalar part, vector part. -/
abbrev State := Vec3 × ℝ × Vec3

/-- The closed-loop vector field. -/
noncomputable def closedLoopField (J D : Matrix (Fin 3) (Fin 3) ℝ) (k : ℝ) (x : State) : State :=
  (J⁻¹ *ᵥ (-(x.1 ⨯₃ (J *ᵥ x.1)) + controlTorque k D x.2.2 x.1),
    -(1 / 2) * (x.2.2 ⬝ᵥ x.1),
    (1 / 2 : ℝ) • (x.2.1 • x.1 + x.2.2 ⨯₃ x.1))

lemma contDiff_closedLoopField (J D : Matrix (Fin 3) (Fin 3) ℝ) (k : ℝ) :
    ContDiff ℝ 1 (closedLoopField J D k) := by
  have h1 : ∀ i, ContDiff ℝ 1 fun x : State => x.1 i := fun i => by fun_prop
  have h2 : ∀ i, ContDiff ℝ 1 fun x : State => x.2.2 i := fun i => by fun_prop
  have h3 : ContDiff ℝ 1 fun x : State => x.2.1 := by fun_prop
  refine ContDiff.prodMk (contDiff_pi.2 fun i => ?_) (ContDiff.prodMk ?_ (contDiff_pi.2 fun i => ?_))
  · fin_cases i <;>
    · simp [controlTorque, mulVec, dotProduct, Fin.sum_univ_three, cross_apply]
      fun_prop
  · simp only [dotProduct, Fin.sum_univ_three]
    fun_prop
  · fin_cases i <;>
    · simp [cross_apply, vecHead, vecTail]
      fun_prop

lemma PositiveDefinite.mulVec_inv {J : Matrix (Fin 3) (Fin 3) ℝ} (hJ : PositiveDefinite J)
    (v : Vec3) : J *ᵥ (J⁻¹ *ᵥ v) = v := by
  have hdet : J.det ≠ 0 := by
    intro h0
    obtain ⟨x, hx, hx0⟩ := exists_mulVec_eq_zero_iff.2 h0
    have := hJ x hx
    simp [hx0] at this
  rw [mulVec_mulVec, mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hdet), one_mulVec]

/-- **Existence for all times.** From every initial angular velocity `ω₀` and every initial unit
quaternion `(η₀, ε₀)` there is a controlled motion defined for all `t ≥ 0`. -/
theorem exists_controlled_motion {J D : Matrix (Fin 3) (Fin 3) ℝ} {k : ℝ}
    (hJsymm : J.IsSymm) (hJ : PositiveDefinite J) (hk : 0 < k) (hD : PositiveDefinite D)
    (ω₀ : Vec3) (η₀ : ℝ) (ε₀ : Vec3) (h₀ : η₀ ^ 2 + ε₀ ⬝ᵥ ε₀ = 1) :
    ∃ (ω : ℝ → Vec3) (η : ℝ → ℝ) (ε : ℝ → Vec3),
      IsControlledMotion J D k ω η ε ∧ ω 0 = ω₀ ∧ η 0 = η₀ ∧ ε 0 = ε₀ := by
  obtain ⟨j, hj, hjb⟩ := hJ.exists_lower_bound
  have hdotnn : ∀ x : Vec3, 0 ≤ x ⬝ᵥ x := fun x => by
    simp only [dotProduct, Fin.sum_univ_three]
    nlinarith [mul_self_nonneg (x 0), mul_self_nonneg (x 1), mul_self_nonneg (x 2)]
  set V₀ := energy J k ω₀ η₀ ε₀ with hV₀
  have hVlow : ∀ (w : Vec3) (n : ℝ) (e : Vec3), j / 2 * ‖w‖ ^ 2 ≤ energy J k w n e :=
    fun w n e => by
      have h1 := hjb w
      have h2 : 0 ≤ k * (e ⬝ᵥ e + (1 - n) * (1 - n)) :=
        mul_nonneg hk.le (add_nonneg (hdotnn _) (mul_self_nonneg _))
      simp only [energy]; linarith
  have hV₀nn : 0 ≤ V₀ := le_trans (by positivity) (hVlow ω₀ η₀ ε₀)
  -- radius of the region which motions cannot leave
  set R : ℝ := 2 * V₀ / j + 2 with hR
  have hRpos : 0 < R := by positivity
  let χ : ContDiffBump (0 : State) := ⟨R, R + 1, hRpos, by linarith⟩
  let G : State → State := fun x => χ x • closedLoopField J D k x
  have hGc : ContDiff ℝ 1 G := χ.contDiff.smul (contDiff_closedLoopField J D k)
  have hGs : HasCompactSupport G := χ.hasCompactSupport.smul_right
  obtain ⟨K, hK⟩ := hGc.lipschitzWith_of_hasCompactSupport hGs one_ne_zero
  obtain ⟨M, hM⟩ := hGs.exists_bound_of_continuous hGc.continuous
  have hM' : ∀ x, ‖G x‖ ≤ (⟨|M|, abs_nonneg M⟩ : ℝ≥0) := fun x => (hM x).trans (le_abs_self M)
  obtain ⟨α, hα0, hα⟩ := exists_global_solution hK hM' (ω₀, η₀, ε₀)
  set ω : ℝ → Vec3 := fun t => (α t).1 with hωdef
  set η : ℝ → ℝ := fun t => (α t).2.1 with hηdef
  set ε : ℝ → Vec3 := fun t => (α t).2.2 with hεdef
  have h1 : ∀ t, 0 ≤ t → HasDerivWithinAt ω (χ (α t) • (closedLoopField J D k (α t)).1)
      (Ici 0) t := fun t ht => (hα t ht).fst
  have h2 : ∀ t, 0 ≤ t → HasDerivWithinAt η (χ (α t) * (-(1 / 2) * (ε t ⬝ᵥ ω t)))
      (Ici 0) t := fun t ht => (hα t ht).snd.fst
  have h3 : ∀ t, 0 ≤ t → HasDerivWithinAt ε
      (χ (α t) • ((1 / 2 : ℝ) • (η t • ω t + ε t ⨯₃ ω t))) (Ici 0) t :=
    fun t ht => (hα t ht).snd.snd
  have hE : ∀ t, J *ᵥ (closedLoopField J D k (α t)).1 =
      -(ω t ⨯₃ (J *ᵥ ω t)) + controlTorque k D (ε t) (ω t) := fun t => hJ.mulVec_inv _
  -- the quaternion norm is conserved
  have hunit : ∀ t, 0 ≤ t → η t * η t + ε t ⬝ᵥ ε t = 1 := by
    intro t ht
    have := lipschitz_of_deriv_bound (C := 0) (g' := fun _ => 0)
      (fun t ht => hasDeriv_unit_aux (h2 t ht) (h3 t ht)) (by simp) t ht 0 le_rfl
    simp only [zero_mul, abs_nonpos_iff] at this
    have e1 : η 0 = η₀ := by simp [hηdef, hα0]
    have e2 : ε 0 = ε₀ := by simp [hεdef, hα0]
    rw [e1, e2] at this
    nlinarith
  -- the energy does not increase
  have hen : ∀ t, 0 ≤ t → energy J k (ω t) (η t) (ε t) ≤ V₀ := by
    have hder := fun t ht => hasDeriv_energy_aux (k := k) (D := D) hJsymm (h1 t ht) (hE t)
      (h2 t ht) (h3 t ht)
    have hanti : AntitoneOn (fun t => energy J k (ω t) (η t) (ε t)) (Ici 0) := by
      refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0)
        (fun t ht => (hder t ht).continuousWithinAt)
        (f' := fun t => χ (α t) * -(ω t ⬝ᵥ (D *ᵥ ω t))) ?_ ?_
      · intro t ht
        rw [interior_Ici] at ht ⊢
        exact (hder t (le_of_lt ht)).mono Ioi_subset_Ici_self
      · intro t _
        refine mul_nonpos_of_nonneg_of_nonpos χ.nonneg ?_
        by_cases hz : ω t = 0
        · simp [hz]
        · exact neg_nonpos.2 (hD _ hz).le
    intro t ht
    have := hanti (mem_Ici.2 le_rfl) (mem_Ici.2 ht) ht
    simpa [hωdef, hηdef, hεdef, hα0, hV₀] using this
  -- hence the cutoff is never active
  have hχ : ∀ t, 0 ≤ t → χ (α t) = 1 := by
    intro t ht
    refine χ.one_of_mem_closedBall ?_
    rw [mem_closedBall_zero_iff]
    show ‖α t‖ ≤ R
    have hu := hunit t ht
    have hR2 : 2 ≤ R := by rw [hR]; linarith [show 0 ≤ 2 * V₀ / j by positivity]
    have b1 : ‖ω t‖ ≤ R := by
      have h := (hVlow (ω t) (η t) (ε t)).trans (hen t ht)
      have h' : ‖ω t‖ ^ 2 ≤ 2 * V₀ / j := by rw [le_div_iff₀ hj]; linarith
      rw [hR]; nlinarith [sq_nonneg (‖ω t‖ - 1)]
    have b2 : ‖η t‖ ≤ R := by
      refine le_trans ?_ (one_le_two.trans hR2)
      rw [Real.norm_eq_abs, abs_le]; constructor <;> nlinarith [hdotnn (ε t)]
    have b3 : ‖ε t‖ ≤ R := by
      refine le_trans ?_ (one_le_two.trans hR2)
      rw [pi_norm_le_iff_of_nonneg zero_le_one]
      intro i
      have hi : ε t i * ε t i ≤ ε t ⬝ᵥ ε t :=
        Finset.single_le_sum (f := fun i => ε t i * ε t i)
          (fun i _ => mul_self_nonneg _) (Finset.mem_univ i)
      rw [Real.norm_eq_abs, abs_le]
      constructor <;> nlinarith [mul_self_nonneg (η t)]
    exact max_le b1 (max_le b2 b3)
  refine ⟨ω, η, ε, ⟨fun t ht => ⟨_, ?_, hE t⟩, fun t ht => ?_, fun t ht => ?_, ?_⟩, ?_, ?_, ?_⟩
  · simpa [hχ t ht] using h1 t ht
  · simpa [hχ t ht] using h2 t ht
  · simpa [hχ t ht] using h3 t ht
  · simpa [hηdef, hεdef, hα0] using h₀
  · simp [hωdef, hα0]
  · simp [hηdef, hα0]
  · simp [hεdef, hα0]

end SpaceflightMath

import SpaceflightMath.Bdot
import SpaceflightMath.DetumblingExistence

/-!
# Existence of motions under the B-dot law

`exists_bdot_motion`: from every initial angular velocity and every initial orthogonal matrix
there is a motion under the B-dot law, defined for all `t ≥ 0`.  So the hypotheses of the theorems
in `SpaceflightMath.Bdot` are never vacuous.

The energy can grow under the B-dot law, but at most linearly in time.  So the cutoff method of
`SpaceflightMath.Existence` works on every interval `[0, N]`, and the solutions are glued by
uniqueness.
-/

open Matrix Set Filter Topology Metric
open scoped NNReal

namespace SpaceflightMath

/-- Solutions on all intervals `[0, N]` of an equation that is locally Lipschitz in the state give
a solution on `[0, ∞)`. -/
theorem exists_global_of_forall_nat {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G : ℝ → E → E} {x₀ : E}
    (hlip : ∀ r : ℝ, ∃ K : ℝ≥0, ∀ t, 0 ≤ t → LipschitzOnWith K (G t) (closedBall 0 r))
    (hloc : ∀ n : ℕ, ∃ α : ℝ → E, α 0 = x₀ ∧
      ∀ t ∈ Icc (0 : ℝ) n, HasDerivWithinAt α (G t (α t)) (Icc 0 (n : ℝ)) t) :
    ∃ α : ℝ → E, α 0 = x₀ ∧ ∀ t, 0 ≤ t → HasDerivWithinAt α (G t (α t)) (Ici 0) t := by
  choose α hα0 hα using hloc
  have hbd : ∀ n : ℕ, ∃ r, ∀ t ∈ Icc (0 : ℝ) n, ‖α n t‖ ≤ r := fun n =>
    isCompact_Icc.exists_bound_of_continuousOn fun t ht => (hα n t ht).continuousWithinAt
  choose r hr using hbd
  -- solutions agree on common intervals
  have hagree : ∀ m n : ℕ, m ≤ n → EqOn (α m) (α n) (Icc 0 (m : ℝ)) := by
    intro m n hmn
    have hmn' : (m : ℝ) ≤ n := by exact_mod_cast hmn
    obtain ⟨K, hK⟩ := hlip (max (r m) (r n))
    have key : ∀ p : ℕ, m ≤ p → ∀ t ∈ Ico (0 : ℝ) m,
        HasDerivWithinAt (α p) (G t (α p t)) (Ici t) t := by
      intro p hp t ht
      have hp' : (m : ℝ) ≤ p := by exact_mod_cast hp
      refine (hα p t ⟨ht.1, ht.2.le.trans hp'⟩).mono_of_mem_nhdsWithin ?_
      refine mem_of_superset (Icc_mem_nhdsGE (ht.2.trans_le hp')) (Icc_subset_Icc_left ht.1)
    refine ODE_solution_unique_of_mem_Icc_right (v := G)
      (s := fun _ => closedBall 0 (max (r m) (r n))) (K := K)
      (fun t ht => hK t ht.1) ?_ (key m le_rfl) (fun t ht => ?_) ?_ (key n hmn)
      (fun t ht => ?_) (by rw [hα0, hα0])
    · exact fun t ht => (hα m t ht).continuousWithinAt
    · exact mem_closedBall_zero_iff.2 ((hr m t ⟨ht.1, ht.2.le⟩).trans (le_max_left _ _))
    · exact fun t ht => ((hα n t ⟨ht.1, ht.2.trans hmn'⟩).continuousWithinAt).mono
        (Icc_subset_Icc_right hmn')
    · exact mem_closedBall_zero_iff.2
        ((hr n t ⟨ht.1, ht.2.le.trans hmn'⟩).trans (le_max_right _ _))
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

/-- The closed-loop vector field of the B-dot law, as a function of the inertial field value, its
rate of change, and the state. -/
noncomputable def bdotField (J : Matrix (Fin 3) (Fin 3) ℝ) (k : ℝ)
    (y : (Vec3 × Vec3) × TumbleState) : TumbleState :=
  (J⁻¹ *ᵥ (-(y.2.1 ⨯₃ (J *ᵥ y.2.1)) +
      (k • (y.2.1 ⨯₃ bodyField (Matrix.of y.2.2) y.1.1 - bodyField (Matrix.of y.2.2) y.1.2)) ⨯₃
        bodyField (Matrix.of y.2.2) y.1.1),
    fun i l => (Matrix.of y.2.2 * skew y.2.1) i l)

lemma contDiff_bdotField (J : Matrix (Fin 3) (Fin 3) ℝ) (k : ℝ) :
    ContDiff ℝ 1 (bdotField J k) := by
  have h1 : ∀ i, ContDiff ℝ 1 fun y : (Vec3 × Vec3) × TumbleState => y.1.1 i :=
    fun i => by fun_prop
  have h1' : ∀ i, ContDiff ℝ 1 fun y : (Vec3 × Vec3) × TumbleState => y.1.2 i :=
    fun i => by fun_prop
  have h2 : ∀ i, ContDiff ℝ 1 fun y : (Vec3 × Vec3) × TumbleState => y.2.1 i :=
    fun i => by fun_prop
  have h3 : ∀ i l, ContDiff ℝ 1 fun y : (Vec3 × Vec3) × TumbleState => y.2.2 i l :=
    fun i l => by fun_prop
  have hcross : ∀ {u v : (Vec3 × Vec3) × TumbleState → Vec3},
      (∀ i, ContDiff ℝ 1 fun y => u y i) → (∀ i, ContDiff ℝ 1 fun y => v y i) →
      ∀ i, ContDiff ℝ 1 fun y => (u y ⨯₃ v y) i := by
    intro u v hu hv i
    simp only [cross_apply]
    fin_cases i
    · exact ((hu 1).mul (hv 2)).sub ((hu 2).mul (hv 1))
    · exact ((hu 2).mul (hv 0)).sub ((hu 0).mul (hv 2))
    · exact ((hu 0).mul (hv 1)).sub ((hu 1).mul (hv 0))
  have hmul : ∀ (M : Matrix (Fin 3) (Fin 3) ℝ) {u : (Vec3 × Vec3) × TumbleState → Vec3},
      (∀ i, ContDiff ℝ 1 fun y => u y i) → ∀ i, ContDiff ℝ 1 fun y => (M *ᵥ u y) i := by
    intro M u hu i
    simp only [mulVec, dotProduct]
    exact ContDiff.sum fun l _ => contDiff_const.mul (hu l)
  have hB : ∀ {u : (Vec3 × Vec3) × TumbleState → Vec3}, (∀ i, ContDiff ℝ 1 fun y => u y i) →
      ∀ i, ContDiff ℝ 1 fun y => bodyField (Matrix.of y.2.2) (u y) i := by
    intro u hu i
    simp only [bodyField, mulVec, dotProduct, transpose_apply, of_apply]
    exact ContDiff.sum fun l _ => (h3 l i).mul (hu l)
  refine ContDiff.prodMk (contDiff_pi.2 (hmul _ fun i => ?_))
    (contDiff_pi.2 fun i => contDiff_pi.2 fun l => ?_)
  · have e1 := hcross h2 (hmul J h2) i
    have e2 := hcross (u := fun y => k • (y.2.1 ⨯₃ bodyField (Matrix.of y.2.2) y.1.1 -
        bodyField (Matrix.of y.2.2) y.1.2))
      (fun i => by
        simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
        exact contDiff_const.mul ((hcross h2 (hB h1) i).sub (hB h1' i))) (hB h1) i
    exact e1.neg.add e2
  · simp only [Matrix.mul_apply, of_apply]
    refine ContDiff.sum fun m _ => (h3 i m).mul ?_
    fin_cases m <;> fin_cases l <;>
      first
        | exact contDiff_const
        | exact h2 _
        | exact (h2 _).neg

/-- The vector field multiplied by a cutoff at radius `ρ`. -/
lemma exists_cutoff_bdotField (J : Matrix (Fin 3) (Fin 3) ℝ) (k : ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ (χ : (Vec3 × Vec3) × TumbleState → ℝ) (K M : ℝ≥0),
      (∀ y, 0 ≤ χ y) ∧ (∀ y, χ y ≤ 1) ∧ (∀ y, ‖y‖ ≤ ρ → χ y = 1) ∧
      LipschitzWith K (fun y => χ y • bdotField J k y) ∧ ∀ y, ‖χ y • bdotField J k y‖ ≤ M := by
  let χ : ContDiffBump (0 : (Vec3 × Vec3) × TumbleState) := ⟨ρ, ρ + 1, hρ, by linarith⟩
  have hHc : ContDiff ℝ 1 (fun y => χ y • bdotField J k y) :=
    χ.contDiff.smul (contDiff_bdotField J k)
  have hHs : HasCompactSupport (fun y => χ y • bdotField J k y) :=
    χ.hasCompactSupport.smul_right
  obtain ⟨K, hK⟩ := hHc.lipschitzWith_of_hasCompactSupport hHs one_ne_zero
  obtain ⟨M, hM⟩ := hHs.exists_bound_of_continuous hHc.continuous
  exact ⟨χ, K, ⟨|M|, abs_nonneg M⟩, fun _ => χ.nonneg, fun _ => χ.le_one,
    fun y hy => χ.one_of_mem_closedBall (mem_closedBall_zero_iff.2 hy), hK,
    fun y => (hM y).trans (le_abs_self M)⟩

/-- A solution on `[0, N]`. -/
lemma exists_bdot_solution_Icc {J : Matrix (Fin 3) (Fin 3) ℝ} {k : ℝ} {b b' : ℝ → Vec3}
    (hJsymm : J.IsSymm) (hJ : PositiveDefinite J) (hk : 0 ≤ k)
    (hbc : ContinuousOn b (Ici 0)) (hbc' : ContinuousOn b' (Ici 0)) {M D : ℝ}
    (hM : ∀ t, 0 ≤ t → ‖b t‖ ≤ M) (hD : ∀ t, 0 ≤ t → ‖b' t‖ ≤ D)
    (ω₀ : Vec3) (R₀ : Matrix (Fin 3) (Fin 3) ℝ) (h₀ : R₀ * R₀ᵀ = 1) (N : ℕ) :
    ∃ α : ℝ → TumbleState, α 0 = (ω₀, fun i l => R₀ i l) ∧
      ∀ t ∈ Icc (0 : ℝ) N,
        HasDerivWithinAt α (bdotField J k ((b t, b' t), α t)) (Icc 0 (N : ℝ)) t := by
  obtain ⟨j, hj, hjb⟩ := hJ.exists_lower_bound
  have hVlow : ∀ w : Vec3, j / 2 * ‖w‖ ^ 2 ≤ 1 / 2 * (w ⬝ᵥ (J *ᵥ w)) := fun w => by
    have h1 := hjb w
    linarith
  set V₀ := 1 / 2 * (ω₀ ⬝ᵥ (J *ᵥ ω₀)) with hV₀
  have hV₀nn : 0 ≤ V₀ := le_trans (by positivity) (hVlow ω₀)
  set γ := 3 * k / 2 * D ^ 2 with hγ
  have hγn : 0 ≤ γ := by positivity
  set V := V₀ + γ * N with hV
  have hVn : 0 ≤ V := by positivity
  set ρ : ℝ := 2 * V / j + 2 + |M| + |D| with hρ
  have hq : 0 ≤ 2 * V / j := by positivity
  have hMn := abs_nonneg M
  have hDn := abs_nonneg D
  have hρpos : 0 < ρ := by positivity
  obtain ⟨χ, K, L, hχ0, hχ1, hχ, hK, hL⟩ := exists_cutoff_bdotField J k hρpos
  obtain ⟨α, hα0, hα⟩ := exists_global_solution_time
    (G := fun t x => χ ((b t, b' t), x) • bdotField J k ((b t, b' t), x)) (K := K * 1)
    (M := L) (fun t => hK.comp (LipschitzWith.prodMk_left (b t, b' t)))
    (fun x => hK.continuous.comp_continuousOn ((hbc.prodMk hbc').prodMk continuousOn_const))
    (fun t x => hL _) (ω₀, fun i l => R₀ i l)
  refine ⟨α, hα0, ?_⟩
  set ω : ℝ → Vec3 := fun t => (α t).1 with hωdef
  set R : ℝ → Matrix (Fin 3) (Fin 3) ℝ := fun t => Matrix.of (α t).2 with hRdef
  set c : ℝ → ℝ := fun t => χ ((b t, b' t), α t) with hcdef
  have hω0 : ω 0 = ω₀ := by simp [hωdef, hα0]
  have hR0 : R 0 = R₀ := by ext i l; simp [hRdef, hα0]
  have h1 : ∀ t, 0 ≤ t → HasDerivWithinAt ω (c t • (bdotField J k ((b t, b' t), α t)).1)
      (Ici 0) t := fun t ht => (hα t ht).fst
  have h2 : ∀ t, 0 ≤ t → ∀ i l,
      HasDerivWithinAt (fun s => R s i l) (c t * (R t * skew (ω t)) i l) (Ici 0) t :=
    fun t ht i l => hasDerivWithinAt_pi.1 (hasDerivWithinAt_pi.1 (hα t ht).snd i) l
  have hE : ∀ t, J *ᵥ (bdotField J k ((b t, b' t), α t)).1 = -(ω t ⨯₃ (J *ᵥ ω t)) +
      (k • (ω t ⨯₃ bodyField (R t) (b t) - bodyField (R t) (b' t))) ⨯₃ bodyField (R t) (b t) :=
    fun t => hJ.mulVec_inv _
  have hO : ∀ t, 0 ≤ t → R t * (R t)ᵀ = 1 := fun t ht =>
    orthogonal_of_kinematics h2 (by rw [hR0]; exact h₀) ht
  -- the energy grows at most linearly
  have hen : ∀ t, 0 ≤ t → 1 / 2 * (ω t ⬝ᵥ (J *ᵥ ω t)) ≤ V₀ + γ * t := by
    have hder := fun t ht => (hasDeriv_damped_aux hJsymm (h1 t ht) (hE t)).sub
      (((hasDerivAt_id t).const_mul γ).hasDerivWithinAt (s := Ici 0))
    intro t ht
    have := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0)
      (fun t ht => (hder t ht).continuousWithinAt)
      (fun t ht => by
        rw [interior_Ici] at ht ⊢
        exact (hder t (le_of_lt ht)).mono Ioi_subset_Ici_self)
      (fun t ht => by
        rw [interior_Ici] at ht
        have ht' : 0 ≤ t := le_of_lt ht
        have e1 : bodyField (R t) (b' t) ⬝ᵥ bodyField (R t) (b' t) ≤ 3 * D ^ 2 := by
          have h3 := pow_le_pow_left₀ (norm_nonneg _) (hD t ht') 2
          rw [bodyField_dot_self (hO t ht')]
          refine (le_abs_self _).trans ((abs_dot_le _ _).trans ?_)
          linarith
        have e2 := damped_rate_le hk (x := ω t ⨯₃ bodyField (R t) (b t)) e1
        have e3 : 0 ≤ k / 2 * ((ω t ⨯₃ bodyField (R t) (b t)) ⬝ᵥ
          (ω t ⨯₃ bodyField (R t) (b t))) := mul_nonneg (by linarith) (dot_self_nonneg' _)
        have e4 := mul_le_mul_of_nonneg_left
          (show _ ≤ γ from e2.trans (by rw [hγ]; linarith)) (hχ0 ((b t, b' t), α t))
        have e5 := mul_le_mul_of_nonneg_right (hχ1 ((b t, b' t), α t)) hγn
        linarith)
      (mem_Ici.2 le_rfl) (mem_Ici.2 ht) ht
    simp only [Pi.sub_apply, id, hω0] at this
    linarith
  -- hence the cutoff is not active on `[0, N]`
  have hc1 : ∀ t ∈ Icc (0 : ℝ) N, c t = 1 := by
    intro t ht
    refine hχ _ ?_
    have b0 : ‖b t‖ ≤ ρ := (hM t ht.1).trans ((le_abs_self _).trans (by rw [hρ]; linarith))
    have b0' : ‖b' t‖ ≤ ρ := (hD t ht.1).trans ((le_abs_self _).trans (by rw [hρ]; linarith))
    have b1 : ‖ω t‖ ≤ ρ := by
      have h := (hVlow (ω t)).trans (hen t ht.1)
      have h3 : γ * t ≤ γ * N := mul_le_mul_of_nonneg_left ht.2 hγn
      have h' : ‖ω t‖ ^ 2 ≤ 2 * V / j := by rw [le_div_iff₀ hj, hV]; linarith
      rw [hρ]; nlinarith [sq_nonneg (‖ω t‖ - 1)]
    have b2 : ‖(α t).2‖ ≤ ρ := by
      refine le_trans ?_ (show (1 : ℝ) ≤ ρ by rw [hρ]; linarith)
      rw [pi_norm_le_iff_of_nonneg zero_le_one]
      intro i
      rw [pi_norm_le_iff_of_nonneg zero_le_one]
      exact fun l => entry_le_one (hO t ht.1) i l
    exact max_le (max_le b0 b0') (max_le b1 b2)
  intro t ht
  have h3 := (hα t ht.1).mono (show Icc (0 : ℝ) N ⊆ Ici 0 from fun y hy => hy.1)
  have h4 : χ ((b t, b' t), α t) = 1 := hc1 t ht
  simpa only [h4, one_smul] using h3

/-- **Existence for all times.** From every initial angular velocity `ω₀` and every initial
orthogonal matrix `R₀` there is a motion under the B-dot law defined for all `t ≥ 0`. -/
theorem exists_bdot_motion {J : Matrix (Fin 3) (Fin 3) ℝ} {k : ℝ} {b b' : ℝ → Vec3}
    (hJsymm : J.IsSymm) (hJ : PositiveDefinite J) (hk : 0 ≤ k)
    (hb : ∀ t, 0 ≤ t → HasDerivWithinAt b (b' t) (Ici 0) t) (hbc' : ContinuousOn b' (Ici 0))
    {M D : ℝ} (hM : ∀ t, 0 ≤ t → ‖b t‖ ≤ M) (hD : ∀ t, 0 ≤ t → ‖b' t‖ ≤ D)
    (ω₀ : Vec3) (R₀ : Matrix (Fin 3) (Fin 3) ℝ) (h₀ : R₀ * R₀ᵀ = 1) :
    ∃ (ω : ℝ → Vec3) (R : ℝ → Matrix (Fin 3) (Fin 3) ℝ),
      IsBdotMotion J k b ω R ∧ ω 0 = ω₀ ∧ R 0 = R₀ := by
  -- Lipschitz bound on balls
  have hlip : ∀ r : ℝ, ∃ K : ℝ≥0, ∀ t, 0 ≤ t → LipschitzOnWith K
      (fun x => bdotField J k ((b t, b' t), x)) (closedBall (0 : TumbleState) r) := by
    intro r
    have hρ : 0 < |r| + |M| + |D| + 1 := by positivity
    obtain ⟨χ, K, L, -, -, hχ, hK, -⟩ := exists_cutoff_bdotField J k hρ
    refine ⟨K * 1, fun t ht => ?_⟩
    have h1 := (hK.comp (LipschitzWith.prodMk_left (b t, b' t))).lipschitzOnWith
      (s := closedBall (0 : TumbleState) r)
    have h2 : EqOn (fun x => bdotField J k ((b t, b' t), x))
        ((fun y => χ y • bdotField J k y) ∘ Prod.mk (b t, b' t)) (closedBall 0 r) := by
      intro x hx
      have hx' := mem_closedBall_zero_iff.1 hx
      have e : χ ((b t, b' t), x) = 1 := by
        have hr := le_abs_self r
        have hr' := abs_nonneg r
        have hMa := (hM t ht).trans (le_abs_self M)
        have hDa := (hD t ht).trans (le_abs_self D)
        have hMn := abs_nonneg M
        have hDn := abs_nonneg D
        exact hχ _ (max_le (max_le (by linarith) (by linarith)) (by linarith))
      simp only [Function.comp, e, one_smul]
    intro x hx y hy
    have h3 := h1 hx hy
    rwa [← h2 hx, ← h2 hy] at h3
  obtain ⟨α, hα0, hα⟩ := exists_global_of_forall_nat
    (G := fun t x => bdotField J k ((b t, b' t), x)) hlip
    (exists_bdot_solution_Icc hJsymm hJ hk (fun t ht => (hb t ht).continuousWithinAt) hbc'
      hM hD ω₀ R₀ h₀)
  have h2 : ∀ t, 0 ≤ t → ∀ i l, HasDerivWithinAt (fun s => (Matrix.of (α s).2) i l)
      ((Matrix.of (α t).2 * skew (α t).1) i l) (Ici 0) t :=
    fun t ht i l => hasDerivWithinAt_pi.1 (hasDerivWithinAt_pi.1 (hα t ht).snd i) l
  have hR0 : Matrix.of (α 0).2 = R₀ := by ext i l; simp [hα0]
  refine ⟨fun t => (α t).1, fun t => Matrix.of (α t).2, ⟨fun t ht => ⟨_, _, (hα t ht).fst,
    hasDerivWithinAt_bodyField (ω := fun t => (α t).1) (h2 t ht) (hb t ht), ?_⟩, h2, ?_⟩,
    by simp [hα0], hR0⟩
  · rw [← smul_neg, neg_sub]
    exact hJ.mulVec_inv _
  · show Matrix.of (α 0).2 * (Matrix.of (α 0).2)ᵀ = 1
    rw [hR0]; exact h₀

/-- Motions under the B-dot law on a circular polar orbit in a dipole field. -/
theorem exists_bdot_motion_polar {J : Matrix (Fin 3) (Fin 3) ℝ} {k μ n : ℝ}
    (hJsymm : J.IsSymm) (hJ : PositiveDefinite J) (hk : 0 ≤ k) (hn : 0 < n)
    (ω₀ : Vec3) (R₀ : Matrix (Fin 3) (Fin 3) ℝ) (h₀ : R₀ * R₀ᵀ = 1) :
    ∃ (ω : ℝ → Vec3) (R : ℝ → Matrix (Fin 3) (Fin 3) ℝ),
      IsBdotMotion J k (polarDipoleField μ n) ω R ∧ ω 0 = ω₀ ∧ R 0 = R₀ := by
  have hd : ∀ t, 0 ≤ t → HasDerivWithinAt (polarDipoleField μ n) (polarDipoleRate μ n t)
      (Ici 0) t := fun t _ => (hasDerivAt_polarDipoleField μ n t).hasDerivWithinAt
  have hs := sweepsWith_polarDipole μ hn
  obtain ⟨b', hb'⟩ := hs.rate
  refine exists_bdot_motion hJsymm hJ hk hd ?_ hs.bounded (D := |μ| * (6 * n))
    (fun t ht => ?_) ω₀ R₀ h₀
  · refine Continuous.continuousOn (continuous_pi fun i => ?_)
    unfold polarDipoleRate
    fin_cases i
    · show Continuous fun t => μ * (3 * n * (Real.cos (n * t) * Real.cos (n * t) -
        Real.sin (n * t) * Real.sin (n * t)))
      fun_prop
    · exact continuous_const
    · show Continuous fun t => μ * (6 * n * (Real.sin (n * t) * Real.cos (n * t)))
      fun_prop
  · rw [(uniqueDiffOn_Ici (0 : ℝ) t ht).eq_deriv _ (hd t ht) (hb' t ht).1]
    exact (hb' t ht).2

end SpaceflightMath

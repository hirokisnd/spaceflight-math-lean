import SpaceflightMath.DetumblingExistence

/-!
# Limit motions in a periodic field

`exists_limit_motion`: if the field is periodic, then every detumbling motion has a limit motion.
It solves the same equations, and its energy is constant and equal to the limit of the energy of
the original motion.  This is the compactness step of LaSalle's invariance principle.
-/

open Matrix Set Filter Topology Metric
open scoped NNReal

namespace SpaceflightMath

variable {J : Matrix (Fin 3) (Fin 3) ℝ} {k : ℝ} {b : ℝ → Vec3} {ω : ℝ → Vec3}
  {R : ℝ → Matrix (Fin 3) (Fin 3) ℝ}

/-- A motion as a curve in the state space. -/
def toState (ω : Vec3) (R : Matrix (Fin 3) (Fin 3) ℝ) : TumbleState := (ω, fun i l => R i l)

lemma PositiveDefinite.inv_mulVec {J : Matrix (Fin 3) (Fin 3) ℝ} (hJ : PositiveDefinite J)
    (v : Vec3) : J⁻¹ *ᵥ (J *ᵥ v) = v := by
  have hdet : J.det ≠ 0 := by
    intro h0
    obtain ⟨x, hx, hx0⟩ := exists_mulVec_eq_zero_iff.2 h0
    have := hJ x hx
    simp [hx0] at this
  rw [mulVec_mulVec, nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hdet), one_mulVec]

lemma IsDetumblingMotion.hasDeriv_state (hJ : PositiveDefinite J)
    (h : IsDetumblingMotion J k b ω R) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun t => toState (ω t) (R t))
      (detumblingField J k (b t, toState (ω t) (R t))) (Ici 0) t := by
  obtain ⟨a, ha, hE⟩ := h.euler t ht
  have ha' : a = (detumblingField J k (b t, toState (ω t) (R t))).1 := by
    rw [← hJ.inv_mulVec a, hE]
    rfl
  rw [ha'] at ha
  exact ha.prodMk (hasDerivWithinAt_pi.2 fun i => hasDerivWithinAt_pi.2 fun l =>
    h.attitude t ht i l)

/-- The state stays in a ball which depends only on a bound for the initial energy. -/
lemma IsDetumblingMotion.norm_state_le (h : IsDetumblingMotion J k b ω R) (hJs : J.IsSymm)
    (hk : 0 ≤ k) {j V₀ : ℝ} (hj : 0 < j) (hjb : ∀ x : Vec3, j * ‖x‖ ^ 2 ≤ x ⬝ᵥ (J *ᵥ x))
    (h0 : 1 / 2 * (ω 0 ⬝ᵥ (J *ᵥ ω 0)) ≤ V₀) {t : ℝ} (ht : 0 ≤ t) :
    ‖toState (ω t) (R t)‖ ≤ 2 * V₀ / j + 2 := by
  have h1 := (h.kinetic_antitone hJs hk) (mem_Ici.2 le_rfl) (mem_Ici.2 ht) ht
  have h2 := hjb (ω t)
  have h3 : ‖ω t‖ ^ 2 ≤ 2 * V₀ / j := by
    rw [le_div_iff₀ hj]; simp only at h1; linarith
  have h4 : 0 ≤ 2 * V₀ / j := le_trans (by positivity) h3
  refine max_le ?_ ?_
  · show ‖ω t‖ ≤ _
    nlinarith [sq_nonneg (‖ω t‖ - 1)]
  · refine le_trans ?_ (show (1 : ℝ) ≤ 2 * V₀ / j + 2 by linarith)
    rw [pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    rw [pi_norm_le_iff_of_nonneg zero_le_one]
    exact fun l => entry_le_one (h.orthogonal_forever ht) i l

/-- The closed-loop vector field is Lipschitz on balls. -/
lemma exists_lipschitz_detumblingField (J : Matrix (Fin 3) (Fin 3) ℝ) (k : ℝ) {r : ℝ}
    (hr : 0 < r) : ∃ K, LipschitzOnWith K (detumblingField J k) (closedBall 0 r) := by
  let χ : ContDiffBump (0 : Vec3 × TumbleState) := ⟨r, r + 1, hr, by linarith⟩
  obtain ⟨K, hK⟩ := (χ.contDiff.smul (contDiff_detumblingField J k) :
    ContDiff ℝ 1 fun y => χ y • detumblingField J k y).lipschitzWith_of_hasCompactSupport
      χ.hasCompactSupport.smul_right one_ne_zero
  refine ⟨K, fun x hx y hy => ?_⟩
  have := hK x y
  simpa [χ.one_of_mem_closedBall hx, χ.one_of_mem_closedBall hy] using this

/-- In a periodic field, a motion shifted by a multiple of the period is a motion. -/
lemma IsDetumblingMotion.shift (h : IsDetumblingMotion J k b ω R) {s : ℝ} (hs : 0 ≤ s)
    (hb : ∀ t, 0 ≤ t → b (s + t) = b t) :
    IsDetumblingMotion J k b (fun t => ω (s + t)) (fun t => R (s + t)) := by
  have hsub : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ → E} {f' : E} {t : ℝ},
      HasDerivWithinAt f f' (Ici 0) (s + t) →
        HasDerivWithinAt (fun t => f (s + t)) f' (Ici 0) t := by
    intro E _ _ f f' t hf
    have h2 : HasDerivWithinAt (fun t : ℝ => s + t) 1 (Ici 0) t :=
      ((hasDerivAt_id t).const_add s).hasDerivWithinAt
    have h3 := HasDerivWithinAt.scomp t hf h2 (fun z hz => mem_Ici.2 (add_nonneg hs hz))
    simpa [Function.comp_def] using h3
  refine ⟨fun t ht => ?_, fun t ht i l => ?_, ?_⟩
  · obtain ⟨a, ha, hE⟩ := h.euler (s + t) (add_nonneg hs ht)
    rw [hb t ht] at hE
    exact ⟨a, hsub ha, hE⟩
  · exact hsub (h.attitude (s + t) (add_nonneg hs ht) i l)
  · exact h.orthogonal_forever (by simpa using hs)

/-- Continuous dependence on the initial state, for motions with bounded initial energy. -/
lemma exists_continuous_dependence (hJs : J.IsSymm) (hJ : PositiveDefinite J) (hk : 0 ≤ k)
    {M₀ : ℝ} (hM₀ : ∀ t, 0 ≤ t → ‖b t‖ ≤ M₀) (V₀ : ℝ) :
    ∃ K : ℝ≥0, ∀ {ω₁ ω₂ : ℝ → Vec3} {R₁ R₂ : ℝ → Matrix (Fin 3) (Fin 3) ℝ},
      IsDetumblingMotion J k b ω₁ R₁ → IsDetumblingMotion J k b ω₂ R₂ →
      1 / 2 * (ω₁ 0 ⬝ᵥ (J *ᵥ ω₁ 0)) ≤ V₀ → 1 / 2 * (ω₂ 0 ⬝ᵥ (J *ᵥ ω₂ 0)) ≤ V₀ →
      ∀ t, 0 ≤ t → dist (toState (ω₁ t) (R₁ t)) (toState (ω₂ t) (R₂ t)) ≤
        dist (toState (ω₁ 0) (R₁ 0)) (toState (ω₂ 0) (R₂ 0)) * Real.exp (K * (t - 0)) := by
  obtain ⟨j, hj, hjb⟩ := hJ.exists_lower_bound
  set r : ℝ := 2 * V₀ / j + 2 with hr
  obtain ⟨K, hK⟩ := exists_lipschitz_detumblingField J k (r := max (max r |M₀|) 1)
    (lt_max_of_lt_right one_pos)
  have hv : ∀ t, 0 ≤ t →
      LipschitzOnWith K (fun x => detumblingField J k (b t, x)) (closedBall 0 r) := by
    intro t ht x hx z hz
    have hmem : ∀ x ∈ closedBall (0 : TumbleState) r,
        (b t, x) ∈ closedBall (0 : Vec3 × TumbleState) (max (max r |M₀|) 1) := fun x hx =>
      mem_closedBall_zero_iff.2 ((max_le
        ((hM₀ t ht).trans ((le_abs_self _).trans (le_max_right _ _)))
        ((mem_closedBall_zero_iff.1 hx).trans (le_max_left _ _))).trans (le_max_left _ _))
    refine (hK (hmem x hx) (hmem z hz)).trans (le_of_eq ?_)
    simp [Prod.edist_eq]
  refine ⟨K, fun {ω₁ ω₂ R₁ R₂} h₁ h₂ e₁ e₂ t ht => ?_⟩
  exact dist_le_of_trajectories_ODE_of_mem (a := 0) (b := t)
      (v := fun s x => detumblingField J k (b s, x)) (s := fun _ => closedBall 0 r)
      (fun s hs => hv s hs.1)
      (fun s hs => ((h₁.hasDeriv_state hJ hs.1).continuousWithinAt).mono Icc_subset_Ici_self)
      (fun s hs => (h₁.hasDeriv_state hJ hs.1).mono (Ici_subset_Ici.2 hs.1))
      (fun s hs => mem_closedBall_zero_iff.2 (h₁.norm_state_le hJs hk hj hjb e₁ hs.1))
      (fun s hs => ((h₂.hasDeriv_state hJ hs.1).continuousWithinAt).mono Icc_subset_Ici_self)
      (fun s hs => (h₂.hasDeriv_state hJ hs.1).mono (Ici_subset_Ici.2 hs.1))
      (fun s hs => mem_closedBall_zero_iff.2 (h₂.norm_state_le hJs hk hj hjb e₂ hs.1))
      le_rfl t ⟨ht, le_rfl⟩

/-- The rotational energy of a motion converges. -/
lemma IsDetumblingMotion.exists_energy_limit (h : IsDetumblingMotion J k b ω R) (hJs : J.IsSymm)
    (hJ : PositiveDefinite J) (hk : 0 ≤ k) :
    ∃ L, 0 ≤ L ∧ Tendsto (fun t => 1 / 2 * (ω t ⬝ᵥ (J *ᵥ ω t))) atTop (𝓝 L) := by
  have hanti := h.kinetic_antitone hJs hk
  have hnn : ∀ w : Vec3, 0 ≤ 1 / 2 * (w ⬝ᵥ (J *ᵥ w)) := fun w => by
    by_cases hw : w = 0
    · simp [hw]
    · have := hJ w hw; positivity
  have hanti' : Antitone fun t => 1 / 2 * (ω (max 0 t) ⬝ᵥ (J *ᵥ ω (max 0 t))) := fun s t hst =>
    hanti (mem_Ici.2 (le_max_left _ _)) (mem_Ici.2 (le_max_left _ _)) (max_le_max le_rfl hst)
  have hbdd : BddBelow (range fun t => 1 / 2 * (ω (max 0 t) ⬝ᵥ (J *ᵥ ω (max 0 t)))) :=
    ⟨0, by rintro _ ⟨t, rfl⟩; exact hnn _⟩
  have hL : Tendsto (fun t => 1 / 2 * (ω t ⬝ᵥ (J *ᵥ ω t))) atTop _ :=
    (tendsto_atTop_ciInf hanti' hbdd).congr' (by
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      rw [max_eq_right ht])
  exact ⟨_, ge_of_tendsto' hL fun t => hnn _, hL⟩

theorem exists_limit_motion (hJs : J.IsSymm) (hJ : PositiveDefinite J) (hk : 0 ≤ k)
    (hbc : ContinuousOn b (Ici 0)) {M₀ : ℝ} (hM₀ : ∀ t, 0 ≤ t → ‖b t‖ ≤ M₀) {T : ℝ} (hT : 0 < T)
    (hper : ∀ t, 0 ≤ t → b (t + T) = b t) (h : IsDetumblingMotion J k b ω R) {L : ℝ}
    (hL : Tendsto (fun t => 1 / 2 * (ω t ⬝ᵥ (J *ᵥ ω t))) atTop (𝓝 L)) :
    ∃ (ω' : ℝ → Vec3) (R' : ℝ → Matrix (Fin 3) (Fin 3) ℝ),
      IsDetumblingMotion J k b ω' R' ∧
      ∀ t, 0 ≤ t → 1 / 2 * (ω' t ⬝ᵥ (J *ᵥ ω' t)) = L := by
  obtain ⟨j, hj, hjb⟩ := hJ.exists_lower_bound
  have hec : Continuous fun w : Vec3 => 1 / 2 * (w ⬝ᵥ (J *ᵥ w)) := by
    simp only [dotProduct, mulVec]; fun_prop
  have hanti := h.kinetic_antitone hJs hk
  obtain ⟨V₀, hV₀⟩ : ∃ V₀, V₀ = 1 / 2 * (ω 0 ⬝ᵥ (J *ᵥ ω 0)) := ⟨_, rfl⟩
  have hle : ∀ t, 0 ≤ t → 1 / 2 * (ω t ⬝ᵥ (J *ᵥ ω t)) ≤ V₀ := fun t ht => by
    rw [hV₀]; exact hanti (mem_Ici.2 le_rfl) (mem_Ici.2 ht) ht
  -- a limit of the states at the times `m T`
  have hmT : ∀ m : ℕ, 0 ≤ (m : ℝ) * T := fun m => by positivity
  obtain ⟨y, -, φ, hφ, hy⟩ :=
    (isCompact_closedBall (0 : TumbleState) (2 * V₀ / j + 2)).tendsto_subseq
      (x := fun m : ℕ => toState (ω (m * T)) (R (m * T)))
      (fun m => mem_closedBall_zero_iff.2
        (h.norm_state_le hJs hk hj hjb (hle 0 le_rfl) (hmT m)))
  have hy1 : Tendsto (fun m => ω (φ m * T)) atTop (𝓝 y.1) :=
    (continuous_fst.tendsto y).comp hy
  have hy2 : ∀ i l, Tendsto (fun m => R (φ m * T) i l) atTop (𝓝 (y.2 i l)) := fun i l =>
    tendsto_pi_nhds.1 (tendsto_pi_nhds.1 ((continuous_snd.tendsto y).comp hy) i) l
  have hyO : (Matrix.of y.2) * (Matrix.of y.2)ᵀ = 1 := by
    ext i l
    have h1 : Tendsto (fun m => (R (φ m * T) * (R (φ m * T))ᵀ) i l) atTop
        (𝓝 ((Matrix.of y.2 * (Matrix.of y.2)ᵀ) i l)) := by
      simp only [Matrix.mul_apply, transpose_apply, of_apply]
      exact tendsto_finsetSum _ fun p _ => (hy2 i p).mul (hy2 l p)
    refine tendsto_nhds_unique h1 (tendsto_const_nhds.congr fun m => ?_)
    rw [h.orthogonal_forever (hmT _)]
  -- the motion that starts there
  obtain ⟨ω', R', h', hω'0, hR'0⟩ :=
    exists_detumbling_motion_of_bounded hJs hJ hk hbc hM₀ y.1 (Matrix.of y.2) hyO
  have hV' : 1 / 2 * (ω' 0 ⬝ᵥ (J *ᵥ ω' 0)) ≤ V₀ := by
    rw [hω'0]
    exact le_of_tendsto ((hec.tendsto _).comp hy1) (Eventually.of_forall fun m => hle _ (hmT _))
  have hY0 : toState (ω' 0) (R' 0) = y := by
    rw [hω'0, hR'0]; rfl
  have hbm : ∀ (m : ℕ) t, 0 ≤ t → b (m * T + t) = b t := by
    intro m
    induction m with
    | zero => intro t _; simp
    | succ m ih =>
      intro t ht
      have : ((m + 1 : ℕ) : ℝ) * T + t = (m * T + t) + T := by push_cast; ring
      rw [this, hper _ (add_nonneg (hmT m) ht), ih t ht]
  -- the shifted motions converge to it
  obtain ⟨K, hK⟩ := exists_continuous_dependence hJs hJ hk hM₀ V₀
  refine ⟨ω', R', h', fun t ht => ?_⟩
  have hφT : Tendsto (fun m => (φ m : ℝ) * T + t) atTop atTop :=
    tendsto_atTop_add_const_right _ _
      ((tendsto_natCast_atTop_atTop.comp hφ.tendsto_atTop).atTop_mul_const hT)
  have hdist : ∀ m, dist (ω (φ m * T + t)) (ω' t) ≤
      dist (toState (ω (φ m * T)) (R (φ m * T))) y * Real.exp (K * (t - 0)) := by
    intro m
    have h1 := hK (h.shift (hmT (φ m)) (hbm (φ m))) h'
      (hle _ (by simpa using hmT (φ m))) hV' t ht
    simp only [add_zero, hY0] at h1
    exact (le_max_left _ _).trans h1
  have hlim : Tendsto (fun m => ω (φ m * T + t)) atTop (𝓝 (ω' t)) := by
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (fun _ => dist_nonneg) hdist ?_
    have := (tendsto_iff_dist_tendsto_zero.1 hy).mul_const (Real.exp (K * (t - 0)))
    rw [zero_mul] at this
    exact this
  exact tendsto_nhds_unique ((hec.tendsto _).comp hlim) (hL.comp hφT)

end SpaceflightMath

import SpaceflightMath.FastRotation

/-!
# Uniform decay of fast rotations

`exists_fast_decay`: in a field whose direction changes by a fixed amount in every time window, a
rotation with enough energy loses a fixed fraction of it in every window, for every disturbance
with a given bound.

`exists_decay_of_turning`: hence the angular velocity decays exponentially down to a bound that
does not depend on the initial state.

The proof is by contradiction, with sequences.  `N n` is the square root of the energy, `e n` is
`1 / (n + 1)`, and all estimates are of the form `O(N ^ a * e ^ b)`.
-/

open Matrix Set Filter Topology Asymptotics

namespace SpaceflightMath

/-! ### Calculus of orders of magnitude for vectors -/

section bigO
variable {l : Filter ℕ} {u v : ℕ → Vec3} {f g : ℕ → ℝ}

lemma bigO_cross (hu : u =O[l] f) (hv : v =O[l] g) :
    (fun n => u n ⨯₃ v n) =O[l] fun n => f n * g n := by
  refine IsBigO.trans (IsBigO.of_bound 2 (Eventually.of_forall fun n => ?_))
    (hu.norm_left.mul hv.norm_left)
  rw [Real.norm_of_nonneg (by positivity)]
  linarith [norm_cross_le (u n) (v n)]

lemma bigO_dot (hu : u =O[l] f) (hv : v =O[l] g) :
    (fun n => u n ⬝ᵥ v n) =O[l] fun n => f n * g n := by
  refine IsBigO.trans (IsBigO.of_bound 3 (Eventually.of_forall fun n => ?_))
    (hu.norm_left.mul hv.norm_left)
  rw [Real.norm_eq_abs (u n ⬝ᵥ v n), Real.norm_of_nonneg (by positivity)]
  linarith [abs_dot_le (u n) (v n)]

lemma bigO_of_le {f g : ℕ → ℝ} (h : ∀ᶠ n in l, |f n| ≤ g n) : f =O[l] g :=
  IsBigO.of_bound 1 (h.mono fun n hn => by
    rw [one_mul, Real.norm_eq_abs]; exact hn.trans (le_abs_self _))

lemma bigO_of_norm_le (h : ∀ᶠ n in l, ‖u n‖ ≤ f n) : u =O[l] f :=
  IsBigO.of_bound 1 (h.mono fun n hn => by
    rw [one_mul, Real.norm_eq_abs]; exact hn.trans (le_abs_self _))

/-- Divide an estimate by a quantity that is bounded below. -/
lemma bigO_div {q r : ℕ → ℝ} {c : ℝ} (hc : 0 < c) (hr : ∀ᶠ n in l, 0 < r n)
    (hq : ∀ᶠ n in l, c * r n ≤ q n) (h : (fun n => ‖u n‖ * q n) =O[l] fun n => f n * r n) :
    u =O[l] f := by
  obtain ⟨C, hC⟩ := h.bound
  refine IsBigO.of_bound (C / c) ?_
  filter_upwards [hC, hr, hq] with n h1 h2 h3
  have h4 : 0 ≤ q n := le_trans (by positivity) h3
  rw [Real.norm_of_nonneg (by positivity), norm_mul, Real.norm_of_nonneg h2.le] at h1
  have h5 := mul_le_mul_of_nonneg_left h3 (norm_nonneg (u n))
  have h6 : (‖u n‖ * c) * r n ≤ (C * ‖f n‖) * r n := by linarith
  have h7 := le_of_mul_le_mul_right h6 h2
  rw [div_mul_eq_mul_div, le_div_iff₀ hc]
  exact h7

/-- `cross_transfer` in terms of orders of magnitude. -/
lemma bigO_transfer {w : ℕ → Vec3} {fv fw a a' F : ℕ → ℝ} (hu : u =O[l] f) (hv : v =O[l] fv)
    (hw : w =O[l] fw) (huw : (fun n => u n ⨯₃ w n) =O[l] a)
    (huv : (fun n => u n ⨯₃ v n) =O[l] a') (h1 : ∀ n, |f n * fv n * a n| ≤ F n)
    (h2 : ∀ n, |f n * a' n * fw n| ≤ F n) :
    (fun n => ‖v n ⨯₃ w n‖ * (u n ⬝ᵥ u n)) =O[l] F := by
  have e1 := ((hu.norm_left.mul hv.norm_left).mul huw.norm_left).trans
    (bigO_of_le (Eventually.of_forall h1))
  have e2 := ((hu.norm_left.mul huv.norm_left).mul hw.norm_left).trans
    (bigO_of_le (Eventually.of_forall h2))
  refine IsBigO.trans (IsBigO.of_bound 1 (Eventually.of_forall fun n => ?_))
    ((e1.const_mul_left 3).add (e2.const_mul_left 4))
  have h0 := dot_self_nonneg' (u n)
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), one_mul]
  linarith [cross_transfer (u n) (v n) (w n)]

end bigO

variable {J : Matrix (Fin 3) (Fin 3) ℝ} {k : ℝ} {b : ℝ → Vec3}

/-- A sequence of rotations, faster and faster, that lose less and less of their energy during a
window of length `T + 2`. -/
structure FastSequence (J : Matrix (Fin 3) (Fin 3) ℝ) (k : ℝ) (b : ℝ → Vec3) (G T : ℝ)
    (β ω : ℕ → ℝ → Vec3) (R : ℕ → ℝ → Matrix (Fin 3) (Fin 3) ℝ) (s N e : ℕ → ℝ) : Prop where
  motion : ∀ n, IsDampedMotion J k b (β n) (ω n) (R n)
  disturbance : ∀ n t, 0 ≤ t → β n t ⬝ᵥ β n t ≤ 3 * G ^ 2
  start : ∀ n, 0 ≤ s n
  e_pos : ∀ n, 0 < e n
  e_le : ∀ n, e n ≤ 1
  N_pos : ∀ n, 1 ≤ N n
  N_e : ∀ n, 1 ≤ N n * e n ^ 3
  energy : ∀ n, 1 / 2 * (ω n (s n) ⬝ᵥ (J *ᵥ ω n (s n))) = N n ^ 2
  loss : ∀ n, N n ^ 2 - 1 / 2 * (ω n (s n + (T + 2)) ⬝ᵥ (J *ᵥ ω n (s n + (T + 2)))) ≤
    N n ^ 2 * e n ^ 5
  tendsto : Tendsto e atTop (𝓝 0)

set_option maxHeartbeats 1600000 in
/-- During such a window the initial angular momentum is almost parallel to the field. -/
lemma FastSequence.aligned (hJs : J.IsSymm) (hJ : PositiveDefinite J) (hk : 0 < k)
    {M c D G T : ℝ} (hM : 0 ≤ M) (hc : 0 < c) (hD : 0 ≤ D) (hG : 0 ≤ G) (hT : 0 ≤ T)
    {b' : ℝ → Vec3} (hb' : ∀ t, 0 ≤ t → HasDerivWithinAt b (b' t) (Ici 0) t ∧ ‖b' t‖ ≤ D)
    (hMb : ∀ t, 0 ≤ t → ‖b t‖ ≤ M) (hcb : ∀ t, 0 ≤ t → c ≤ b t ⬝ᵥ b t)
    {β ω : ℕ → ℝ → Vec3} {R : ℕ → ℝ → Matrix (Fin 3) (Fin 3) ℝ} {s N e : ℕ → ℝ}
    (h : FastSequence J k b G T β ω R s N e) {r : ℕ → ℝ} (hr : ∀ n, r n ∈ Icc (s n) (s n + T)) :
    (fun n => b (r n) ⨯₃ (R n (s n) *ᵥ (J *ᵥ ω n (s n)))) =O[atTop] fun n => N n * e n := by
  obtain ⟨j, hj, hjb⟩ := hJ.exists_lower_bound
  obtain ⟨mJ, hmJ, hmJb⟩ := exists_mulVec_bound J
  obtain ⟨K, hK, hfast⟩ := fast_bounds hJs hJ hk hM hG hMb
  have he0 := h.e_pos
  have he1 := h.e_le
  have hN1 := h.N_pos
  have hN0 : ∀ n, 0 < N n := fun n => lt_of_lt_of_le one_pos (hN1 n)
  have hNe := h.N_e
  set En : ℕ → ℝ → ℝ := fun n t => 1 / 2 * (ω n t ⬝ᵥ (J *ᵥ ω n t)) with hEn
  set γ := 3 * k / 2 * G ^ 2 with hγ
  have hγn : 0 ≤ γ := by positivity
  have hs := h.start
  have hgrow : ∀ n {t u}, 0 ≤ t → t ≤ u → En n u ≤ En n t + γ * (u - t) := fun n t u ht htu =>
    (h.motion n).energy_growth hJs hk.le (h.disturbance n) ht htu
  have hE0 : ∀ n, En n (s n) = N n ^ 2 := h.energy
  have hloss : ∀ n, N n ^ 2 - En n (s n + (T + 2)) ≤ N n ^ 2 * e n ^ 5 := h.loss
  -- upper bound for the angular velocity
  set w := Real.sqrt (2 * (1 + γ * (T + 2)) / j) + 1 with hw
  have hw1 : 1 ≤ w := by rw [hw]; linarith [Real.sqrt_nonneg (2 * (1 + γ * (T + 2)) / j)]
  have hω : ∀ n, ∀ t ∈ Icc (s n) (s n + (T + 2)), ‖ω n t‖ ≤ w * N n := by
    intro n t ht
    have h1 := hgrow n (hs n) ht.1
    have h2 := hjb (ω n t)
    have h3 : γ * (t - s n) ≤ γ * (T + 2) := mul_le_mul_of_nonneg_left (by linarith [ht.2]) hγn
    have h4 : 1 ≤ N n ^ 2 := one_le_pow₀ (hN1 n)
    have h5 : γ * (T + 2) ≤ γ * (T + 2) * N n ^ 2 := le_mul_of_one_le_right (by positivity) h4
    have h6 : j * ‖ω n t‖ ^ 2 ≤ 2 * (1 + γ * (T + 2)) * N n ^ 2 := by
      rw [hE0 n] at h1
      have : ω n t ⬝ᵥ (J *ᵥ ω n t) = 2 * En n t := by simp only [hEn]; ring
      rw [this] at h2
      linarith
    have h7 : ‖ω n t‖ ≤ Real.sqrt (2 * (1 + γ * (T + 2)) / j) * N n := by
      refine le_of_sq_le_sq ?_ (by have := hN0 n; positivity)
      rw [mul_pow, Real.sq_sqrt (by positivity), div_mul_eq_mul_div, le_div_iff₀ hj]
      linarith
    refine h7.trans (mul_le_mul_of_nonneg_right ?_ (hN0 n).le)
    rw [hw]; linarith
  -- lower bound for the energy
  have hlow : ∀ᶠ n in atTop, ∀ t ∈ Icc (s n) (s n + (T + 2)), 1 / 2 * N n ^ 2 ≤ En n t := by
    have h0 : Tendsto (fun n => (1 + γ * (T + 2)) * e n) atTop (𝓝 0) := by
      simpa using h.tendsto.const_mul (1 + γ * (T + 2))
    filter_upwards [h0.eventually_le_const (show (0 : ℝ) < 1 / 2 by norm_num)] with n hn t ht
    have h1 := hgrow n ((hs n).trans ht.1) ht.2
    have h2 := hloss n
    have h3 : γ * (s n + (T + 2) - t) ≤ γ * (T + 2) :=
      mul_le_mul_of_nonneg_left (by linarith [ht.1]) hγn
    have h4 : e n ^ 5 ≤ e n := pow_le_of_le_one (he0 n).le (he1 n) (by norm_num)
    have h5 : 1 ≤ N n ^ 2 * e n := by
      have k1 := hNe n
      have k2 : e n ^ 3 ≤ e n := pow_le_of_le_one (he0 n).le (he1 n) (by norm_num)
      have k3 : N n ≤ N n ^ 2 := by nlinarith [hN1 n]
      calc (1 : ℝ) ≤ N n * e n ^ 3 := k1
        _ ≤ N n ^ 2 * e n := by have := he0 n; have := hN0 n; gcongr
    have h6 := mul_le_mul_of_nonneg_left h4 (sq_nonneg (N n))
    have h7 := mul_le_mul_of_nonneg_left h5 (show 0 ≤ γ * (T + 2) by positivity)
    have h8 := mul_le_mul_of_nonneg_left hn (sq_nonneg (N n))
    linarith
  -- the short time and the two times with small dissipation
  set δ : ℕ → ℝ := fun n => e n / N n with hδ
  have hδ0 : ∀ n, 0 < δ n := fun n => div_pos (he0 n) (hN0 n)
  have hδ1 : ∀ n, δ n ≤ 1 := fun n => (div_le_one (hN0 n)).2 ((he1 n).trans (hN1 n))
  have hδN : ∀ n, δ n * N n = e n := fun n => div_mul_cancel₀ _ (hN0 n).ne'
  have hzex := fun n => (h.motion n).exists_small hJs hk (h.disturbance n) (hs n) (hr n).1
    (he0 n) (hδ0 n).le (show r n + e n + δ n ≤ s n + (T + 2) by
      linarith [(hr n).2, he1 n, hδ1 n])
  choose z hz hzx using hzex
  set z' : ℕ → ℝ := fun n => z n + δ n with hz'
  have hzs : ∀ n, z n ∈ Icc (s n) (s n + (T + 2)) := fun n =>
    ⟨(hr n).1.trans (hz n).1.le, by linarith [(hz n).2, (hr n).2, he1 n]⟩
  have hzs' : ∀ n, z' n ∈ Icc (s n) (s n + (T + 2)) := fun n =>
    ⟨(hzs n).1.trans (by simp only [hz']; linarith [hδ0 n]),
      by simp only [hz']; linarith [(hz n).2, (hr n).2, he1 n, hδ1 n]⟩
  have hz0 : ∀ n, 0 ≤ z n := fun n => (hs n).trans (hzs n).1
  have hz0' : ∀ n, 0 ≤ z' n := fun n => (hs n).trans (hzs' n).1
  have hr0 : ∀ n, 0 ≤ r n := fun n => (hs n).trans (hr n).1
  -- the loss including the disturbance
  have hloss' : ∀ n, 1 / 2 * (ω n (s n) ⬝ᵥ (J *ᵥ ω n (s n))) -
      1 / 2 * (ω n (s n + (T + 2)) ⬝ᵥ (J *ᵥ ω n (s n + (T + 2)))) +
      3 * k / 2 * G ^ 2 * (s n + (T + 2) - s n) ≤ (1 + γ * (T + 2)) * (N n ^ 2 * e n ^ 5) := by
    intro n
    have h1 := hloss n
    have h2 : 1 ≤ N n ^ 2 * e n ^ 5 := by
      have k1 := hNe n
      have k2 : (1 : ℝ) ≤ (N n * e n ^ 3) ^ 2 := one_le_pow₀ k1
      have k3 : e n ^ 6 ≤ e n ^ 5 := pow_le_pow_of_le_one (he0 n).le (he1 n) (by norm_num)
      have k4 := mul_le_mul_of_nonneg_left k3 (sq_nonneg (N n))
      nlinarith
    have h3 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ γ * (T + 2) by positivity)
    have h4 := hE0 n
    simp only [hEn] at h1 h4
    rw [h4, add_sub_cancel_left, ← hγ]
    linarith
  set X := 2 / k * (2 * (1 + γ * (T + 2)) + 3 * k * G ^ 2) with hX
  have hXn : 0 ≤ X := by positivity
  have hsmall : ∀ n, ‖ω n (z n) ⨯₃ bodyField (R n (z n)) (b (z n))‖ ^ 2 +
      ‖ω n (z' n) ⨯₃ bodyField (R n (z' n)) (b (z' n))‖ ^ 2 ≤ X * (N n * e n ^ 2) ^ 2 := by
    intro n
    refine (hzx n).trans ?_
    have e1 : X * (N n * e n ^ 2) ^ 2 = 2 / k * ((2 * (1 + γ * (T + 2)) + 3 * k * G ^ 2) *
        (N n * e n ^ 2) ^ 2) := by rw [hX]; ring
    rw [e1]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have h1 : 2 * (1 / 2 * (ω n (s n) ⬝ᵥ (J *ᵥ ω n (s n))) -
        1 / 2 * (ω n (s n + (T + 2)) ⬝ᵥ (J *ᵥ ω n (s n + (T + 2)))) +
        3 * k / 2 * G ^ 2 * (s n + (T + 2) - s n)) / e n ≤
        2 * (1 + γ * (T + 2)) * (N n * e n ^ 2) ^ 2 := by
      rw [div_le_iff₀ (he0 n)]
      have := hloss' n
      calc _ ≤ 2 * ((1 + γ * (T + 2)) * (N n ^ 2 * e n ^ 5)) := by linarith
        _ = _ := by ring
    have h2 : 1 ≤ (N n * e n ^ 2) ^ 2 := by
      refine one_le_pow₀ ((hNe n).trans ?_)
      have := hN0 n
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one (he0 n).le (he1 n) (by norm_num)) this.le
    have h3 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 3 * k * G ^ 2 by positivity)
    linarith
  have hNe2 : ∀ n, 0 ≤ N n * e n ^ 2 := fun n => by
    have := hN0 n; positivity
  have hx1 : ∀ n, ‖ω n (z n) ⨯₃ bodyField (R n (z n)) (b (z n))‖ ≤
      Real.sqrt X * (N n * e n ^ 2) := fun n => by
    refine le_of_sq_le_sq ?_ (mul_nonneg (Real.sqrt_nonneg _) (hNe2 n))
    rw [mul_pow, Real.sq_sqrt hXn]
    linarith [hsmall n, sq_nonneg ‖ω n (z' n) ⨯₃ bodyField (R n (z' n)) (b (z' n))‖]
  have hx2 : ∀ n, ‖ω n (z' n) ⨯₃ bodyField (R n (z' n)) (b (z' n))‖ ≤
      Real.sqrt X * (N n * e n ^ 2) := fun n => by
    refine le_of_sq_le_sq ?_ (mul_nonneg (Real.sqrt_nonneg _) (hNe2 n))
    rw [mul_pow, Real.sq_sqrt hXn]
    linarith [hsmall n, sq_nonneg ‖ω n (z n) ⨯₃ bodyField (R n (z n)) (b (z n))‖]
  -- orders of magnitude
  have hO : ∀ n {t}, 0 ≤ t → R n t * (R n t)ᵀ = 1 := fun n t ht =>
    (h.motion n).orthogonal_forever ht
  have hO' : ∀ n {t}, 0 ≤ t → (R n t)ᵀ * R n t = 1 := fun n t ht => mul_eq_one_comm.1 (hO n ht)
  have hRB : ∀ n {t}, 0 ≤ t → R n t *ᵥ bodyField (R n t) (b t) = b t := fun n t ht => by
    rw [bodyField, mulVec_mulVec, hO n ht, one_mulVec]
  have hRn : ∀ n {t}, 0 ≤ t → ∀ v : Vec3, ‖R n t *ᵥ v‖ ≤ 3 * ‖v‖ := fun n t ht v =>
    norm_mulVec_le_of_entry (entry_le_one (hO n ht)) v
  have hbig : ∀ {u : ℕ → Vec3} {f : ℕ → ℝ} (C : ℝ), (∀ n, ‖u n‖ ≤ C * f n) →
      u =O[atTop] f := fun C hu =>
    (bigO_of_norm_le (Eventually.of_forall hu)).trans
      ((isBigO_refl _ _).const_mul_left C)
  have oω : (fun n => ω n (z n)) =O[atTop] N := hbig w fun n => hω n _ (hzs n)
  have oJω : (fun n => J *ᵥ ω n (z n)) =O[atTop] N := hbig (mJ * w) fun n =>
    (hmJb _).trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hω n _ (hzs n)) hmJ)
  have oΩ : (fun n => R n (z n) *ᵥ ω n (z n)) =O[atTop] N := hbig (3 * w) fun n =>
    (hRn n (hz0 n) _).trans (by linarith [hω n _ (hzs n)])
  have oΩ' : (fun n => R n (z' n) *ᵥ ω n (z' n)) =O[atTop] N := hbig (3 * w) fun n =>
    (hRn n (hz0' n) _).trans (by linarith [hω n _ (hzs' n)])
  have op : (fun n => R n (z n) *ᵥ (J *ᵥ ω n (z n))) =O[atTop] N := hbig (3 * (mJ * w)) fun n =>
    (hRn n (hz0 n) _).trans (by
      have := (hmJb (ω n (z n))).trans (mul_le_mul_of_nonneg_left (hω n _ (hzs n)) hmJ)
      linarith)
  have oB : (fun n => bodyField (R n (z n)) (b (z n))) =O[atTop] fun _ => (1 : ℝ) :=
    hbig (3 * M) fun n => by
      rw [mul_one]
      exact (norm_mulVec_le_of_entry (fun i l => entry_le_one (hO n (hz0 n)) l i) _).trans
        (by linarith [hMb _ (hz0 n)])
  have ob : (fun n => b (z n)) =O[atTop] fun _ => (1 : ℝ) := hbig M fun n => by
    rw [mul_one]; exact hMb _ (hz0 n)
  have obr : (fun n => b (r n)) =O[atTop] fun _ => (1 : ℝ) := hbig M fun n => by
    rw [mul_one]; exact hMb _ (hr0 n)
  have hblip : ∀ {t u}, 0 ≤ t → t ≤ u → ‖b u - b t‖ ≤ D * (u - t) := fun {t u} ht htu => by
    have h1 := (convex_Ici (0 : ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun t (ht : t ∈ Ici (0 : ℝ)) => (hb' t ht).1) (fun t ht => (hb' t ht).2)
      (mem_Ici.2 ht) (mem_Ici.2 (ht.trans htu))
    rwa [Real.norm_of_nonneg (by linarith)] at h1
  have oxω : (fun n => ω n (z n) ⨯₃ bodyField (R n (z n)) (b (z n))) =O[atTop]
      fun n => N n * e n ^ 2 := hbig _ hx1
  -- the field and the inertial angular velocity are almost parallel at both times
  have ouΩ : (fun n => b (z n) ⨯₃ (R n (z n) *ᵥ ω n (z n))) =O[atTop]
      fun n => N n * e n ^ 2 := hbig (2 * Real.sqrt X) fun n => by
    have h1 := norm_cross_mulVec_le (hO' n (hz0 n)) (bodyField (R n (z n)) (b (z n))) (ω n (z n))
    rw [hRB n (hz0 n), ← cross_anticomm (ω n (z n)), norm_neg] at h1
    linarith [hx1 n]
  have ouΩ' : (fun n => b (z n) ⨯₃ (R n (z' n) *ᵥ ω n (z' n))) =O[atTop]
      fun n => N n * e n ^ 2 := by
    have h1 : (fun n => b (z' n) ⨯₃ (R n (z' n) *ᵥ ω n (z' n))) =O[atTop]
        fun n => N n * e n ^ 2 := hbig (2 * Real.sqrt X) fun n => by
      have h1 := norm_cross_mulVec_le (hO' n (hz0' n))
        (bodyField (R n (z' n)) (b (z' n))) (ω n (z' n))
      rw [hRB n (hz0' n), ← cross_anticomm (ω n (z' n)), norm_neg] at h1
      linarith [hx2 n]
    have h2 : (fun n => b (z' n) - b (z n)) =O[atTop] δ := hbig D fun n => by
      have := hblip (hz0 n) (show z n ≤ z' n by simp only [hz']; linarith [hδ0 n])
      simpa only [hz', add_sub_cancel_left] using this
    have h3 := (bigO_cross h2 oΩ').trans (bigO_of_le (g := fun n => N n * e n ^ 2)
      (Eventually.of_forall fun n => by
        rw [hδN, abs_of_pos (he0 n)]
        refine (he1 n).trans ((hNe n).trans ?_)
        exact mul_le_mul_of_nonneg_left
          (pow_le_pow_of_le_one (he0 n).le (he1 n) (by norm_num)) (hN0 n).le))
    refine (h1.sub h3).congr_left fun n => ?_
    simp only [map_sub, LinearMap.sub_apply]
    abel
  have oΩΩ : (fun n => (R n (z n) *ᵥ ω n (z n)) ⨯₃ (R n (z' n) *ᵥ ω n (z' n))) =O[atTop]
      fun n => N n ^ 2 * e n ^ 2 := by
    refine bigO_div (q := fun n => b (z n) ⬝ᵥ b (z n)) (r := fun _ => 1) hc
      (Eventually.of_forall fun _ => one_pos)
      (Eventually.of_forall fun n => by rw [mul_one]; exact hcb _ (hz0 n)) ?_
    refine bigO_transfer ob oΩ oΩ' ouΩ' ouΩ (fun n => ?_) (fun n => ?_)
    · rw [abs_of_nonneg (by have := hN0 n; positivity)]; exact le_of_eq (by ring)
    · rw [abs_of_nonneg (by have := hN0 n; positivity)]; exact le_of_eq (by ring)
  -- short-time bounds
  have hNe1 : ∀ n, 1 ≤ N n * e n := fun n => (hNe n).trans
    (mul_le_mul_of_nonneg_left (pow_le_of_le_one (he0 n).le (he1 n) (by norm_num)) (hN0 n).le)
  have hf := fun n => hfast (h.motion n) (h.disturbance n) (hz0 n) (hδ0 n).le
    (show 1 ≤ w * N n by nlinarith [hN1 n]) (fun t ht => hω n t
      ⟨(hzs n).1.trans ht.1, ht.2.trans (hzs' n).2⟩)
  have hNN : ∀ n, N n * e n ≤ N n ^ 2 * e n ^ 2 := fun n => by
    have h1 := hNe1 n
    nlinarith
  have odp : (fun n => R n (z' n) *ᵥ (J *ᵥ ω n (z' n)) - R n (z n) *ᵥ (J *ᵥ ω n (z n))) =O[atTop]
      e := hbig (K * w) fun n => (hf n).2.1.trans (le_of_eq (by
        rw [← hδN n]; ring))
  have odot : (fun n => (R n (z n) *ᵥ (J *ᵥ ω n (z n))) ⬝ᵥ (R n (z' n) *ᵥ ω n (z' n)) -
      (R n (z n) *ᵥ (J *ᵥ ω n (z n))) ⬝ᵥ (R n (z n) *ᵥ ω n (z n))) =O[atTop]
      fun n => N n ^ 2 * e n ^ 2 := by
    have hdot : ∀ n {t}, 0 ≤ t →
        (R n t *ᵥ (J *ᵥ ω n t)) ⬝ᵥ (R n t *ᵥ ω n t) = ω n t ⬝ᵥ (J *ᵥ ω n t) := fun n t ht => by
      rw [dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, hO' n ht, one_mulVec,
        dotProduct_comm]
    have h1 : (fun n => 1 / 2 * (ω n (z' n) ⬝ᵥ (J *ᵥ ω n (z' n))) -
        1 / 2 * (ω n (z n) ⬝ᵥ (J *ᵥ ω n (z n)))) =O[atTop] fun n => N n ^ 2 * e n ^ 2 := by
      refine (bigO_of_le (Eventually.of_forall fun n => (hf n).2.2)).trans ?_
      refine IsBigO.of_bound (K * w ^ 2) (Eventually.of_forall fun n => ?_)
      have hn := hN0 n
      have hd := hδ0 n
      rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
      calc K * (w * N n) ^ 2 * δ n = K * w ^ 2 * (N n * (δ n * N n)) := by ring
        _ ≤ _ := by rw [hδN n]; exact mul_le_mul_of_nonneg_left (hNN n) (by positivity)
    have h2 := (bigO_dot odp oΩ').trans (bigO_of_le (g := fun n => N n ^ 2 * e n ^ 2)
      (Eventually.of_forall fun n => by
        rw [abs_of_nonneg (mul_nonneg (he0 n).le (hN0 n).le), mul_comm]; exact hNN n))
    refine ((h1.const_mul_left 2).sub h2).congr_left fun n => ?_
    rw [sub_dotProduct, hdot n (hz0' n), hdot n (hz0 n)]
    ring
  have oΔ : (fun n => R n (z' n) *ᵥ ω n (z' n) - R n (z n) *ᵥ ω n (z n)) =O[atTop]
      fun n => N n * e n ^ 2 := by
    refine bigO_div (q := fun n => |(R n (z n) *ᵥ (J *ᵥ ω n (z n))) ⬝ᵥ (R n (z n) *ᵥ ω n (z n))|)
      (r := fun n => N n ^ 2) one_pos (Eventually.of_forall fun n => pow_pos (hN0 n) 2) ?_ ?_
    · filter_upwards [hlow] with n hn
      have h1 := hn (z n) (hzs n)
      have h2 : (R n (z n) *ᵥ (J *ᵥ ω n (z n))) ⬝ᵥ (R n (z n) *ᵥ ω n (z n)) =
          2 * En n (z n) := by
        rw [dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, hO' n (hz0 n), one_mulVec,
          dotProduct_comm]
        simp only [hEn]; ring
      rw [h2]
      exact le_trans (by linarith) (le_abs_self _)
    · have h1 : (fun n => ‖R n (z n) *ᵥ (J *ᵥ ω n (z n))‖ *
          ‖(R n (z n) *ᵥ ω n (z n)) ⨯₃ (R n (z' n) *ᵥ ω n (z' n))‖) =O[atTop]
          fun n => N n * e n ^ 2 * N n ^ 2 :=
        (op.norm_left.mul oΩΩ.norm_left).congr_right fun n => by ring
      have h2 : (fun n => |(R n (z n) *ᵥ (J *ᵥ ω n (z n))) ⬝ᵥ (R n (z' n) *ᵥ ω n (z' n)) -
          (R n (z n) *ᵥ (J *ᵥ ω n (z n))) ⬝ᵥ (R n (z n) *ᵥ ω n (z n))| *
          ‖R n (z n) *ᵥ ω n (z n)‖) =O[atTop] fun n => N n * e n ^ 2 * N n ^ 2 :=
        (odot.norm_left.mul oΩ.norm_left).congr_right fun n => by ring
      refine IsBigO.trans (IsBigO.of_bound 1 (Eventually.of_forall fun n => ?_))
        ((h1.const_mul_left 2).add h2)
      rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), one_mul]
      linarith [sub_transfer (R n (z n) *ᵥ (J *ᵥ ω n (z n))) (R n (z n) *ᵥ ω n (z n))
        (R n (z' n) *ᵥ ω n (z' n))]
  -- the gyroscopic term is small
  have oV : (fun n => R n (z n) *ᵥ (J⁻¹ *ᵥ (ω n (z n) ⨯₃ (J *ᵥ ω n (z n))))) =O[atTop]
      fun n => N n ^ 2 * e n := by
    obtain ⟨C, hC⟩ := oΔ.bound
    refine IsBigO.of_bound (C + K * (w ^ 3 + w)) ?_
    filter_upwards [hC] with n hn
    have hNn := hN0 n
    have hen := he0 n
    rw [Real.norm_of_nonneg (by positivity)] at hn ⊢
    have h1 := (hf n).1
    have h2 := mul_le_mul_of_nonneg_right (h1.trans (add_le_add hn le_rfl)) hNn.le
    have h3 : N n ≤ N n ^ 2 * e n := by nlinarith [hNe1 n]
    have h4 : ‖R n (z n) *ᵥ (J⁻¹ *ᵥ (ω n (z n) ⨯₃ (J *ᵥ ω n (z n))))‖ * e n ≤
        (C * (N n ^ 2 * e n) + K * (w ^ 3 * (N n ^ 2 * e n) + w * N n)) * e n := by
      have e1 : ‖R n (z n) *ᵥ (J⁻¹ *ᵥ (ω n (z n) ⨯₃ (J *ᵥ ω n (z n))))‖ * δ n * N n =
          ‖R n (z n) *ᵥ (J⁻¹ *ᵥ (ω n (z n) ⨯₃ (J *ᵥ ω n (z n))))‖ * e n := by
        rw [mul_assoc, hδN n]
      have e2 : (C * (N n * e n ^ 2) + K * δ n * ((w * N n) ^ 3 * δ n + w * N n)) * N n =
          C * (N n ^ 2 * e n) * e n +
          K * (δ n * N n) * (w ^ 3 * (N n ^ 2 * (δ n * N n)) + w * N n) := by ring
      rw [e1, e2, hδN n] at h2
      linarith
    have h5 := le_of_mul_le_mul_right h4 hen
    have h6 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ K * w by positivity)
    linarith
  have ogy : (fun n => ω n (z n) ⨯₃ (J *ᵥ ω n (z n))) =O[atTop] fun n => N n ^ 2 * e n := by
    refine IsBigO.trans (IsBigO.of_bound (mJ * 3) (Eventually.of_forall fun n => ?_)) oV
    have e1 : ω n (z n) ⨯₃ (J *ᵥ ω n (z n)) = J *ᵥ ((R n (z n))ᵀ *ᵥ
        (R n (z n) *ᵥ (J⁻¹ *ᵥ (ω n (z n) ⨯₃ (J *ᵥ ω n (z n)))))) := by
      rw [mulVec_mulVec _ (R n (z n))ᵀ, hO' n (hz0 n), one_mulVec, hJ.mulVec_inv]
    conv_lhs => rw [e1]
    refine (hmJb _).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (norm_mulVec_le_of_entry
      (fun i l => entry_le_one (hO n (hz0 n)) l i) _) hmJ
  -- so the angular momentum is almost parallel to the field
  have oBJ : (fun n => bodyField (R n (z n)) (b (z n)) ⨯₃ (J *ᵥ ω n (z n))) =O[atTop]
      fun n => N n * e n := by
    refine bigO_div (q := fun n => ω n (z n) ⬝ᵥ ω n (z n)) (r := fun n => N n ^ 2)
      (c := 1 / (3 * mJ + 1)) (by positivity)
      (Eventually.of_forall fun n => pow_pos (hN0 n) 2) ?_ ?_
    · filter_upwards [hlow] with n hn
      have h1 := hn (z n) (hzs n)
      have h2 := (le_abs_self _).trans (abs_dot_le (ω n (z n)) (J *ᵥ ω n (z n)))
      have h3 := mul_le_mul_of_nonneg_left (hmJb (ω n (z n)))
        (show 0 ≤ 3 * ‖ω n (z n)‖ by positivity)
      have h4 := norm_sq_le_dot_self (ω n (z n))
      have h5 := mul_le_mul_of_nonneg_left h4 (show 0 ≤ 3 * mJ by positivity)
      have h6 := dot_self_nonneg' (ω n (z n))
      simp only [hEn] at h1
      rw [one_div_mul_eq_div, div_le_iff₀ (by positivity)]
      nlinarith
    · refine bigO_transfer oω oB oJω ogy oxω (fun n => ?_) (fun n => ?_)
      · rw [abs_of_nonneg (by have := hN0 n; have := he0 n; positivity)]
        exact le_of_eq (by ring)
      · have hNn := hN0 n
        have hen := he0 n
        rw [abs_of_nonneg (by positivity)]
        calc N n * (N n * e n ^ 2) * N n = N n ^ 3 * e n * e n := by ring
          _ ≤ N n ^ 3 * e n * 1 := by have := he1 n; gcongr
          _ = _ := by ring
  have oup : (fun n => b (z n) ⨯₃ (R n (z n) *ᵥ (J *ᵥ ω n (z n)))) =O[atTop]
      fun n => N n * e n := by
    refine IsBigO.trans (IsBigO.of_bound 2 (Eventually.of_forall fun n => ?_)) oBJ
    have h1 := norm_cross_mulVec_le (hO' n (hz0 n)) (bodyField (R n (z n)) (b (z n)))
      (J *ᵥ ω n (z n))
    rwa [hRB n (hz0 n)] at h1
  -- move to the time `r` and to the initial momentum
  have obb : (fun n => b (z n) - b (r n)) =O[atTop] e := hbig D fun n =>
    (hblip (hr0 n) (hz n).1.le).trans
      (mul_le_mul_of_nonneg_left (by linarith [(hz n).2]) hD)
  have odr : (fun n => R n (z n) *ᵥ (J *ᵥ ω n (z n)) - R n (s n) *ᵥ (J *ᵥ ω n (s n))) =O[atTop]
      fun n => N n * e n := by
    refine hbig (18 * M * ((1 + γ * (T + 2)) + (k / 2 + 2 * k * G) * (T + 2))) fun n => ?_
    have hNn := hN0 n
    have hen := he0 n
    have hθ : 0 < 1 / (N n * e n ^ 2) := by positivity
    refine ((h.motion n).momentum_drift hJs hk.le hG hM (h.disturbance n) hMb (hs n) (hzs n).1
      hθ).trans ?_
    rw [mul_assoc (18 * M)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have h1 := hloss' n
    have h2 := hgrow n (hz0 n) (hzs n).2
    simp only [hEn] at h2
    have h3 : 1 / 2 * (ω n (s n) ⬝ᵥ (J *ᵥ ω n (s n))) - 1 / 2 * (ω n (z n) ⬝ᵥ (J *ᵥ ω n (z n))) +
        3 * k / 2 * G ^ 2 * (z n - s n) ≤ (1 + γ * (T + 2)) * (N n ^ 2 * e n ^ 5) := by
      rw [← hγ] at h1 ⊢
      linarith
    have h4 : 1 / (N n * e n ^ 2) * ((1 + γ * (T + 2)) * (N n ^ 2 * e n ^ 5)) =
        (1 + γ * (T + 2)) * (N n * e n ^ 3) := by field_simp
    have h5 : k / (2 * (1 / (N n * e n ^ 2))) = k / 2 * (N n * e n ^ 2) := by field_simp
    have h6 : N n * e n ^ 3 ≤ N n * e n := mul_le_mul_of_nonneg_left
      (pow_le_of_le_one hen.le (he1 n) (by norm_num)) hNn.le
    have h7 : N n * e n ^ 2 ≤ N n * e n := mul_le_mul_of_nonneg_left
      (pow_le_of_le_one hen.le (he1 n) (by norm_num)) hNn.le
    have h8 : z n - s n ≤ T + 2 := by linarith [(hzs n).2]
    have h9 : 0 ≤ z n - s n := by linarith [(hzs n).1]
    have h10 := mul_le_mul_of_nonneg_left h3 hθ.le
    rw [h4] at h10
    rw [h5]
    have h11 : k / 2 * (N n * e n ^ 2) + 2 * k * G ≤ (k / 2 + 2 * k * G) * (N n * e n) := by
      have k1 := mul_le_mul_of_nonneg_left h7 (show 0 ≤ k / 2 by positivity)
      have k2 := mul_le_mul_of_nonneg_left (hNe1 n) (show 0 ≤ 2 * k * G by positivity)
      linarith
    have h12 : (k / 2 * (N n * e n ^ 2) + 2 * k * G) * (z n - s n) ≤
        (k / 2 + 2 * k * G) * (N n * e n) * (T + 2) := by gcongr
    have h13 := mul_le_mul_of_nonneg_left h6 (show 0 ≤ 1 + γ * (T + 2) by positivity)
    linarith
  have h1 : (fun n => (b (z n) - b (r n)) ⨯₃ (R n (z n) *ᵥ (J *ᵥ ω n (z n)))) =O[atTop]
      fun n => N n * e n := (bigO_cross obb op).congr_right fun n => mul_comm _ _
  have h2 := (bigO_cross obr odr).congr_right fun n => one_mul (N n * e n)
  refine ((oup.sub h1).sub h2).congr_left fun n => ?_
  simp only [map_sub, LinearMap.sub_apply]
  abel

/-- **Fast rotations slow down.** If the field direction changes by at least `κ` in every window
of length `T`, a rotation with enough energy loses a fixed fraction of it in every window of
length `T + 2`. -/
theorem exists_fast_decay (hJs : J.IsSymm) (hJ : PositiveDefinite J) (hk : 0 < k)
    {M c D G T κ : ℝ} (hM : 0 ≤ M) (hc : 0 < c) (hD : 0 ≤ D) (hG : 0 ≤ G) (hT : 0 ≤ T)
    (hκ : 0 < κ)
    {b' : ℝ → Vec3} (hb' : ∀ t, 0 ≤ t → HasDerivWithinAt b (b' t) (Ici 0) t ∧ ‖b' t‖ ≤ D)
    (hMb : ∀ t, 0 ≤ t → ‖b t‖ ≤ M) (hcb : ∀ t, 0 ≤ t → c ≤ b t ⬝ᵥ b t)
    (hturn : ∀ s, 0 ≤ s → ∃ t₁ ∈ Icc s (s + T), ∃ t₂ ∈ Icc s (s + T), κ ≤ ‖b t₁ ⨯₃ b t₂‖) :
    ∃ q E₀ : ℝ, 0 < q ∧ q < 1 ∧ 0 ≤ E₀ ∧
      ∀ {β ω : ℝ → Vec3} {R : ℝ → Matrix (Fin 3) (Fin 3) ℝ},
      IsDampedMotion J k b β ω R → (∀ t, 0 ≤ t → β t ⬝ᵥ β t ≤ 3 * G ^ 2) →
      ∀ s, 0 ≤ s → E₀ ≤ 1 / 2 * (ω s ⬝ᵥ (J *ᵥ ω s)) →
        1 / 2 * (ω (s + (T + 2)) ⬝ᵥ (J *ᵥ ω (s + (T + 2)))) ≤
          q * (1 / 2 * (ω s ⬝ᵥ (J *ᵥ ω s))) := by
  by_contra hcon
  push Not at hcon
  set e : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 2) with he
  have he0 : ∀ n, 0 < e n := fun n => by positivity
  have he1 : ∀ n, e n < 1 := fun n => by
    rw [he]; simp only
    rw [div_lt_one (by positivity)]
    linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]
  have hex := fun n : ℕ => hcon (1 - e n ^ 5) ((1 / e n ^ 3) ^ 2)
    (by linarith [pow_lt_one₀ (he0 n).le (he1 n) (show 5 ≠ 0 by norm_num)])
    (by linarith [pow_pos (he0 n) 5]) (by positivity)
  choose β ω R hm hβ s hs hE hlt using hex
  set N : ℕ → ℝ := fun n => Real.sqrt (1 / 2 * (ω n (s n) ⬝ᵥ (J *ᵥ ω n (s n)))) with hN
  have hNl : ∀ n, 1 / e n ^ 3 ≤ N n := fun n => Real.le_sqrt_of_sq_le (hE n)
  have hN2 : ∀ n, N n ^ 2 = 1 / 2 * (ω n (s n) ⬝ᵥ (J *ᵥ ω n (s n))) := fun n =>
    Real.sq_sqrt ((sq_nonneg _).trans (hE n))
  have hNe : ∀ n, 1 ≤ N n * e n ^ 3 := fun n => by
    have h1 := hNl n
    rwa [div_le_iff₀ (pow_pos (he0 n) 3)] at h1
  have hN0 : ∀ n, 0 < N n := fun n =>
    lt_of_lt_of_le (div_pos one_pos (pow_pos (he0 n) 3)) (hNl n)
  have hetend : Tendsto e atTop (𝓝 0) := by
    refine Tendsto.div_atTop tendsto_const_nhds ?_
    exact tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have hseq : FastSequence J k b G T β ω R s N e :=
    { motion := hm
      disturbance := hβ
      start := hs
      e_pos := he0
      e_le := fun n => (he1 n).le
      N_pos := fun n => (hNe n).trans (mul_le_of_le_one_right (hN0 n).le
        (pow_le_one₀ (he0 n).le (he1 n).le))
      N_e := hNe
      energy := fun n => (hN2 n).symm
      loss := fun n => by
        have := hlt n
        rw [← hN2 n] at this
        linarith
      tendsto := hetend }
  choose t₁ ht₁ t₂ ht₂ hκt using fun n => hturn (s n) (hs n)
  have h1 := hseq.aligned hJs hJ hk hM hc hD hG hT hb' hMb hcb ht₁
  have h2 := hseq.aligned hJs hJ hk hM hc hD hG hT hb' hMb hcb ht₂
  set p : ℕ → Vec3 := fun n => R n (s n) *ᵥ (J *ᵥ ω n (s n)) with hp
  have hflip : ∀ {t : ℕ → ℝ}, (fun n => b (t n) ⨯₃ p n) =O[atTop] (fun n => N n * e n) →
      (fun n => p n ⨯₃ b (t n)) =O[atTop] fun n => N n * e n := fun {t} h => by
    refine (h.neg_left).congr_left fun n => cross_anticomm _ _
  obtain ⟨j, hj, hjb⟩ := hJ.exists_lower_bound
  obtain ⟨mJ, hmJ, hmJb⟩ := exists_mulVec_bound J
  -- size of the momentum
  have hO := fun n => (hm n).orthogonal_forever (hs n)
  have hpp : ∀ n, p n ⬝ᵥ p n = (J *ᵥ ω n (s n)) ⬝ᵥ (J *ᵥ ω n (s n)) := fun n => by
    simp only [hp]
    rw [dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, mul_eq_one_comm.1 (hO n),
      one_mulVec]
  have op : p =O[atTop] N := by
    refine IsBigO.of_bound (3 * (mJ * Real.sqrt (2 / j))) (Eventually.of_forall fun n => ?_)
    have h3 : ‖ω n (s n)‖ ≤ Real.sqrt (2 / j) * N n := by
      refine le_of_sq_le_sq ?_ (by have := hN0 n; positivity)
      rw [mul_pow, Real.sq_sqrt (by positivity), hN2 n, div_mul_eq_mul_div, le_div_iff₀ hj]
      linarith [hjb (ω n (s n))]
    rw [Real.norm_of_nonneg (hN0 n).le]
    refine (norm_mulVec_le_of_entry (entry_le_one (hO n)) _).trans ?_
    have h4 := (hmJb (ω n (s n))).trans (mul_le_mul_of_nonneg_left h3 hmJ)
    linarith
  have hplow : ∀ n, 2 * j / 9 * N n ^ 2 ≤ p n ⬝ᵥ p n := fun n => by
    rw [hpp n, hN2 n]
    have h3 := (le_abs_self _).trans (abs_dot_le (ω n (s n)) (J *ᵥ ω n (s n)))
    have h4 := hjb (ω n (s n))
    have h5 := norm_sq_le_dot_self (J *ᵥ ω n (s n))
    set x := ‖ω n (s n)‖
    set y := ‖J *ᵥ ω n (s n)‖
    have hx : 0 ≤ x := norm_nonneg _
    have hy : 0 ≤ y := norm_nonneg _
    set E := ω n (s n) ⬝ᵥ (J *ᵥ ω n (s n))
    have hE0 : 0 ≤ E := le_trans (by positivity) h4
    -- `j x ^ 2 ≤ E ≤ 3 x y` gives `j E ≤ 9 y ^ 2`
    have h6 : j * x ≤ 3 * y := by
      rcases hx.eq_or_lt with h0 | h0
      · rw [← h0]; simpa using hy
      · have : j * x * x ≤ 3 * y * x := by nlinarith
        exact le_of_mul_le_mul_right this h0
    have h7 : j * E ≤ 9 * y ^ 2 := by
      have k1 := mul_le_mul_of_nonneg_left h3 hj.le
      have k2 := mul_le_mul_of_nonneg_right h6 (show 0 ≤ 3 * y by positivity)
      nlinarith
    linarith
  have obd : ∀ {t : ℕ → ℝ}, (∀ n, t n ∈ Icc (s n) (s n + T)) →
      (fun n => b (t n)) =O[atTop] fun _ => (1 : ℝ) := fun {t} ht =>
    IsBigO.of_bound M (Eventually.of_forall fun n => by
      rw [norm_one, mul_one]; exact hMb _ ((hs n).trans (ht n).1))
  have h3 : (fun n => b (t₁ n) ⨯₃ b (t₂ n)) =O[atTop] e := by
    refine bigO_div (q := fun n => p n ⬝ᵥ p n) (r := fun n => N n ^ 2)
      (c := 2 * j / 9) (by positivity) (Eventually.of_forall fun n => pow_pos (hN0 n) 2)
      (Eventually.of_forall hplow) ?_
    refine bigO_transfer op (obd ht₁) (obd ht₂) (hflip h2) (hflip h1) (fun n => ?_) (fun n => ?_)
    · rw [abs_of_nonneg (by have := hN0 n; have := he0 n; positivity)]
      exact le_of_eq (by ring)
    · rw [abs_of_nonneg (by have := hN0 n; have := he0 n; positivity)]
      exact le_of_eq (by ring)
  have h4 : Tendsto (fun n => b (t₁ n) ⨯₃ b (t₂ n)) atTop (𝓝 0) := h3.trans_tendsto hetend
  have h5 := h4.norm
  rw [norm_zero] at h5
  obtain ⟨n, hn⟩ := (h5.eventually_lt_const hκ).exists
  exact absurd (hκt n) (not_le.2 hn)

/-- **Decay to a uniform bound.** In a field whose direction changes in every window, the angular
velocity decays exponentially down to a bound, for every disturbance bounded by `G`.  The
constants do not depend on the motion. -/
theorem exists_decay_of_turning (hJs : J.IsSymm) (hJ : PositiveDefinite J) (hk : 0 < k)
    {M c D G T κ : ℝ} (hM : 0 ≤ M) (hc : 0 < c) (hD : 0 ≤ D) (hG : 0 ≤ G) (hT : 0 ≤ T)
    (hκ : 0 < κ)
    {b' : ℝ → Vec3} (hb' : ∀ t, 0 ≤ t → HasDerivWithinAt b (b' t) (Ici 0) t ∧ ‖b' t‖ ≤ D)
    (hMb : ∀ t, 0 ≤ t → ‖b t‖ ≤ M) (hcb : ∀ t, 0 ≤ t → c ≤ b t ⬝ᵥ b t)
    (hturn : ∀ s, 0 ≤ s → ∃ t₁ ∈ Icc s (s + T), ∃ t₂ ∈ Icc s (s + T), κ ≤ ‖b t₁ ⨯₃ b t₂‖) :
    ∃ C ρ : ℝ, 0 < C ∧ 0 < ρ ∧ ∀ {β ω : ℝ → Vec3} {R : ℝ → Matrix (Fin 3) (Fin 3) ℝ},
      IsDampedMotion J k b β ω R → (∀ t, 0 ≤ t → β t ⬝ᵥ β t ≤ 3 * G ^ 2) →
      ∀ t, 0 ≤ t → ‖ω t‖ ^ 2 ≤ C * (Real.exp (-ρ * t) * ‖ω 0‖ ^ 2 + 1) := by
  obtain ⟨j, hj, hjb⟩ := hJ.exists_lower_bound
  obtain ⟨mJ, hmJ, hmJb⟩ := exists_mulVec_bound J
  obtain ⟨q, E₀, hq0, hq1, hE₀, hq⟩ :=
    exists_fast_decay hJs hJ hk hM hc hD hG hT hκ hb' hMb hcb hturn
  set Λ := T + 2 with hΛ
  have hΛpos : 0 < Λ := by positivity
  set A := E₀ + 3 * k / 2 * G ^ 2 * Λ with hA
  have hAn : 0 ≤ A := by positivity
  have h1q : 0 < 1 - q := by linarith
  refine ⟨2 / j * (q⁻¹ * (3 / 2 * mJ) + (A / (1 - q) + A) + 1), -Real.log q / Λ, by positivity,
    div_pos (neg_pos.2 (Real.log_neg hq0 hq1)) hΛpos, fun {β ω R} hm hβ t ht => ?_⟩
  set E : ℝ → ℝ := fun t => 1 / 2 * (ω t ⬝ᵥ (J *ᵥ ω t)) with hE
  have hlow : ∀ t, j / 2 * ‖ω t‖ ^ 2 ≤ E t := fun t => by
    have := hjb (ω t)
    simp only [hE]; linarith
  have hEn : ∀ t, 0 ≤ E t := fun t => le_trans (by positivity) (hlow t)
  have hgrow : ∀ s, 0 ≤ s → ∀ t ∈ Icc s (s + Λ), E t ≤ E s + 3 * k / 2 * G ^ 2 * Λ :=
    fun s hs t ht => by
      have h1 : E t ≤ E s + 3 * k / 2 * G ^ 2 * (t - s) :=
        hm.energy_growth hJs hk.le hβ hs ht.1
      have h2 : 3 * k / 2 * G ^ 2 * (t - s) ≤ 3 * k / 2 * G ^ 2 * Λ :=
        mul_le_mul_of_nonneg_left (by linarith [ht.2]) (by positivity)
      linarith
  have hall := iterate_windows (f := E) hΛpos hq0 hq1 hAn (hEn 0) (fun s hs => ?_)
    (fun s hs t ht => (hgrow s hs t ht).trans (by rw [hA]; linarith)) ht
  · have h0 : E 0 ≤ 3 / 2 * mJ * ‖ω 0‖ ^ 2 := by
      have h1 := (le_abs_self _).trans (abs_dot_le (ω 0) (J *ᵥ ω 0))
      have h2 := mul_le_mul_of_nonneg_left (hmJb (ω 0)) (show 0 ≤ 3 * ‖ω 0‖ by positivity)
      simp only [hE]; nlinarith
    set Ex := Real.exp (-(-Real.log q / Λ) * t) with hEx
    have hExn : 0 < Ex := Real.exp_pos _
    have h3 : ‖ω t‖ ^ 2 ≤ 2 / j * E t := by
      have := hlow t
      rw [div_mul_eq_mul_div, le_div_iff₀ hj]; linarith
    have h4 := mul_le_mul_of_nonneg_left h0 (show 0 ≤ q⁻¹ * Ex by positivity)
    refine h3.trans ?_
    rw [mul_assoc (2 / j)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have p1 : 0 ≤ (A / (1 - q) + A + 1) * (Ex * ‖ω 0‖ ^ 2) := by positivity
    have p2 : 0 ≤ q⁻¹ * (3 / 2 * mJ) := by positivity
    linarith
  · rcases le_total E₀ (E s) with h | h
    · have h1 : E (s + Λ) ≤ q * E s := hq hm hβ s hs h
      linarith
    · have h1 := hgrow s hs (s + Λ) ⟨by linarith, le_rfl⟩
      have h2 := mul_nonneg hq0.le (hEn s)
      rw [hA]; linarith

end SpaceflightMath

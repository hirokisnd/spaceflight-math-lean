import SpaceflightMath.BdotStatement
import SpaceflightMath.Detumbling

/-!
# Exponential decay of the energy up to a disturbance

Technical core for `SpaceflightMath.Bdot`.  We study the torque `k (ω × B - β) × B` with a bounded
disturbance `β`.  The case `β = 0` is the law `m = k (ω × B)`, the case `β = Rᵀ b'` is the B-dot
law.  Over one time window the energy shrinks by a fixed factor, up to a multiple of the square
of the bound of `β`.  No constant depends on the motion.
-/

open Matrix Set Filter Topology

namespace SpaceflightMath

/-! ### Real inequalities -/

lemma sq_le_of_forall_pos {y Δ K : ℝ} (hK : 0 < K) (hΔ : 0 ≤ Δ)
    (h : ∀ θ : ℝ, 0 < θ → y ≤ θ * Δ + K / θ) (hy : 0 ≤ y) : y ^ 2 ≤ 4 * K * Δ := by
  rcases hy.eq_or_lt with h0 | h0
  · rw [← h0]; simp; positivity
  · have h1 := h (2 * K / y) (by positivity)
    have h2 : K / (2 * K / y) = y / 2 := by field_simp
    rw [h2] at h1
    have h3 : y / 2 ≤ 2 * K * Δ / y := by
      have : 2 * K / y * Δ = 2 * K * Δ / y := by ring
      linarith
    rw [le_div_iff₀ h0] at h3
    nlinarith

/-- If the derivative of `f` is bounded by the derivative of `φ`, so are the increments. -/
lemma abs_sub_le_of_deriv_le {f f' φ φ' : ℝ → ℝ}
    (hf : ∀ t, 0 ≤ t → HasDerivWithinAt f (f' t) (Ici 0) t)
    (hφ : ∀ t, 0 ≤ t → HasDerivWithinAt φ (φ' t) (Ici 0) t)
    (h : ∀ t, 0 ≤ t → |f' t| ≤ φ' t) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    |f t - f s| ≤ φ t - φ s := by
  have mono : ∀ {g g' : ℝ → ℝ}, (∀ t, 0 ≤ t → HasDerivWithinAt g (g' t) (Ici 0) t) →
      (∀ t, 0 ≤ t → 0 ≤ g' t) → g s ≤ g t := by
    intro g g' hg hg'
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
      (fun t ht => (hg t ht).continuousWithinAt) (f' := g') ?_ ?_
      (mem_Ici.2 hs) (mem_Ici.2 (hs.trans hst)) hst
    · intro t ht
      rw [interior_Ici] at ht ⊢
      exact (hg t (le_of_lt ht)).mono Ioi_subset_Ici_self
    · intro t ht
      rw [interior_Ici] at ht
      exact hg' t (le_of_lt ht)
  have h1 := mono (fun t ht => (hφ t ht).sub (hf t ht))
    (fun t ht => by linarith [le_abs_self (f' t), h t ht])
  have h2 := mono (fun t ht => (hφ t ht).add (hf t ht))
    (fun t ht => by linarith [neg_abs_le (f' t), h t ht])
  simp only [Pi.sub_apply, Pi.add_apply] at h1 h2
  rw [abs_le]; constructor <;> linarith

/-- The arithmetic of one window. -/
lemma window_arithmetic {j c k M mJ D δ Λ G e₀ e₁ E w dr ξ : ℝ}
    (hj : 0 < j) (hc : 0 < c) (hk : 0 < k) (hM : 0 ≤ M) (_hmJ : 0 ≤ mJ) (hδ : 0 < δ) (hΛ : 0 < Λ)
    (_hG : 0 ≤ G) (he₀ : 0 ≤ e₀) (hdr : 0 ≤ dr) (_hξ : 0 ≤ ξ)
    (hw2 : j * w ^ 2 = 2 * (e₀ + 3 * k / 2 * G ^ 2 * Λ))
    (hδD : 162 * M * mJ * D * δ ≤ j * c / 2)
    (hΔ : 0 ≤ e₀ - e₁ + 3 * k / 2 * G ^ 2 * Λ)
    (hdr' : ∀ θ : ℝ, 0 < θ → dr ≤ 18 * M * (θ * (e₀ - e₁ + 3 * k / 2 * G ^ 2 * Λ) +
      (k / (2 * θ) + 2 * k * G) * Λ))
    (hξ' : ξ ^ 2 ≤ 2 / k * (e₀ - e₁ + 3 * k / 2 * G ^ 2 * Λ) / δ)
    (hE : c * (2 * E) ≤ 9 * M * w * (3 * M * dr + 9 * D * δ * mJ * w) + 18 * M * mJ * w * ξ)
    (he₁ : e₁ ≤ E + 3 * k / 2 * G ^ 2 * Λ) :
    let A₁ := (4 * (27 * M ^ 2) ^ 2 * (18 * M) ^ 2 * (2 * k * Λ) +
      4 * (18 * M * mJ) ^ 2 / (k * δ)) / (2 * j * c ^ 2)
    let A₂ := 4 * (27 * M ^ 2) ^ 2 * (18 * M) ^ 2 * (2 * k * Λ) ^ 2 / (2 * j * c ^ 2)
    (1 + A₁) * e₁ ≤ (1 / 2 + A₁) * e₀ +
      ((3 / 2 + A₁) * (3 * k / 2 * Λ) + A₂) * G ^ 2 := by
  intro A₁ A₂
  set g := 3 * k / 2 * G ^ 2 * Λ with hg
  set Δ := e₀ - e₁ + g with hΔdef
  have hgn : 0 ≤ g := by positivity
  -- the drift
  have h1 : dr ^ 2 ≤ (18 * M) ^ 2 * (2 * (2 * k * Λ * Δ) + 2 * (2 * k * G * Λ) ^ 2) := by
    rcases hM.eq_or_lt with h0 | h0
    · have := hdr' 1 one_pos
      rw [← h0] at this ⊢
      have : dr = 0 := le_antisymm (by simpa using this) hdr
      rw [this]; simp
    · set y := dr / (18 * M) - 2 * k * G * Λ with hy
      have hy' : ∀ θ : ℝ, 0 < θ → y ≤ θ * Δ + (k * Λ / 2) / θ := by
        intro θ hθ
        have h2 := hdr' θ hθ
        rw [hy, sub_le_iff_le_add, div_le_iff₀ (by positivity)]
        have e : k / (2 * θ) * Λ = (k * Λ / 2) / θ := by field_simp
        calc dr ≤ _ := h2
          _ = (θ * Δ + k / (2 * θ) * Λ + 2 * k * G * Λ) * (18 * M) := by ring
          _ = _ := by rw [e]
      have h3 : dr = 18 * M * (y + 2 * k * G * Λ) := by rw [hy]; field_simp; ring
      rcases le_total 0 y with h4 | h4
      · have h5 := sq_le_of_forall_pos (by positivity) hΔ hy' h4
        rw [h3, mul_pow]
        gcongr
        nlinarith [sq_nonneg (y - 2 * k * G * Λ)]
      · have h6 : 0 ≤ y + 2 * k * G * Λ := by
          rw [hy]; have : 0 ≤ dr / (18 * M) := by positivity
          linarith
        have h7 : (y + 2 * k * G * Λ) ^ 2 ≤ (2 * k * G * Λ) ^ 2 := by
          apply pow_le_pow_left₀ h6; linarith
        have h8 : 0 ≤ 2 * (2 * k * Λ * Δ) := by positivity
        have h9 := sq_nonneg (2 * k * G * Λ)
        rw [h3, mul_pow]
        gcongr
        linarith
  set Q := 27 * M ^ 2 * dr + 18 * M * mJ * ξ with hQ
  have h2 : Q ^ 2 ≤ 2 * (27 * M ^ 2) ^ 2 * dr ^ 2 + 2 * (18 * M * mJ) ^ 2 * ξ ^ 2 := by
    rw [hQ]; nlinarith [sq_nonneg (27 * M ^ 2 * dr - 18 * M * mJ * ξ)]
  -- absorb `w Q`
  have h3 : 2 * (j * c) * (w * Q) ≤ c * j * (c * (e₀ + g)) + 2 * Q ^ 2 := by
    have h4 : c * j * (c * (e₀ + g)) = (c * (j * w)) ^ 2 / 2 := by
      have : (e₀ + g) = j * w ^ 2 / 2 := by linarith
      rw [this]; ring
    rw [h4]
    nlinarith [sq_nonneg (c * (j * w) - 2 * Q)]
  have h5 : j * (81 * M * D * δ * mJ * w ^ 2) ≤ j * (c / 2 * (e₀ + g)) := by
    have h6 := mul_le_mul_of_nonneg_right hδD (add_nonneg he₀ hgn)
    calc j * (81 * M * D * δ * mJ * w ^ 2) = 81 * M * D * δ * mJ * (j * w ^ 2) := by ring
      _ = 162 * M * mJ * D * δ * (e₀ + g) := by rw [hw2]; ring
      _ ≤ _ := by linarith
  have h7 : 2 * j * c ^ 2 * E ≤ j * c ^ 2 * (e₀ + g) + Q ^ 2 := by
    have h8 : c * (2 * E) ≤ w * Q + 81 * M * D * δ * mJ * w ^ 2 := by
      rw [hQ]; linarith
    have h9 := mul_le_mul_of_nonneg_left h8 (show 0 ≤ j * c by positivity)
    have h10 := mul_le_mul_of_nonneg_left h5 hc.le
    linarith
  have h8 : Q ^ 2 ≤ 2 * j * c ^ 2 * (A₁ * Δ + A₂ * G ^ 2) := by
    have e : 2 * j * c ^ 2 * (A₁ * Δ + A₂ * G ^ 2) =
        2 * (27 * M ^ 2) ^ 2 * ((18 * M) ^ 2 * (2 * (2 * k * Λ * Δ) + 2 * (2 * k * G * Λ) ^ 2)) +
        2 * (18 * M * mJ) ^ 2 * (2 / k * Δ / δ) := by
      simp only [A₁, A₂]
      field_simp
      ring
    rw [e]
    refine h2.trans (add_le_add ?_ ?_)
    · exact mul_le_mul_of_nonneg_left h1 (by positivity)
    · exact mul_le_mul_of_nonneg_left hξ' (by positivity)
  have h9 : E ≤ (e₀ + g) / 2 + (A₁ * Δ + A₂ * G ^ 2) := by
    have : 2 * j * c ^ 2 * E ≤ 2 * j * c ^ 2 * ((e₀ + g) / 2 + (A₁ * Δ + A₂ * G ^ 2)) := by
      linarith
    exact le_of_mul_le_mul_left this (by positivity)
  have h10 : g = 3 * k / 2 * Λ * G ^ 2 := by rw [hg]; ring
  have h11 : e₁ ≤ (e₀ + g) / 2 + (A₁ * (e₀ - e₁ + g) + A₂ * G ^ 2) + g := by linarith
  rw [h10] at h11
  linarith

/-- Iteration over windows. -/
lemma iterate_windows {f : ℝ → ℝ} {Λ q a : ℝ} (hΛ : 0 < Λ) (hq0 : 0 < q) (hq1 : q < 1)
    (ha : 0 ≤ a) (hf0 : 0 ≤ f 0) (hstep : ∀ s, 0 ≤ s → f (s + Λ) ≤ q * f s + a)
    (hgrow : ∀ s, 0 ≤ s → ∀ t ∈ Icc s (s + Λ), f t ≤ f s + a) {t : ℝ} (ht : 0 ≤ t) :
    f t ≤ q⁻¹ * Real.exp (-(-Real.log q / Λ) * t) * f 0 + (a / (1 - q) + a) := by
  have h1q : 0 < 1 - q := by linarith
  have hm : ∀ m : ℕ, f (m * Λ) ≤ q ^ m * f 0 + a / (1 - q) := by
    intro m
    induction m with
    | zero => simp; positivity
    | succ m ih =>
      have e : ((m + 1 : ℕ) : ℝ) * Λ = m * Λ + Λ := by push_cast; ring
      rw [e]
      refine (hstep _ (by positivity)).trans ?_
      have h2 := mul_le_mul_of_nonneg_left ih hq0.le
      have h3 : q * (a / (1 - q)) + a = a / (1 - q) := by field_simp; ring
      rw [pow_succ]
      linarith
  set m := ⌊t / Λ⌋₊ with hmdef
  have h4 : (m : ℝ) * Λ ≤ t := by
    have := Nat.floor_le (div_nonneg ht hΛ.le)
    rwa [le_div_iff₀ hΛ] at this
  have h5 : t / Λ < m + 1 := Nat.lt_floor_add_one _
  have h6 : t ≤ m * Λ + Λ := by
    rw [div_lt_iff₀ hΛ] at h5; linarith
  have h7 := hgrow (m * Λ) (by positivity) t ⟨h4, h6⟩
  have h8 : q ^ m ≤ q⁻¹ * Real.exp (-(-Real.log q / Λ) * t) := by
    have hlog : Real.log q < 0 := Real.log_neg hq0 hq1
    have e1 : q ^ m = Real.exp (Real.log q * m) := by
      rw [mul_comm, Real.exp_natCast_mul, Real.exp_log hq0]
    have e2 : q⁻¹ = Real.exp (-Real.log q) := by rw [Real.exp_neg, Real.exp_log hq0]
    rw [e1, e2, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have e3 : -(-Real.log q / Λ) * t = Real.log q * (t / Λ) := by ring
    rw [e3]
    nlinarith
  have h9 := mul_le_mul_of_nonneg_right h8 hf0
  linarith [hm m]

/-! ### Motions with a disturbed damping torque -/

/-- Rigid motion with the torque `k (ω × B - β) × B`, where `β` is a disturbance. -/
structure IsDampedMotion (J : Matrix (Fin 3) (Fin 3) ℝ) (k : ℝ) (b β : ℝ → Vec3)
    (ω : ℝ → Vec3) (R : ℝ → Matrix (Fin 3) (Fin 3) ℝ) : Prop where
  euler : ∀ t, 0 ≤ t → ∃ ω' : Vec3, HasDerivWithinAt ω ω' (Ici 0) t ∧
    J *ᵥ ω' = -(ω t ⨯₃ (J *ᵥ ω t)) +
      (k • (ω t ⨯₃ bodyField (R t) (b t) - β t)) ⨯₃ bodyField (R t) (b t)
  attitude : ∀ t, 0 ≤ t → ∀ i l,
    HasDerivWithinAt (fun s => R s i l) ((R t * skew (ω t)) i l) (Ici 0) t
  orthogonal : R 0 * (R 0)ᵀ = 1

section
variable {J : Matrix (Fin 3) (Fin 3) ℝ} {k : ℝ} {b β : ℝ → Vec3} {ω : ℝ → Vec3}
  {R : ℝ → Matrix (Fin 3) (Fin 3) ℝ}

theorem IsDampedMotion.orthogonal_forever (h : IsDampedMotion J k b β ω R) {t : ℝ}
    (ht : 0 ≤ t) : R t * (R t)ᵀ = 1 :=
  orthogonal_of_kinematics (c := fun _ => 1) (by simpa using h.attitude) h.orthogonal ht

/-- Derivative of the energy when the vector field is run at speed `c`. -/
lemma hasDeriv_damped_aux (hJ : J.IsSymm) {t c : ℝ} {a B v : Vec3} {s : Set ℝ}
    (ha : HasDerivWithinAt ω (c • a) s t)
    (hE : J *ᵥ a = -(ω t ⨯₃ (J *ᵥ ω t)) + (k • (ω t ⨯₃ B - v)) ⨯₃ B) :
    HasDerivWithinAt (fun t => 1 / 2 * (ω t ⬝ᵥ (J *ᵥ ω t)))
      (c * (-k * ((ω t ⨯₃ B) ⬝ᵥ (ω t ⨯₃ B)) + k * (v ⬝ᵥ (ω t ⨯₃ B)))) s t := by
  refine ((hasDerivWithinAt_dot ha (hasDerivWithinAt_mulVec J ha)).const_mul
    (1 / 2)).congr_deriv ?_
  have hsymm : (c • a) ⬝ᵥ (J *ᵥ ω t) = c * (ω t ⬝ᵥ (J *ᵥ a)) := by
    rw [smul_dotProduct, smul_eq_mul, dotProduct_mulVec, ← mulVec_transpose, hJ.eq,
      dotProduct_comm]
  rw [hsymm, mulVec_smul, dotProduct_smul, hE]
  simp [dotProduct, Fin.sum_univ_three, cross_apply, vecHead, vecTail]
  ring

lemma damped_rate_le (hk : 0 ≤ k) {G : ℝ} {x v : Vec3} (hv : v ⬝ᵥ v ≤ 3 * G ^ 2) :
    -k * (x ⬝ᵥ x) + k * (v ⬝ᵥ x) ≤ -(k / 2) * (x ⬝ᵥ x) + 3 * k / 2 * G ^ 2 := by
  have h1 : v ⬝ᵥ x ≤ (x ⬝ᵥ x + v ⬝ᵥ v) / 2 := by
    simp only [dotProduct, Fin.sum_univ_three]
    nlinarith [sq_nonneg (x 0 - v 0), sq_nonneg (x 1 - v 1), sq_nonneg (x 2 - v 2)]
  nlinarith

lemma IsDampedMotion.hasDeriv_energy (h : IsDampedMotion J k b β ω R) (hJ : J.IsSymm) {t : ℝ}
    (ht : 0 ≤ t) :
    HasDerivWithinAt (fun t => 1 / 2 * (ω t ⬝ᵥ (J *ᵥ ω t)))
      (-k * ((ω t ⨯₃ bodyField (R t) (b t)) ⬝ᵥ (ω t ⨯₃ bodyField (R t) (b t))) +
        k * (β t ⬝ᵥ (ω t ⨯₃ bodyField (R t) (b t)))) (Ici 0) t := by
  obtain ⟨a, ha, hE⟩ := h.euler t ht
  simpa using hasDeriv_damped_aux (c := 1) hJ (by simpa using ha) hE

/-- The energy grows at most linearly. -/
lemma IsDampedMotion.energy_growth (h : IsDampedMotion J k b β ω R) (hJ : J.IsSymm) (hk : 0 ≤ k)
    {G : ℝ} (hβ : ∀ t, 0 ≤ t → β t ⬝ᵥ β t ≤ 3 * G ^ 2) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    1 / 2 * (ω t ⬝ᵥ (J *ᵥ ω t)) ≤ 1 / 2 * (ω s ⬝ᵥ (J *ᵥ ω s)) + 3 * k / 2 * G ^ 2 * (t - s) := by
  have hd := fun t (ht : 0 ≤ t) => (h.hasDeriv_energy hJ ht).sub
    (((hasDerivAt_id t).const_mul (3 * k / 2 * G ^ 2)).hasDerivWithinAt (s := Ici 0))
  have := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0)
    (fun t ht => (hd t ht).continuousWithinAt)
    (fun t ht => by
      rw [interior_Ici] at ht ⊢
      exact (hd t (le_of_lt ht)).mono Ioi_subset_Ici_self)
    (fun t ht => by
      rw [interior_Ici] at ht
      have h1 := damped_rate_le hk (x := ω t ⨯₃ bodyField (R t) (b t)) (hβ t (le_of_lt ht))
      have h2 : 0 ≤ k / 2 * ((ω t ⨯₃ bodyField (R t) (b t)) ⬝ᵥ
          (ω t ⨯₃ bodyField (R t) (b t))) :=
        mul_nonneg (by linarith) (dot_self_nonneg' _)
      linarith)
    (mem_Ici.2 hs) (mem_Ici.2 (hs.trans hst)) hst
  simp only [Pi.sub_apply, id] at this
  linarith

/-- Drift of the angular momentum in inertial coordinates. -/
lemma IsDampedMotion.momentum_drift (h : IsDampedMotion J k b β ω R) (hJ : J.IsSymm)
    (hk : 0 ≤ k) {G M : ℝ} (hG : 0 ≤ G) (hM : 0 ≤ M)
    (hβ : ∀ t, 0 ≤ t → β t ⬝ᵥ β t ≤ 3 * G ^ 2)
    (hMb : ∀ t, 0 ≤ t → ‖b t‖ ≤ M) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) {θ : ℝ} (hθ : 0 < θ) :
    ‖R t *ᵥ (J *ᵥ ω t) - R s *ᵥ (J *ᵥ ω s)‖ ≤
      18 * M * (θ * (1 / 2 * (ω s ⬝ᵥ (J *ᵥ ω s)) - 1 / 2 * (ω t ⬝ᵥ (J *ᵥ ω t)) +
        3 * k / 2 * G ^ 2 * (t - s)) + (k / (2 * θ) + 2 * k * G) * (t - s)) := by
  have hO := fun t (ht : 0 ≤ t) => h.orthogonal_forever ht
  choose! a ha hE using h.euler
  have hfin : 0 ≤ 18 * M * (θ * (1 / 2 * (ω s ⬝ᵥ (J *ᵥ ω s)) - 1 / 2 * (ω t ⬝ᵥ (J *ᵥ ω t)) +
        3 * k / 2 * G ^ 2 * (t - s)) + (k / (2 * θ) + 2 * k * G) * (t - s)) := by
    have h1 := h.energy_growth hJ hk hβ hs hst
    have h2 : 0 ≤ t - s := sub_nonneg.2 hst
    have h3 : 0 ≤ 1 / 2 * (ω s ⬝ᵥ (J *ᵥ ω s)) - 1 / 2 * (ω t ⬝ᵥ (J *ᵥ ω t)) +
        3 * k / 2 * G ^ 2 * (t - s) := by linarith
    positivity
  rw [pi_norm_le_iff_of_nonneg hfin]
  intro l
  have hφ : ∀ t, 0 ≤ t → HasDerivWithinAt
      (fun t => 18 * M * (-θ * (1 / 2 * (ω t ⬝ᵥ (J *ᵥ ω t))) +
        (θ * (3 * k / 2 * G ^ 2) + (k / (2 * θ) + 2 * k * G)) * t))
      (18 * M * (-θ * (-k * ((ω t ⨯₃ bodyField (R t) (b t)) ⬝ᵥ (ω t ⨯₃ bodyField (R t) (b t))) +
        k * (β t ⬝ᵥ (ω t ⨯₃ bodyField (R t) (b t)))) +
        (θ * (3 * k / 2 * G ^ 2) + (k / (2 * θ) + 2 * k * G)))) (Ici 0) t := by
    intro t ht
    have h1 := (((h.hasDeriv_energy hJ ht).const_mul (-θ)).add
      (((hasDerivAt_id t).const_mul
        (θ * (3 * k / 2 * G ^ 2) + (k / (2 * θ) + 2 * k * G))).hasDerivWithinAt
          (s := Ici 0))).const_mul (18 * M)
    simpa using h1
  have hp : ∀ t, 0 ≤ t → HasDerivWithinAt (fun t => (R t *ᵥ (J *ᵥ ω t)) l)
      ((R t *ᵥ ((k • (ω t ⨯₃ bodyField (R t) (b t) - β t)) ⨯₃ bodyField (R t) (b t))) l)
      (Ici 0) t := by
    intro t ht
    refine (hasDerivWithinAt_pi.1 (hasDerivWithinAt_matrix_mulVec (h.attitude t ht)
      (hasDerivWithinAt_mulVec J (ha t ht))) l).congr_deriv ?_
    rw [hE t ht, ← mulVec_mulVec, skew_mulVec, ← mulVec_add]
    congr 2
    abel
  have key := abs_sub_le_of_deriv_le hp hφ (fun t ht => ?_) hs hst
  · rw [Real.norm_eq_abs, Pi.sub_apply]
    refine key.trans (le_of_eq ?_)
    ring
  · set B := bodyField (R t) (b t) with hB
    set x := ω t ⨯₃ B with hx
    have hBn : ‖B‖ ≤ 3 * M := (norm_mulVec_le_of_entry
      (fun i l => entry_le_one (hO t ht) l i) _).trans (by have := hMb t ht; gcongr)
    have hβn : ‖β t‖ ≤ 2 * G := by
      have h1 := (norm_sq_le_dot_self (β t)).trans (hβ t ht)
      exact le_of_sq_le_sq (by nlinarith [sq_nonneg G]) (by positivity)
    have hτ : ‖(k • (x - β t)) ⨯₃ B‖ ≤ 6 * k * M * (‖x‖ + 2 * G) := by
      calc ‖(k • (x - β t)) ⨯₃ B‖ ≤ 2 * ‖k • (x - β t)‖ * ‖B‖ := norm_cross_le _ _
        _ = 2 * (k * ‖x - β t‖) * ‖B‖ := by rw [norm_smul, Real.norm_of_nonneg hk]
        _ ≤ 2 * (k * (‖x‖ + 2 * G)) * (3 * M) := by
            have := (norm_sub_le x (β t)).trans (add_le_add le_rfl hβn)
            gcongr
        _ = _ := by ring
    have h1 := (norm_le_pi_norm (R t *ᵥ ((k • (x - β t)) ⨯₃ B)) l).trans
      ((norm_mulVec_le_of_entry (entry_le_one (hO t ht)) _).trans
        (mul_le_mul_of_nonneg_left hτ (by norm_num : (0 : ℝ) ≤ 3)))
    rw [Real.norm_eq_abs] at h1
    refine h1.trans ?_
    have h2 := damped_rate_le hk (x := x) (hβ t ht)
    have h3 := norm_sq_le_dot_self x
    -- arithmetic-geometric mean inequality with weight `θ`
    have h4 : k * ‖x‖ ≤ θ * (k / 2 * (x ⬝ᵥ x)) + k / (2 * θ) := by
      have h5 : ‖x‖ ≤ θ * (‖x‖ ^ 2) / 2 + 1 / (2 * θ) := by
        have : θ * (‖x‖ ^ 2) / 2 + 1 / (2 * θ) - ‖x‖ = (θ * ‖x‖ - 1) ^ 2 / (2 * θ) := by
          field_simp; ring
        have h6 : 0 ≤ (θ * ‖x‖ - 1) ^ 2 / (2 * θ) := by positivity
        linarith
      calc k * ‖x‖ ≤ k * (θ * (‖x‖ ^ 2) / 2 + 1 / (2 * θ)) := by gcongr
        _ ≤ k * (θ * (x ⬝ᵥ x) / 2 + 1 / (2 * θ)) := by gcongr
        _ = _ := by field_simp
    have h7 : θ * (k / 2 * (x ⬝ᵥ x)) ≤
        -θ * (-k * (x ⬝ᵥ x) + k * (β t ⬝ᵥ x)) + θ * (3 * k / 2 * G ^ 2) := by
      have := mul_le_mul_of_nonneg_left h2 hθ.le
      linarith
    calc 3 * (6 * k * M * (‖x‖ + 2 * G)) = 18 * M * (k * ‖x‖ + 2 * k * G) := by ring
      _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        linarith

set_option maxHeartbeats 1600000 in
/-- **Exponential decay up to the disturbance.** The constants depend only on the inertia
matrix, the gain and the constants of the field. -/
theorem exists_decay (hJs : J.IsSymm) (hJ : PositiveDefinite J) (hk : 0 < k) {M c D T : ℝ}
    (hM : 0 ≤ M) (hc : 0 < c) (hD : 0 ≤ D) (hT : 0 ≤ T) :
    ∃ C ρ : ℝ, 0 < C ∧ 0 < ρ ∧ ∀ {b β ω : ℝ → Vec3} {R : ℝ → Matrix (Fin 3) (Fin 3) ℝ} {G : ℝ},
      SweepsWith M c D T b → 0 ≤ G → (∀ t, 0 ≤ t → β t ⬝ᵥ β t ≤ 3 * G ^ 2) →
      IsDampedMotion J k b β ω R →
      ∀ t, 0 ≤ t → ‖ω t‖ ^ 2 ≤ C * (Real.exp (-ρ * t) * ‖ω 0‖ ^ 2 + G ^ 2) := by
  obtain ⟨j, hj, hjb⟩ := hJ.exists_lower_bound
  obtain ⟨mJ, hmJ, hmJb⟩ := exists_mulVec_bound J
  set δ := j * c / 2 / (162 * M * mJ * D + 1) with hδ
  have hδpos : 0 < δ := by positivity
  have hδD : 162 * M * mJ * D * δ ≤ j * c / 2 := by
    rw [hδ, mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith [mul_pos hj hc]
  set Λ := T + δ with hΛ
  have hΛpos : 0 < Λ := by positivity
  set A₁ := (4 * (27 * M ^ 2) ^ 2 * (18 * M) ^ 2 * (2 * k * Λ) +
      4 * (18 * M * mJ) ^ 2 / (k * δ)) / (2 * j * c ^ 2) with hA₁
  set A₂ := 4 * (27 * M ^ 2) ^ 2 * (18 * M) ^ 2 * (2 * k * Λ) ^ 2 / (2 * j * c ^ 2) with hA₂
  have hA₁n : 0 ≤ A₁ := by positivity
  have hA₂n : 0 ≤ A₂ := by positivity
  set A₃ := (3 / 2 + A₁) * (3 * k / 2 * Λ) + A₂ with hA₃
  have hA₃pos : 0 < A₃ := by positivity
  have hgA : 3 * k / 2 * Λ ≤ A₃ := by
    rw [hA₃]; nlinarith [show 0 < 3 * k / 2 * Λ by positivity]
  set q := (1 / 2 + A₁) / (1 + A₁) with hq
  have hq0 : 0 < q := by positivity
  have hq1 : q < 1 := by rw [hq, div_lt_one (by positivity)]; linarith
  have h1q : 0 < 1 - q := by linarith
  set ρ := -Real.log q / Λ with hρ
  have hρpos : 0 < ρ := div_pos (neg_pos.2 (Real.log_neg hq0 hq1)) hΛpos
  set C := 2 / j * (q⁻¹ * (3 / 2 * mJ) + (A₃ / (1 - q) + A₃)) with hC
  have hCpos : 0 < C := by positivity
  refine ⟨C, ρ, hCpos, hρpos, fun {b β ω R G} hb hG hβ h t ht => ?_⟩
  obtain ⟨b', hb'⟩ := hb.rate
  have hMb := hb.bounded
  have hO := fun t (ht : 0 ≤ t) => h.orthogonal_forever ht
  set e : ℝ → ℝ := fun t => 1 / 2 * (ω t ⬝ᵥ (J *ᵥ ω t)) with he
  have hlow : ∀ t, j / 2 * ‖ω t‖ ^ 2 ≤ e t := fun t => by
    have := hjb (ω t)
    simp only [he]; linarith
  have henn : ∀ t, 0 ≤ e t := fun t => le_trans (by positivity) (hlow t)
  have hgrow : ∀ s, 0 ≤ s → ∀ t, s ≤ t → e t ≤ e s + 3 * k / 2 * G ^ 2 * (t - s) :=
    fun s hs t hst => h.energy_growth hJs hk.le hβ hs hst
  have hγ : 0 ≤ 3 * k / 2 * G ^ 2 := by positivity
  -- one window
  have hstep : ∀ s, 0 ≤ s → e (s + Λ) ≤ q * e s + A₃ * G ^ 2 := by
    intro s hs
    obtain ⟨r, hr, hr0⟩ := hb.sweeps s hs (R s *ᵥ (J *ᵥ ω s))
    have hr0' : 0 ≤ r := hs.trans hr.1
    -- a time in `[r, r + δ]` with small dissipation
    obtain ⟨z, hz, hzd⟩ := exists_hasDerivAt_eq_slope e _
      (show r < r + δ by linarith)
      (fun t ht => ((h.hasDeriv_energy hJs (hr0'.trans ht.1)).continuousWithinAt).mono
        (fun y hy => mem_Ici.2 (hr0'.trans hy.1)))
      (fun t ht => (h.hasDeriv_energy hJs (hr0'.trans ht.1.le)).hasDerivAt
        (Ici_mem_nhds (lt_of_le_of_lt hr0' ht.1)))
    have hz0 : 0 ≤ z := hr0'.trans hz.1.le
    have hsz : s ≤ z := hr.1.trans hz.1.le
    have hzΛ : z ≤ s + Λ := by rw [hΛ]; linarith [hz.2, hr.2]
    set B := bodyField (R z) (b z) with hB
    set x := ω z ⨯₃ B with hx
    set Δ := e s - e (s + Λ) + 3 * k / 2 * G ^ 2 * Λ with hΔ
    have hΔn : 0 ≤ Δ := by
      have := hgrow s hs (s + Λ) (by linarith)
      rw [hΔ]; ring_nf at this ⊢; linarith
    have hdiss : x ⬝ᵥ x ≤ 2 / k * Δ / δ := by
      have h1 := damped_rate_le hk.le (x := x) (hβ z hz0)
      have h2 := hgrow s hs r hr.1
      have h3 := hgrow (r + δ) (by linarith) (s + Λ) (by rw [hΛ]; linarith [hr.2])
      rw [hzd, add_sub_cancel_left, div_le_iff₀ hδpos] at h1
      rw [le_div_iff₀ hδpos, div_mul_eq_mul_div, le_div_iff₀ hk]
      have h4 : s + Λ - (r + δ) = T - (r - s) := by rw [hΛ]; ring
      rw [h4] at h3
      have h5 : 3 * k / 2 * G ^ 2 * Λ = 3 * k / 2 * G ^ 2 * T + 3 * k / 2 * G ^ 2 * δ := by
        rw [hΛ]; ring
      rw [hΔ, h5]
      nlinarith
    -- bound for the angular velocity in the window
    set S := e s + 3 * k / 2 * G ^ 2 * Λ with hS
    have hSn : 0 ≤ S := add_nonneg (henn s) (by positivity)
    set w := Real.sqrt (2 * S / j) with hw
    have hw2 : w ^ 2 = 2 * S / j := Real.sq_sqrt (by positivity)
    have hwn : 0 ≤ w := Real.sqrt_nonneg _
    have hωb : ∀ t, s ≤ t → t ≤ s + Λ → ‖ω t‖ ≤ w := by
      intro t h1 h2
      refine Real.le_sqrt_of_sq_le ?_
      rw [le_div_iff₀ hj]
      have h3 := (hlow t).trans (hgrow s hs t h1)
      have h4 : 3 * k / 2 * G ^ 2 * (t - s) ≤ 3 * k / 2 * G ^ 2 * Λ :=
        mul_le_mul_of_nonneg_left (by linarith) hγ
      rw [hS]; linarith
    have hωz := hωb z hsz hzΛ
    have hωs := hωb s le_rfl (by linarith)
    have hJz : ‖J *ᵥ ω z‖ ≤ mJ * w := (hmJb _).trans (by gcongr)
    have hJs' : ‖J *ᵥ ω s‖ ≤ mJ * w := (hmJb _).trans (by gcongr)
    have hBn : ‖B‖ ≤ 3 * M := (norm_mulVec_le_of_entry
      (fun i l => entry_le_one (hO z hz0) l i) _).trans (by have := hMb z hz0; gcongr)
    have hBB : B ⬝ᵥ B = b z ⬝ᵥ b z := by
      simp only [hB, bodyField]
      rw [dotProduct_mulVec, vecMul_transpose, mulVec_mulVec, hO z hz0, one_mulVec]
    set p : ℝ → Vec3 := fun t => R t *ᵥ (J *ᵥ ω t) with hp
    have hps : ‖p s‖ ≤ 3 * (mJ * w) :=
      (norm_mulVec_le_of_entry (entry_le_one (hO s hs)) _).trans (by gcongr)
    have hbz : ‖b z - b r‖ ≤ D * δ := by
      have h1 := (convex_Ici (0 : ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun t (ht : t ∈ Ici (0 : ℝ)) => (hb' t ht).1) (fun t ht => (hb' t ht).2)
        (mem_Ici.2 hr0') (mem_Ici.2 hz0)
      refine h1.trans (mul_le_mul_of_nonneg_left ?_ hD)
      rw [Real.norm_of_nonneg (by linarith [hz.1])]; linarith [hz.2]
    have hBp : B ⬝ᵥ (J *ᵥ ω z) = b z ⬝ᵥ (p z - p s) + (b z - b r) ⬝ᵥ p s := by
      have h1 : B ⬝ᵥ (J *ᵥ ω z) = b z ⬝ᵥ p z := by
        simp only [hB, bodyField, hp]
        rw [mulVec_transpose, ← dotProduct_mulVec]
      rw [h1, dotProduct_sub, sub_dotProduct, hr0]; ring
    have hEz : c * (2 * e z) ≤ 9 * M * w * (3 * M * ‖p z - p s‖ + 9 * D * δ * mJ * w) +
        18 * M * mJ * w * ‖x‖ := by
      have hid := lagrange_identity (ω z) B (J *ᵥ ω z)
      have h5 : 2 * e z = ω z ⬝ᵥ (J *ᵥ ω z) := by simp only [he]; ring
      have e2 : |ω z ⬝ᵥ B| ≤ 3 * w * (3 * M) := (abs_dot_le _ _).trans (by gcongr)
      have e3 : |B ⬝ᵥ (J *ᵥ ω z)| ≤ 3 * M * ‖p z - p s‖ + 3 * (D * δ) * (3 * (mJ * w)) := by
        rw [hBp]
        refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
        · exact (abs_dot_le _ _).trans (by have := hMb z hz0; gcongr)
        · exact (abs_dot_le _ _).trans (by gcongr)
      have e4 : |x ⬝ᵥ ((J *ᵥ ω z) ⨯₃ B)| ≤ 3 * ‖x‖ * (2 * (mJ * w) * (3 * M)) := by
        have : ‖(J *ᵥ ω z) ⨯₃ B‖ ≤ 2 * (mJ * w) * (3 * M) :=
          (norm_cross_le _ _).trans (by gcongr)
        exact (abs_dot_le _ _).trans (by gcongr)
      calc c * (2 * e z) ≤ (B ⬝ᵥ B) * (ω z ⬝ᵥ (J *ᵥ ω z)) := by
            rw [h5, hBB]
            exact mul_le_mul_of_nonneg_right (hb.nonvanishing z hz0)
              (by rw [← h5]; linarith [henn z])
        _ ≤ |ω z ⬝ᵥ B| * |B ⬝ᵥ (J *ᵥ ω z)| + |x ⬝ᵥ ((J *ᵥ ω z) ⨯₃ B)| := by
            rw [hid, ← abs_mul]
            exact add_le_add (le_abs_self _) (le_abs_self _)
        _ ≤ 3 * w * (3 * M) * (3 * M * ‖p z - p s‖ + 3 * (D * δ) * (3 * (mJ * w))) +
            3 * ‖x‖ * (2 * (mJ * w) * (3 * M)) := by gcongr
        _ = _ := by ring
    have hfin := window_arithmetic (e₁ := e (s + Λ)) (E := e z) (w := w) (dr := ‖p z - p s‖)
      (ξ := ‖x‖) (G := G) hj hc hk hM hmJ hδpos hΛpos hG (henn s) (norm_nonneg _) (norm_nonneg _)
      (by rw [hw2, mul_div_cancel₀ _ hj.ne']) hδD hΔn (fun θ hθ => by
        refine (h.momentum_drift hJs hk.le hG hM hβ hMb hs hsz hθ).trans ?_
        have h6 := hgrow z hz0 (s + Λ) hzΛ
        have h7 : z - s ≤ Λ := by linarith
        have h8 : e s - e z + 3 * k / 2 * G ^ 2 * (z - s) ≤
            e s - e (s + Λ) + 3 * k / 2 * G ^ 2 * Λ := by linarith
        have h9 : 0 ≤ k / (2 * θ) + 2 * k * G := by positivity
        exact mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left h8 hθ.le)
          (mul_le_mul_of_nonneg_left h7 h9)) (by positivity))
      ((norm_sq_le_dot_self x).trans hdiss) hEz
      ((hgrow z hz0 (s + Λ) hzΛ).trans (by
        have : 3 * k / 2 * G ^ 2 * (s + Λ - z) ≤ 3 * k / 2 * G ^ 2 * Λ :=
          mul_le_mul_of_nonneg_left (by linarith) hγ
        linarith))
    have hfin' : (1 + A₁) * e (s + Λ) ≤ (1 / 2 + A₁) * e s + A₃ * G ^ 2 := hfin
    have h1A : 0 < 1 + A₁ := by positivity
    have h10 : e (s + Λ) ≤ ((1 / 2 + A₁) * e s + A₃ * G ^ 2) / (1 + A₁) := by
      rw [le_div_iff₀ h1A]; linarith
    refine h10.trans ?_
    rw [add_div, hq, div_mul_eq_mul_div]
    have h11 : A₃ * G ^ 2 / (1 + A₁) ≤ A₃ * G ^ 2 := div_le_self (by positivity) (by linarith)
    linarith
  -- all windows
  have hall := iterate_windows hΛpos hq0 hq1 (show 0 ≤ A₃ * G ^ 2 by positivity) (henn 0) hstep
    (fun s hs t ht' => (hgrow s hs t ht'.1).trans (by
      have h1 : 3 * k / 2 * G ^ 2 * (t - s) ≤ 3 * k / 2 * G ^ 2 * Λ :=
        mul_le_mul_of_nonneg_left (by linarith [ht'.2]) hγ
      have h2 := mul_le_mul_of_nonneg_right hgA (sq_nonneg G)
      have h3 : 3 * k / 2 * G ^ 2 * Λ = 3 * k / 2 * Λ * G ^ 2 := by ring
      linarith)) ht
  have h0 : e 0 ≤ 3 / 2 * mJ * ‖ω 0‖ ^ 2 := by
    have h1 := (le_abs_self _).trans (abs_dot_le (ω 0) (J *ᵥ ω 0))
    have h2 := mul_le_mul_of_nonneg_left (hmJb (ω 0)) (show 0 ≤ 3 * ‖ω 0‖ by positivity)
    simp only [he]; nlinarith
  have h3 : ‖ω t‖ ^ 2 ≤ 2 / j * e t := by
    have := hlow t
    rw [div_mul_eq_mul_div, le_div_iff₀ hj]; linarith
  set Ex := Real.exp (-ρ * t) with hEx
  have hExn : 0 < Ex := Real.exp_pos _
  have h4 : e t ≤ q⁻¹ * Ex * (3 / 2 * mJ * ‖ω 0‖ ^ 2) + (A₃ / (1 - q) + A₃) * G ^ 2 := by
    refine hall.trans (add_le_add ?_ (le_of_eq ?_))
    · exact mul_le_mul_of_nonneg_left h0 (by positivity)
    · ring
  calc ‖ω t‖ ^ 2 ≤ 2 / j * e t := h3
    _ ≤ 2 / j * (q⁻¹ * Ex * (3 / 2 * mJ * ‖ω 0‖ ^ 2) + (A₃ / (1 - q) + A₃) * G ^ 2) := by gcongr
    _ ≤ C * (Ex * ‖ω 0‖ ^ 2 + G ^ 2) := by
        have p1 : 0 ≤ (A₃ / (1 - q) + A₃) * (Ex * ‖ω 0‖ ^ 2) := by positivity
        have p2 : 0 ≤ q⁻¹ * (3 / 2 * mJ) * G ^ 2 := by positivity
        have e : C * (Ex * ‖ω 0‖ ^ 2 + G ^ 2) = 2 / j * ((q⁻¹ * (3 / 2 * mJ) +
            (A₃ / (1 - q) + A₃)) * (Ex * ‖ω 0‖ ^ 2 + G ^ 2)) := by rw [hC]; ring
        rw [e]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        linarith

end

end SpaceflightMath

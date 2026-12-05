module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Negar Mohammadnejad, "Positive singular
   solutions of a certain elliptic PDE", arXiv:2503.09818, https://arxiv.org/abs/2503.09818,
   DOI: https://doi.org/10.1016/j.jmaa.2025.130033. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2503_09818.SphericalModeODE

/-!
# Kernel Uniqueness for $L_0^\pm$ and $L_t^\pm$ via Phragmén–Lindelöf & Integrating Factor

Kernel triviality for the linearized radial-drift operators `L_t^±` across all `0 ≤ t ≤ ∞` and
`0 < R ≤ ∞`: Phragmén–Lindelöf maximum-principle barrier for higher spherical modes (`k ≥ 1`),
explicit integrating factor for `k = 0` when `κ = -p` (including Liouville constancy on
`ℝ^N \ {0}`), and full kernel uniqueness on `zeroMeanC1Subspace N p` and `WeightedC1ZeroSpace N p`.

## Main declarations

- `Papers.arxiv_2503_09818.eq_zero_of_solvesLtOn_zero`,
  `Papers.arxiv_2503_09818.eq_zero_of_mem_zeroMeanC1Subspace_of_solvesLt_zero`.
- `Papers.arxiv_2503_09818.eq_zero_of_solvesLtOn_pos`,
  `Papers.arxiv_2503_09818.eq_const_of_solvesLtOn_top_neg`,
  `Papers.arxiv_2503_09818.eq_zero_of_solvesLtOn_neg`,
  `Papers.arxiv_2503_09818.eq_zero_of_hasZeroSphericalMeanOn_of_solvesLtOn`,
  `Papers.arxiv_2503_09818.eq_zero_of_mem_zeroMeanC1Subspace_of_solvesLt`,
  `Papers.arxiv_2503_09818.eq_zero_of_solvesLt_neg`.

## Source correspondence

Corresponds to `main.tex`.

## Formalization Notes

None.
-/

public section

open Filter InnerProductSpace MeasureTheory Metric Set Topology
open scoped ENNReal Gradient MvPolynomial RealInnerProductSpace

namespace Papers.arxiv_2503_09818

private abbrev Euc (N : ℕ) := EuclideanSpace ℝ (Fin N)
private noncomputable abbrev UnitS (N : ℕ) := sphere (0 : Euc N) 1
private noncomputable abbrev sphMeas (N : ℕ) : Measure (UnitS N) :=
  (volume : Measure (Euc N)).toSphere

/-! ### 4. Phragmén–Lindelöf Barrier ($k \ge 1$) and Integrating Factor ($k = 0$, $\kappa = -p$) -/

private lemma second_deriv_nonpos_of_isLocalMax {v : ℝ → ℝ} {U : Set ℝ} {τ₀ : ℝ}
    (hU : IsOpen U) (hτ₀ : τ₀ ∈ U) (hv : ContDiffOn ℝ 2 v U) (hmax : IsLocalMax v τ₀) :
    deriv v τ₀ = 0 ∧ deriv (deriv v) τ₀ ≤ 0 := by
  refine ⟨hmax.deriv_eq_zero, ?_⟩; by_contra! hpos
  have hv'' := (hv.deriv_of_isOpen hU (by norm_num)).continuousOn_deriv_of_isOpen hU le_rfl
  obtain ⟨δ₁, _, hsub₁⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hτ₀)
  obtain ⟨δ₂, _, hmax₂⟩ := Metric.eventually_nhds_iff.mp hmax
  obtain ⟨δ₃, _, hpos₃⟩ := Metric.mem_nhds_iff.mp
    ((hv''.continuousAt (hU.mem_nhds hτ₀)).eventually (lt_mem_nhds hpos))
  set δ := min (min δ₁ δ₂) δ₃ / 2
  have hδ_def : δ = min (min δ₁ δ₂) δ₃ / 2 := rfl; have hδ : 0 < δ := by positivity
  have hδ₁' : δ < δ₁ := by linarith [hδ_def, min_le_left (min δ₁ δ₂) δ₃, min_le_left δ₁ δ₂]
  have hδ₂' : δ < δ₂ := by linarith [hδ_def, min_le_left (min δ₁ δ₂) δ₃, min_le_right δ₁ δ₂]
  have hδ₃' : δ < δ₃ := by linarith [hδ_def, min_le_right (min δ₁ δ₂) δ₃]
  have hIcc_U : Icc τ₀ (τ₀ + δ) ⊆ U := fun τ hτ ↦ hsub₁ (Metric.mem_ball.mpr
    (by rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hτ.1)]; linarith [hτ.2, hδ₁']))
  have hv1_mono : StrictMonoOn (deriv v) (Icc τ₀ (τ₀ + δ)) := strictMonoOn_of_deriv_pos
    (convex_Icc _ _) ((hv.continuousOn_deriv_of_isOpen hU one_le_two).mono hIcc_U) fun τ hτ ↦ by
      rw [interior_Icc] at hτ; exact hpos₃ (Metric.mem_ball.mpr
        (by rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hτ.1.le)]; linarith [hτ.2, hδ₃']))
  have hv_mono : StrictMonoOn v (Icc τ₀ (τ₀ + δ)) := strictMonoOn_of_deriv_pos (convex_Icc _ _)
    (hv.continuousOn.mono hIcc_U) fun τ hτ ↦ by
      rw [interior_Icc] at hτ
      have := hv1_mono ⟨le_rfl, by linarith⟩ (Ioo_subset_Icc_self hτ) hτ.1
      rwa [hmax.deriv_eq_zero] at this
  have hlt := hv_mono ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩ (by linarith)
  have hle := hmax₂ (Metric.mem_ball.mpr (by
    rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hδ]; exact hδ₂'))
  linarith

private lemma exp_mul_derivs (c : ℝ) : ContDiff ℝ 2 (fun τ ↦ Real.exp (c * τ)) ∧
    (∀ τ, deriv (fun t ↦ Real.exp (c * t)) τ = c * Real.exp (c * τ)) ∧
    (∀ τ, deriv (deriv (fun t ↦ Real.exp (c * t))) τ = c ^ 2 * Real.exp (c * τ)) := by
  have hd_at (τ : ℝ) : HasDerivAt (fun t ↦ Real.exp (c * t)) (c * Real.exp (c * τ)) τ :=
    ((Real.hasDerivAt_exp (c * τ)).comp τ ((hasDerivAt_id τ).const_mul c)).congr_deriv (by ring)
  have hd : ∀ τ, deriv (fun t ↦ Real.exp (c * t)) τ = c * Real.exp (c * τ) :=
    fun τ ↦ (hd_at τ).deriv
  refine ⟨(Real.contDiff_exp (n := 2)).comp (contDiff_const.mul contDiff_id), hd, fun τ ↦ ?_⟩
  rw [show deriv (fun t ↦ Real.exp (c * t)) = fun t ↦ c * Real.exp (c * t) from funext hd]
  exact (((hd_at τ).const_mul c).congr_deriv (by ring)).deriv

private lemma phragmen_lindelof_barrier_zero {p : ℝ} {R : ℝ≥0∞} (hR : 0 < R)
    {a g Ck : ℝ → ℝ} {G C : ℝ} (hG : 0 ≤ G) (_hC : 0 ≤ C)
    (ha_cd : ContDiffOn ℝ 2 a (radialInterval R))
    (ha_bdd : ∀ r ∈ radialInterval R, r ^ sigmaParam p * |a r| ≤ C)
    (ha_bdry : ∀ R₀ : ℝ, 0 < R₀ → R = ENNReal.ofReal R₀ →
      ContinuousOn a (Ioc 0 R₀) ∧ a R₀ = 0)
    (h_g : ∀ τ : ℝ, Real.exp τ ∈ radialInterval R → |g τ| ≤ G)
    (h_Ck : ∀ τ : ℝ, Real.exp τ ∈ radialInterval R → Ck τ ≤ -1)
    (h_ode : ∀ τ : ℝ, Real.exp τ ∈ radialInterval R →
      deriv (deriv (fun s ↦ Real.exp (sigmaParam p * s) * a (Real.exp s))) τ +
        g τ * deriv (fun s ↦ Real.exp (sigmaParam p * s) * a (Real.exp s)) τ +
        Ck τ * (Real.exp (sigmaParam p * τ) * a (Real.exp τ)) = 0) :
    ∀ r ∈ radialInterval R, a r = 0 := by
  let w : ℝ → ℝ := fun τ ↦ Real.exp (sigmaParam p * τ) * a (Real.exp τ)
  let J : Set ℝ := (fun τ : ℝ ↦ Real.exp τ) ⁻¹' radialInterval R
  have hJ_open : IsOpen J := (isOpen_radialInterval R).preimage Real.continuous_exp
  have hw_cd : ContDiffOn ℝ 2 w J := (exp_mul_derivs (sigmaParam p)).1.contDiffOn.mul
    (ha_cd.comp ((Real.contDiff_exp : ContDiff ℝ 2 Real.exp).contDiffOn) fun _ h ↦ h)
  have hw_bdd : ∀ τ ∈ J, |w τ| ≤ C := fun τ hτ ↦ by
    have hpow : Real.exp (sigmaParam p * τ) = (Real.exp τ) ^ sigmaParam p := by
      rw [Real.rpow_def_of_pos (Real.exp_pos τ), Real.log_exp, mul_comm]
    simpa [w, hpow, abs_mul, abs_of_pos (Real.rpow_pos_of_pos (Real.exp_pos τ) _)] using
      ha_bdd (Real.exp τ) hτ
  let ε : ℝ := min (1 / 2) (1 / (4 * (G + 1))); have hε_pos : 0 < ε := by positivity
  have hε_sq : ε ^ 2 + G * ε ≤ 1 / 2 := by
    have h1 : ε ≤ 1 / 2 := min_le_left _ _; have h2 : ε ≤ 1 / (4 * (G + 1)) := min_le_right _ _
    have hGε : G * ε ≤ 1 / 4 := by
      calc G * ε ≤ G * (1 / (4 * (G + 1))) := mul_le_mul_of_nonneg_left h2 hG
        _ = (G / (G + 1)) * (1 / 4) := by field_simp [show (1 + G : ℝ) ≠ 0 by linarith]
        _ ≤ 1 / 4 := mul_le_of_le_one_left (by norm_num)
            (by rw [div_le_one (by linarith)]; linarith)
    nlinarith
  obtain ⟨hc1, hd1, _⟩ := exp_mul_derivs (-ε); obtain ⟨hc2, hd2, _⟩ := exp_mul_derivs ε
  let Φ : ℝ → ℝ → ℝ := fun c₂ τ ↦ Real.exp (-ε * τ) + c₂ * Real.exp (ε * τ)
  have hΦ_cd (c₂ : ℝ) : ContDiff ℝ 2 (Φ c₂) := hc1.add (contDiff_const.mul hc2)
  have hΦ_pos {c₂ : ℝ} (hc₂ : 0 ≤ c₂) (τ : ℝ) : 0 < Φ c₂ τ :=
    add_pos_of_pos_of_nonneg (Real.exp_pos _) (mul_nonneg hc₂ (Real.exp_pos _).le)
  have hdΦ (c₂ t : ℝ) : deriv (Φ c₂) t = -ε * Real.exp (-ε * t) + c₂ * (ε * Real.exp (ε * t)) := by
    have h := (((hc1.differentiable (by norm_num) t).hasDerivAt).add
      (((hc2.differentiable (by norm_num) t).hasDerivAt).const_mul c₂)).deriv
    change deriv (Φ c₂) t = _ at h; rw [hd1 t, hd2 t] at h; exact h
  have hΦ_d1 {c₂ : ℝ} (hc₂ : 0 ≤ c₂) (τ : ℝ) : |deriv (Φ c₂) τ| ≤ ε * Φ c₂ τ := by
    rw [hdΦ c₂ τ]
    calc |-ε * Real.exp (-ε * τ) + c₂ * (ε * Real.exp (ε * τ))|
        ≤ |-ε * Real.exp (-ε * τ)| + |c₂ * (ε * Real.exp (ε * τ))| := abs_add_le _ _
      _ = ε * Φ c₂ τ := by
          rw [abs_mul, abs_neg, abs_of_pos hε_pos, abs_of_pos (Real.exp_pos _), abs_mul,
            abs_of_nonneg hc₂, abs_mul, abs_of_pos hε_pos, abs_of_pos (Real.exp_pos _)]
          dsimp [Φ]; ring
  have hΦ_d2 (c₂ τ : ℝ) : deriv (deriv (Φ c₂)) τ = ε ^ 2 * Φ c₂ τ := by
    have h_neg : HasDerivAt (fun t ↦ -ε * Real.exp (-ε * t)) ((-ε) ^ 2 * Real.exp (-ε * τ)) τ :=
      (((Real.hasDerivAt_exp (-ε * τ)).comp τ ((hasDerivAt_id τ).const_mul (-ε))).const_mul
        (-ε)).congr_deriv (by ring)
    have h_pos : HasDerivAt (fun t ↦ c₂ * (ε * Real.exp (ε * t)))
        (c₂ * (ε ^ 2 * Real.exp (ε * τ))) τ :=
      ((((Real.hasDerivAt_exp (ε * τ)).comp τ ((hasDerivAt_id τ).const_mul ε)).const_mul
        ε).const_mul c₂).congr_deriv (by ring)
    have hsum := ((h_neg.add h_pos).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).deriv
    change deriv (fun t ↦ -ε * Real.exp (-ε * t) + c₂ * (ε * Real.exp (ε * t))) τ = _ at hsum
    rw [show deriv (Φ c₂) = fun t ↦ -ε * Real.exp (-ε * t) + c₂ * (ε * Real.exp (ε * t)) from
      funext (hdΦ c₂), hsum]; dsimp [Φ]; ring
  have hcompact {c₂ : ℝ} (hc₂ : 0 ≤ c₂) (a b : ℝ) (hsub : Ioo a b ⊆ J) {s : ℝ} (τ₁ : ℝ)
      (hτ₁ : τ₁ ∈ Ioo a b) (hs_pos : 0 < s * w τ₁) (hv_cont : ContinuousOn (fun τ ↦ s * w τ -
        (s * w τ₁ / (2 * Φ c₂ τ₁)) * Φ c₂ τ) (Icc a b))
      (ha_neg : s * w a - (s * w τ₁ / (2 * Φ c₂ τ₁)) * Φ c₂ a < 0)
      (hb_neg : s * w b - (s * w τ₁ / (2 * Φ c₂ τ₁)) * Φ c₂ b < 0) : False := by
    let δ := s * w τ₁ / (2 * Φ c₂ τ₁)
    have hδ_pos : 0 < δ := div_pos hs_pos (mul_pos two_pos (hΦ_pos hc₂ τ₁))
    have hv_τ₁ : 0 < s * w τ₁ - δ * Φ c₂ τ₁ := by
      dsimp [δ]; field_simp [(hΦ_pos hc₂ τ₁).ne']; linarith
    obtain ⟨τ₀, hτ₀_mem, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨τ₁, Ioo_subset_Icc_self hτ₁⟩ hv_cont
    have hv_pos : 0 < s * w τ₀ - δ * Φ c₂ τ₀ := hv_τ₁.trans_le (hmax (Ioo_subset_Icc_self hτ₁))
    have hτ₀_Ioo : τ₀ ∈ Ioo a b := ⟨lt_of_le_of_ne hτ₀_mem.1 (by rintro rfl; linarith),
      lt_of_le_of_ne hτ₀_mem.2 (by rintro rfl; linarith)⟩
    have hτ₀ : τ₀ ∈ J := hsub hτ₀_Ioo; let v : ℝ → ℝ := fun τ ↦ s * w τ - δ * Φ c₂ τ
    obtain ⟨hv', hv''⟩ := second_deriv_nonpos_of_isLocalMax hJ_open hτ₀
      ((contDiffOn_const.mul hw_cd).sub (contDiffOn_const.mul (hΦ_cd c₂).contDiffOn))
      (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hτ₀_Ioo) fun τ hτ ↦
        hmax (Ioo_subset_Icc_self hτ))
    have h_rel1 : deriv v τ₀ = s * deriv w τ₀ - δ * deriv (Φ c₂) τ₀ := by
      have hwd := ((hw_cd.of_le one_le_two).contDiffAt
        (hJ_open.mem_nhds hτ₀)).differentiableAt one_ne_zero
      have hΦd := ((hΦ_cd c₂).differentiable (by norm_num)) τ₀
      exact (deriv_sub (hwd.const_mul s) (hΦd.const_mul δ)).trans
        (by rw [deriv_const_mul _ hwd, deriv_const_mul _ hΦd])
    have h_rel2 : deriv (deriv v) τ₀ = s * deriv (deriv w) τ₀ - δ * deriv (deriv (Φ c₂)) τ₀ := by
      have hw1 := ((hw_cd.deriv_of_isOpen hJ_open (by norm_num)).contDiffAt
        (hJ_open.mem_nhds hτ₀)).differentiableAt one_ne_zero
      have hΦ1 := (((hΦ_cd c₂).deriv' (n := 1)).differentiable one_ne_zero) τ₀
      have hev : deriv v =ᶠ[𝓝 τ₀] fun τ ↦ s * deriv w τ - δ * deriv (Φ c₂) τ := by
        filter_upwards [hJ_open.mem_nhds hτ₀] with τ hτ
        have hwd := ((hw_cd.of_le one_le_two).contDiffAt
          (hJ_open.mem_nhds hτ)).differentiableAt one_ne_zero
        have hΦd := ((hΦ_cd c₂).differentiable (by norm_num)) τ
        exact (deriv_sub (hwd.const_mul s) (hΦd.const_mul δ)).trans
          (by rw [deriv_const_mul _ hwd, deriv_const_mul _ hΦd])
      rw [hev.deriv_eq]; exact (deriv_sub (hw1.const_mul s) (hΦ1.const_mul δ)).trans
        (by rw [deriv_const_mul _ hw1, deriv_const_mul _ hΦ1])
    have hv_ode : deriv (deriv v) τ₀ + g τ₀ * deriv v τ₀ + Ck τ₀ * v τ₀ =
        -δ * (deriv (deriv (Φ c₂)) τ₀ + g τ₀ * deriv (Φ c₂) τ₀ + Ck τ₀ * Φ c₂ τ₀) := by
      rw [h_rel2, h_rel1]; dsimp only [v]; linear_combination s * h_ode τ₀ hτ₀
    have hPhi_neg : deriv (deriv (Φ c₂)) τ₀ + g τ₀ * deriv (Φ c₂) τ₀ + Ck τ₀ * Φ c₂ τ₀ < 0 := by
      have h1 : g τ₀ * deriv (Φ c₂) τ₀ ≤ G * (ε * Φ c₂ τ₀) := by
        refine (le_abs_self _).trans ?_; rw [abs_mul]
        exact mul_le_mul (h_g τ₀ hτ₀) (hΦ_d1 hc₂ τ₀) (abs_nonneg _) hG
      have h2 := mul_le_mul_of_nonneg_right (h_Ck τ₀ hτ₀) (hΦ_pos hc₂ τ₀).le
      rw [hΦ_d2 c₂ τ₀]; linarith [mul_neg_of_neg_of_pos (by linarith : ε ^ 2 + G * ε - 1 < 0)
        (hΦ_pos hc₂ τ₀)]
    have hc := mul_nonpos_of_nonpos_of_nonneg ((h_Ck τ₀ hτ₀).trans (by norm_num)) hv_pos.le
    rw [hv'] at hv_ode; nlinarith
  have hw_zero : ∀ τ ∈ J, w τ = 0 := fun τ₁ hτ₁ ↦ by
    suffices h_le : ∀ s ∈ ({(1 : ℝ), (-1 : ℝ)} : Set ℝ), s * w τ₁ ≤ 0 by
      have h1 := h_le 1 (by simp); have h2 := h_le (-1) (by simp); linarith
    intro s hs; by_contra! hs_pos; have hs_abs : |s| = 1 := by rcases hs with rfl | rfl <;> simp
    have hlim_neg : Tendsto (fun τ : ℝ ↦ Real.exp (-ε * τ)) atBot atTop :=
      Real.tendsto_exp_atTop.comp ((tendsto_neg_atBot_atTop.const_mul_atTop hε_pos).congr fun τ ↦ by
        ring)
    have hneg_lt (c₂ : ℝ) (τ : ℝ) (hτJ : τ ∈ J)
        (hΦB : C / (s * w τ₁ / (2 * Φ c₂ τ₁)) + 1 ≤ Φ c₂ τ) (hc₂ : 0 ≤ c₂) :
        s * w τ - (s * w τ₁ / (2 * Φ c₂ τ₁)) * Φ c₂ τ < 0 := by
      have h1 : s * w τ ≤ C := (le_abs_self _).trans (by
        rw [abs_mul, hs_abs, one_mul]; exact hw_bdd τ hτJ)
      have hδ_pos : 0 < s * w τ₁ / (2 * Φ c₂ τ₁) := div_pos hs_pos (mul_pos two_pos (hΦ_pos hc₂ τ₁))
      have h2 : C + (s * w τ₁ / (2 * Φ c₂ τ₁)) ≤ (s * w τ₁ / (2 * Φ c₂ τ₁)) * Φ c₂ τ := by
        have := mul_le_mul_of_nonneg_left hΦB hδ_pos.le
        rwa [mul_add, mul_div_cancel₀ _ hδ_pos.ne', mul_one] at this
      linarith
    rcases eq_or_lt_of_le (le_top : R ≤ ⊤) with rfl | hRtop
    · let δ := s * w τ₁ / (2 * Φ 1 τ₁)
      have hlim_top : Tendsto (Φ 1) atTop atTop := Filter.tendsto_atTop_mono (fun τ ↦ by
        dsimp [Φ]; rw [one_mul]; exact (lt_add_of_pos_left _ (Real.exp_pos _)).le)
        (Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop hε_pos))
      have hlim_bot : Tendsto (Φ 1) atBot atTop := Filter.tendsto_atTop_mono (fun τ ↦ by
        dsimp [Φ]; exact (lt_add_of_pos_right _ (mul_pos zero_lt_one (Real.exp_pos _))).le) hlim_neg
      obtain ⟨M₁, hM₁⟩ := eventually_atTop.mp (hlim_top.eventually_ge_atTop (C / δ + 1))
      obtain ⟨M₂, hM₂⟩ := eventually_atBot.mp (hlim_bot.eventually_ge_atTop (C / δ + 1))
      let M := max (|τ₁| + 1) (max M₁ (-M₂))
      have hJ_univ : J = univ := by ext τ; simp [J, Real.exp_pos τ]
      have hM₂' : C / δ + 1 ≤ Φ 1 (-M) := hM₂ (-M)
        (by linarith [le_max_right (|τ₁| + 1) (max M₁ (-M₂)), le_max_right M₁ (-M₂)])
      have hM₁' : C / δ + 1 ≤ Φ 1 M := hM₁ M
        ((le_max_left M₁ (-M₂)).trans (le_max_right (|τ₁| + 1) (max M₁ (-M₂))))
      exact hcompact zero_le_one (-M) M (by rw [hJ_univ]; exact subset_univ _) τ₁
        ⟨by linarith [le_max_left (|τ₁| + 1) (max M₁ (-M₂)), neg_abs_le τ₁],
          by linarith [le_max_left (|τ₁| + 1) (max M₁ (-M₂)), le_abs_self τ₁]⟩ hs_pos
        ((continuousOn_const.mul (hw_cd.continuousOn.mono
          (by rw [hJ_univ]; exact subset_univ _))).sub
          (continuousOn_const.mul (hΦ_cd 1).continuous.continuousOn))
        (hneg_lt 1 (-M) (by rw [hJ_univ]; trivial) (by simpa [δ] using hM₂') zero_le_one)
        (hneg_lt 1 M (by rw [hJ_univ]; trivial) (by simpa [δ] using hM₁') zero_le_one)
    · have hR₀_pos := ENNReal.toReal_pos hR.ne' hRtop.ne
      obtain ⟨ha_cont, ha_zero⟩ := ha_bdry R.toReal hR₀_pos (ENNReal.ofReal_toReal hRtop.ne).symm
      let δ := s * w τ₁ / (2 * Φ 0 τ₁)
      obtain ⟨M₂, hM₂⟩ := eventually_atBot.mp (hlim_neg.eventually_ge_atTop (C / δ + 1))
      let M := min (τ₁ - 1) M₂
      have hτ₁_lt_log : τ₁ < Real.log R.toReal := by
        rw [← Real.exp_lt_exp, Real.exp_log hR₀_pos]
        have hmem : Real.exp τ₁ ∈ radialInterval R := hτ₁
        rw [radialInterval_lt_top hR hRtop] at hmem; exact hmem.2
      have hw_Iic : ContinuousOn w (Iic (Real.log R.toReal)) := (Real.continuous_exp.comp
        (continuous_const.mul continuous_id)).continuousOn.mul (ha_cont.comp
          Real.continuous_exp.continuousOn fun τ hτ ↦
            ⟨Real.exp_pos τ, by rw [← Real.exp_log hR₀_pos]; exact Real.exp_le_exp.mpr hτ⟩)
      have hτM : M ∈ J := by
        rw [mem_preimage, radialInterval_lt_top hR hRtop]; refine ⟨Real.exp_pos M, ?_⟩
        rw [← Real.exp_log hR₀_pos]
        exact Real.exp_lt_exp.mpr (by linarith [min_le_left (τ₁ - 1) M₂, hτ₁_lt_log])
      have hv_end : s * w (Real.log R.toReal) - δ * Φ 0 (Real.log R.toReal) < 0 := by
        have hw_end : w (Real.log R.toReal) = 0 := by
          dsimp [w]; rw [Real.exp_log hR₀_pos, ha_zero, mul_zero]
        rw [hw_end, mul_zero, zero_sub]
        exact neg_lt_zero.mpr (mul_pos (div_pos hs_pos (mul_pos two_pos (hΦ_pos le_rfl τ₁)))
          (hΦ_pos le_rfl _))
      have hM₂' : C / (s * w τ₁ / (2 * Φ 0 τ₁)) + 1 ≤ Φ 0 M := by
        have hM₂'' : C / δ + 1 ≤ Real.exp (-ε * M) := hM₂ M (min_le_right _ _)
        simpa [Φ, δ] using hM₂''
      exact hcompact le_rfl M (Real.log R.toReal) (fun τ hτ ↦ by
          rw [mem_preimage, radialInterval_lt_top hR hRtop]
          exact ⟨Real.exp_pos τ, by rw [← Real.exp_log hR₀_pos]; exact Real.exp_lt_exp.mpr hτ.2⟩)
        τ₁ ⟨by linarith [min_le_left (τ₁ - 1) M₂], hτ₁_lt_log⟩ hs_pos
        ((continuousOn_const.mul (hw_Iic.mono Icc_subset_Iic_self)).sub
          ((hΦ_cd 0).continuous.continuousOn.const_mul δ))
        (hneg_lt 0 M hτM hM₂' le_rfl) hv_end
  intro r hr; have := hw_zero (Real.log r) (by simpa [J, Real.exp_log hr.1] using hr)
  dsimp [w] at this; rw [Real.exp_log hr.1] at this
  exact (mul_eq_zero.mp this).resolve_left (Real.exp_pos _).ne'

private lemma radialMode_eq_zero_of_one_le {N k : ℕ} {p : ℝ} {R t : ℝ≥0∞} {κ : ℝ}
    (hN : 3 ≤ N) (hp_lo : (N : ℝ) / ((N : ℝ) - 1) < p) (hp_hi : p < 2)
    (hR : 0 < R) (hk : 1 ≤ k) (hκ : κ = p ∨ κ = -p)
    {a : ℝ → ℝ} (ha_cd : ContDiffOn ℝ 2 a (radialInterval R))
    (ha_bdd : ∃ C ≥ 0, ∀ r ∈ radialInterval R, r ^ sigmaParam p * |a r| ≤ C)
    (ha_bdry : ∀ R₀ : ℝ, 0 < R₀ → R = ENNReal.ofReal R₀ →
      ContinuousOn a (Ioc 0 R₀) ∧ a R₀ = 0)
    (hode : ∀ r ∈ radialInterval R, -deriv (deriv a) r - ((N : ℝ) - 1) * deriv a r / r +
      sphereEigenvalue N k * a r / r ^ 2 +
      (if t = ⊤ then 0 else
        κ * deriv a r / (betaParam N p * r + t.toReal * r ^ xiParam N p)) = 0) :
    ∀ r ∈ radialInterval R, a r = 0 := by
  obtain ⟨C, hC0, hC⟩ := ha_bdd; have hp1 := one_lt_p_of_div_lt hN hp_lo
  have hσ := sigmaParam_pos hp1 hp_hi; have hβ := betaParam_pos hN hp_lo
  let σ := sigmaParam p
  let d : ℝ → ℝ := fun r ↦
    if t = ⊤ then 0 else κ / (t.toReal * r ^ (xiParam N p - 1) + betaParam N p)
  let g : ℝ → ℝ := fun τ ↦ (N : ℝ) - 2 - 2 * σ - d (Real.exp τ)
  let Ck : ℝ → ℝ := fun τ ↦ -sphereEigenvalue N k - σ * ((N : ℝ) - 2 - σ) + σ * d (Real.exp τ)
  let G : ℝ := |(N : ℝ) - 2 - 2 * σ| + p / betaParam N p
  have h_g : ∀ τ : ℝ, Real.exp τ ∈ radialInterval R → |g τ| ≤ G := fun τ _ ↦ by
    have hd_abs : |d (Real.exp τ)| ≤ p / betaParam N p := by
      dsimp [d]; split_ifs with ht
      · simpa using (div_pos (zero_lt_one.trans hp1) hβ).le
      · rw [abs_div, show |κ| = p by
          rcases hκ with rfl | rfl <;> simp [abs_of_pos (zero_lt_one.trans hp1)]]
        exact div_le_div_of_nonneg_left (zero_lt_one.trans hp1).le hβ (le_trans
          (le_add_of_nonneg_left (mul_nonneg ENNReal.toReal_nonneg
            (Real.rpow_nonneg (Real.exp_pos τ).le _))) (le_abs_self _))
    dsimp [G, g]; linarith [abs_sub ((N : ℝ) - 2 - 2 * σ) (d (Real.exp τ)), hd_abs]
  have h_Ck : ∀ τ : ℝ, Real.exp τ ∈ radialInterval R → Ck τ ≤ -1 := fun τ _ ↦ by
    have heig := le_sphereEigenvalue_of_one_le (N := N) (by omega) hk
    have hd_le : d (Real.exp τ) ≤ p / betaParam N p := by
      dsimp [d]; split_ifs with ht
      · exact (div_pos (zero_lt_one.trans hp1) hβ).le
      · have hden := le_add_of_nonneg_left (mul_nonneg (ENNReal.toReal_nonneg (a := t))
          (Real.rpow_nonneg (Real.exp_pos τ).le (xiParam N p - 1))) (a := betaParam N p)
        exact (div_le_div_of_nonneg_right (by rcases hκ with rfl | rfl <;> linarith)
          (hβ.trans_le hden).le).trans
            (div_le_div_of_nonneg_left (zero_lt_one.trans hp1).le hβ hden)
    have hdim := dim_sub_two_sub_sigmaParam hN hp_lo; have hxi := one_lt_xiParam hN hp_lo
    have hid : -((N : ℝ) - 1) - σ * (1 / betaParam N p) + σ * (p / betaParam N p) =
        -xiParam N p - σ := by
      have hp1' := (sub_pos.mpr hp1).ne'; have hxi1' := (xiParam_sub_one_pos hN hp_lo).ne'
      change -((N : ℝ) - 1) - sigmaParam p * (1 / betaParam N p) +
          sigmaParam p * (p / betaParam N p) = -xiParam N p - sigmaParam p
      rw [sigmaParam_def, betaParam_def, xiParam_def]; field_simp [hp1', hxi1']; ring
    have h1 : σ * d (Real.exp τ) ≤ σ * (p / betaParam N p) := mul_le_mul_of_nonneg_left hd_le hσ.le
    have hCk_le : Ck τ ≤ -((N : ℝ) - 1) - σ * ((N : ℝ) - 2 - σ) + σ * (p / betaParam N p) := by
      dsimp [Ck]; linarith [heig, h1]
    rw [hdim, hid] at hCk_le; exact hCk_le.trans (by dsimp [σ]; linarith [hσ, hxi])
  have h_ode : ∀ τ : ℝ, Real.exp τ ∈ radialInterval R →
      deriv (deriv (fun s ↦ Real.exp (σ * s) * a (Real.exp s))) τ +
        g τ * deriv (fun s ↦ Real.exp (σ * s) * a (Real.exp s)) τ +
        Ck τ * (Real.exp (σ * τ) * a (Real.exp τ)) = 0 := fun τ hτ ↦ by
    let J := (fun s : ℝ ↦ Real.exp s) ⁻¹' radialInterval R
    have hJ_open : IsOpen J := (isOpen_radialInterval R).preimage Real.continuous_exp
    have hω1 : ∀ s ∈ J, HasDerivAt (fun t ↦ Real.exp (σ * t) * a (Real.exp t))
        (σ * (Real.exp (σ * s) * a (Real.exp s)) +
          Real.exp ((σ + 1) * s) * deriv a (Real.exp s)) s := fun s hs ↦ by
      have ha_d : HasDerivAt a (deriv a (Real.exp s)) (Real.exp s) :=
        (((ha_cd.of_le one_le_two).contDiffAt
          ((isOpen_radialInterval R).mem_nhds hs)).differentiableAt one_ne_zero).hasDerivAt
      have he1 : HasDerivAt (fun t ↦ Real.exp (σ * t)) (σ * Real.exp (σ * s)) s :=
        ((Real.hasDerivAt_exp (σ * s)).comp s ((hasDerivAt_id s).const_mul σ)).congr_deriv (by ring)
      have hexp : Real.exp ((σ + 1) * s) = Real.exp (σ * s) * Real.exp s := by
        rw [← Real.exp_add, show σ * s + s = (σ + 1) * s by ring]
      refine ((he1.mul (ha_d.comp s (Real.hasDerivAt_exp s))).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
      dsimp only [Function.comp_apply]; rw [hexp]; ring
    have hev : deriv (fun t ↦ Real.exp (σ * t) * a (Real.exp t)) =ᶠ[𝓝 τ] fun s ↦
        σ * (Real.exp (σ * s) * a (Real.exp s)) +
          Real.exp ((σ + 1) * s) * deriv a (Real.exp s) := by
      filter_upwards [hJ_open.mem_nhds hτ] with s hs; exact (hω1 s hs).deriv
    have ha2_d : HasDerivAt (deriv a) (deriv (deriv a) (Real.exp τ)) (Real.exp τ) :=
      (((ha_cd.deriv_of_isOpen (isOpen_radialInterval R) (by norm_num)).contDiffAt
        ((isOpen_radialInterval R).mem_nhds hτ)).differentiableAt one_ne_zero).hasDerivAt
    have he2 : HasDerivAt (fun t ↦ Real.exp ((σ + 1) * t)) ((σ + 1) * Real.exp ((σ + 1) * τ)) τ :=
      ((Real.hasDerivAt_exp ((σ + 1) * τ)).comp τ
        ((hasDerivAt_id τ).const_mul (σ + 1))).congr_deriv (by ring)
    have hω2 : HasDerivAt (fun s ↦ σ * (Real.exp (σ * s) * a (Real.exp s)) +
          Real.exp ((σ + 1) * s) * deriv a (Real.exp s))
        (σ * (σ * (Real.exp (σ * τ) * a (Real.exp τ)) +
            Real.exp ((σ + 1) * τ) * deriv a (Real.exp τ)) +
          ((σ + 1) * Real.exp ((σ + 1) * τ) * deriv a (Real.exp τ) +
            Real.exp ((σ + 1) * τ) * (deriv (deriv a) (Real.exp τ) * Real.exp τ))) τ :=
      (((hω1 τ hτ).const_mul σ).add
        (he2.mul (ha2_d.comp τ (Real.hasDerivAt_exp τ)))).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl)
    rw [hev.deriv_eq, hω2.deriv, (hω1 τ hτ).deriv]
    have hode_τ := hode (Real.exp τ) hτ; set r := Real.exp τ; have hr := Real.exp_pos τ
    have hdrift : (if t = ⊤ then 0 else κ * deriv a r /
        (betaParam N p * r + t.toReal * r ^ xiParam N p)) = d r * deriv a r / r := by
      dsimp [d]; split_ifs with ht
      · simp
      · have hr_xi : r ^ xiParam N p = r * r ^ (xiParam N p - 1) := by
          rw [mul_comm, ← Real.rpow_add_one hr.ne', sub_add_cancel]
        have hden1 : t.toReal * r ^ (xiParam N p - 1) + betaParam N p ≠ 0 := by
          have h1 : 0 ≤ t.toReal * r ^ (xiParam N p - 1) :=
            mul_nonneg (ENNReal.toReal_nonneg (a := t)) (Real.rpow_nonneg hr.le _)
          linarith [hβ]
        have hden2 : betaParam N p + t.toReal * r ^ (xiParam N p - 1) ≠ 0 := by
          rw [add_comm]; exact hden1
        rw [hr_xi]; field_simp [hr.ne', hden1, hden2]; ring
    rw [hdrift] at hode_τ
    have hexp1 : Real.exp ((σ + 1) * τ) = Real.exp (σ * τ) * r := by
      rw [← Real.exp_add, show σ * τ + τ = (σ + 1) * τ by ring]
    have hexp2 : Real.exp ((σ + 1) * τ) * r = Real.exp (σ * τ) * r ^ 2 := by rw [hexp1]; ring
    have hode_mul := congrArg (fun z ↦ Real.exp (σ * τ) * r ^ 2 * z) hode_τ
    simp only [mul_zero] at hode_mul; have hr' : r ≠ 0 := hr.ne'
    have hrel : Real.exp (σ * τ) * r ^ 2 * (-deriv (deriv a) r - ((N : ℝ) - 1) * deriv a r / r +
        sphereEigenvalue N k * a r / r ^ 2 + d r * deriv a r / r) =
        -(Real.exp ((σ + 1) * τ) * r * deriv (deriv a) r) -
          ((N : ℝ) - 1 - d r) * (Real.exp ((σ + 1) * τ) * deriv a r) +
          sphereEigenvalue N k * (Real.exp (σ * τ) * a r) := by
      rw [hexp2, hexp1]; field_simp [hr']; ring
    rw [hrel] at hode_mul; dsimp [g, Ck]; change _ + _ + _ = 0; linear_combination -hode_mul
  exact phragmen_lindelof_barrier_zero hR (by positivity) hC0 ha_cd hC ha_bdry h_g h_Ck h_ode

private lemma const_mul_deriv_eq_zero_of_decay {p : ℝ} {R : ℝ≥0∞} (hR : 0 < R) {a μ : ℝ → ℝ}
    {C α K : ℝ} (hα : α < 0) (hK : 0 < K)
    (hC : ∀ r ∈ radialInterval R, r ^ (sigmaParam p + 1) * |deriv a r| ≤ C)
    (hμ_pos : ∀ r ∈ radialInterval R, 0 < μ r)
    (hder : ∀ r ∈ radialInterval R, HasDerivAt (fun s ↦ μ s * deriv a s) 0 r)
    (hμ_lo : ∀ r ∈ radialInterval R, K * r ^ α ≤ r ^ (sigmaParam p + 1) / μ r) :
    ∀ r ∈ radialInterval R, deriv a r = 0 := by
  obtain ⟨C₀, hC₀⟩ := (isOpen_radialInterval R).exists_is_const_of_deriv_eq_zero
    (convex_radialInterval R).isPreconnected
    (fun r hr ↦ (hder r hr).differentiableAt.differentiableWithinAt) fun r hr ↦ (hder r hr).deriv
  have hC₀_zero : C₀ = 0 := by
    by_contra hne
    have hmem : radialInterval R ∈ 𝓝[>] (0 : ℝ) := by
      rcases eq_or_lt_of_le (le_top : R ≤ ⊤) with rfl | hRtop
      · rw [radialInterval_top]; exact self_mem_nhdsWithin
      · rw [radialInterval_lt_top hR hRtop]
        exact Ioo_mem_nhdsGT (ENNReal.toReal_pos hR.ne' hRtop.ne)
    obtain ⟨r, hrC, hr⟩ := (((tendsto_rpow_neg_nhdsGT_zero hα).const_mul_atTop
      (mul_pos (abs_pos.mpr hne) hK)).eventually_gt_atTop C |>.and hmem).exists
    have hμp := hμ_pos r hr
    have hda : |deriv a r| = |C₀| / μ r := by
      rw [← hC₀ r hr, abs_mul, abs_of_pos hμp, mul_div_cancel_left₀ _ hμp.ne']
    have hle : |C₀| * K * r ^ α ≤ C := by
      calc |C₀| * K * r ^ α = |C₀| * (K * r ^ α) := by ring
        _ ≤ |C₀| * (r ^ (sigmaParam p + 1) / μ r) :=
            mul_le_mul_of_nonneg_left (hμ_lo r hr) (abs_nonneg C₀)
        _ = r ^ (sigmaParam p + 1) * (|C₀| / μ r) := by ring
        _ = r ^ (sigmaParam p + 1) * |deriv a r| := by rw [hda]
        _ ≤ C := hC r hr
    exact hrC.not_ge hle
  intro r hr; have hmul0 : μ r * deriv a r = 0 := by simpa [hC₀_zero] using hC₀ r hr
  exact (mul_eq_zero.mp hmul0).resolve_left (hμ_pos r hr).ne'

private lemma deriv_eq_zero_of_neg_zero_mode {N : ℕ} {p : ℝ} {R t : ℝ≥0∞}
    (hN : 3 ≤ N) (hp_lo : (N : ℝ) / ((N : ℝ) - 1) < p) (hR : 0 < R)
    {a : ℝ → ℝ} (ha_cd : ContDiffOn ℝ 2 a (radialInterval R))
    (ha_bdd : ∃ C ≥ 0, ∀ r ∈ radialInterval R, r ^ (sigmaParam p + 1) * |deriv a r| ≤ C)
    (hode : ∀ r ∈ radialInterval R, -deriv (deriv a) r - ((N : ℝ) - 1) * deriv a r / r +
      (if t = ⊤ then 0 else
        (-p) * deriv a r / (betaParam N p * r + t.toReal * r ^ xiParam N p)) = 0) :
    ∀ r ∈ radialInterval R, deriv a r = 0 := by
  obtain ⟨C, _, hC⟩ := ha_bdd; have hp1 := one_lt_p_of_div_lt hN hp_lo
  have hβ := betaParam_pos hN hp_lo
  by_cases ht : t = ⊤
  · refine const_mul_deriv_eq_zero_of_decay hR (μ := fun r ↦ r ^ ((N : ℝ) - 1))
      (α := sigmaParam p + 2 - (N : ℝ))
      (by rw [sigmaParam_add_two_sub_dim hN hp_lo]; exact neg_lt_zero.mpr (one_div_pos.mpr hβ))
      one_pos hC (fun r hr ↦ Real.rpow_pos_of_pos hr.1 _) (fun r hr ↦ ?_) (fun r hr ↦ ?_)
    · have hμ := Real.hasDerivAt_rpow_const (p := (N : ℝ) - 1) (Or.inl hr.1.ne')
      have hda := (((ha_cd.deriv_of_isOpen (isOpen_radialInterval R) (by norm_num)).contDiffAt
        ((isOpen_radialInterval R).mem_nhds hr)).differentiableAt one_ne_zero).hasDerivAt
      refine (hμ.mul hda).congr_deriv ?_
      have hode_r := hode r hr; simp only [ht, ↓reduceIte, add_zero] at hode_r
      rw [show r ^ ((N : ℝ) - 1 - 1) = r ^ ((N : ℝ) - 1) / r by
        rw [Real.rpow_sub hr.1, Real.rpow_one]]
      have : r ^ ((N : ℝ) - 1) * (-deriv (deriv a) r - ((N : ℝ) - 1) * deriv a r / r) = 0 := by
        rw [hode_r, mul_zero]
      linear_combination -this
    · rw [one_mul, div_eq_mul_inv, ← Real.rpow_neg hr.1.le, ← Real.rpow_add hr.1]
      exact le_of_eq (congrArg (r ^ ·) (by ring))
  · let A : ℝ → ℝ := fun r ↦ t.toReal * r ^ (xiParam N p - 1) + betaParam N p
    have hA_pos : ∀ r > 0, 0 < A r := fun r hr ↦ by
      have h1 : 0 ≤ t.toReal * r ^ (xiParam N p - 1) :=
        mul_nonneg ENNReal.toReal_nonneg (Real.rpow_nonneg hr.le _)
      dsimp [A]; linarith
    let q : ℝ := p / (p - 1)
    have hq_pos : 0 < q := div_pos (zero_lt_one.trans hp1) (sub_pos.mpr hp1)
    let μ : ℝ → ℝ := fun r ↦ r ^ ((N : ℝ) - 1 + p / betaParam N p) * A r ^ (-q)
    refine const_mul_deriv_eq_zero_of_decay hR (μ := μ)
      (α := sigmaParam p + 2 - (N : ℝ) - p / betaParam N p)
      (by rw [sigmaParam_add_two_sub_dim hN hp_lo]
          linarith [one_div_pos.mpr hβ, div_pos (zero_lt_one.trans hp1) hβ])
      (Real.rpow_pos_of_pos hβ q) hC
      (fun r hr ↦ mul_pos (Real.rpow_pos_of_pos hr.1 _) (Real.rpow_pos_of_pos (hA_pos r hr.1) _))
      (fun r hr ↦ ?_) (fun r hr ↦ ?_)
    · have hA_d : HasDerivAt A (t.toReal * (xiParam N p - 1) * r ^ (xiParam N p - 2)) r :=
        (((Real.hasDerivAt_rpow_const (p := xiParam N p - 1) (Or.inl hr.1.ne')).const_mul
          t.toReal).add_const (betaParam N p)).congr_deriv
          (by rw [show xiParam N p - 1 - 1 = xiParam N p - 2 by ring]; ring)
      have hAq_d : HasDerivAt (fun s ↦ A s ^ (-q))
          (-q * A r ^ (-q - 1) * (t.toReal * (xiParam N p - 1) * r ^ (xiParam N p - 2))) r :=
        ((Real.hasDerivAt_rpow_const (p := -q) (Or.inl (hA_pos r hr.1).ne')).comp r
          hA_d).congr_deriv (by ring)
      have hda := (((ha_cd.deriv_of_isOpen (isOpen_radialInterval R) (by norm_num)).contDiffAt
        ((isOpen_radialInterval R).mem_nhds hr)).differentiableAt one_ne_zero).hasDerivAt
      refine (((Real.hasDerivAt_rpow_const (p := (N : ℝ) - 1 + p / betaParam N p)
        (Or.inl hr.1.ne')).mul hAq_d).mul hda).congr_deriv ?_
      have hode_r := hode r hr; simp only [ht, ↓reduceIte] at hode_r
      have hr_pow1 : r ^ ((N : ℝ) - 1 + p / betaParam N p - 1) =
          r ^ ((N : ℝ) - 1 + p / betaParam N p) / r := by rw [Real.rpow_sub hr.1, Real.rpow_one]
      have hA_pow1 : A r ^ (-q - 1) = A r ^ (-q) / A r := by
        rw [Real.rpow_sub (hA_pos r hr.1), Real.rpow_one]
      have hr_xi1 : r ^ (xiParam N p - 2) * r = r ^ (xiParam N p - 1) := by
        rw [← Real.rpow_add_one hr.1.ne']; congr 1; ring
      have hr_xi2 : r ^ xiParam N p = r * r ^ (xiParam N p - 1) := by
        rw [mul_comm, ← Real.rpow_add_one hr.1.ne', sub_add_cancel]
      have hq_xi : q * (xiParam N p - 1) = p / betaParam N p := by
        dsimp [q]; rw [← mul_xiParam_sub_one_div_sub_one hN hp_lo]; ring
      have h_alg : ((N : ℝ) - 1 + p / betaParam N p) / r -
          q * (t.toReal * (xiParam N p - 1) * r ^ (xiParam N p - 2)) / A r =
          ((N : ℝ) - 1) / r + p / (betaParam N p * r + t.toReal * r ^ xiParam N p) := by
        have hAr' := (hA_pos r hr.1).ne'; have hr' := hr.1.ne'
        rw [show betaParam N p * r + t.toReal * r ^ xiParam N p = r * A r from by
          dsimp [A]; rw [hr_xi2]; ring]
        calc ((N : ℝ) - 1 + p / betaParam N p) / r -
              q * (t.toReal * (xiParam N p - 1) * r ^ (xiParam N p - 2)) / A r
            = ((N : ℝ) - 1) / r + (p / betaParam N p * A r - (q * (xiParam N p - 1)) *
                (t.toReal * (r ^ (xiParam N p - 2) * r))) / (r * A r) := by
              field_simp [hr', hAr']; ring
          _ = ((N : ℝ) - 1) / r + (p / betaParam N p * A r -
                p / betaParam N p * (t.toReal * r ^ (xiParam N p - 1))) / (r * A r) := by
              rw [hq_xi, hr_xi1]
          _ = ((N : ℝ) - 1) / r + p / (r * A r) := by
              dsimp [A]; field_simp [hβ.ne', hr', hAr']; ring
      rw [hr_pow1, hA_pow1]
      have hμ_ode : μ r * (-deriv (deriv a) r - ((N : ℝ) - 1) * deriv a r / r +
          (-p) * deriv a r / (betaParam N p * r + t.toReal * r ^ xiParam N p)) = 0 := by
        rw [hode_r, mul_zero]
      have h1 : (((N : ℝ) - 1 + p / betaParam N p) * (r ^ ((N : ℝ) - 1 + p / betaParam N p) / r) *
          A r ^ (-q) + r ^ ((N : ℝ) - 1 + p / betaParam N p) *
          (-q * (A r ^ (-q) / A r) * (t.toReal * (xiParam N p - 1) * r ^ (xiParam N p - 2)))) *
          deriv a r = μ r * (((N : ℝ) - 1) / r +
            p / (betaParam N p * r + t.toReal * r ^ xiParam N p)) * deriv a r := by
        rw [← h_alg]; dsimp [μ]; ring
      rw [h1]; dsimp [μ] at *; linear_combination -hμ_ode
    · have hAq : betaParam N p ^ q ≤ A r ^ q := Real.rpow_le_rpow hβ.le
        (le_add_of_nonneg_left (mul_nonneg ENNReal.toReal_nonneg (Real.rpow_nonneg hr.1.le _)))
        hq_pos.le
      have hrpow : r ^ (sigmaParam p + 2 - (N : ℝ) - p / betaParam N p) =
          r ^ (sigmaParam p + 1) * r ^ (-((N : ℝ) - 1 + p / betaParam N p)) := by
        rw [← Real.rpow_add hr.1]; congr 1; ring
      have hr1 := (Real.rpow_pos_of_pos hr.1 ((N : ℝ) - 1 + p / betaParam N p)).ne'
      have haq := (Real.rpow_pos_of_pos (hA_pos r hr.1) q).ne'
      calc betaParam N p ^ q * r ^ (sigmaParam p + 2 - (N : ℝ) - p / betaParam N p)
          ≤ A r ^ q * r ^ (sigmaParam p + 2 - (N : ℝ) - p / betaParam N p) :=
            mul_le_mul_of_nonneg_right hAq (Real.rpow_nonneg hr.1.le _)
        _ = r ^ (sigmaParam p + 1) / μ r := by
            dsimp [μ]; rw [hrpow, Real.rpow_neg hr.1.le, Real.rpow_neg (hA_pos r hr.1).le]
            field_simp [hr1, haq]

/-! ### 5. Kernel Uniqueness Theorems for $L_0^\pm$ and $L_t^\pm$ -/

private lemma eq_zero_of_forall_sphericalMode_eq_zero {N : ℕ} {R : ℝ≥0∞} {φ : Euc N → ℝ}
    (hφ : ContinuousOn φ (puncturedDomain N R))
    (hmodes : ∀ (k : ℕ) (Y : C(UnitS N, ℝ)), Y ∈ MvPolynomial.sphericalHarmonicSubmodule (Fin N) k →
      ∀ r ∈ radialInterval R, sphericalMode φ Y r = 0) : ∀ x ∈ puncturedDomain N R, φ x = 0 := by
  intro x hx; have hx0 : x ≠ 0 := (mem_puncturedDomain_iff.mp hx).2
  have hr : ‖x‖ ∈ radialInterval R :=
    ⟨norm_pos_iff.mpr hx0, by rw [ofReal_norm]; exact (mem_puncturedDomain_iff.mp hx).1⟩
  let g : C(UnitS N, ℝ) := ⟨fun θ ↦ φ (‖x‖ • (θ : Euc N)),
    hφ.comp_continuous (continuous_subtype_val.const_smul ‖x‖) (smul_sphere_mem_puncturedDomain hr)⟩
  have hg0 : g = 0 := eq_zero_of_forall_integral_sphericalHarmonic_mul_eq_zero fun k Y hY ↦ by
    simpa [g, sphericalMode_def] using hmodes k Y hY ‖x‖ hr
  let θx : UnitS N := ⟨‖x‖⁻¹ • x, mem_sphere_zero_iff_norm.mpr (norm_smul_inv_norm hx0)⟩
  simpa [g, θx, smul_inv_smul₀ (norm_pos_iff.mpr hx0).ne'] using congrArg (· θx) hg0

private lemma sphericalMode_eq_zero_of_one_le_of_solvesLtOn {N k : ℕ} {p : ℝ} {R t : ℝ≥0∞} {κ : ℝ}
    (hN : 3 ≤ N) (hp_lo : (N : ℝ) / ((N : ℝ) - 1) < p) (hp_hi : p < 2) (hR : 0 < R) (hk : 1 ≤ k)
    (hκ : κ = p ∨ κ = -p) {φ : Euc N → ℝ} (hφ : isWeightedC1ZeroOn N p R φ)
    (hsol : solvesLtOn N p R t κ φ 0) {Y : C(UnitS N, ℝ)}
    (hY : Y ∈ MvPolynomial.sphericalHarmonicSubmodule (Fin N) k) :
    ∀ r ∈ radialInterval R, sphericalMode φ Y r = 0 := by
  obtain ⟨C, hC0, hC⟩ := exists_weighted_sphericalMode_le_of_isWeightedC1ZeroOn hφ Y
  exact radialMode_eq_zero_of_one_le hN hp_lo hp_hi hR hk hκ
    (contDiffOn_two_sphericalMode_of_solvesLtOn hN hp_lo hsol hY)
    ⟨C, hC0, fun s hs ↦ le_trans (le_add_of_nonneg_right
      (mul_nonneg (Real.rpow_nonneg hs.1.le _) (abs_nonneg _))) (hC s hs.1 hs.2)⟩
    (fun R₀ hR₀ hReq ↦ continuousOn_sphericalMode_of_isWeightedC1ZeroOn hR₀ hReq hφ Y)
    (fun s hs ↦ sphericalMode_ode_of_solvesLtOn hN hp_lo hsol hY hs.1 hs.2)

/-- **Kernel uniqueness for `L_t^+` across all `0 < R ≤ ∞` and `0 ≤ t ≤ ∞`**: any `C¹` function
with weighted `C¹` decay, zero boundary value when `R < ∞`, and zero spherical means solving
`L_t^+ φ = 0` on `puncturedDomain N R` vanishes identically. -/
theorem eq_zero_of_solvesLtOn_pos {N : ℕ} {p : ℝ} {R t : ℝ≥0∞}
    (hN : 3 ≤ N) (hp_lo : (N : ℝ) / ((N : ℝ) - 1) < p) (hp_hi : p < 2) (hR : 0 < R)
    {φ : EuclideanSpace ℝ (Fin N) → ℝ} (hφ : isWeightedC1ZeroOn N p R φ)
    (hmean : hasZeroSphericalMeanOn N R φ) (hsol : solvesLtOn N p R t p φ 0) :
    ∀ x ∈ puncturedDomain N R, φ x = 0 := by
  refine eq_zero_of_forall_sphericalMode_eq_zero
    ((isWeightedC1ZeroOn_def N p R φ).mp hφ).1.continuousOn fun k Y hY r hr ↦ ?_
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · obtain ⟨c, hc⟩ := exists_eq_const_of_mem_sphericalHarmonicSubmodule_zero hY
    simp_rw [sphericalMode_def, hc, integral_mul_const]
    rw [(hasZeroSphericalMeanOn_def N R φ).mp hmean r hr.1 hr.2, zero_mul]
  · exact sphericalMode_eq_zero_of_one_le_of_solvesLtOn hN hp_lo hp_hi hR hk (Or.inl rfl)
      hφ hsol hY r hr

/-- **Liouville rigidity for `L_t^-` on `ℝ^N \ {0}` (`R = ∞`)**: any `C¹` solution of
`L_t^- φ = 0` on `ℝ^N \ {0}` satisfying `‖x‖ ^ (σ + 1) * ‖∇ φ x‖ ≤ C` is constant. -/
theorem eq_const_of_solvesLtOn_top_neg {N : ℕ} {p : ℝ} {t : ℝ≥0∞}
    (hN : 3 ≤ N) (hp_lo : (N : ℝ) / ((N : ℝ) - 1) < p) (hp_hi : p < 2)
    {φ : EuclideanSpace ℝ (Fin N) → ℝ} (hφ : ContDiffOn ℝ 1 φ (puncturedDomain N ⊤))
    (hgrad : ∃ C ≥ 0, ∀ x ∈ puncturedDomain N ⊤, ‖x‖ ^ (sigmaParam p + 1) * ‖∇ φ x‖ ≤ C)
    (hsol : solvesLtOn N p ⊤ t (-p) φ 0) : ∃ c : ℝ, ∀ x ∈ puncturedDomain N ⊤, φ x = c := by
  obtain ⟨M, hM0, hM⟩ := hgrad; have hp1 := one_lt_p_of_div_lt hN hp_lo
  have hmodes1 : ∀ (k : ℕ), 1 ≤ k → ∀ (Y : C(UnitS N, ℝ)),
      Y ∈ MvPolynomial.sphericalHarmonicSubmodule (Fin N) k → ∀ r > 0, sphericalMode φ Y r = 0 :=
    fun k hk Y hY r hr0 ↦ by
      obtain ⟨C, hC0, hC⟩ :=
        exists_weighted_sphericalMode_le_of_weighted_grad_le hN hp1 hk hφ hM0 hM hY
      refine radialMode_eq_zero_of_one_le hN hp_lo hp_hi ENNReal.zero_lt_top hk (Or.inr rfl)
        (contDiffOn_two_sphericalMode_of_solvesLtOn hN hp_lo hsol hY)
        ⟨C, hC0, fun s hs ↦ le_trans (le_add_of_nonneg_right (mul_nonneg
          (Real.rpow_nonneg hs.1.le _) (abs_nonneg _))) (hC s hs.1 hs.2)⟩
        (fun _ _ htop ↦ False.elim (ENNReal.top_ne_ofReal htop))
        (fun s hs ↦ sphericalMode_ode_of_solvesLtOn hN hp_lo hsol hY hs.1 hs.2)
        r ⟨hr0, ENNReal.ofReal_lt_top⟩
  let Y₁ : C(UnitS N, ℝ) := MvPolynomial.sphereEval 1
  have hY₁ : Y₁ ∈ MvPolynomial.sphericalHarmonicSubmodule (Fin N) 0 :=
    MvPolynomial.sphereEval_one_mem_sphericalHarmonicSubmodule_zero
  have : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp (by omega)
  have : Nontrivial (Euc N) := inferInstance
  have : NeZero (sphMeas N) := ⟨(volume : Measure (Euc N)).toSphere_ne_zero⟩
  have hder0 : ∀ r ∈ radialInterval ⊤, deriv (sphericalMode φ Y₁) r = 0 :=
    deriv_eq_zero_of_neg_zero_mode hN hp_lo ENNReal.zero_lt_top
      (contDiffOn_two_sphericalMode_of_solvesLtOn hN hp_lo hsol hY₁)
      ⟨(sphMeas N).real univ * ‖Y₁‖ * M, mul_nonneg (mul_nonneg measureReal_nonneg (norm_nonneg Y₁))
        hM0, fun r hr ↦ weighted_deriv_sphericalMode_le hφ hM Y₁ hr.1 hr.2⟩
      (fun r hr ↦ by simpa using sphericalMode_ode_of_solvesLtOn hN hp_lo hsol hY₁ hr.1 hr.2)
  obtain ⟨A, hA⟩ := (isOpen_radialInterval ⊤).exists_is_const_of_deriv_eq_zero
    (convex_radialInterval ⊤).isPreconnected
    ((contDiffOn_one_sphericalMode hφ Y₁).differentiableOn one_ne_zero) hder0
  refine ⟨A / (sphMeas N).real univ, fun x hx ↦ ?_⟩
  have hx0 : x ≠ 0 := (mem_puncturedDomain_iff.mp hx).2
  have hr : ‖x‖ ∈ radialInterval ⊤ := ⟨norm_pos_iff.mpr hx0, ENNReal.ofReal_lt_top⟩
  let g : C(UnitS N, ℝ) := ⟨fun θ ↦ φ (‖x‖ • (θ : Euc N)),
    hφ.continuousOn.comp_continuous (continuous_subtype_val.const_smul ‖x‖)
      (smul_sphere_mem_puncturedDomain hr)⟩
  obtain ⟨cr, hcr⟩ := exists_eq_const_of_forall_one_le_sphericalHarmonic_ort (g := g)
    fun k hk Y hY ↦ by simpa [g, sphericalMode_def] using hmodes1 k hk Y hY ‖x‖ hr.1
  have hmode_A : sphericalMode φ Y₁ ‖x‖ = (sphMeas N).real univ * cr := by
    have hφ_cr : ∀ θ : UnitS N, φ (‖x‖ • (θ : Euc N)) = cr := fun θ ↦ by simpa [g] using hcr θ
    simp_rw [sphericalMode_def, show ∀ θ, Y₁ θ = 1 from fun θ ↦ by simp [Y₁], mul_one, hφ_cr,
      integral_const, smul_eq_mul]
  have hcr_eq : cr = A / (sphMeas N).real univ := by
    rw [← hA ‖x‖ hr, hmode_A, mul_comm, mul_div_cancel_right₀ _ measureReal_univ_ne_zero]
  let θx : UnitS N := ⟨‖x‖⁻¹ • x, mem_sphere_zero_iff_norm.mpr (norm_smul_inv_norm hx0)⟩
  simpa [g, θx, smul_inv_smul₀ (norm_pos_iff.mpr hx0).ne', hcr_eq] using hcr θx

/-- **Kernel uniqueness for `L_t^-` across all `0 < R ≤ ∞` and `0 ≤ t ≤ ∞` without a zero-mean
hypothesis**: any `isWeightedC1ZeroOn N p R φ` solving `L_t^- φ = 0` on `puncturedDomain N R`
vanishes identically. -/
theorem eq_zero_of_solvesLtOn_neg {N : ℕ} {p : ℝ} {R t : ℝ≥0∞}
    (hN : 3 ≤ N) (hp_lo : (N : ℝ) / ((N : ℝ) - 1) < p) (hp_hi : p < 2) (hR : 0 < R)
    {φ : EuclideanSpace ℝ (Fin N) → ℝ} (hφ : isWeightedC1ZeroOn N p R φ)
    (hsol : solvesLtOn N p R t (-p) φ 0) : ∀ x ∈ puncturedDomain N R, φ x = 0 := by
  have : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp (by omega)
  have : Nontrivial (Euc N) := inferInstance
  obtain ⟨hφ_cd, _, Cφ, hCφ0, hCφ⟩ := (isWeightedC1ZeroOn_def N p R φ).mp hφ
  rcases eq_or_lt_of_le (le_top : R ≤ ⊤) with rfl | hRtop
  · obtain ⟨c, hc⟩ := eq_const_of_solvesLtOn_top_neg hN hp_lo hp_hi hφ_cd ⟨Cφ, hCφ0, fun x hx ↦
      le_trans (le_add_of_nonneg_left
        (mul_nonneg (Real.rpow_nonneg (norm_nonneg x) _) (abs_nonneg _))) (hCφ x hx)⟩ hsol
    have hc0 : c = 0 := by
      by_contra hne; have hσ := sigmaParam_pos (one_lt_p_of_div_lt hN hp_lo) hp_hi
      obtain ⟨r, hrC, hr1⟩ := (((tendsto_rpow_atTop hσ).const_mul_atTop
        (abs_pos.mpr hne)).eventually_gt_atTop Cφ |>.and (eventually_gt_atTop (0 : ℝ))).exists
      obtain ⟨u, hu⟩ := exists_norm_eq (E := Euc N) (by norm_num : (0 : ℝ) ≤ 1)
      have hnorm : ‖r • u‖ = r := by rw [norm_smul, hu, mul_one, Real.norm_of_nonneg hr1.le]
      have hmem : r • u ∈ puncturedDomain N ⊤ := by
        refine mem_puncturedDomain_iff.mpr ⟨?_, norm_ne_zero_iff.mp (by rw [hnorm]; exact hr1.ne')⟩
        rw [← ofReal_norm]; exact ENNReal.ofReal_lt_top
      have hbd := hCφ (r • u) hmem; rw [hnorm, hc _ hmem] at hbd
      linarith [mul_nonneg (Real.rpow_nonneg hr1.le (sigmaParam p + 1)) (norm_nonneg (∇ φ (r • u)))]
    exact fun x hx ↦ (hc x hx).trans hc0
  · refine eq_zero_of_forall_sphericalMode_eq_zero hφ_cd.continuousOn fun k Y hY r hr ↦ ?_
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · have hR₀_pos := ENNReal.toReal_pos hR.ne' hRtop.ne
      have hR_eq : R = ENNReal.ofReal R.toReal := (ENNReal.ofReal_toReal hRtop.ne).symm
      obtain ⟨C, hC0, hC⟩ := exists_weighted_sphericalMode_le_of_isWeightedC1ZeroOn hφ Y
      have hder0 : ∀ s ∈ radialInterval R, deriv (sphericalMode φ Y) s = 0 :=
        deriv_eq_zero_of_neg_zero_mode hN hp_lo hR
          (contDiffOn_two_sphericalMode_of_solvesLtOn hN hp_lo hsol hY)
          ⟨C, hC0, fun s hs ↦ le_trans (le_add_of_nonneg_left
            (mul_nonneg (Real.rpow_nonneg hs.1.le _) (abs_nonneg _))) (hC s hs.1 hs.2)⟩
          (fun s hs ↦ by simpa using sphericalMode_ode_of_solvesLtOn hN hp_lo hsol hY hs.1 hs.2)
      obtain ⟨ha_cont, ha_zero⟩ :=
        continuousOn_sphericalMode_of_isWeightedC1ZeroOn hR₀_pos hR_eq hφ Y
      have hr_Ioo : r ∈ Ioo 0 R.toReal := by rwa [← radialInterval_lt_top hR hRtop]
      obtain ⟨c₀, hc₀⟩ := isOpen_Ioo.exists_is_const_of_deriv_eq_zero isPreconnected_Ioo
        ((contDiffOn_one_sphericalMode hφ_cd Y).differentiableOn one_ne_zero |>.mono
          (by change Ioo 0 R.toReal ⊆ radialInterval R; rw [radialInterval_lt_top hR hRtop]))
        (fun s hs ↦ hder0 s (by rwa [radialInterval_lt_top hR hRtop]))
      have hconst {s : ℝ} (hs : s ∈ Ioo 0 R.toReal) : sphericalMode φ Y s = sphericalMode φ Y r :=
        (hc₀ s hs).trans (hc₀ r hr_Ioo).symm
      have hlim : Tendsto (sphericalMode φ Y) (𝓝[<] R.toReal) (𝓝 (sphericalMode φ Y r)) :=
        tendsto_const_nhds.congr'
          (Filter.eventually_of_mem (Ioo_mem_nhdsLT hR₀_pos) fun s hs ↦ (hconst hs).symm)
      have hlim2 : Tendsto (sphericalMode φ Y) (𝓝[<] R.toReal) (𝓝 0) := by
        rw [← ha_zero]; exact (ha_cont R.toReal ⟨hR₀_pos, le_rfl⟩).tendsto.mono_left
          (nhdsWithin_le_iff.mpr (Filter.eventually_of_mem (Ioo_mem_nhdsLT hR₀_pos)
            fun s hs ↦ ⟨hs.1, hs.2.le⟩))
      exact tendsto_nhds_unique hlim hlim2
    · exact sphericalMode_eq_zero_of_one_le_of_solvesLtOn hN hp_lo hp_hi hR hk (Or.inr rfl)
        hφ hsol hY r hr

/-- Unified kernel uniqueness for `L_t^κ` (`κ = p ∨ κ = -p`) on zero-spherical-mean functions
for all `0 < R ≤ ∞` and `0 ≤ t ≤ ∞`. -/
theorem eq_zero_of_hasZeroSphericalMeanOn_of_solvesLtOn {N : ℕ} {p : ℝ} {R t : ℝ≥0∞} {κ : ℝ}
    (hN : 3 ≤ N) (hp_lo : (N : ℝ) / ((N : ℝ) - 1) < p) (hp_hi : p < 2) (hR : 0 < R)
    (hκ : κ = p ∨ κ = -p) {φ : EuclideanSpace ℝ (Fin N) → ℝ} (hφ : isWeightedC1ZeroOn N p R φ)
    (hmean : hasZeroSphericalMeanOn N R φ) (hsol : solvesLtOn N p R t κ φ 0) :
    ∀ x ∈ puncturedDomain N R, φ x = 0 := by
  rcases hκ with rfl | rfl
  · exact eq_zero_of_solvesLtOn_pos hN hp_lo hp_hi hR hφ hmean hsol
  · exact eq_zero_of_solvesLtOn_neg hN hp_lo hp_hi hR hφ hsol

/-- **Kernel triviality for `L_0^±` on `puncturedDomain N R`**: any weighted `C¹` zero-boundary
function with zero spherical means solving `L_0^κ φ = 0` (`κ = p` or `-p`) vanishes identically. -/
theorem eq_zero_of_solvesLtOn_zero {N : ℕ} {p : ℝ} {R : ℝ≥0∞} {κ : ℝ}
    (hN : 3 ≤ N) (hp_lo : (N : ℝ) / ((N : ℝ) - 1) < p) (hp_hi : p < 2) (hR : 0 < R)
    (hκ : κ = p ∨ κ = -p) {φ : EuclideanSpace ℝ (Fin N) → ℝ} (hφ : isWeightedC1ZeroOn N p R φ)
    (hmean : hasZeroSphericalMeanOn N R φ) (hsol : solvesLtOn N p R 0 κ φ 0) :
    ∀ x ∈ puncturedDomain N R, φ x = 0 :=
  eq_zero_of_hasZeroSphericalMeanOn_of_solvesLtOn hN hp_lo hp_hi hR hκ hφ hmean hsol

/-- **Kernel triviality for `L_0^±` on `zeroMeanC1Subspace N p`** (unit ball). -/
theorem eq_zero_of_mem_zeroMeanC1Subspace_of_solvesLt_zero {N : ℕ} {p κ : ℝ}
    (hN : 3 ≤ N) (hp_lo : (N : ℝ) / ((N : ℝ) - 1) < p) (hp_hi : p < 2) (hκ : κ = p ∨ κ = -p)
    {φ : WeightedC1ZeroSpace N p} (hφ : φ ∈ zeroMeanC1Subspace N p) (hsol : solvesLt N p 0 κ φ 0) :
    φ = 0 :=
  WeightedC1ZeroSpace.ext_puncturedBall fun x hx ↦
    eq_zero_of_solvesLtOn_zero hN hp_lo hp_hi zero_lt_one hκ (isWeightedC1ZeroOn_one_of_mem φ)
      (mem_zeroMeanC1Subspace_iff_hasZeroSphericalMeanOn.mp hφ)
      (by simpa [ENNReal.ofReal_zero] using (solvesLtOn_one_ofReal_iff le_rfl φ 0).mpr hsol) x
      (by rw [puncturedDomain_one, mem_puncturedBallOpens_iff]; exact mem_puncturedBall_iff.mp hx)

/-- **Kernel uniqueness for `L_t^±` on `zeroMeanC1Subspace N p`** (`0 ≤ t`, unit ball). -/
theorem eq_zero_of_mem_zeroMeanC1Subspace_of_solvesLt {N : ℕ} {p t κ : ℝ}
    (hN : 3 ≤ N) (hp_lo : (N : ℝ) / ((N : ℝ) - 1) < p) (hp_hi : p < 2) (ht : 0 ≤ t)
    (hκ : κ = p ∨ κ = -p) {φ : WeightedC1ZeroSpace N p} (hφ : φ ∈ zeroMeanC1Subspace N p)
    (hsol : solvesLt N p t κ φ 0) : φ = 0 :=
  WeightedC1ZeroSpace.ext_puncturedBall fun x hx ↦
    eq_zero_of_hasZeroSphericalMeanOn_of_solvesLtOn hN hp_lo hp_hi zero_lt_one hκ
      (isWeightedC1ZeroOn_one_of_mem φ) (mem_zeroMeanC1Subspace_iff_hasZeroSphericalMeanOn.mp hφ)
      ((solvesLtOn_one_ofReal_iff ht φ 0).mpr hsol) x
      (by rw [puncturedDomain_one, mem_puncturedBallOpens_iff]; exact mem_puncturedBall_iff.mp hx)

/-- **Full-space kernel uniqueness for `L_t^-` on `WeightedC1ZeroSpace N p`** (`0 ≤ t`, unit ball,
without any zero-mean assumption). -/
theorem eq_zero_of_solvesLt_neg {N : ℕ} {p t : ℝ}
    (hN : 3 ≤ N) (hp_lo : (N : ℝ) / ((N : ℝ) - 1) < p) (hp_hi : p < 2) (ht : 0 ≤ t)
    {φ : WeightedC1ZeroSpace N p} (hsol : solvesLt N p t (-p) φ 0) : φ = 0 :=
  WeightedC1ZeroSpace.ext_puncturedBall fun x hx ↦
    eq_zero_of_solvesLtOn_neg hN hp_lo hp_hi zero_lt_one (isWeightedC1ZeroOn_one_of_mem φ)
      ((solvesLtOn_one_ofReal_iff ht φ 0).mpr hsol) x
      (by rw [puncturedDomain_one, mem_puncturedBallOpens_iff]; exact mem_puncturedBall_iff.mp hx)

end Papers.arxiv_2503_09818


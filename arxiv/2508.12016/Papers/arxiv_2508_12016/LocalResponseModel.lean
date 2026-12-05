module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liang Chen, "A Law of Emergence: Maximum
   Causal Power at the Mesoscale", arXiv:2508.12016 (v1), https://arxiv.org/abs/2508.12016.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_12016.MiddleScalePeak

/-!
# Canonical Local-Interaction Response Profile and Parameter Modulation

This module formalizes the canonical finite-range local-interaction response profile, its exact
analytical optimal mesoscale, unique strict global peak properties, and Appendix C
correlation-length
modulation from `arXiv:2508.12016v1`:

1. **Canonical Local-Interaction Response Profile**:
   $s_{r, \alpha}(\ell) = (1 + (\ell / r)^2)^{-\alpha}$ ($r > 0, \alpha > 0$) satisfies
   $s_{r, \alpha}(0) = 1$, $s_{r, \alpha}(\ell) \in (0, 1)$ for $\ell > 0$, strict monotonicity
   decreasing on $(0, \infty)$, asymptotic vanishing $\lim_{\ell \to \infty} s_{r, \alpha}(\ell) =
   0$
   (Assumption A2), and faster-than-$\ell^{-d/2}$ decay
   $\lim_{\ell \to \infty} s_{r, \alpha}(\ell) \ell^{d/2} = 0$ whenever $\alpha > d / 4$ (Lemma 2).
2. **Joint Hypothesis Satisfaction for Theorem 1**: For $r > 0$, $d > 0$, and $\alpha > d / 4$,
   `localResponse r α` satisfies all hypotheses of `middle_scale_peak_of_snrDerivFactor_pos` and
   `middle_scale_peak_effectiveInfoBits` at every small scale $\ell_0 \in (0, \ell^*)$, and in
   particular at $\ell_0 = r$ whenever $d / 4 < \alpha < d / 2$.
3. **Unique Strict Mesoscale Peak & Appendix C Modulation**: At
   $\ell^* = \mathrm{optimalMesoscale}(r, d, \alpha) = r \sqrt{d / (4\alpha - d)}$, the derivative
   factor $g(\ell) = 2 \ell s'(\ell) + d s(\ell)$ changes sign from strictly positive on
   $(0, \ell^*)$ to strictly negative on $(\ell^*, \infty)$, so `mesoscaleEILowerBound`,
   `effectiveInfoBits`, and multi-block `perBlockEffectiveInfoBits` all attain a unique strict
   global maximum on $(0, \infty)$ at $\ell^*$, with $\ell^* > r$ for $d / 4 < \alpha < d / 2$ and
   $\ell^*$ strictly increasing in $r$.

## Main declarations

- `Papers.«arxiv-2508.12016».localResponse`,
  `Papers.«arxiv-2508.12016».localResponse_def`,
  `Papers.«arxiv-2508.12016».localResponse_apply`,
  `Papers.«arxiv-2508.12016».localResponse_zero`,
  `Papers.«arxiv-2508.12016».localResponse_pos`,
  `Papers.«arxiv-2508.12016».localResponse_mem_Ioo`,
  `Papers.«arxiv-2508.12016».strictAntiOn_localResponse`,
  `Papers.«arxiv-2508.12016».tendsto_localResponse_atTop_zero`,
  `Papers.«arxiv-2508.12016».tendsto_localResponse_mul_rpow_half_atTop`
- `Papers.«arxiv-2508.12016».optimalMesoscale`,
  `Papers.«arxiv-2508.12016».optimalMesoscale_def`,
  `Papers.«arxiv-2508.12016».optimalMesoscale_apply`,
  `Papers.«arxiv-2508.12016».optimalMesoscale_pos`,
  `Papers.«arxiv-2508.12016».optimalMesoscale_gt_range`
- `Papers.«arxiv-2508.12016».hasDerivAt_localResponse`,
  `Papers.«arxiv-2508.12016».snrDerivFactor_localResponse`,
  `Papers.«arxiv-2508.12016».localResponse_satisfies_middle_scale_peak_hypotheses`,
  `Papers.«arxiv-2508.12016».localResponse_satisfies_middle_scale_peak_hypotheses_of_lt`,
  `Papers.«arxiv-2508.12016».localResponse_unique_mesoscale_peak`,
  `Papers.«arxiv-2508.12016».localResponse_unique_mesoscale_peak_effectiveInfoBits`,
  `Papers.«arxiv-2508.12016».localResponse_unique_mesoscale_peak_perBlockEffectiveInfoBits`,
  `Papers.«arxiv-2508.12016».optimalMesoscale_strictMono_range`

## Source correspondence

Corresponds to `main.tex` (`arXiv:2508.12016v1`):
- Section 3.2, Assumption A2 (line 139) and Appendix A, Lemma 2 (lines 296–298):
  `localResponse`, `localResponse_mem_Ioo`, `strictAntiOn_localResponse`,
  `tendsto_localResponse_atTop_zero`, `tendsto_localResponse_mul_rpow_half_atTop`.
- Section 3.3, Theorem 1 (lines 144–157) and Appendix A, Equation (5) and Proof of Theorem 1
  (lines 300–311): `hasDerivAt_localResponse`, `snrDerivFactor_localResponse`,
  `localResponse_satisfies_middle_scale_peak_hypotheses`,
  `localResponse_satisfies_middle_scale_peak_hypotheses_of_lt`,
  `localResponse_unique_mesoscale_peak`,
  `localResponse_unique_mesoscale_peak_effectiveInfoBits`,
  `localResponse_unique_mesoscale_peak_perBlockEffectiveInfoBits`.
- Appendix C (lines 359–370): `optimalMesoscale`, `optimalMesoscale_gt_range`,
  `optimalMesoscale_strictMono_range`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped Topology

namespace Papers.arxiv_2508_12016

/-! ### Canonical Local-Interaction Response Profile, Unique Peak & Appendix C Modulation -/

section CanonicalLocalResponse

/-- The canonical finite-range local-interaction response profile
$s_{r, \alpha}(\ell) = (1 + (\ell / r)^2)^{-\alpha}$ with interaction range / correlation length
$r > 0$ and decay exponent $\alpha > 0$. -/
def localResponse (r α l : ℝ) : ℝ :=
  (1 + (l / r) ^ 2) ^ (-α)

/-- Definitional unfolding of `localResponse`. -/
theorem localResponse_def (r α l : ℝ) :
    localResponse r α l = (1 + (l / r) ^ 2) ^ (-α) := by
  rfl

@[simp, grind =]
theorem localResponse_apply (r α l : ℝ) :
    localResponse r α l = (1 + (l / r) ^ 2) ^ (-α) := by
  rfl

/-- At $\ell = 0$, `localResponse r α 0 = 1`. -/
theorem localResponse_zero (r α : ℝ) :
    localResponse r α 0 = 1 := by
  simp

/-- For every $r, \alpha, \ell \in \mathbb{R}$, `localResponse r α l` is strictly positive. -/
theorem localResponse_pos (r α l : ℝ) :
    0 < localResponse r α l := by
  rw [localResponse_def]
  exact Real.rpow_pos_of_pos (by positivity) (-α)

/-- For $r > 0, \alpha > 0$, and $\ell > 0$, `localResponse r α l ∈ Ioo 0 1` (Assumption A2). -/
theorem localResponse_mem_Ioo {r α l : ℝ} (hr : 0 < r) (hα : 0 < α) (hl : 0 < l) :
    localResponse r α l ∈ Ioo 0 1 := by
  refine ⟨localResponse_pos r α l, ?_⟩
  rw [localResponse_def]
  have hgt : 1 < 1 + (l / r) ^ 2 := lt_add_of_pos_right 1 (sq_pos_of_pos (div_pos hl hr))
  exact Real.rpow_lt_one_of_one_lt_of_neg hgt (neg_lt_zero.mpr hα)

/-- For $r > 0$ and $\alpha > 0$, `localResponse r α` is strictly decreasing on $(0, \infty)$
(Assumption A2). -/
theorem strictAntiOn_localResponse {r α : ℝ} (hr : 0 < r) (hα : 0 < α) :
    StrictAntiOn (localResponse r α) (Ioi 0) := by
  intro l₁ hl₁ l₂ hl₂ hlt
  rw [localResponse_def, localResponse_def]
  have hdiv : l₁ / r < l₂ / r := div_lt_div_of_pos_right hlt hr
  have hsq : (l₁ / r) ^ 2 < (l₂ / r) ^ 2 :=
    sq_lt_sq.mpr (by rw [abs_of_pos (div_pos hl₁ hr), abs_of_pos (div_pos hl₂ hr)]; exact hdiv)
  have hbase : 1 + (l₁ / r) ^ 2 < 1 + (l₂ / r) ^ 2 := by linarith
  exact Real.rpow_lt_rpow_of_neg (by positivity) hbase (neg_lt_zero.mpr hα)

/-- For $r > 0, \alpha > 0$, and $\alpha > d / 4$, `localResponse r α l` decays faster than
$\ell^{-d/2}$ as $\ell \to \infty$ (Lemma 2). -/
theorem tendsto_localResponse_mul_rpow_half_atTop {r d α : ℝ} (hr : 0 < r) (hα0 : 0 < α)
    (hα : d / 4 < α) :
    Tendsto (fun l : ℝ ↦ localResponse r α l * l ^ (d / 2)) atTop (nhds 0) := by
  have h2α : d / 2 < 2 * α := by linarith
  have hpow := tendsto_powerLaw_mul_rpow_half_atTop (r ^ (2 * α)) d h2α
  refine squeeze_zero' (g := fun l : ℝ ↦ (r ^ (2 * α) * l ^ (-(2 * α))) * l ^ (d / 2)) ?_ ?_ hpow
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with l hl
    exact mul_nonneg (localResponse_pos r α l).le (Real.rpow_nonneg hl.le (d / 2))
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with l hl
    refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hl.le (d / 2))
    rw [localResponse_def]
    have hle_base : (l / r) ^ 2 ≤ 1 + (l / r) ^ 2 := le_add_of_nonneg_left zero_le_one
    have hdiv_pos : 0 < l / r := div_pos hl hr
    have h1 : (1 + (l / r) ^ 2) ^ (-α) ≤ ((l / r) ^ 2) ^ (-α) :=
      Real.rpow_le_rpow_of_nonpos (sq_pos_of_pos hdiv_pos) hle_base (neg_nonpos.mpr hα0.le)
    have h2 : ((l / r) ^ 2) ^ (-α) = r ^ (2 * α) * l ^ (-(2 * α)) := by
      rw [← Real.rpow_natCast (l / r) 2, ← Real.rpow_mul hdiv_pos.le,
        Real.div_rpow hl.le hr.le, div_eq_mul_inv,
        ← Real.rpow_neg hr.le]
      simp only [Nat.cast_ofNat]
      rw [show (2 : ℝ) * -α = -(2 * α) by ring, neg_neg, mul_comm]
    exact h1.trans_eq h2

/-- For $r > 0$ and $\alpha > 0$, `localResponse r α l` vanishes as $\ell \to \infty$
(Assumption A2). -/
theorem tendsto_localResponse_atTop_zero {r α : ℝ} (hr : 0 < r) (hα : 0 < α) :
    Tendsto (localResponse r α) atTop (nhds 0) := by
  have h0 := tendsto_localResponse_mul_rpow_half_atTop (d := 0) hr hα (by linarith)
  refine h0.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with l _
  simp

/-- The analytical optimal mesoscale $\ell^* = r \sqrt{d / (4\alpha - d)}$ maximizing causal power
for the local-interaction response profile $s_{r, \alpha}(\ell) = (1 + (\ell / r)^2)^{-\alpha}$
when $r > 0, d > 0$, and $4\alpha > d$. -/
def optimalMesoscale (r d α : ℝ) : ℝ :=
  r * Real.sqrt (d / (4 * α - d))

/-- Definitional unfolding of `optimalMesoscale`. -/
theorem optimalMesoscale_def (r d α : ℝ) :
    optimalMesoscale r d α = r * Real.sqrt (d / (4 * α - d)) := by
  rfl

@[simp, grind =]
theorem optimalMesoscale_apply (r d α : ℝ) :
    optimalMesoscale r d α = r * Real.sqrt (d / (4 * α - d)) := by
  rfl

/-- When $r > 0, d > 0$, and $d / 4 < \alpha$, the optimal mesoscale $\ell^*$ is strictly positive.
-/
theorem optimalMesoscale_pos {r d α : ℝ} (hr : 0 < r) (hd : 0 < d) (hα : d / 4 < α) :
    0 < optimalMesoscale r d α := by
  rw [optimalMesoscale_def]
  exact mul_pos hr (Real.sqrt_pos.mpr (div_pos hd (by linarith)))

/-- When $r > 0$ and $d / 4 < \alpha < d / 2$, the optimal mesoscale $\ell^*$ lies strictly above
the interaction range $r$. -/
theorem optimalMesoscale_gt_range {r d α : ℝ} (hr : 0 < r)
    (hα₁ : d / 4 < α) (hα₂ : α < d / 2) :
    r < optimalMesoscale r d α := by
  rw [optimalMesoscale_def]
  have hden : 0 < 4 * α - d := by linarith
  have hgt1 : 1 < d / (4 * α - d) := (one_lt_div hden).mpr (by linarith)
  have hsqrt : 1 < Real.sqrt (d / (4 * α - d)) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt zero_le_one hgt1
  linarith [mul_lt_mul_of_pos_left hsqrt hr]

/-- Exact derivative of `localResponse r α` at every $\ell \in \mathbb{R}$ ($r \ne 0$). -/
theorem hasDerivAt_localResponse {r : ℝ} (hr : r ≠ 0) (α l : ℝ) :
    HasDerivAt (localResponse r α)
      (-2 * α * (l / r ^ 2) * (1 + (l / r) ^ 2) ^ (-α - 1)) l := by
  have hinner : HasDerivAt (fun x : ℝ ↦ 1 + (x / r) ^ 2) (2 * (l / r) * r⁻¹) l := by
    have hdiv : HasDerivAt (fun x : ℝ ↦ x / r) r⁻¹ l := by
      simpa [div_eq_mul_inv] using (hasDerivAt_id l).mul_const r⁻¹
    have hsq : HasDerivAt (fun x : ℝ ↦ (x / r) ^ 2) (2 * (l / r) * r⁻¹) l := by
      have hfun : (fun x : ℝ ↦ (x / r) ^ 2) = fun x ↦ (x / r) * (x / r) := by funext x; ring
      rw [hfun]
      exact (hdiv.mul hdiv).congr_deriv (by ring)
    exact hsq.const_add 1
  have hrpow : HasDerivAt (fun u : ℝ ↦ u ^ (-α))
      ((-α) * (1 + (l / r) ^ 2) ^ (-α - 1)) (1 + (l / r) ^ 2) :=
    Real.hasDerivAt_rpow_const (Or.inl (by positivity))
  refine (hrpow.comp l hinner).congr_deriv ?_
  field_simp [hr]

/-- Closed-form evaluation of the derivative sign factor $g(\ell) = 2 \ell s'(\ell) + d s(\ell)$
for `localResponse r α`:
$g(\ell) = (1 + (\ell / r)^2)^{-\alpha - 1} \bigl(d - (4\alpha - d) (\ell / r)^2\bigr)$. -/
theorem snrDerivFactor_localResponse {r : ℝ} (hr : r ≠ 0) (d α l : ℝ) :
    snrDerivFactor d (localResponse r α l)
        (-2 * α * (l / r ^ 2) * (1 + (l / r) ^ 2) ^ (-α - 1)) l =
      (1 + (l / r) ^ 2) ^ (-α - 1) * (d - (4 * α - d) * (l / r) ^ 2) := by
  have hbase_pos : 0 < 1 + (l / r) ^ 2 := by positivity
  have hsplit : (1 + (l / r) ^ 2) ^ (-α) =
      (1 + (l / r) ^ 2) ^ (-α - 1) * (1 + (l / r) ^ 2) := by
    rw [← Real.rpow_add_one hbase_pos.ne' (-α - 1), sub_add_cancel]
  rw [snrDerivFactor_def, localResponse_def, hsplit]
  field_simp [hr]
  ring

/-- **Joint non-vacuity of the Middle-Scale Peak Theorem hypotheses**: for any interaction range
$r > 0$, dimension $d \in \mathbb{R}$, and decay exponent $d / 4 < \alpha < d / 2$ (which forces
$d > 0$ and $\alpha > 0$), the canonical local response `localResponse r α` simultaneously
satisfies every hypothesis of `middle_scale_peak_of_snrDerivFactor_pos` and
`middle_scale_peak_effectiveInfoBits` at $\ell_0 = r$ (positivity, differentiability, strict
small-scale coherence $g(r) > 0$, continuity on $[r, \infty)$, and decay
$\lim_{\ell \to \infty} s(\ell)\ell^{d/2} = 0$). -/
theorem localResponse_satisfies_middle_scale_peak_hypotheses {r d α : ℝ} (hr : 0 < r)
    (hα₁ : d / 4 < α) (hα₂ : α < d / 2) :
    let s := localResponse r α
    let s'r := -2 * α * (r / r ^ 2) * (1 + (r / r) ^ 2) ^ (-α - 1)
    0 < s r ∧
      HasDerivAt s s'r r ∧
      0 < snrDerivFactor d (s r) s'r r ∧
      ContinuousOn s (Ici r) ∧
      Tendsto (fun l : ℝ ↦ s l * l ^ (d / 2)) atTop (nhds 0) := by
  intro s s'r
  have hα0 : 0 < α := by linarith
  have hpos : 0 < s r := localResponse_pos r α r
  have hderiv : HasDerivAt s s'r r := hasDerivAt_localResponse hr.ne' α r
  have hg : 0 < snrDerivFactor d (s r) s'r r := by
    rw [snrDerivFactor_localResponse hr.ne' d α r, div_self hr.ne', one_pow, mul_one]
    have hbase : 0 < (1 + (1 : ℝ)) ^ (-α - 1) := Real.rpow_pos_of_pos (by norm_num) (-α - 1)
    have hcoeff : 0 < d - (4 * α - d) := by linarith
    exact mul_pos hbase hcoeff
  have hcont : ContinuousOn s (Ici r) :=
    fun l _ ↦ (hasDerivAt_localResponse hr.ne' α l).continuousAt.continuousWithinAt
  have hdecay : Tendsto (fun l : ℝ ↦ s l * l ^ (d / 2)) atTop (nhds 0) :=
    tendsto_localResponse_mul_rpow_half_atTop hr hα0 hα₁
  exact ⟨hpos, hderiv, hg, hcont, hdecay⟩

/-- **Joint satisfaction of the Middle-Scale Peak Theorem hypotheses at any sub-optimal scale**:
for $r > 0$, $d > 0$, $\alpha > d / 4$, and any small scale $0 < \ell_0 <
\mathrm{optimalMesoscale}(r, d, \alpha)$,
`localResponse r α` satisfies all hypotheses of `middle_scale_peak_of_snrDerivFactor_pos` at
$\ell_0$. -/
theorem localResponse_satisfies_middle_scale_peak_hypotheses_of_lt {r d α : ℝ} (hr : 0 < r)
    (hd : 0 < d) (hα : d / 4 < α) {l₀ : ℝ} (hl₀ : 0 < l₀)
    (hlt : l₀ < optimalMesoscale r d α) :
    let s := localResponse r α
    let s'₀ := -2 * α * (l₀ / r ^ 2) * (1 + (l₀ / r) ^ 2) ^ (-α - 1)
    0 < s l₀ ∧
      HasDerivAt s s'₀ l₀ ∧
      0 < snrDerivFactor d (s l₀) s'₀ l₀ ∧
      ContinuousOn s (Ici l₀) ∧
      Tendsto (fun l : ℝ ↦ s l * l ^ (d / 2)) atTop (nhds 0) := by
  intro s s'₀
  have h4α : 0 < 4 * α - d := by linarith
  have hα0 : 0 < α := by linarith
  have hlStar_pos : 0 < optimalMesoscale r d α := optimalMesoscale_pos hr hd hα
  have hlStar_sq : (optimalMesoscale r d α / r) ^ 2 = d / (4 * α - d) := by
    rw [optimalMesoscale_def, mul_div_cancel_left₀ _ hr.ne',
      Real.sq_sqrt (div_nonneg hd.le h4α.le)]
  have hpos : 0 < s l₀ := localResponse_pos r α l₀
  have hderiv : HasDerivAt s s'₀ l₀ := hasDerivAt_localResponse hr.ne' α l₀
  have hg : 0 < snrDerivFactor d (s l₀) s'₀ l₀ := by
    rw [snrDerivFactor_localResponse hr.ne' d α l₀]
    have hlt_sq : (l₀ / r) ^ 2 < (optimalMesoscale r d α / r) ^ 2 := by
      rw [sq_lt_sq, abs_of_pos (div_pos hl₀ hr), abs_of_pos (div_pos hlStar_pos hr)]
      exact div_lt_div_of_pos_right hlt hr
    rw [hlStar_sq] at hlt_sq
    have hcoeff : 0 < d - (4 * α - d) * (l₀ / r) ^ 2 := by
      have := (lt_div_iff₀' h4α).mp hlt_sq
      linarith
    have hbase : 0 < (1 + (l₀ / r) ^ 2) ^ (-α - 1) :=
      Real.rpow_pos_of_pos (by positivity) (-α - 1)
    exact mul_pos hbase hcoeff
  have hcont : ContinuousOn s (Ici l₀) :=
    fun l _ ↦ (hasDerivAt_localResponse hr.ne' α l).continuousAt.continuousWithinAt
  have hdecay : Tendsto (fun l : ℝ ↦ s l * l ^ (d / 2)) atTop (nhds 0) :=
    tendsto_localResponse_mul_rpow_half_atTop hr hα0 hα
  exact ⟨hpos, hderiv, hg, hcont, hdecay⟩

/-- **Unique Strict Mesoscale Peak for the Canonical Local-Interaction Response**: for every
dimension $d > 0$, interaction range $r > 0$, decay exponent $\alpha > d / 4$, and signal-to-noise
constant $C > 0$, the local-interaction response $s(\ell) = \mathrm{localResponse}(r, \alpha, \ell)$
makes $\mathrm{mesoscaleEILowerBound}(C, d, s, \ell)$ strictly increasing on $(0, \ell^*]$,
strictly decreasing on $[\ell^*, \infty)$, and uniquely maximized on $(0, \infty)$ at
$\ell^* = \mathrm{optimalMesoscale}(r, d, \alpha)$. -/
theorem localResponse_unique_mesoscale_peak {C r d α : ℝ} (hC : 0 < C) (hr : 0 < r)
    (hd : 0 < d) (hα : d / 4 < α) :
    let lStar := optimalMesoscale r d α
    0 < lStar ∧
      deriv (snrProxy d (localResponse r α)) lStar = 0 ∧
      StrictMonoOn (mesoscaleEILowerBound C d (localResponse r α)) (Ioc 0 lStar) ∧
      StrictAntiOn (mesoscaleEILowerBound C d (localResponse r α)) (Ici lStar) ∧
      ∀ l > 0, l ≠ lStar →
        mesoscaleEILowerBound C d (localResponse r α) l <
          mesoscaleEILowerBound C d (localResponse r α) lStar := by
  intro lStar
  let s' : ℝ → ℝ := fun l ↦ -2 * α * (l / r ^ 2) * (1 + (l / r) ^ 2) ^ (-α - 1)
  have h4α : 0 < 4 * α - d := by linarith
  have hlStar_pos : 0 < lStar := optimalMesoscale_pos hr hd hα
  have hlStar_sq : (lStar / r) ^ 2 = d / (4 * α - d) := by
    dsimp [lStar]
    rw [optimalMesoscale_def, mul_div_cancel_left₀ _ hr.ne',
      Real.sq_sqrt (div_nonneg hd.le h4α.le)]
  have hderiv_s : ∀ l > 0, HasDerivAt (localResponse r α) (s' l) l :=
    fun l _ ↦ hasDerivAt_localResponse hr.ne' α l
  have hs_cont : ContinuousOn (localResponse r α) (Ioi 0) :=
    fun l hl ↦ (hderiv_s l hl).continuousAt.continuousWithinAt
  have hs_pos : ∀ l > 0, 0 < localResponse r α l := fun l _ ↦ localResponse_pos r α l
  have hpos_left : ∀ l ∈ Ioo 0 lStar,
      0 < snrDerivFactor d (localResponse r α l) (s' l) l := by
    intro l hl
    rw [snrDerivFactor_localResponse hr.ne' d α l]
    have hlt_sq : (l / r) ^ 2 < (lStar / r) ^ 2 := by
      rw [sq_lt_sq, abs_of_pos (div_pos hl.1 hr), abs_of_pos (div_pos hlStar_pos hr)]
      exact div_lt_div_of_pos_right hl.2 hr
    rw [hlStar_sq] at hlt_sq
    have hfactor_pos : 0 < d - (4 * α - d) * (l / r) ^ 2 := by
      have := (lt_div_iff₀' h4α).mp hlt_sq
      linarith
    have hbase : 0 < (1 + (l / r) ^ 2) ^ (-α - 1) :=
      Real.rpow_pos_of_pos (by positivity) (-α - 1)
    exact mul_pos hbase hfactor_pos
  have hneg_right : ∀ l ∈ Ioi lStar,
      snrDerivFactor d (localResponse r α l) (s' l) l < 0 := by
    intro l hl
    have hl_pos : 0 < l := hlStar_pos.trans hl
    rw [snrDerivFactor_localResponse hr.ne' d α l]
    have hgt_sq : (lStar / r) ^ 2 < (l / r) ^ 2 := by
      rw [sq_lt_sq, abs_of_pos (div_pos hlStar_pos hr), abs_of_pos (div_pos hl_pos hr)]
      exact div_lt_div_of_pos_right hl hr
    rw [hlStar_sq] at hgt_sq
    have hfactor_neg : d - (4 * α - d) * (l / r) ^ 2 < 0 := by
      have := (div_lt_iff₀' h4α).mp hgt_sq
      linarith
    have hbase : 0 < (1 + (l / r) ^ 2) ^ (-α - 1) :=
      Real.rpow_pos_of_pos (by positivity) (-α - 1)
    exact mul_neg_of_pos_of_neg hbase hfactor_neg
  have hderiv_lStar : deriv (snrProxy d (localResponse r α)) lStar = 0 := by
    have hd_lStar := hasDerivAt_snrProxy_factored d hlStar_pos (hderiv_s lStar hlStar_pos)
    rw [hd_lStar.deriv, snrDerivFactor_localResponse hr.ne' d α lStar, hlStar_sq,
      mul_div_cancel₀ d h4α.ne', sub_self, mul_zero, mul_zero]
  obtain ⟨hEI_mono, hEI_anti, huniq⟩ :=
    strict_global_max_of_snrDerivFactor_sign_change hC hlStar_pos hs_cont hderiv_s hs_pos
      hpos_left hneg_right
  exact ⟨hlStar_pos, hderiv_lStar, hEI_mono, hEI_anti, huniq⟩

/-- **Unique Strict Mesoscale Peak of Effective Information for the Canonical Local-Interaction
Response**: for $\sigma \ne 0$, $V_0 > 0$, $r > 0$, $d > 0$, and $\alpha > d / 4$, the actual
effective information `effectiveInfoBits` of the linear Gaussian channel with response
`localResponse r α` and noise variance `noiseVariance σ d l` under the continuous MaxEnt Gaussian
intervention `gaussianReal 0 V₀.toNNReal` is strictly increasing on $(0, \ell^*]$, strictly
decreasing on $[\ell^*, \infty)$, and uniquely maximized on $(0, \infty)$ at
$\ell^* = \mathrm{optimalMesoscale}(r, d, \alpha)$. -/
theorem localResponse_unique_mesoscale_peak_effectiveInfoBits {σ V₀ r d α : ℝ} (hσ : σ ≠ 0)
    (hV₀ : 0 < V₀) (hr : 0 < r) (hd : 0 < d) (hα : d / 4 < α) :
    let lStar := optimalMesoscale r d α
    let ei : ℝ → ℝ := fun l ↦
      effectiveInfoBits
        (linearGaussianKernel (localResponse r α l) (noiseVariance σ d l).toNNReal) 1 id
        (gaussianReal 0 V₀.toNNReal)
    0 < lStar ∧
      deriv (snrProxy d (localResponse r α)) lStar = 0 ∧
      StrictMonoOn ei (Ioc 0 lStar) ∧
      StrictAntiOn ei (Ici lStar) ∧
      ∀ l > 0, l ≠ lStar → ei l < ei lStar := by
  intro lStar ei
  have hC : 0 < V₀ / σ ^ 2 := div_pos hV₀ (sq_pos_of_ne_zero hσ)
  obtain ⟨hlStar_pos, hderiv_lStar, hEI_mono, hEI_anti, huniq⟩ :=
    localResponse_unique_mesoscale_peak hC hr hd hα
  have hei_eq : ∀ l > 0, ei l = mesoscaleEILowerBound (V₀ / σ ^ 2) d (localResponse r α) l :=
    fun l hl ↦ effectiveInfoBits_linearGaussianKernel_noiseVariance hσ hV₀ (localResponse r α) hl
  refine ⟨hlStar_pos, hderiv_lStar, ?_, ?_, fun l hl hne ↦ ?_⟩
  · intro l₁ hl₁ l₂ hl₂ hlt
    rw [hei_eq l₁ hl₁.1, hei_eq l₂ hl₂.1]
    exact hEI_mono hl₁ hl₂ hlt
  · intro l₁ (hl₁ : lStar ≤ l₁) l₂ (hl₂ : lStar ≤ l₂) hlt
    rw [hei_eq l₁ (hlStar_pos.trans_le hl₁), hei_eq l₂ (hlStar_pos.trans_le hl₂)]
    exact hEI_anti hl₁ hl₂ hlt
  · rw [hei_eq l hl, hei_eq lStar hlStar_pos]
    exact huniq l hl hne

/-- **Unique Strict Mesoscale Peak of Multi-Block Per-Block Effective Information for the Canonical
Local-Interaction Response**: for `0 < numBlocks`, $\sigma \ne 0$, $V_0 > 0$, $r > 0$, $d > 0$,
and $\alpha > d / 4$, the multi-block `perBlockEffectiveInfoBits` of
`productLinearGaussianKernel numBlocks (localResponse r α l) (noiseVariance σ d l).toNNReal` under
the i.i.d. centered continuous MaxEnt Gaussian intervention
`Measure.pi fun _ ↦ gaussianReal 0 V₀.toNNReal` is strictly increasing on $(0, \ell^*]$, strictly
decreasing on $[\ell^*, \infty)$, and uniquely maximized on $(0, \infty)$ at
$\ell^* = \mathrm{optimalMesoscale}(r, d, \alpha)$. -/
theorem localResponse_unique_mesoscale_peak_perBlockEffectiveInfoBits {numBlocks : ℕ}
    (hnum : 0 < numBlocks) {σ V₀ r d α : ℝ} (hσ : σ ≠ 0) (hV₀ : 0 < V₀) (hr : 0 < r)
    (hd : 0 < d) (hα : d / 4 < α) :
    let lStar := optimalMesoscale r d α
    let ei : ℝ → ℝ := fun l ↦
      perBlockEffectiveInfoBits numBlocks
        (productLinearGaussianKernel numBlocks (localResponse r α l) (noiseVariance σ d l).toNNReal)
        1 id (Measure.pi fun _ ↦ gaussianReal 0 V₀.toNNReal)
    0 < lStar ∧
      deriv (snrProxy d (localResponse r α)) lStar = 0 ∧
      StrictMonoOn ei (Ioc 0 lStar) ∧
      StrictAntiOn ei (Ici lStar) ∧
      ∀ l > 0, l ≠ lStar → ei l < ei lStar := by
  intro lStar ei
  have hC : 0 < V₀ / σ ^ 2 := div_pos hV₀ (sq_pos_of_ne_zero hσ)
  obtain ⟨hlStar_pos, hderiv_lStar, hEI_mono, hEI_anti, huniq⟩ :=
    localResponse_unique_mesoscale_peak hC hr hd hα
  have hei_eq : ∀ l > 0, ei l = mesoscaleEILowerBound (V₀ / σ ^ 2) d (localResponse r α) l :=
    fun l hl ↦
      perBlockEffectiveInfoBits_productLinearGaussianKernel_noiseVariance hnum hσ hV₀
        (localResponse r α) hl
  refine ⟨hlStar_pos, hderiv_lStar, ?_, ?_, fun l hl hne ↦ ?_⟩
  · intro l₁ hl₁ l₂ hl₂ hlt
    rw [hei_eq l₁ hl₁.1, hei_eq l₂ hl₂.1]
    exact hEI_mono hl₁ hl₂ hlt
  · intro l₁ (hl₁ : lStar ≤ l₁) l₂ (hl₂ : lStar ≤ l₂) hlt
    rw [hei_eq l₁ (hlStar_pos.trans_le hl₁), hei_eq l₂ (hlStar_pos.trans_le hl₂)]
    exact hEI_anti hl₁ hl₂ hlt
  · rw [hei_eq l hl, hei_eq lStar hlStar_pos]
    exact huniq l hl hne

/-- **Appendix C Correlation-Length Modulation of the Optimal Mesoscale**: for fixed dimension
$d > 0$ and decay exponent $\alpha > d / 4$, the optimal mesoscale
$\ell^* = \mathrm{optimalMesoscale}(r, d, \alpha)$ is strictly increasing in the interaction range
/ correlation length $r$. -/
theorem optimalMesoscale_strictMono_range {d α : ℝ} (hd : 0 < d) (hα : d / 4 < α) :
    StrictMono fun r : ℝ ↦ optimalMesoscale r d α := by
  have hsqrt_pos : 0 < Real.sqrt (d / (4 * α - d)) :=
    Real.sqrt_pos.mpr (div_pos hd (by linarith))
  intro r₁ r₂ hlt
  dsimp only
  rw [optimalMesoscale_def, optimalMesoscale_def]
  exact mul_lt_mul_of_pos_right hlt hsqrt_pos

end CanonicalLocalResponse

end Papers.arxiv_2508_12016

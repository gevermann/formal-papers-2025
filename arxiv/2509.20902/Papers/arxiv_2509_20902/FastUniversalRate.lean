module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yurii Nesterov, "Universal Complexity
   Bounds for Universal Gradient Methods in Nonlinear Optimization", arXiv:2509.20902,
   https://arxiv.org/abs/2509.20902. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2509_20902.FastUniversalGM

/-!
# Universal Fast Gradient Method: Direct Complexity and Line-Search Bounds

Formalization of Section 6 Part 2 (`\label{sc-UFast}`) of Nesterov's paper: the function-value
accuracy bound `\label{eq-DF}`, Theorem `\label{th-RateUFGM}` establishing the lower curvature
guarantee `\label{eq-EMu}` under `\label{eq-AssA}` and the direct universal iteration complexity
`\label{eq-RateUFGM}` for all $k \ge 0$, and the total line-search oracle call count $N_k$ with
upper bound `\label{eq-UpN}`.

## Main declarations

- **Function-value accuracy (`eq-DF`)**:
  `Papers.«arxiv-2509.20902».ufgm_sub_le_div_ufgmA_add_half`.
- **Direct universal complexity (`th-RateUFGM`, `eq-AssA`, `eq-EMu`, `eq-RateUFGM`)**:
  `Papers.«arxiv-2509.20902».ufgm_curvatureBound_ge_of_ufgmA_le_nonneg`,
  `Papers.«arxiv-2509.20902».ufgm_curvatureBound_ge_of_ufgmA_le`,
  `Papers.«arxiv-2509.20902».ufgmA_ge_of_rate_le_nonneg`,
  `Papers.«arxiv-2509.20902».ufgmA_ge_of_rate_le`,
  `Papers.«arxiv-2509.20902».ufgm_sub_le_of_rate_le`,
  `Papers.«arxiv-2509.20902».th_RateUFGM`.
- **Total line-search oracle calls (`eq-UpN`)**:
  `Papers.«arxiv-2509.20902».ufgmTotalSteps`,
  `Papers.«arxiv-2509.20902».ufgmTotalSteps_def`,
  `Papers.«arxiv-2509.20902».ufgmTotalSteps_zero`,
  `Papers.«arxiv-2509.20902».ufgmTotalSteps_succ`,
  `Papers.«arxiv-2509.20902».ufgmL_succ_eq_two_pow`,
  `Papers.«arxiv-2509.20902».ufgmTotalSteps_eq_logb`,
  `Papers.«arxiv-2509.20902».ufgmTotalSteps_le_logb_nonneg`,
  `Papers.«arxiv-2509.20902».ufgmTotalSteps_le_logb`.

## Source correspondence

Read against `SelfGMArXiv.tex` (`arXiv:2509.20902v1`,
lines 1486–1560):
- `\label{eq-DF}` (lines 1488–1493): `ufgm_sub_le_div_ufgmA_add_half`.
- `\label{th-RateUFGM}` (lines 1496–1537), `\label{eq-AssA}`, `\label{eq-EMu}`,
  `\label{eq-RateUFGM}`: `ufgm_curvatureBound_ge_of_ufgmA_le`, `ufgmA_ge_of_rate_le`,
  `ufgm_sub_le_of_rate_le`, `th_RateUFGM`.
- Total line-search oracle calls $N_k$ and `\label{eq-UpN}` (lines 1539–1559):
  `ufgmTotalSteps`, `ufgmL_succ_eq_two_pow`, `ufgmTotalSteps_eq_logb`, `ufgmTotalSteps_le_logb`.
-/

public section

noncomputable section

open Filter Optimization Set

namespace Papers.arxiv_2509_20902

section DirectComplexity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Function-value accuracy bound (`eq-DF`)**:
$\tilde{f}(y_{k+1}) - \tilde{f}(x^*) \le \frac{\beta(x_0, x^*)}{A_{k+1}} + \frac{\varepsilon}{2}$
for all $k \ge 0$ (`SelfGMArXiv.tex:1488–1493`). -/
theorem ufgm_sub_le_div_ufgmA_add_half [FiniteDimensional ℝ E]
    {Q : Set E} {f d Ψ : E → ℝ} {ε : ℝ} {x₀ xStar : E} {L₀ : ℝ}
    (hQ_closed : IsClosed Q) (hd_sc : StrongConvexOn Q 1 d)
    (hd_diff : ∀ z ∈ Q, DifferentiableAt ℝ d z) (hΨ_conv : ConvexOn ℝ Q Ψ)
    (hΨ_lsc : LowerSemicontinuousOn Ψ Q) (hdom : HasGlobalCurvatureDom f univ)
    (hconv : ConvexOn ℝ univ f) (hL₀ : 0 < L₀) (hε : 0 < ε)
    (hL₀_le : L₀ ≤ 2 * curvatureScaleBound f ε) (hx₀ : x₀ ∈ Q) (hxStar : xStar ∈ Q)
    (k : ℕ) :
    f (ufgmY Q f d Ψ ε x₀ L₀ (k + 1)) + Ψ (ufgmY Q f d Ψ ε x₀ L₀ (k + 1)) -
        (f xStar + Ψ xStar) ≤
      bregmanDivergence d xStar x₀ / ufgmA Q f d Ψ ε x₀ L₀ (k + 1) + ε / 2 := by
  have hA_pos := ufgmA_pos_succ (Q := Q) (f := f) (d := d) (Ψ := Ψ) (ε := ε) (x₀ := x₀) hL₀ k
  have h1 := ufgmA_mul_sub_le_ufgmPhiStar hQ_closed hd_sc hd_diff hΨ_conv hΨ_lsc hdom hconv
    hL₀ hε hL₀_le hx₀ (k + 1)
  rw [ufgmPhiStar_def] at h1
  have h2 := isMinOn_ufgmV (f := f) (ε := ε) (L₀ := L₀) hQ_closed hd_sc hd_diff hΨ_conv
    hΨ_lsc hL₀ hx₀ (k + 1) hxStar
  change ufgmPhi Q f d Ψ ε x₀ L₀ (k + 1) (ufgmV Q f d Ψ ε x₀ L₀ (k + 1)) ≤
    ufgmPhi Q f d Ψ ε x₀ L₀ (k + 1) xStar at h2
  have h3 := ufgmPhi_le_bregman_add (Q := Q) (d := d) (Ψ := Ψ) (ε := ε) (x₀ := x₀)
    hdom hconv hL₀ (k + 1) xStar
  have hmul : ufgmA Q f d Ψ ε x₀ L₀ (k + 1) *
      (f (ufgmY Q f d Ψ ε x₀ L₀ (k + 1)) + Ψ (ufgmY Q f d Ψ ε x₀ L₀ (k + 1)) -
        (f xStar + Ψ xStar) - ε / 2) ≤
      bregmanDivergence d xStar x₀ := by
    have hexp : ufgmA Q f d Ψ ε x₀ L₀ (k + 1) *
        (f (ufgmY Q f d Ψ ε x₀ L₀ (k + 1)) + Ψ (ufgmY Q f d Ψ ε x₀ L₀ (k + 1)) -
          (f xStar + Ψ xStar) - ε / 2) =
        ufgmA Q f d Ψ ε x₀ L₀ (k + 1) *
          (f (ufgmY Q f d Ψ ε x₀ L₀ (k + 1)) + Ψ (ufgmY Q f d Ψ ε x₀ L₀ (k + 1)) - ε / 2) -
        ufgmA Q f d Ψ ε x₀ L₀ (k + 1) * (f xStar + Ψ xStar) := by ring
    linarith [h1, h2, h3, hexp]
  have hdiv := (le_div_iff₀' hA_pos).mpr hmul
  linarith

/-- Lower curvature guarantee (`eq-EMu`) from `A_{k+1} ≤ (2 / ε) * D` for any `D ≥ 0`. -/
theorem ufgm_curvatureBound_ge_of_ufgmA_le_nonneg [FiniteDimensional ℝ E]
    {Q : Set E} {f d Ψ : E → ℝ} {ε D : ℝ} {x₀ : E} {L₀ : ℝ}
    (hdom : HasGlobalCurvatureDom f univ) (hconv : ConvexOn ℝ univ f)
    (hL₀ : 0 < L₀) (hε : 0 < ε) (hL₀_le : L₀ ≤ 2 * curvatureScaleBound f ε)
    (hD : 0 ≤ D) (k : ℕ)
    (hA_le : ufgmA Q f d Ψ ε x₀ L₀ (k + 1) ≤ (2 / ε) * D) :
    ε ≤ (2 / ufgmTau Q f d Ψ ε x₀ L₀ k) *
      globalCurvatureBound f univ
        (2 * ufgmTau Q f d Ψ ε x₀ L₀ k ^ (3 / 2 : ℝ) * Real.sqrt D) := by
  have hne := exists_pos_globalCurvatureBound_of_pos_curvatureScaleBound hε (by linarith)
  set A : ℝ := ufgmA Q f d Ψ ε x₀ L₀ (k + 1)
  set τ : ℝ := ufgmTau Q f d Ψ ε x₀ L₀ k
  set L : ℝ := ufgmL Q f d Ψ ε x₀ L₀ (k + 1)
  have hA_pos : 0 < A := ufgmA_pos_succ hL₀ k
  have hτ_pos : 0 < τ := ufgmTau_pos hL₀ k
  have hquad : L * A * τ ^ 2 = 1 := ufgmL_mul_ufgmA_mul_ufgmTau_sq hL₀ k
  have hL_le : L ≤ 2 * curvatureScaleBound f (ε * τ) :=
    ufgmL_succ_le_curvatureScaleBound hdom hconv hL₀ hε hL₀_le k
  set s : ℝ := complexityGauge f ((ε * τ) / 2)
  have hs_pos : 0 < s := complexityGauge_pos hdom hconv hne (by positivity)
  have hεA : ε * A ≤ 2 * D := by
    have hmul := mul_le_mul_of_nonneg_left hA_le hε.le
    have heq : ε * ((2 / ε) * D) = 2 * D := by field_simp [hε.ne']
    linarith
  have hone_le : 1 ≤ 2 * ((ε * τ) / s ^ 2) * (A * τ ^ 2) := by
    calc (1 : ℝ) = L * A * τ ^ 2 := hquad.symm
      _ = L * (A * τ ^ 2) := by ring
      _ ≤ (2 * curvatureScaleBound f (ε * τ)) * (A * τ ^ 2) :=
          mul_le_mul_of_nonneg_right hL_le (by positivity)
      _ = 2 * ((ε * τ) / s ^ 2) * (A * τ ^ 2) := by rw [curvatureScaleBound_def]
  have hs_sq_le : s ^ 2 ≤ (2 * τ ^ (3 / 2 : ℝ) * Real.sqrt D) ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_right hone_le (sq_pos_of_pos hs_pos).le
    have hsimp : 2 * ((ε * τ) / s ^ 2) * (A * τ ^ 2) * s ^ 2 = 2 * (ε * A) * τ ^ 3 := by
      field_simp [hs_pos.ne']
    have hrhs : 2 * (2 * D) * τ ^ 3 = (2 * τ ^ (3 / 2 : ℝ) * Real.sqrt D) ^ 2 := by
      have hpow : (τ ^ (3 / 2 : ℝ)) ^ 2 = τ ^ 3 := by
        rw [← Real.rpow_natCast (τ ^ (3 / 2 : ℝ)) 2, ← Real.rpow_mul hτ_pos.le]
        norm_num
      calc 2 * (2 * D) * τ ^ 3 = 4 * τ ^ 3 * D := by ring
        _ = 4 * (τ ^ (3 / 2 : ℝ)) ^ 2 * (Real.sqrt D) ^ 2 := by rw [hpow, Real.sq_sqrt hD]
        _ = (2 * τ ^ (3 / 2 : ℝ) * Real.sqrt D) ^ 2 := by ring
    have hmono : 2 * (ε * A) * τ ^ 3 ≤ 2 * (2 * D) * τ ^ 3 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hεA zero_le_two) (by positivity)
    linarith
  have hs_le : s ≤ 2 * τ ^ (3 / 2 : ℝ) * Real.sqrt D :=
    (sq_le_sq₀ hs_pos.le (by positivity)).mp hs_sq_le
  have hμ_ge : (ε * τ) / 2 ≤
      globalCurvatureBound f univ (2 * τ ^ (3 / 2 : ℝ) * Real.sqrt D) :=
    (complexityGauge_le_iff hdom hconv hne (by positivity) (by positivity)).mp hs_le
  have hmul := mul_le_mul_of_nonneg_left hμ_ge (div_pos zero_lt_two hτ_pos).le
  have hlhs : (2 / τ) * ((ε * τ) / 2) = ε := by field_simp [hτ_pos.ne']
  linarith

/-- Strict lower curvature guarantee when `A_{k+1} < (2 / ε) * D`, used in the contradiction
argument of `th-RateUFGM` Part 2 (`SelfGMArXiv.tex:1529–1536`). -/
private lemma ufgm_curvatureBound_gt_of_ufgmA_lt [FiniteDimensional ℝ E]
    {Q : Set E} {f d Ψ : E → ℝ} {ε D : ℝ} {x₀ : E} {L₀ : ℝ}
    (hdom : HasGlobalCurvatureDom f univ) (hconv : ConvexOn ℝ univ f)
    (hL₀ : 0 < L₀) (hε : 0 < ε) (hL₀_le : L₀ ≤ 2 * curvatureScaleBound f ε)
    (hD : 0 ≤ D) (k : ℕ)
    (hA_lt : ufgmA Q f d Ψ ε x₀ L₀ (k + 1) < (2 / ε) * D) :
    ε < (2 / ufgmTau Q f d Ψ ε x₀ L₀ k) *
      globalCurvatureBound f univ
        (2 * ufgmTau Q f d Ψ ε x₀ L₀ k ^ (3 / 2 : ℝ) * Real.sqrt D) := by
  have hne := exists_pos_globalCurvatureBound_of_pos_curvatureScaleBound hε (by linarith)
  set A : ℝ := ufgmA Q f d Ψ ε x₀ L₀ (k + 1)
  set τ : ℝ := ufgmTau Q f d Ψ ε x₀ L₀ k
  set L : ℝ := ufgmL Q f d Ψ ε x₀ L₀ (k + 1)
  have hA_pos : 0 < A := ufgmA_pos_succ hL₀ k
  have hτ_pos : 0 < τ := ufgmTau_pos hL₀ k
  have hquad : L * A * τ ^ 2 = 1 := ufgmL_mul_ufgmA_mul_ufgmTau_sq hL₀ k
  have hL_le : L ≤ 2 * curvatureScaleBound f (ε * τ) :=
    ufgmL_succ_le_curvatureScaleBound hdom hconv hL₀ hε hL₀_le k
  set s : ℝ := complexityGauge f ((ε * τ) / 2)
  have hs_pos : 0 < s := complexityGauge_pos hdom hconv hne (by positivity)
  have hεA : ε * A < 2 * D := by
    have hmul := mul_lt_mul_of_pos_left hA_lt hε
    have heq : ε * ((2 / ε) * D) = 2 * D := by field_simp [hε.ne']
    linarith
  have hone_le : 1 ≤ 2 * ((ε * τ) / s ^ 2) * (A * τ ^ 2) := by
    calc (1 : ℝ) = L * A * τ ^ 2 := hquad.symm
      _ = L * (A * τ ^ 2) := by ring
      _ ≤ (2 * curvatureScaleBound f (ε * τ)) * (A * τ ^ 2) :=
          mul_le_mul_of_nonneg_right hL_le (by positivity)
      _ = 2 * ((ε * τ) / s ^ 2) * (A * τ ^ 2) := by rw [curvatureScaleBound_def]
  have hs_sq_lt : s ^ 2 < (2 * τ ^ (3 / 2 : ℝ) * Real.sqrt D) ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_right hone_le (sq_pos_of_pos hs_pos).le
    have hsimp : 2 * ((ε * τ) / s ^ 2) * (A * τ ^ 2) * s ^ 2 = 2 * (ε * A) * τ ^ 3 := by
      field_simp [hs_pos.ne']
    have hrhs : 2 * (2 * D) * τ ^ 3 = (2 * τ ^ (3 / 2 : ℝ) * Real.sqrt D) ^ 2 := by
      have hpow : (τ ^ (3 / 2 : ℝ)) ^ 2 = τ ^ 3 := by
        rw [← Real.rpow_natCast (τ ^ (3 / 2 : ℝ)) 2, ← Real.rpow_mul hτ_pos.le]
        norm_num
      calc 2 * (2 * D) * τ ^ 3 = 4 * τ ^ 3 * D := by ring
        _ = 4 * (τ ^ (3 / 2 : ℝ)) ^ 2 * (Real.sqrt D) ^ 2 := by rw [hpow, Real.sq_sqrt hD]
        _ = (2 * τ ^ (3 / 2 : ℝ) * Real.sqrt D) ^ 2 := by ring
    have hstrict : 2 * (ε * A) * τ ^ 3 < 2 * (2 * D) * τ ^ 3 :=
      mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hεA zero_lt_two) (pow_pos hτ_pos 3)
    linarith
  have hs_lt : s < 2 * τ ^ (3 / 2 : ℝ) * Real.sqrt D := by
    by_contra hge; push Not at hge
    exact lt_irrefl _ (hs_sq_lt.trans_le ((sq_le_sq₀ (by positivity) hs_pos.le).mpr hge))
  have hμ_gt : (ε * τ) / 2 <
      globalCurvatureBound f univ (2 * τ ^ (3 / 2 : ℝ) * Real.sqrt D) := by
    have hmono := (strictMonoOn_globalCurvatureBound_of_convexOn hdom hconv hne).lt_iff_lt
      (show (0 : ℝ) ≤ s from hs_pos.le)
      (show (0 : ℝ) ≤ 2 * τ ^ (3 / 2 : ℝ) * Real.sqrt D by positivity)
    rw [globalCurvatureBound_complexityGauge hdom hconv hne (by positivity)] at hmono
    exact hmono.mpr hs_lt
  have hmul := mul_lt_mul_of_pos_left hμ_gt (div_pos zero_lt_two hτ_pos)
  have hlhs : (2 / τ) * ((ε * τ) / 2) = ε := by field_simp [hτ_pos.ne']
  linarith

/-- **Theorem (`th-RateUFGM`, Part 1, `eq-AssA` → `eq-EMu`)**:
if $A_{k+1} \le \frac{2}{\varepsilon}\beta(x_0, x^*)$, then
$\frac{2}{\tau_k} \hat{\mu}_f(2 \tau_k^{3/2} \beta(x_0, x^*)^{1/2}) \ge \varepsilon$. -/
theorem ufgm_curvatureBound_ge_of_ufgmA_le [FiniteDimensional ℝ E]
    {Q : Set E} {f d Ψ : E → ℝ} {ε : ℝ} {x₀ xStar : E} {L₀ : ℝ}
    (hd_sc : StrongConvexOn Q 1 d) (hd_diff : ∀ z ∈ Q, DifferentiableAt ℝ d z)
    (hdom : HasGlobalCurvatureDom f univ) (hconv : ConvexOn ℝ univ f)
    (hL₀ : 0 < L₀) (hε : 0 < ε) (hL₀_le : L₀ ≤ 2 * curvatureScaleBound f ε)
    (hx₀ : x₀ ∈ Q) (hxStar : xStar ∈ Q) (k : ℕ)
    (hA_le : ufgmA Q f d Ψ ε x₀ L₀ (k + 1) ≤ (2 / ε) * bregmanDivergence d xStar x₀) :
    ε ≤ (2 / ufgmTau Q f d Ψ ε x₀ L₀ k) *
      globalCurvatureBound f univ
        (2 * ufgmTau Q f d Ψ ε x₀ L₀ k ^ (3 / 2 : ℝ) *
          Real.sqrt (bregmanDivergence d xStar x₀)) := by
  have hD : 0 ≤ bregmanDivergence d xStar x₀ :=
    le_trans (by positivity)
      (bregmanDivergence_ge_half_mul_norm_sq hd_sc hxStar hx₀ (hd_diff x₀ hx₀))
  exact ufgm_curvatureBound_ge_of_ufgmA_le_nonneg hdom hconv hL₀ hε hL₀_le hD k hA_le

/-- Lower bound $A_{k+1} \ge \frac{2}{\varepsilon} D$ under the universal complexity condition
`\label{eq-RateUFGM}` for all $k \ge 0$ (`SelfGMArXiv.tex:1510–1516, 1529–1536`). -/
theorem ufgmA_ge_of_rate_le_nonneg [FiniteDimensional ℝ E]
    {Q : Set E} {f d Ψ : E → ℝ} {ε D : ℝ} {x₀ : E} {L₀ : ℝ}
    (hdom : HasGlobalCurvatureDom f univ) (hconv : ConvexOn ℝ univ f)
    (hL₀ : 0 < L₀) (hε : 0 < ε) (hL₀_le : L₀ ≤ 2 * curvatureScaleBound f ε)
    (hD : 0 ≤ D) (k : ℕ)
    (hRate : (k + 1 : ℝ) *
      globalCurvatureBound f univ (2 * (2 / (k + 1 : ℝ)) ^ (3 / 2 : ℝ) * Real.sqrt D) ≤ ε) :
    (2 / ε) * D ≤ ufgmA Q f d Ψ ε x₀ L₀ (k + 1) := by
  by_contra hlt
  push Not at hlt
  have hgt := ufgm_curvatureBound_gt_of_ufgmA_lt hdom hconv hL₀ hε hL₀_le hD k hlt
  set τ : ℝ := ufgmTau Q f d Ψ ε x₀ L₀ k
  set τ_bar : ℝ := 2 / (k + 1 : ℝ)
  have hτ_pos : 0 < τ := ufgmTau_pos hL₀ k
  have hτ_bar_pos : 0 < τ_bar := by positivity
  have hτ_le : τ ≤ τ_bar := ufgmTau_le_div hL₀ k
  have hratio_pos : 0 < τ / τ_bar := div_pos hτ_pos hτ_bar_pos
  have hratio_le : τ / τ_bar ≤ 1 := (div_le_one hτ_bar_pos).mpr hτ_le
  set β : ℝ := (τ / τ_bar) ^ (3 / 2 : ℝ)
  have hβ_pos : 0 < β := Real.rpow_pos_of_pos hratio_pos (3 / 2 : ℝ)
  have hβ_le : β ≤ 1 := Real.rpow_le_one hratio_pos.le hratio_le (by norm_num)
  have harg : β * (2 * τ_bar ^ (3 / 2 : ℝ) * Real.sqrt D) =
      2 * τ ^ (3 / 2 : ℝ) * Real.sqrt D := by
    have hmul_pow : (τ / τ_bar) ^ (3 / 2 : ℝ) * τ_bar ^ (3 / 2 : ℝ) = τ ^ (3 / 2 : ℝ) := by
      rw [← Real.mul_rpow hratio_pos.le hτ_bar_pos.le, div_mul_cancel₀ _ hτ_bar_pos.ne']
    calc β * (2 * τ_bar ^ (3 / 2 : ℝ) * Real.sqrt D)
        = 2 * ((τ / τ_bar) ^ (3 / 2 : ℝ) * τ_bar ^ (3 / 2 : ℝ)) * Real.sqrt D := by
          dsimp only [β]; ring
      _ = 2 * τ ^ (3 / 2 : ℝ) * Real.sqrt D := by rw [hmul_pow]
  have hsmul := globalCurvatureBound_smul_le_of_convexOn hdom hconv
    (r := 2 * τ_bar ^ (3 / 2 : ℝ) * Real.sqrt D) (by positivity) hβ_pos.le hβ_le
  rw [harg] at hsmul
  have hcoeff_le : (2 / τ) * β ≤ (k + 1 : ℝ) := by
    have hsplit : β = (τ / τ_bar) * (τ / τ_bar) ^ (1 / 2 : ℝ) := by
      dsimp only [β]
      rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hratio_pos, Real.rpow_one]
    have hhalf_le : (τ / τ_bar) ^ (1 / 2 : ℝ) ≤ 1 :=
      Real.rpow_le_one hratio_pos.le hratio_le (by norm_num)
    have heq : (2 / τ) * β = (k + 1 : ℝ) * (τ / τ_bar) ^ (1 / 2 : ℝ) := by
      rw [hsplit]
      dsimp only [τ_bar]
      field_simp [hτ_pos.ne']
    rw [heq]
    exact mul_le_of_le_one_right (by positivity) hhalf_le
  have hμ_nn : 0 ≤ globalCurvatureBound f univ (2 * τ_bar ^ (3 / 2 : ℝ) * Real.sqrt D) :=
    globalCurvatureBound_nonneg f univ _
  have hub : (2 / τ) * globalCurvatureBound f univ (2 * τ ^ (3 / 2 : ℝ) * Real.sqrt D) ≤
      (k + 1 : ℝ) * globalCurvatureBound f univ (2 * τ_bar ^ (3 / 2 : ℝ) * Real.sqrt D) := by
    calc (2 / τ) * globalCurvatureBound f univ (2 * τ ^ (3 / 2 : ℝ) * Real.sqrt D)
        ≤ (2 / τ) * (β * globalCurvatureBound f univ (2 * τ_bar ^ (3 / 2 : ℝ) * Real.sqrt D)) :=
          mul_le_mul_of_nonneg_left hsmul (div_pos zero_lt_two hτ_pos).le
      _ = ((2 / τ) * β) * globalCurvatureBound f univ (2 * τ_bar ^ (3 / 2 : ℝ) * Real.sqrt D) := by
          ring
      _ ≤ (k + 1 : ℝ) * globalCurvatureBound f univ (2 * τ_bar ^ (3 / 2 : ℝ) * Real.sqrt D) :=
          mul_le_mul_of_nonneg_right hcoeff_le hμ_nn
  linarith

/-- Lower bound $A_{k+1} \ge \frac{2}{\varepsilon}\beta(x_0, x^*)$ under `\label{eq-RateUFGM}`
for all $k \ge 0$. -/
theorem ufgmA_ge_of_rate_le [FiniteDimensional ℝ E]
    {Q : Set E} {f d Ψ : E → ℝ} {ε : ℝ} {x₀ xStar : E} {L₀ : ℝ}
    (hd_sc : StrongConvexOn Q 1 d) (hd_diff : ∀ z ∈ Q, DifferentiableAt ℝ d z)
    (hdom : HasGlobalCurvatureDom f univ) (hconv : ConvexOn ℝ univ f)
    (hL₀ : 0 < L₀) (hε : 0 < ε) (hL₀_le : L₀ ≤ 2 * curvatureScaleBound f ε)
    (hx₀ : x₀ ∈ Q) (hxStar : xStar ∈ Q) (k : ℕ)
    (hRate : (k + 1 : ℝ) *
      globalCurvatureBound f univ
        (2 * (2 / (k + 1 : ℝ)) ^ (3 / 2 : ℝ) *
          Real.sqrt (bregmanDivergence d xStar x₀)) ≤ ε) :
    (2 / ε) * bregmanDivergence d xStar x₀ ≤ ufgmA Q f d Ψ ε x₀ L₀ (k + 1) := by
  have hD : 0 ≤ bregmanDivergence d xStar x₀ :=
    le_trans (by positivity)
      (bregmanDivergence_ge_half_mul_norm_sq hd_sc hxStar hx₀ (hd_diff x₀ hx₀))
  exact ufgmA_ge_of_rate_le_nonneg hdom hconv hL₀ hε hL₀_le hD k hRate

/-- Objective accuracy $\tilde{f}(y_{k+1}) - \tilde{f}(x^*) \le \varepsilon$ under
`\label{eq-RateUFGM}` for all $k \ge 0$ (`SelfGMArXiv.tex:1510–1516, 1536`). -/
theorem ufgm_sub_le_of_rate_le [FiniteDimensional ℝ E]
    {Q : Set E} {f d Ψ : E → ℝ} {ε : ℝ} {x₀ xStar : E} {L₀ : ℝ}
    (hQ_closed : IsClosed Q) (hd_sc : StrongConvexOn Q 1 d)
    (hd_diff : ∀ z ∈ Q, DifferentiableAt ℝ d z) (hΨ_conv : ConvexOn ℝ Q Ψ)
    (hΨ_lsc : LowerSemicontinuousOn Ψ Q) (hdom : HasGlobalCurvatureDom f univ)
    (hconv : ConvexOn ℝ univ f) (hL₀ : 0 < L₀) (hε : 0 < ε)
    (hL₀_le : L₀ ≤ 2 * curvatureScaleBound f ε) (hx₀ : x₀ ∈ Q) (hxStar : xStar ∈ Q) (k : ℕ)
    (hRate : (k + 1 : ℝ) *
      globalCurvatureBound f univ
        (2 * (2 / (k + 1 : ℝ)) ^ (3 / 2 : ℝ) *
          Real.sqrt (bregmanDivergence d xStar x₀)) ≤ ε) :
    f (ufgmY Q f d Ψ ε x₀ L₀ (k + 1)) + Ψ (ufgmY Q f d Ψ ε x₀ L₀ (k + 1)) -
        (f xStar + Ψ xStar) ≤ ε := by
  have hA_ge := ufgmA_ge_of_rate_le (Ψ := Ψ) hd_sc hd_diff hdom hconv hL₀ hε hL₀_le
    hx₀ hxStar k hRate
  have hA_pos := ufgmA_pos_succ (Q := Q) (f := f) (d := d) (Ψ := Ψ) (ε := ε) (x₀ := x₀) hL₀ k
  have hDF := ufgm_sub_le_div_ufgmA_add_half hQ_closed hd_sc hd_diff hΨ_conv hΨ_lsc hdom hconv
    hL₀ hε hL₀_le hx₀ hxStar k
  have hD_div : bregmanDivergence d xStar x₀ / ufgmA Q f d Ψ ε x₀ L₀ (k + 1) ≤ ε / 2 := by
    rw [div_le_iff₀ hA_pos]
    have hmul := mul_le_mul_of_nonneg_left hA_ge (half_pos hε).le
    have hlhs : (ε / 2) * ((2 / ε) * bregmanDivergence d xStar x₀) =
        bregmanDivergence d xStar x₀ := by field_simp [hε.ne']
    linarith
  linarith

/-- **Theorem (`th-RateUFGM`)**: bundled direct complexity theorem for `met-UFGM`
(`SelfGMArXiv.tex:1496–1517`), combining Part 1 (`eq-AssA` → `eq-EMu`) and Part 2
(`eq-RateUFGM` → $A_{k+1} \ge \frac{2}{\varepsilon}\beta(x_0, x^*)$ and
$\tilde{f}(y_{k+1}) - \tilde{f}(x^*) \le \varepsilon$) for all $k \ge 0$. -/
theorem th_RateUFGM [FiniteDimensional ℝ E]
    {Q : Set E} {f d Ψ : E → ℝ} {ε : ℝ} {x₀ xStar : E} {L₀ : ℝ}
    (hQ_closed : IsClosed Q) (hd_sc : StrongConvexOn Q 1 d)
    (hd_diff : ∀ z ∈ Q, DifferentiableAt ℝ d z) (hΨ_conv : ConvexOn ℝ Q Ψ)
    (hΨ_lsc : LowerSemicontinuousOn Ψ Q) (hdom : HasGlobalCurvatureDom f univ)
    (hconv : ConvexOn ℝ univ f) (hL₀ : 0 < L₀) (hε : 0 < ε)
    (hL₀_le : L₀ ≤ 2 * curvatureScaleBound f ε) (hx₀ : x₀ ∈ Q) (hxStar : xStar ∈ Q) (k : ℕ) :
    (ufgmA Q f d Ψ ε x₀ L₀ (k + 1) ≤ (2 / ε) * bregmanDivergence d xStar x₀ →
      ε ≤ (2 / ufgmTau Q f d Ψ ε x₀ L₀ k) *
        globalCurvatureBound f univ
          (2 * ufgmTau Q f d Ψ ε x₀ L₀ k ^ (3 / 2 : ℝ) *
            Real.sqrt (bregmanDivergence d xStar x₀))) ∧
    ((k + 1 : ℝ) *
      globalCurvatureBound f univ
        (2 * (2 / (k + 1 : ℝ)) ^ (3 / 2 : ℝ) *
          Real.sqrt (bregmanDivergence d xStar x₀)) ≤ ε →
      (2 / ε) * bregmanDivergence d xStar x₀ ≤ ufgmA Q f d Ψ ε x₀ L₀ (k + 1) ∧
        f (ufgmY Q f d Ψ ε x₀ L₀ (k + 1)) + Ψ (ufgmY Q f d Ψ ε x₀ L₀ (k + 1)) -
          (f xStar + Ψ xStar) ≤ ε) :=
  ⟨ufgm_curvatureBound_ge_of_ufgmA_le hd_sc hd_diff hdom hconv hL₀ hε hL₀_le hx₀ hxStar k,
    fun hRate ↦ ⟨ufgmA_ge_of_rate_le hd_sc hd_diff hdom hconv hL₀ hε hL₀_le hx₀ hxStar k hRate,
      ufgm_sub_le_of_rate_le hQ_closed hd_sc hd_diff hΨ_conv hΨ_lsc hdom hconv hL₀ hε hL₀_le
        hx₀ hxStar k hRate⟩⟩

end DirectComplexity

section LineSearchComplexity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Total number of additional line-search oracle calls $N_k = \sum_{p=0}^k i_p$ after $k + 1$
iterations of `met-UFGM` (`SelfGMArXiv.tex:1543`). -/
def ufgmTotalSteps (Q : Set E) (f d Ψ : E → ℝ) (ε : ℝ) (x₀ : E) (L₀ : ℝ) (k : ℕ) : ℕ :=
  ∑ p ∈ Finset.range (k + 1), ufgmIdx Q f d Ψ ε x₀ L₀ p

/-- Definitional unfolding of `Papers.«arxiv-2509.20902».ufgmTotalSteps`. -/
theorem ufgmTotalSteps_def (Q : Set E) (f d Ψ : E → ℝ) (ε : ℝ) (x₀ : E) (L₀ : ℝ) (k : ℕ) :
    ufgmTotalSteps Q f d Ψ ε x₀ L₀ k =
      ∑ p ∈ Finset.range (k + 1), ufgmIdx Q f d Ψ ε x₀ L₀ p := by rfl

@[simp, grind =]
theorem ufgmTotalSteps_zero (Q : Set E) (f d Ψ : E → ℝ) (ε : ℝ) (x₀ : E) (L₀ : ℝ) :
    ufgmTotalSteps Q f d Ψ ε x₀ L₀ 0 = ufgmIdx Q f d Ψ ε x₀ L₀ 0 := by
  rw [ufgmTotalSteps_def, Finset.range_one, Finset.sum_singleton]

theorem ufgmTotalSteps_succ (Q : Set E) (f d Ψ : E → ℝ) (ε : ℝ) (x₀ : E) (L₀ : ℝ) (k : ℕ) :
    ufgmTotalSteps Q f d Ψ ε x₀ L₀ (k + 1) =
      ufgmTotalSteps Q f d Ψ ε x₀ L₀ k + ufgmIdx Q f d Ψ ε x₀ L₀ (k + 1) := by
  rw [ufgmTotalSteps_def, ufgmTotalSteps_def, Finset.sum_range_succ]

/-- Cumulative Lipschitz estimate identity $L_{k+1} = 2^{N_k} L_0$ (`SelfGMArXiv.tex:1543`). -/
theorem ufgmL_succ_eq_two_pow (Q : Set E) (f d Ψ : E → ℝ) (ε : ℝ) (x₀ : E) (L₀ : ℝ) (k : ℕ) :
    ufgmL Q f d Ψ ε x₀ L₀ (k + 1) =
      (2 : ℝ) ^ ufgmTotalSteps Q f d Ψ ε x₀ L₀ k * L₀ := by
  induction k with
  | zero => rw [ufgmL_succ, ufgmL_zero, ufgmTotalSteps_zero]
  | succ k ih =>
    rw [ufgmL_succ, ih, ufgmTotalSteps_succ, pow_add]
    ring

/-- Logarithmic identity $N_k = \log_2(L_{k+1} / L_0)$ (`SelfGMArXiv.tex:1543`). -/
theorem ufgmTotalSteps_eq_logb {Q : Set E} {f d Ψ : E → ℝ} {ε : ℝ} {x₀ : E} {L₀ : ℝ}
    (hL₀ : 0 < L₀) (k : ℕ) :
    (ufgmTotalSteps Q f d Ψ ε x₀ L₀ k : ℝ) =
      Real.logb 2 (ufgmL Q f d Ψ ε x₀ L₀ (k + 1) / L₀) := by
  rw [ufgmL_succ_eq_two_pow, mul_div_cancel_right₀ _ hL₀.ne', Real.logb_pow,
    Real.logb_self_eq_one (by norm_num), mul_one]

/-- **Total line-search oracle call upper bound (`eq-UpN`)** for any $D \ge 0$:
whenever $A_{k+1} \le \frac{2}{\varepsilon} D$,
$N_k \le 1 + \log_2 \gamma_f(\frac{\varepsilon^3}{4 \hat{\mu}_f^2(2 D^{1/2})}) - \log_2 L_0$. -/
theorem ufgmTotalSteps_le_logb_nonneg [FiniteDimensional ℝ E]
    {Q : Set E} {f d Ψ : E → ℝ} {ε D : ℝ} {x₀ : E} {L₀ : ℝ}
    (hdom : HasGlobalCurvatureDom f univ) (hconv : ConvexOn ℝ univ f)
    (hL₀ : 0 < L₀) (hε : 0 < ε) (hL₀_le : L₀ ≤ 2 * curvatureScaleBound f ε)
    (hD : 0 ≤ D) (k : ℕ)
    (hA_le : ufgmA Q f d Ψ ε x₀ L₀ (k + 1) ≤ (2 / ε) * D) :
    (ufgmTotalSteps Q f d Ψ ε x₀ L₀ k : ℝ) ≤
      1 + Real.logb 2 (curvatureScaleBound f
        (ε ^ 3 / (4 * globalCurvatureBound f univ (2 * Real.sqrt D) ^ 2))) -
      Real.logb 2 L₀ := by
  have hne := exists_pos_globalCurvatureBound_of_pos_curvatureScaleBound hε (by linarith)
  have hEMu := ufgm_curvatureBound_ge_of_ufgmA_le_nonneg hdom hconv hL₀ hε hL₀_le hD k hA_le
  set τ : ℝ := ufgmTau Q f d Ψ ε x₀ L₀ k
  have hτ_pos : 0 < τ := ufgmTau_pos hL₀ k
  have hτ_le_one : τ ≤ 1 := ufgmTau_le_one hL₀ k
  set β : ℝ := τ ^ (3 / 2 : ℝ)
  have hβ_pos : 0 < β := Real.rpow_pos_of_pos hτ_pos (3 / 2 : ℝ)
  have hβ_le : β ≤ 1 := Real.rpow_le_one hτ_pos.le hτ_le_one (by norm_num)
  set μ₀ : ℝ := globalCurvatureBound f univ (2 * Real.sqrt D)
  have hsmul := globalCurvatureBound_smul_le_of_convexOn hdom hconv
    (r := 2 * Real.sqrt D) (by positivity) hβ_pos.le hβ_le
  have harg : β * (2 * Real.sqrt D) = 2 * τ ^ (3 / 2 : ℝ) * Real.sqrt D := by
    dsimp only [β]; ring
  rw [harg] at hsmul
  have hε_le : ε ≤ 2 * τ ^ (1 / 2 : ℝ) * μ₀ := by
    have hcoeff : (2 / τ) * β = 2 * τ ^ (1 / 2 : ℝ) := by
      dsimp only [β]
      rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hτ_pos, Real.rpow_one]
      field_simp [hτ_pos.ne']
    calc ε ≤ (2 / τ) * globalCurvatureBound f univ (2 * τ ^ (3 / 2 : ℝ) * Real.sqrt D) := hEMu
      _ ≤ (2 / τ) * (β * μ₀) := mul_le_mul_of_nonneg_left hsmul (div_pos zero_lt_two hτ_pos).le
      _ = ((2 / τ) * β) * μ₀ := by ring
      _ = 2 * τ ^ (1 / 2 : ℝ) * μ₀ := by rw [hcoeff]
  have hμ₀_pos : 0 < μ₀ := by
    by_contra hle; push Not at hle
    have hrhs_le : 2 * τ ^ (1 / 2 : ℝ) * μ₀ ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) hle
    linarith
  have hτ_ge : ε ^ 3 / (4 * μ₀ ^ 2) ≤ ε * τ := by
    have hhalf_ge : ε / (2 * μ₀) ≤ τ ^ (1 / 2 : ℝ) := by
      rw [div_le_iff₀ (by positivity)]
      linarith
    have hsq : (ε / (2 * μ₀)) ^ 2 ≤ τ := by
      calc (ε / (2 * μ₀)) ^ 2 ≤ (τ ^ (1 / 2 : ℝ)) ^ 2 :=
            (sq_le_sq₀ (by positivity) (by positivity)).mpr hhalf_ge
        _ = τ := by
            rw [← Real.rpow_natCast (τ ^ (1 / 2 : ℝ)) 2, ← Real.rpow_mul hτ_pos.le]
            norm_num
    have hmul := mul_le_mul_of_nonneg_left hsq hε.le
    have heq : ε * (ε / (2 * μ₀)) ^ 2 = ε ^ 3 / (4 * μ₀ ^ 2) := by ring
    linarith
  set t_low : ℝ := ε ^ 3 / (4 * μ₀ ^ 2)
  have ht_low_pos : 0 < t_low := by positivity
  have hγ_anti : curvatureScaleBound f (ε * τ) ≤ curvatureScaleBound f t_low :=
    curvatureScaleBound_antitone hdom hconv hne ht_low_pos (mul_pos hε hτ_pos) hτ_ge
  have hL_le : ufgmL Q f d Ψ ε x₀ L₀ (k + 1) ≤ 2 * curvatureScaleBound f t_low := by
    have h1 := ufgmL_succ_le_curvatureScaleBound (Q := Q) (d := d) (Ψ := Ψ) (x₀ := x₀)
      hdom hconv hL₀ hε hL₀_le k
    linarith
  have hγ_pos : 0 < curvatureScaleBound f t_low :=
    curvatureScaleBound_pos hdom hconv hne ht_low_pos
  have hdiv_le : ufgmL Q f d Ψ ε x₀ L₀ (k + 1) / L₀ ≤ 2 * (curvatureScaleBound f t_low / L₀) := by
    rw [div_le_iff₀ hL₀]
    have heq : 2 * (curvatureScaleBound f t_low / L₀) * L₀ = 2 * curvatureScaleBound f t_low := by
      field_simp [hL₀.ne']
    linarith
  have hlog_le : Real.logb 2 (ufgmL Q f d Ψ ε x₀ L₀ (k + 1) / L₀) ≤
      Real.logb 2 (2 * (curvatureScaleBound f t_low / L₀)) :=
    Real.logb_le_logb_of_le (by norm_num)
      (div_pos (ufgmL_pos hL₀ (k + 1)) hL₀) hdiv_le
  have hlog_expand : Real.logb 2 (2 * (curvatureScaleBound f t_low / L₀)) =
      1 + Real.logb 2 (curvatureScaleBound f t_low) - Real.logb 2 L₀ := by
    rw [Real.logb_mul (by norm_num) (div_pos hγ_pos hL₀).ne',
      Real.logb_self_eq_one (by norm_num), Real.logb_div hγ_pos.ne' hL₀.ne']
    ring
  rw [ufgmTotalSteps_eq_logb hL₀ k]
  linarith

/-- **Total line-search oracle call upper bound (`eq-UpN`)** (`SelfGMArXiv.tex:1546–1559`):
whenever $A_{k+1} \le \frac{2}{\varepsilon}\beta(x_0, x^*)$,
$N_k \le 1 + \log_2 \gamma_f(\frac{\varepsilon^3}{4 \hat{\mu}_f^2(2 \beta(x_0, x^*)^{1/2})}) -
\log_2 L_0$. -/
theorem ufgmTotalSteps_le_logb [FiniteDimensional ℝ E]
    {Q : Set E} {f d Ψ : E → ℝ} {ε : ℝ} {x₀ xStar : E} {L₀ : ℝ}
    (hd_sc : StrongConvexOn Q 1 d) (hd_diff : ∀ z ∈ Q, DifferentiableAt ℝ d z)
    (hdom : HasGlobalCurvatureDom f univ) (hconv : ConvexOn ℝ univ f)
    (hL₀ : 0 < L₀) (hε : 0 < ε) (hL₀_le : L₀ ≤ 2 * curvatureScaleBound f ε)
    (hx₀ : x₀ ∈ Q) (hxStar : xStar ∈ Q) (k : ℕ)
    (hA_le : ufgmA Q f d Ψ ε x₀ L₀ (k + 1) ≤ (2 / ε) * bregmanDivergence d xStar x₀) :
    (ufgmTotalSteps Q f d Ψ ε x₀ L₀ k : ℝ) ≤
      1 + Real.logb 2 (curvatureScaleBound f
        (ε ^ 3 / (4 * globalCurvatureBound f univ
          (2 * Real.sqrt (bregmanDivergence d xStar x₀)) ^ 2))) -
      Real.logb 2 L₀ := by
  have hD : 0 ≤ bregmanDivergence d xStar x₀ :=
    le_trans (by positivity)
      (bregmanDivergence_ge_half_mul_norm_sq hd_sc hxStar hx₀ (hd_diff x₀ hx₀))
  exact ufgmTotalSteps_le_logb_nonneg hdom hconv hL₀ hε hL₀_le hD k hA_le

end LineSearchComplexity

end Papers.arxiv_2509_20902

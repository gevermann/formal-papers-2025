module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aidan Tiruvan, "Robust Randomized Low-Rank
   Approximation with Row-Wise Outlier Detection", arXiv:2504.02432 (v1),
   https://arxiv.org/abs/2504.02432. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_02432.Defs
public import Papers.arxiv_2504_02432.RowConcentration

/-!
# Outlier Detection Guarantee, Median/MAD Breakdown Stability, and Separation Analysis

This module formalizes Section 3.2 (Lemma 3.2,
`main.tex:371–440`), Appendix A.3 (`\label{app:separation}`, `main.tex:1044–1056`), and
Appendix A.5 (`\label{app:subgaussian}`, `main.tex:1080–1091`) of `arXiv:2504.02432v1`:

1. **Square-root projected clean-row norm bounds** (`main.tex:383–391`):
   `rowNorm_sketchMatrix_le_sqrt_add`, `rowNorm_sketchMatrix_le_sqrt_maxCleanRowNorm`, and
   `rowNorm_sketchMatrix_le_one_add_div_kappa`.
2. **50%-breakdown stability of median/MAD and 25%-breakdown stability of trimmed IQR**
   (`main.tex:85, 396–406, 946, 1080–1091`):
   `abs_medianEst_sub_le`, `medianEst_mem_Icc_of_clean_mem_Icc`,
   `abs_abs_sub_medianEst_sub_le`, `unscaledMAD_le_of_clean_mem_Icc`,
   `scaledMAD_le_of_clean_mem_Icc`, `sampleThreshold_le_of_clean_mem_Icc`,
   `le_sampleThreshold_of_clean_mem_Icc`, `iqrScaleEst_nonneg`, and
   `iqrScaleEst_le_of_clean_mem_Icc`.
3. **Threshold estimation error and Appendix A.3 separation gap** (`main.tex:418–430, 1044–1056`):
   `robustThreshold_le_add_estimatorError`, `abs_robustThreshold_sub_le_estimatorError`,
   `le_sub_estimatorError_robustThreshold`, `separation_gap_iff_lt_one_sub_eps_mul`, and
   `robustThreshold_lt_of_separation_gap`.
4. **Adversarial row detection guarantee** (`main.tex:372–378, 408–416`):
   `one_sub_mul_rowNorm_le_of_sq_le`, `lem_outlier_detection_adversarial`, and
   `lem_outlier_detection_adversarial_of_sampleThreshold`.
5. **Sharp repaired two-sided outlier detection guarantee** (`main.tex:372–378, 431–437`):
   `lem_outlier_detection_repaired`, `lem_outlier_detection_repaired_of_sampleThreshold`,
   `lem_outlier_detection_repaired_nonvacuous`, `lem_outlier_detection_gaussian_prob`, and
   `lem_outlier_detection_gaussian_prob_of_concentration`.
6. **Counterexample to the literal clean-row retention claim without a clean-row spread bound**:
   `lem_outlier_detection_counterexample` (covering both `sampleThreshold r c` and
   `sampleThreshold r_clean c` across arbitrary sketch dimensions `s` and JL sketches `Ψ`).

## Main declarations

- `Papers.arxiv_2504_02432.rowNorm_sketchMatrix_le_sqrt_add`,
  `Papers.arxiv_2504_02432.rowNorm_sketchMatrix_le_sqrt_maxCleanRowNorm`,
  `Papers.arxiv_2504_02432.rowNorm_sketchMatrix_le_one_add_div_kappa`.
- `Papers.arxiv_2504_02432.abs_medianEst_sub_le`,
  `Papers.arxiv_2504_02432.unscaledMAD_le_of_clean_mem_Icc`,
  `Papers.arxiv_2504_02432.scaledMAD_le_of_clean_mem_Icc`,
  `Papers.arxiv_2504_02432.sampleThreshold_le_of_clean_mem_Icc`,
  `Papers.arxiv_2504_02432.le_sampleThreshold_of_clean_mem_Icc`,
  `Papers.arxiv_2504_02432.iqrScaleEst_le_of_clean_mem_Icc`.
- `Papers.arxiv_2504_02432.separation_gap_iff_lt_one_sub_eps_mul`,
  `Papers.arxiv_2504_02432.robustThreshold_lt_of_separation_gap`,
  `Papers.arxiv_2504_02432.le_sub_estimatorError_robustThreshold`.
- `Papers.arxiv_2504_02432.lem_outlier_detection_adversarial`,
  `Papers.arxiv_2504_02432.lem_outlier_detection_adversarial_of_sampleThreshold`.
- `Papers.arxiv_2504_02432.lem_outlier_detection_repaired`,
  `Papers.arxiv_2504_02432.lem_outlier_detection_repaired_of_sampleThreshold`,
  `Papers.arxiv_2504_02432.lem_outlier_detection_repaired_nonvacuous`,
  `Papers.arxiv_2504_02432.lem_outlier_detection_gaussian_prob`,
  `Papers.arxiv_2504_02432.lem_outlier_detection_gaussian_prob_of_concentration`.
- `Papers.arxiv_2504_02432.lem_outlier_detection_counterexample`.

## Source correspondence

- `main.tex` (`arXiv:2504.02432v1`):
  - Section 3.2 (`\label{lem:outlier_detection}`, `main.tex:371–440`):
    `lem_outlier_detection_adversarial`, `lem_outlier_detection_adversarial_of_sampleThreshold`,
    `lem_outlier_detection_repaired`, `lem_outlier_detection_repaired_of_sampleThreshold`,
    `lem_outlier_detection_repaired_nonvacuous`, `lem_outlier_detection_gaussian_prob`,
    `lem_outlier_detection_gaussian_prob_of_concentration`, `lem_outlier_detection_counterexample`.
  - Appendix A.3 (`\label{app:separation}`, `main.tex:1044–1056`):
    `separation_gap_iff_lt_one_sub_eps_mul`, `robustThreshold_lt_of_separation_gap`.
  - Appendix A.5 (`\label{app:subgaussian}`, `main.tex:1080–1091`):
    `iqrScaleEst_nonneg`, `iqrScaleEst_le_of_clean_mem_Icc`.

## Formalization Notes

Lemma 3.2 (`\label{lem:outlier_detection}`, `main.tex:372–378`) proves adversarial rejection from
the one-sided separation condition $\tau < (1-\varepsilon)(\max_{i \in S_{\mathrm{clean}}}
\|B_{i,:}\|_2 + \Delta)$ alone (`lem_outlier_detection_adversarial`), but clean-row retention
requires an additional upper bound on clean projected row norms relative to $\tau$, without which
both full-sample and clean-only median/MAD thresholds reject clean row `3` in
`lem_outlier_detection_counterexample`. Also, `main.tex:406, 434` requires `log(8 / δ')` rather than
`log(4 / δ')` so that the median and MAD union bound totals `δ' / 2`. See
`README.md#formalization-notes`.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped BigOperators Matrix

namespace Papers.arxiv_2504_02432

/-! ### 1. Square-root projected clean-row norm bounds (`main.tex:383–391`) -/

section CleanRowSqrtBounds

variable {m n s : ℕ}

/-- Taking square roots of the clean-row concentration bound
$\|(A\Psi)_{i,:}\|_2^2 \le (1 + \varepsilon)\|B_{i,:}\|_2^2 + C\delta^2$ yields
$\|(A\Psi)_{i,:}\|_2 \le \sqrt{1 + \varepsilon}\|B_{i,:}\|_2 + \sqrt{C}\delta$
(`main.tex:385–389`). -/
theorem rowNorm_sketchMatrix_le_sqrt_add {A B : Matrix (Fin m) (Fin n) ℝ}
    {Ψ : Matrix (Fin n) (Fin s) ℝ} {i : Fin m} {ε C δ : ℝ}
    (hJL : rowNorm (sketchMatrix A Ψ) i ^ 2 ≤ (1 + ε) * rowNorm B i ^ 2 + C * δ ^ 2)
    (hε : 0 ≤ 1 + ε) (hC : 0 ≤ C) (hδ : 0 ≤ δ) :
    rowNorm (sketchMatrix A Ψ) i ≤ √(1 + ε) * rowNorm B i + √C * δ := by
  have hB0 : 0 ≤ rowNorm B i := rowNorm_nonneg B i
  have hrhs : 0 ≤ √(1 + ε) * rowNorm B i + √C * δ := by positivity
  have hcross : 0 ≤ 2 * (√(1 + ε) * rowNorm B i) * (√C * δ) := by positivity
  have hsq : rowNorm (sketchMatrix A Ψ) i ^ 2 ≤ (√(1 + ε) * rowNorm B i + √C * δ) ^ 2 := by
    calc rowNorm (sketchMatrix A Ψ) i ^ 2
        ≤ (1 + ε) * rowNorm B i ^ 2 + C * δ ^ 2 := hJL
      _ = √(1 + ε) ^ 2 * rowNorm B i ^ 2 + √C ^ 2 * δ ^ 2 := by
          rw [Real.sq_sqrt hε, Real.sq_sqrt hC]
      _ ≤ (√(1 + ε) * rowNorm B i + √C * δ) ^ 2 := by linarith
  rw [← Real.sqrt_sq (rowNorm_nonneg (sketchMatrix A Ψ) i), ← Real.sqrt_sq hrhs]
  exact Real.sqrt_le_sqrt hsq

/-- For any clean row $i \in S_{\mathrm{clean}}$, the upper bound
$\|(A\Psi)_{i,:}\|_2^2 \le (1 + \varepsilon)\|B_{i,:}\|_2^2 + C\delta^2$ implies
$\|(A\Psi)_{i,:}\|_2 \le \sqrt{(1 + \varepsilon)\max_{k \in S_{\mathrm{clean}}}\|B_{k,:}\|_2^2 +
C\delta^2}$. -/
theorem rowNorm_sketchMatrix_le_sqrt_maxCleanRowNorm {A B : Matrix (Fin m) (Fin n) ℝ}
    {Ψ : Matrix (Fin n) (Fin s) ℝ} {S_clean : Finset (Fin m)} {i : Fin m} {ε C δ : ℝ}
    (hi : i ∈ S_clean)
    (hJL : rowNorm (sketchMatrix A Ψ) i ^ 2 ≤ (1 + ε) * rowNorm B i ^ 2 + C * δ ^ 2)
    (hε : 0 ≤ 1 + ε) :
    rowNorm (sketchMatrix A Ψ) i ≤
      √((1 + ε) * maxCleanRowNorm B S_clean ^ 2 + C * δ ^ 2) := by
  have hB : rowNorm B i ≤ maxCleanRowNorm B S_clean := rowNorm_le_maxCleanRowNorm B hi
  have hBsq : rowNorm B i ^ 2 ≤ maxCleanRowNorm B S_clean ^ 2 :=
    sq_le_sq' (by linarith [rowNorm_nonneg B i, maxCleanRowNorm_nonneg B S_clean]) hB
  rw [← Real.sqrt_sq (rowNorm_nonneg (sketchMatrix A Ψ) i)]
  exact Real.sqrt_le_sqrt (hJL.trans (by nlinarith))

/-- Under the clean-row SNR lower bound $\|B_{i,:}\|_2 \ge \kappa\delta$ with $\kappa > 0$, the
additive $\sqrt{C}\delta$ term in `rowNorm_sketchMatrix_le_sqrt_add` is absorbed into
$(\sqrt{1 + \varepsilon} + \sqrt{C} / \kappa)\|B_{i,:}\|_2$ (`main.tex:387–391`). -/
theorem rowNorm_sketchMatrix_le_one_add_div_kappa {A B : Matrix (Fin m) (Fin n) ℝ}
    {Ψ : Matrix (Fin n) (Fin s) ℝ} {i : Fin m} {ε C δ κ : ℝ}
    (hJL : rowNorm (sketchMatrix A Ψ) i ^ 2 ≤ (1 + ε) * rowNorm B i ^ 2 + C * δ ^ 2)
    (hε : 0 ≤ 1 + ε) (hC : 0 ≤ C) (hδ : 0 ≤ δ) (hκ : 0 < κ)
    (hSNR : κ * δ ≤ rowNorm B i) :
    rowNorm (sketchMatrix A Ψ) i ≤ (√(1 + ε) + √C / κ) * rowNorm B i := by
  have h1 := rowNorm_sketchMatrix_le_sqrt_add hJL hε hC hδ
  have hδ_le : δ ≤ rowNorm B i / κ := (le_div_iff₀ hκ).mpr (by linarith)
  have hCδ : √C * δ ≤ (√C / κ) * rowNorm B i := by
    calc √C * δ ≤ √C * (rowNorm B i / κ) :=
          mul_le_mul_of_nonneg_left hδ_le (Real.sqrt_nonneg C)
      _ = (√C / κ) * rowNorm B i := by ring
  linarith

end CleanRowSqrtBounds

/-! ### 2. 50%-breakdown stability of the sample median and MAD (`main.tex:85, 396–406, 946`) -/

section MedianMADStability

variable {m : ℕ}

/-- **50%-Breakdown Point of the Sample Median (`main.tex:85, 397–406, 946`)**: if the adversarial
fraction satisfies $\alpha < 1/2$ with $|S_{\mathrm{adv}}| \le \alpha m$ and all clean entries
$i \in S_{\mathrm{clean}}$ satisfy $|r_i - \mu| \le \rho$, then
$|\widehat{\mu}(r) - \mu| \le \rho$ regardless of the adversarial entries. -/
theorem abs_medianEst_sub_le [NeZero m] {r : Fin m → ℝ} {S_clean : Finset (Fin m)}
    {μ ρ α : ℝ} (hα : α < 1 / 2)
    (hadv : ((advRows S_clean).card : ℝ) ≤ α * (m : ℝ))
    (hclean : ∀ i ∈ S_clean, |r i - μ| ≤ ρ) :
    |medianEst r - μ| ≤ ρ := by
  rw [medianEst_def]
  exact ProbabilityTheory.abs_centralSampleMedian_sub_le hα
    (one_sub_alpha_mul_le_card_clean hadv) hclean

/-- If $\alpha < 1/2$, $|S_{\mathrm{adv}}| \le \alpha m$, and every clean entry $r_i$
($i \in S_{\mathrm{clean}}$) lies in $[a, b]$, then the sample median $\widehat{\mu}(r)$ also lies
in $[a, b]$. -/
theorem medianEst_mem_Icc_of_clean_mem_Icc [NeZero m] {r : Fin m → ℝ}
    {S_clean : Finset (Fin m)} {a b α : ℝ} (hα : α < 1 / 2)
    (hadv : ((advRows S_clean).card : ℝ) ≤ α * (m : ℝ))
    (hclean : ∀ i ∈ S_clean, r i ∈ Set.Icc a b) :
    medianEst r ∈ Set.Icc a b := by
  have hbound : |medianEst r - (a + b) / 2| ≤ (b - a) / 2 := by
    refine abs_medianEst_sub_le hα hadv fun i hi ↦ ?_
    rcases hclean i hi with ⟨hai, hbi⟩
    rw [abs_le]
    constructor <;> linarith
  rcases abs_le.mp hbound with ⟨hlo, hhi⟩
  exact ⟨by linarith, by linarith⟩

/-- Under $\alpha < 1/2$, $|S_{\mathrm{adv}}| \le \alpha m$, and $|r_i - \mu| \le \rho$ for all
$i \in S_{\mathrm{clean}}$, every clean residual $|r_i - \widehat{\mu}(r)|$ lies within $\rho$ of
$\rho$, i.e., $||r_i - \widehat{\mu}(r)| - \rho| \le \rho$. -/
theorem abs_abs_sub_medianEst_sub_le [NeZero m] {r : Fin m → ℝ}
    {S_clean : Finset (Fin m)} {μ ρ α : ℝ} (hα : α < 1 / 2)
    (hadv : ((advRows S_clean).card : ℝ) ≤ α * (m : ℝ))
    (hclean : ∀ i ∈ S_clean, |r i - μ| ≤ ρ) {i : Fin m} (hi : i ∈ S_clean) :
    |(|r i - medianEst r| - ρ)| ≤ ρ := by
  have hmed : |medianEst r - μ| ≤ ρ := abs_medianEst_sub_le hα hadv hclean
  have hri : |r i - μ| ≤ ρ := hclean i hi
  have hdev : |r i - medianEst r| ≤ 2 * ρ := by
    calc |r i - medianEst r|
        = |(r i - μ) - (medianEst r - μ)| := by ring_nf
      _ ≤ |r i - μ| + |medianEst r - μ| := abs_sub _ _
      _ ≤ 2 * ρ := by linarith
  have hnonneg : 0 ≤ |r i - medianEst r| := abs_nonneg _
  rw [abs_le]
  constructor <;> linarith

/-- **50%-Breakdown Bound for the Unscaled MAD (`main.tex:85, 402–406, 946`)**: if $\alpha < 1/2$,
$|S_{\mathrm{adv}}| \le \alpha m$, and $|r_i - \mu| \le \rho$ for all $i \in S_{\mathrm{clean}}$,
then $\mathrm{unscaledMAD}(r) \le 2\rho$. -/
theorem unscaledMAD_le_of_clean_mem_Icc [NeZero m] {r : Fin m → ℝ}
    {S_clean : Finset (Fin m)} {μ ρ α : ℝ} (hα : α < 1 / 2)
    (hadv : ((advRows S_clean).card : ℝ) ≤ α * (m : ℝ))
    (hclean : ∀ i ∈ S_clean, |r i - μ| ≤ ρ) :
    unscaledMAD r ≤ 2 * ρ := by
  rw [unscaledMAD_def]
  have hbound :
      |ProbabilityTheory.centralSampleMedian (fun i ↦ |r i - medianEst r|) - ρ| ≤ ρ :=
    ProbabilityTheory.abs_centralSampleMedian_sub_le hα
      (one_sub_alpha_mul_le_card_clean hadv)
      (fun i hi ↦ abs_abs_sub_medianEst_sub_le hα hadv hclean hi)
  linarith [(abs_le.mp hbound).2]

/-- **50%-Breakdown Bound for the Scaled MAD (`main.tex:281, 402–406`)**: if $\alpha < 1/2$,
$|S_{\mathrm{adv}}| \le \alpha m$, and $|r_i - \mu| \le \rho$ for all $i \in S_{\mathrm{clean}}$,
then $\widehat{\sigma}(r) \le 2 \cdot 1.4826 \cdot \rho$. -/
theorem scaledMAD_le_of_clean_mem_Icc [NeZero m] {r : Fin m → ℝ}
    {S_clean : Finset (Fin m)} {μ ρ α : ℝ} (hα : α < 1 / 2)
    (hadv : ((advRows S_clean).card : ℝ) ≤ α * (m : ℝ))
    (hclean : ∀ i ∈ S_clean, |r i - μ| ≤ ρ) :
    scaledMAD r ≤ 2 * madScaleFactor * ρ := by
  rw [scaledMAD_def]
  have hmad := unscaledMAD_le_of_clean_mem_Icc hα hadv hclean
  have hpos := madScaleFactor_pos.le
  nlinarith

/-- Under $\alpha < 1/2$, $|S_{\mathrm{adv}}| \le \alpha m$, $c \ge 0$, and $|r_i - \mu| \le \rho$
for all $i \in S_{\mathrm{clean}}$, the data-driven threshold
$\tau(r, c) = \widehat{\mu}(r) + c\widehat{\sigma}(r)$ is bounded above by
$\mu + (1 + 2 c \cdot 1.4826)\rho$. -/
theorem sampleThreshold_le_of_clean_mem_Icc [NeZero m] {r : Fin m → ℝ}
    {S_clean : Finset (Fin m)} {μ ρ α c : ℝ} (hα : α < 1 / 2) (hc : 0 ≤ c)
    (hadv : ((advRows S_clean).card : ℝ) ≤ α * (m : ℝ))
    (hclean : ∀ i ∈ S_clean, |r i - μ| ≤ ρ) :
    sampleThreshold r c ≤ μ + (1 + 2 * c * madScaleFactor) * ρ := by
  rw [sampleThreshold_def]
  have hmed : medianEst r ≤ μ + ρ := by
    have h := abs_medianEst_sub_le hα hadv hclean
    linarith [(abs_le.mp h).2]
  have hmad : scaledMAD r ≤ 2 * madScaleFactor * ρ :=
    scaledMAD_le_of_clean_mem_Icc hα hadv hclean
  nlinarith

/-- Under $\alpha < 1/2$, $|S_{\mathrm{adv}}| \le \alpha m$, $c \ge 0$, and $|r_i - \mu| \le \rho$
for all $i \in S_{\mathrm{clean}}$, the data-driven threshold
$\tau(r, c) = \widehat{\mu}(r) + c\widehat{\sigma}(r)$ is bounded below by $\mu - \rho$. -/
theorem le_sampleThreshold_of_clean_mem_Icc [NeZero m] {r : Fin m → ℝ}
    {S_clean : Finset (Fin m)} {μ ρ α c : ℝ} (hα : α < 1 / 2) (hc : 0 ≤ c)
    (hadv : ((advRows S_clean).card : ℝ) ≤ α * (m : ℝ))
    (hclean : ∀ i ∈ S_clean, |r i - μ| ≤ ρ) :
    μ - ρ ≤ sampleThreshold r c := by
  rw [sampleThreshold_def]
  have hmed : μ - ρ ≤ medianEst r := by
    have h := abs_medianEst_sub_le hα hadv hclean
    linarith [(abs_le.mp h).1]
  have hmad : 0 ≤ scaledMAD r := scaledMAD_nonneg r
  nlinarith

private lemma orderStatistic_mono_index {n : ℕ} {x : Fin n → ℝ} {k₁ k₂ : Fin n}
    (hk : (k₁ : ℕ) ≤ (k₂ : ℕ)) :
    TauCeti.orderStatistic k₁ x ≤ TauCeti.orderStatistic k₂ x :=
  (TauCeti.orderStatistic_le_iff k₁ x (TauCeti.orderStatistic k₂ x)).mpr
    (hk.trans_lt ((TauCeti.orderStatistic_le_iff k₂ x (TauCeti.orderStatistic k₂ x)).mp le_rfl))

/-- Nonnegativity of the trimmed IQR scale estimator `iqrScaleEst` (`main.tex:1089`). -/
theorem iqrScaleEst_nonneg [NeZero m] (r : Fin m → ℝ) : 0 ≤ iqrScaleEst r := by
  rw [iqrScaleEst_def]
  refine sub_nonneg.mpr (orderStatistic_mono_index ?_)
  dsimp
  exact Nat.div_le_div_right (by omega)

/-- **25%-Breakdown Stability of the Trimmed IQR Scale Estimator (`main.tex:1080–1091`)**: if
$\alpha \le 1/4$, $|S_{\mathrm{adv}}| \le \alpha m$, and $|r_i - \mu| \le \rho$ for all clean
entries $i \in S_{\mathrm{clean}}$, then $\mathrm{iqrScaleEst}(r) \le 2\rho$. -/
theorem iqrScaleEst_le_of_clean_mem_Icc [NeZero m] {r : Fin m → ℝ}
    {S_clean : Finset (Fin m)} {μ ρ α : ℝ} (hα : α ≤ 1 / 4)
    (hadv : ((advRows S_clean).card : ℝ) ≤ α * (m : ℝ))
    (hclean : ∀ i ∈ S_clean, |r i - μ| ≤ ρ) :
    iqrScaleEst r ≤ 2 * ρ := by
  have hm_pos : 0 < m := NeZero.pos m
  let dev : Fin m → ℝ := fun i ↦ |r i - medianEst r|
  have hq25 : 0 ≤ TauCeti.orderStatistic ⟨(m - 1) / 4, by omega⟩ dev := by
    by_contra hlt
    rw [not_le, TauCeti.orderStatistic_lt_iff] at hlt
    have hempty : (Finset.univ.filter fun i ↦ dev i < 0) = ∅ :=
      Finset.filter_eq_empty_iff.mpr fun i _ ↦ not_lt.mpr (abs_nonneg _)
    rw [hempty, Finset.card_empty] at hlt
    exact Nat.not_lt_zero _ hlt
  have hcard_clean : 3 * m ≤ 4 * S_clean.card := by
    have h1 : (1 - α) * (m : ℝ) ≤ (S_clean.card : ℝ) :=
      one_sub_alpha_mul_le_card_clean hadv
    have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    have h34 : ((3 * m : ℕ) : ℝ) ≤ ((4 * S_clean.card : ℕ) : ℝ) := by push_cast; nlinarith
    exact Nat.cast_le.mp h34
  have hk_lt : (3 * (m - 1)) / 4 < (Finset.univ.filter fun i ↦ dev i ≤ 2 * ρ).card := by
    have hsub : S_clean ⊆ Finset.univ.filter fun i ↦ dev i ≤ 2 * ρ := by
      intro i hi
      have hmed : |medianEst r - μ| ≤ ρ := abs_medianEst_sub_le (by linarith) hadv hclean
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ i, ?_⟩
      calc dev i = |(r i - μ) - (medianEst r - μ)| := by dsimp [dev]; ring_nf
        _ ≤ |r i - μ| + |medianEst r - μ| := abs_sub _ _
        _ ≤ 2 * ρ := by linarith [hclean i hi]
    have hdiv : (3 * (m - 1)) / 4 < S_clean.card :=
      (Nat.div_lt_iff_lt_mul (by norm_num)).mpr (by omega)
    exact hdiv.trans_le (Finset.card_le_card hsub)
  have hq75 : TauCeti.orderStatistic ⟨(3 * (m - 1)) / 4, by omega⟩ dev ≤ 2 * ρ :=
    (TauCeti.orderStatistic_le_iff ⟨(3 * (m - 1)) / 4, by omega⟩ dev (2 * ρ)).mpr hk_lt
  rw [iqrScaleEst_def]
  change TauCeti.orderStatistic ⟨(3 * (m - 1)) / 4, _⟩ dev -
      TauCeti.orderStatistic ⟨(m - 1) / 4, _⟩ dev ≤ 2 * ρ
  linarith

end MedianMADStability

/-! ### 3. Threshold estimation error and separation gap (`main.tex:418–430, 1044`) -/

section ThresholdAndSeparationGap

variable {m n : ℕ}

/-- The empirical threshold $\tau = \widehat{\mu} + c\widehat{\sigma}$ satisfies
$\tau \le \mu + c\sigma + \epsilon_{\mathrm{est}}$ where
$\epsilon_{\mathrm{est}} = |\widehat{\mu} - \mu| + c|\widehat{\sigma} - \sigma|$
(`main.tex:419–423`). -/
theorem robustThreshold_le_add_estimatorError {μ_hat μ σ_hat σ c : ℝ} (hc : 0 ≤ c) :
    robustThreshold μ_hat σ_hat c ≤ μ + c * σ + estimatorError μ_hat μ σ_hat σ c := by
  rw [robustThreshold_def, estimatorError_def]
  have hμ : μ_hat - μ ≤ |μ_hat - μ| := le_abs_self _
  have hσ : σ_hat - σ ≤ |σ_hat - σ| := le_abs_self _
  nlinarith

/-- The threshold deviation $|\tau - (\mu + c\sigma)|$ is bounded by
$\epsilon_{\mathrm{est}} = |\widehat{\mu} - \mu| + c|\widehat{\sigma} - \sigma|$ for $c \ge 0$. -/
theorem abs_robustThreshold_sub_le_estimatorError {μ_hat μ σ_hat σ c : ℝ} (hc : 0 ≤ c) :
    |robustThreshold μ_hat σ_hat c - (μ + c * σ)| ≤ estimatorError μ_hat μ σ_hat σ c := by
  rw [robustThreshold_def, estimatorError_def]
  calc |(μ_hat + c * σ_hat) - (μ + c * σ)|
      = |(μ_hat - μ) + c * (σ_hat - σ)| := by ring_nf
    _ ≤ |μ_hat - μ| + |c * (σ_hat - σ)| := abs_add_le _ _
    _ = |μ_hat - μ| + c * |σ_hat - σ| := by rw [abs_mul, abs_of_nonneg hc]

/-- Lower bound $\mu + c\sigma - \epsilon_{\mathrm{est}} \le \tau$ on the empirical threshold
$\tau = \widehat{\mu} + c\widehat{\sigma}$ for $c \ge 0$. -/
theorem le_sub_estimatorError_robustThreshold {μ_hat μ σ_hat σ c : ℝ} (hc : 0 ≤ c) :
    μ + c * σ - estimatorError μ_hat μ σ_hat σ c ≤ robustThreshold μ_hat σ_hat c := by
  have h := (abs_le.mp (abs_robustThreshold_sub_le_estimatorError (μ_hat := μ_hat) (μ := μ)
    (σ_hat := σ_hat) (σ := σ) hc)).1
  linarith

/-- **Equivalence of the Appendix A.3 separation gap condition (`main.tex:425–428, 1048–1055`)**:
for $1 - \varepsilon > 0$, the separation condition
$\Delta > \frac{\mu + c\sigma + \epsilon_{\mathrm{est}}}{1 - \varepsilon} -
\max_{i \in S_{\mathrm{clean}}} \|B_{i,:}\|_2$ is equivalent to
$\mu + c\sigma + \epsilon_{\mathrm{est}} <
(1 - \varepsilon)(\max_{i \in S_{\mathrm{clean}}} \|B_{i,:}\|_2 + \Delta)$. -/
theorem separation_gap_iff_lt_one_sub_eps_mul {B : Matrix (Fin m) (Fin n) ℝ}
    {S_clean : Finset (Fin m)} {μ_hat μ σ_hat σ c ε Δ : ℝ} (hε : 0 < 1 - ε) :
    (μ + c * σ + estimatorError μ_hat μ σ_hat σ c) / (1 - ε) -
        maxCleanRowNorm B S_clean < Δ ↔
      μ + c * σ + estimatorError μ_hat μ σ_hat σ c <
        (1 - ε) * (maxCleanRowNorm B S_clean + Δ) := by
  rw [sub_lt_iff_lt_add', div_lt_iff₀ hε, mul_comm (maxCleanRowNorm B S_clean + Δ) (1 - ε)]

/-- Under $c \ge 0$, $1 - \varepsilon > 0$, and the separation gap inequality
$\Delta > \frac{\mu + c\sigma + \epsilon_{\mathrm{est}}}{1 - \varepsilon} -
\max_{i \in S_{\mathrm{clean}}} \|B_{i,:}\|_2$, the threshold
$\tau = \widehat{\mu} + c\widehat{\sigma}$ satisfies
$\tau < (1 - \varepsilon)(\max_{i \in S_{\mathrm{clean}}} \|B_{i,:}\|_2 + \Delta)$
(`main.tex:425–428`). -/
theorem robustThreshold_lt_of_separation_gap {B : Matrix (Fin m) (Fin n) ℝ}
    {S_clean : Finset (Fin m)} {μ_hat μ σ_hat σ c ε Δ : ℝ}
    (hc : 0 ≤ c) (hε : 0 < 1 - ε)
    (hΔ : (μ + c * σ + estimatorError μ_hat μ σ_hat σ c) / (1 - ε) -
      maxCleanRowNorm B S_clean < Δ) :
    robustThreshold μ_hat σ_hat c < (1 - ε) * (maxCleanRowNorm B S_clean + Δ) :=
  (robustThreshold_le_add_estimatorError hc).trans_lt
    ((separation_gap_iff_lt_one_sub_eps_mul hε).mp hΔ)

end ThresholdAndSeparationGap

/-! ### 4. Adversarial row detection guarantee (`main.tex:372–378, 408–416`) -/

section AdversarialDetection

variable {m n s : ℕ}

/-- If $0 \le \varepsilon \le 1$ and the squared projected row norm satisfies the lower JL bound
$(1 - \varepsilon)\|A_{j,:}\|_2^2 \le \|(A\Psi)_{j,:}\|_2^2$, then
$(1 - \varepsilon)\|A_{j,:}\|_2 \le \|(A\Psi)_{j,:}\|_2$ (`main.tex:409–411`). -/
theorem one_sub_mul_rowNorm_le_of_sq_le {A : Matrix (Fin m) (Fin n) ℝ}
    {Ψ : Matrix (Fin n) (Fin s) ℝ} {j : Fin m} {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hJL : (1 - ε) * rowNorm A j ^ 2 ≤ rowNorm (sketchMatrix A Ψ) j ^ 2) :
    (1 - ε) * rowNorm A j ≤ rowNorm (sketchMatrix A Ψ) j := by
  have h1 : 0 ≤ (1 - ε) * rowNorm A j := mul_nonneg (by linarith) (rowNorm_nonneg A j)
  have hsq : ((1 - ε) * rowNorm A j) ^ 2 ≤ rowNorm (sketchMatrix A Ψ) j ^ 2 := by
    have hfactor : (1 - ε) ^ 2 ≤ 1 - ε := by nlinarith
    have hmul : (1 - ε) ^ 2 * rowNorm A j ^ 2 ≤ (1 - ε) * rowNorm A j ^ 2 :=
      mul_le_mul_of_nonneg_right hfactor (sq_nonneg _)
    calc ((1 - ε) * rowNorm A j) ^ 2
        = (1 - ε) ^ 2 * rowNorm A j ^ 2 := by ring
      _ ≤ (1 - ε) * rowNorm A j ^ 2 := hmul
      _ ≤ rowNorm (sketchMatrix A Ψ) j ^ 2 := hJL
  rw [← Real.sqrt_sq h1, ← Real.sqrt_sq (rowNorm_nonneg (sketchMatrix A Ψ) j)]
  exact Real.sqrt_le_sqrt hsq

/-- **Adversarial Row Detection Guarantee (First Half of Lemma 3.2, `main.tex:372–378`)**:
if $0 \le \varepsilon \le 1$, every adversarial row $j \in S_{\mathrm{adv}}$ satisfies
$\|A_{j,:}\|_2 \ge \max_{i \in S_{\mathrm{clean}}} \|B_{i,:}\|_2 + \Delta$ and the lower JL bound
$(1 - \varepsilon)\|A_{j,:}\|_2^2 \le \|(A\Psi)_{j,:}\|_2^2$, and the separation condition
$\tau < (1 - \varepsilon)(\max_{i \in S_{\mathrm{clean}}} \|B_{i,:}\|_2 + \Delta)$ holds, then
every adversarial row $j \in S_{\mathrm{adv}}$ satisfies $\|(A\Psi)_{j,:}\|_2 > \tau$ and is
rejected ($j \notin \mathcal{S}_{\mathrm{retained}}$). -/
theorem lem_outlier_detection_adversarial {A B : Matrix (Fin m) (Fin n) ℝ}
    {Ψ : Matrix (Fin n) (Fin s) ℝ} {S_clean : Finset (Fin m)} {ε Δ τ : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hAdv : ∀ j ∈ advRows S_clean, maxCleanRowNorm B S_clean + Δ ≤ rowNorm A j)
    (hJL_adv : ∀ j ∈ advRows S_clean,
      (1 - ε) * rowNorm A j ^ 2 ≤ rowNorm (sketchMatrix A Ψ) j ^ 2)
    (hsep : τ < (1 - ε) * (maxCleanRowNorm B S_clean + Δ)) :
    (∀ j ∈ advRows S_clean, τ < rowNorm (sketchMatrix A Ψ) j) ∧
      (∀ j ∈ advRows S_clean, j ∉ retainedRows (projectedRowNorms A Ψ) τ) := by
  have hadv_gt : ∀ j ∈ advRows S_clean, τ < rowNorm (sketchMatrix A Ψ) j := by
    intro j hj
    have hlow : (1 - ε) * rowNorm A j ≤ rowNorm (sketchMatrix A Ψ) j :=
      one_sub_mul_rowNorm_le_of_sq_le hε0 hε1 (hJL_adv j hj)
    have hgap :
        (1 - ε) * (maxCleanRowNorm B S_clean + Δ) ≤ (1 - ε) * rowNorm A j :=
      mul_le_mul_of_nonneg_left (hAdv j hj) (by linarith)
    exact hsep.trans_le (hgap.trans hlow)
  refine ⟨hadv_gt, fun j hj hmem ↦ ?_⟩
  rw [mem_retainedRows, projectedRowNorms_apply] at hmem
  exact not_lt_of_ge hmem (hadv_gt j hj)

/-- **Data-Driven Adversarial Row Detection Guarantee (`main.tex:372–378, 396–416`)**:
under $\alpha < 1/2$, $c \ge 0$, $0 \le \varepsilon \le 1$, $|S_{\mathrm{adv}}| \le \alpha m$,
clean projected row norm concentration $|r_i - \mu| \le \rho$ on $S_{\mathrm{clean}}$, and the
separation gap $\mu + (1 + 2 c \cdot 1.4826)\rho < (1 - \varepsilon)(\max_{i \in
S_{\mathrm{clean}}} \|B_{i,:}\|_2 + \Delta)$, every adversarial row $j \in S_{\mathrm{adv}}$
exceeds `sampleThreshold (projectedRowNorms A Ψ) c` and is rejected. -/
theorem lem_outlier_detection_adversarial_of_sampleThreshold [NeZero m]
    {A B : Matrix (Fin m) (Fin n) ℝ} {Ψ : Matrix (Fin n) (Fin s) ℝ}
    {S_clean : Finset (Fin m)} {ε α c μ ρ Δ : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hα : α < 1 / 2) (hc : 0 ≤ c)
    (hadv : ((advRows S_clean).card : ℝ) ≤ α * (m : ℝ))
    (hclean : ∀ i ∈ S_clean, |projectedRowNorms A Ψ i - μ| ≤ ρ)
    (hsep : μ + (1 + 2 * c * madScaleFactor) * ρ <
      (1 - ε) * (maxCleanRowNorm B S_clean + Δ))
    (hAdv : ∀ j ∈ advRows S_clean, maxCleanRowNorm B S_clean + Δ ≤ rowNorm A j)
    (hJL_adv : ∀ j ∈ advRows S_clean,
      (1 - ε) * rowNorm A j ^ 2 ≤ rowNorm (sketchMatrix A Ψ) j ^ 2) :
    (∀ j ∈ advRows S_clean,
      sampleThreshold (projectedRowNorms A Ψ) c < rowNorm (sketchMatrix A Ψ) j) ∧
    (∀ j ∈ advRows S_clean,
      j ∉ retainedRows (projectedRowNorms A Ψ) (sampleThreshold (projectedRowNorms A Ψ) c)) :=
  lem_outlier_detection_adversarial hε0 hε1 hAdv hJL_adv
    ((sampleThreshold_le_of_clean_mem_Icc hα hc hadv hclean).trans_lt hsep)

end AdversarialDetection

/-! ### 5. Sharp repaired two-sided outlier detection guarantee (`main.tex:372–378, 431–437`) -/

section RepairedOutlierDetection

variable {m n s : ℕ}

/-- **Sharp Repaired Two-Sided Outlier Detection Guarantee (`lem:outlier_detection`)**: when the
threshold $\tau$ satisfies both the upper adversarial separation bound
$\tau < (1 - \varepsilon)(\max_{i \in S_{\mathrm{clean}}} \|B_{i,:}\|_2 + \Delta)$ and the lower
clean-row concentration bound
$\sqrt{(1 + \varepsilon)\max_{i \in S_{\mathrm{clean}}} \|B_{i,:}\|_2^2 + C\delta^2} \le \tau$,
every adversarial row $j \in S_{\mathrm{adv}}$ satisfies $\|(A\Psi)_{j,:}\|_2 > \tau$, every clean
row $i \in S_{\mathrm{clean}}$ satisfies $\|(A\Psi)_{i,:}\|_2 \le \tau$, and the retained row set
coincides exactly with $S_{\mathrm{clean}}$. -/
theorem lem_outlier_detection_repaired {A B : Matrix (Fin m) (Fin n) ℝ}
    {Ψ : Matrix (Fin n) (Fin s) ℝ} {S_clean : Finset (Fin m)} {ε C δ Δ τ : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hJL_clean : ∀ i ∈ S_clean,
      rowNorm (sketchMatrix A Ψ) i ^ 2 ≤ (1 + ε) * rowNorm B i ^ 2 + C * δ ^ 2)
    (hJL_adv : ∀ j ∈ advRows S_clean,
      (1 - ε) * rowNorm A j ^ 2 ≤ rowNorm (sketchMatrix A Ψ) j ^ 2)
    (hAdv : ∀ j ∈ advRows S_clean, maxCleanRowNorm B S_clean + Δ ≤ rowNorm A j)
    (hτ_lo : √((1 + ε) * maxCleanRowNorm B S_clean ^ 2 + C * δ ^ 2) ≤ τ)
    (hτ_hi : τ < (1 - ε) * (maxCleanRowNorm B S_clean + Δ)) :
    (∀ j ∈ advRows S_clean, τ < rowNorm (sketchMatrix A Ψ) j) ∧
      (∀ i ∈ S_clean, rowNorm (sketchMatrix A Ψ) i ≤ τ) ∧
      retainedRows (projectedRowNorms A Ψ) τ = S_clean := by
  have hadv :=
    (lem_outlier_detection_adversarial hε0 hε1 hAdv hJL_adv hτ_hi).1
  have hclean : ∀ i ∈ S_clean, rowNorm (sketchMatrix A Ψ) i ≤ τ := by
    intro i hi
    exact (rowNorm_sketchMatrix_le_sqrt_maxCleanRowNorm hi (hJL_clean i hi)
      (by linarith)).trans hτ_lo
  refine ⟨hadv, hclean, ?_⟩
  ext i
  rw [mem_retainedRows, projectedRowNorms_apply]
  constructor
  · intro hle
    by_contra hi
    have hj : i ∈ advRows S_clean := mem_advRows.mpr hi
    exact not_lt_of_ge hle (hadv i hj)
  · intro hi
    exact hclean i hi

/-- **Data-Driven Repaired Outlier Detection Guarantee (`lem:outlier_detection`,
`main.tex:372–437, 1044–1056`)**: for the empirical threshold
`τ = sampleThreshold (projectedRowNorms A Ψ) c` with `c ≥ 0` and `0 ≤ ε < 1`, combining the
threshold estimation error bound
`estimatorError (medianEst r) μ (scaledMAD r) σ c` with the Appendix A.3 separation condition
`(μ + c * σ + ε_est) / (1 - ε) - maxCleanRowNorm B S_clean < Δ` and the clean-row threshold
margin `√((1 + ε) * maxCleanRowNorm B S_clean ^ 2 + C * δ ^ 2) ≤ μ + c * σ - ε_est` yields
adversarial rejection, clean retention, and exact recovery `retainedRows r τ = S_clean`. -/
theorem lem_outlier_detection_repaired_of_sampleThreshold [NeZero m]
    {A B : Matrix (Fin m) (Fin n) ℝ} {Ψ : Matrix (Fin n) (Fin s) ℝ}
    {S_clean : Finset (Fin m)} {ε C δ Δ c μ σ : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε < 1) (hc : 0 ≤ c)
    (hJL_clean : ∀ i ∈ S_clean,
      rowNorm (sketchMatrix A Ψ) i ^ 2 ≤ (1 + ε) * rowNorm B i ^ 2 + C * δ ^ 2)
    (hJL_adv : ∀ j ∈ advRows S_clean,
      (1 - ε) * rowNorm A j ^ 2 ≤ rowNorm (sketchMatrix A Ψ) j ^ 2)
    (hAdv : ∀ j ∈ advRows S_clean, maxCleanRowNorm B S_clean + Δ ≤ rowNorm A j)
    (hclean_hi : √((1 + ε) * maxCleanRowNorm B S_clean ^ 2 + C * δ ^ 2) ≤
      μ + c * σ - estimatorError (medianEst (projectedRowNorms A Ψ)) μ
        (scaledMAD (projectedRowNorms A Ψ)) σ c)
    (hΔ : (μ + c * σ + estimatorError (medianEst (projectedRowNorms A Ψ)) μ
        (scaledMAD (projectedRowNorms A Ψ)) σ c) / (1 - ε) -
      maxCleanRowNorm B S_clean < Δ) :
    let r := projectedRowNorms A Ψ
    let τ := sampleThreshold r c
    (∀ j ∈ advRows S_clean, τ < rowNorm (sketchMatrix A Ψ) j) ∧
      (∀ i ∈ S_clean, rowNorm (sketchMatrix A Ψ) i ≤ τ) ∧
      retainedRows r τ = S_clean := by
  let r := projectedRowNorms A Ψ
  have hτ_eq :
      sampleThreshold r c =
        robustThreshold (medianEst (projectedRowNorms A Ψ))
          (scaledMAD (projectedRowNorms A Ψ)) c := by
    rw [sampleThreshold_def, robustThreshold_def]
  have hτ_lo :
      √((1 + ε) * maxCleanRowNorm B S_clean ^ 2 + C * δ ^ 2) ≤ sampleThreshold r c := by
    rw [hτ_eq]
    exact hclean_hi.trans (le_sub_estimatorError_robustThreshold hc)
  have hτ_hi : sampleThreshold r c < (1 - ε) * (maxCleanRowNorm B S_clean + Δ) := by
    rw [hτ_eq]
    exact robustThreshold_lt_of_separation_gap hc (sub_pos.mpr hε1) hΔ
  exact lem_outlier_detection_repaired hε0 hε1.le hJL_clean hJL_adv hAdv hτ_lo hτ_hi

/-- **Non-vacuity witness for the data-driven repaired Lemma 3.2**
(`lem_outlier_detection_repaired_of_sampleThreshold`): exhibits non-constant clean rows in
`A = B + N ∈ ℝ^{3 × 2}` (`B.rank = 1`, `S_clean = {0, 1}`, `advRows S_clean = {2}`, `α = 1/3`),
strictly positive clean noise bound `δ = 1`, SNR `κ = 64 ≥ (6 + 4*ε)/ε`, sketch
`Ψ ∈ ℝ^{2 × 1}`, projected row norms `r = ![100, 120, 1000]`, `μ = 120`, strictly positive scale
`σ = scaledMAD r`, and `c = 3`, jointly satisfying every hypothesis of
`lem_outlier_detection_repaired_of_sampleThreshold` (with `estimatorError = 0` and exact
recovery `retainedRows r (sampleThreshold r c) = S_clean`). -/
theorem lem_outlier_detection_repaired_nonvacuous :
    ∃ (B N A : Matrix (Fin 3) (Fin 2) ℝ) (Ψ : Matrix (Fin 2) (Fin 1) ℝ)
      (S_clean : Finset (Fin 3)) (α ε δ κ Δ c μ σ : ℝ),
      A = B + N ∧
      B.rank = 1 ∧
      S_clean.Nonempty ∧
      (advRows S_clean).Nonempty ∧
      0 < α ∧ α < 1 / 2 ∧
      ((advRows S_clean).card : ℝ) = α * (3 : ℝ) ∧
      0 < ε ∧ ε < 1 ∧ 0 < δ ∧ (6 + 4 * ε) / ε ≤ κ ∧ 0 < Δ ∧ 0 ≤ c ∧ 0 < σ ∧
      (∀ i ∈ S_clean, rowNorm N i ≤ δ) ∧
      (∀ i ∈ S_clean, κ * δ ≤ rowNorm B i) ∧
      (∀ j ∈ advRows S_clean, maxCleanRowNorm B S_clean + Δ ≤ rowNorm A j) ∧
      IsCleanRowJLDistortion B N Ψ S_clean (2 * ε / 3) ∧
      (∀ i ∈ S_clean,
        rowNorm (sketchMatrix A Ψ) i ^ 2 ≤
          (1 + ε) * rowNorm B i ^ 2 + crossTermConst ε * δ ^ 2) ∧
      (∀ j ∈ advRows S_clean,
        (1 - ε) * rowNorm A j ^ 2 ≤ rowNorm (sketchMatrix A Ψ) j ^ 2) ∧
      √((1 + ε) * maxCleanRowNorm B S_clean ^ 2 + crossTermConst ε * δ ^ 2) ≤
        μ + c * σ - estimatorError (medianEst (projectedRowNorms A Ψ)) μ
          (scaledMAD (projectedRowNorms A Ψ)) σ c ∧
      (μ + c * σ + estimatorError (medianEst (projectedRowNorms A Ψ)) μ
          (scaledMAD (projectedRowNorms A Ψ)) σ c) / (1 - ε) -
        maxCleanRowNorm B S_clean < Δ ∧
      retainedRows (projectedRowNorms A Ψ) (sampleThreshold (projectedRowNorms A Ψ) c) =
        S_clean := by
  let bVec : Fin 3 → ℝ := ![99, 119, 0]
  let nVec : Fin 3 → ℝ := ![1, 1, 1000]
  let B : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of fun i j ↦ if j = 0 then bVec i else 0
  let N : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of fun i j ↦ if j = 0 then nVec i else 0
  let A : Matrix (Fin 3) (Fin 2) ℝ := B + N
  let Ψ : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun j _ ↦ if j = 0 then (1 : ℝ) else 0
  let S_clean : Finset (Fin 3) := {0, 1}
  let r := projectedRowNorms A Ψ
  have hA_col : ∀ i k, A i k = if k = 0 then bVec i + nVec i else 0 := fun i k ↦ by
    dsimp [A, B, N]
    split_ifs <;> simp
  have hrk : B.rank = 1 := by
    have hfac : B = (Matrix.of fun i (_ : Fin 1) ↦ bVec i) *
        Matrix.of fun (_ : Fin 1) (j : Fin 2) ↦ if j = 0 then (1 : ℝ) else 0 := by
      ext i j; simp [B, Matrix.mul_apply]
    have hle : B.rank ≤ 1 := by
      rw [hfac]
      exact (Matrix.rank_mul_le_left _ _).trans
        (by simpa using (Matrix.of fun i (_ : Fin 1) ↦ bVec i).rank_le_card_width)
    have hpos : 0 < B.rank := by
      rw [Matrix.rank, Module.finrank_pos_iff]
      let x : Fin 2 → ℝ := Pi.single 0 (1 : ℝ)
      refine ⟨⟨⟨B.mulVecLin x, LinearMap.mem_range.mpr ⟨x, rfl⟩⟩, 0, fun hz ↦ ?_⟩⟩
      have h0 := congrArg (fun v ↦ v.1 0) hz
      have hx : B.mulVecLin x 0 = 99 := by
        rw [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
        simp [B, bVec, x]
      simp only [ZeroMemClass.coe_zero, Pi.zero_apply] at h0
      linarith
    omega
  have hrowB : ∀ i : Fin 3, rowNorm B i = bVec i := fun i ↦ by
    have hb0 : 0 ≤ bVec i := by fin_cases i <;> norm_num [bVec]
    have hsq : rowNorm B i ^ 2 = bVec i ^ 2 := by
      rw [rowNorm_sq_eq_sum, Fin.sum_univ_two]; simp [B]
    nlinarith [rowNorm_nonneg B i]
  have hrowN : ∀ i : Fin 3, rowNorm N i = nVec i := fun i ↦ by
    have hn0 : 0 ≤ nVec i := by fin_cases i <;> norm_num [nVec]
    have hsq : rowNorm N i ^ 2 = nVec i ^ 2 := by
      rw [rowNorm_sq_eq_sum, Fin.sum_univ_two]; simp [N]
    nlinarith [rowNorm_nonneg N i]
  have hrowA : ∀ i : Fin 3, rowNorm A i = bVec i + nVec i := fun i ↦ by
    have ha0 : 0 ≤ bVec i + nVec i := by fin_cases i <;> norm_num [bVec, nVec]
    have hsq : rowNorm A i ^ 2 = (bVec i + nVec i) ^ 2 := by
      rw [rowNorm_sq_eq_sum, Fin.sum_univ_two, hA_col i 0, hA_col i 1]
      simp
    nlinarith [rowNorm_nonneg A i]
  have hsk : ∀ (M : Matrix (Fin 3) (Fin 2) ℝ) (i : Fin 3),
      rowNorm (sketchMatrix M Ψ) i = |M i 0| := fun M i ↦ by
    have hsq : rowNorm (sketchMatrix M Ψ) i ^ 2 = |M i 0| ^ 2 := by
      rw [rowNorm_sq_eq_sum, Fin.sum_univ_one, sketchMatrix_apply, Fin.sum_univ_two]
      simp [Ψ]
    exact (sq_eq_sq₀ (rowNorm_nonneg _ i) (abs_nonneg _)).mp hsq
  have hr_eq : r 0 = 100 ∧ r 1 = 120 ∧ r 2 = 1000 := by
    have h0 : r 0 = |A 0 0| := by
      dsimp only [r]; rw [projectedRowNorms_apply]; exact hsk A 0
    have h1 : r 1 = |A 1 0| := by
      dsimp only [r]; rw [projectedRowNorms_apply]; exact hsk A 1
    have h2 : r 2 = |A 2 0| := by
      dsimp only [r]; rw [projectedRowNorms_apply]; exact hsk A 2
    rw [hA_col 0 0] at h0
    rw [hA_col 1 0] at h1
    rw [hA_col 2 0] at h2
    simp only [↓reduceIte, bVec, nVec, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val] at h0 h1 h2
    norm_num at h0 h1 h2
    exact ⟨h0, h1, h2⟩
  have hmed : medianEst r = 120 := by
    rw [medianEst_def, ProbabilityTheory.centralSampleMedian_two_mul_add_one 1]
    apply le_antisymm
    · rw [TauCeti.orderStatistic_le_iff]
      have hsub : ({0, 1} : Finset (Fin 3)) ⊆ Finset.univ.filter fun i ↦ r i ≤ 120 := by
        intro i hi
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ i, ?_⟩
        fin_cases i <;> simp at hi ⊢ <;> linarith [hr_eq.1, hr_eq.2.1]
      have hcard : ({0, 1} : Finset (Fin 3)).card = 2 := by decide
      linarith [Finset.card_le_card hsub]
    · by_contra hlt
      rw [not_le, TauCeti.orderStatistic_lt_iff] at hlt
      have hsub : (Finset.univ.filter fun i : Fin 3 ↦ r i < 120) ⊆ {0} := by
        intro i hi
        rw [Finset.mem_filter] at hi
        fin_cases i
        · simp
        · exfalso; dsimp at hi; linarith [hi.2, hr_eq.2.1]
        · exfalso; dsimp at hi; linarith [hi.2, hr_eq.2.2]
      have hcard : ({0} : Finset (Fin 3)).card = 1 := by decide
      linarith [Finset.card_le_card hsub]
  have hmad : unscaledMAD r = 20 := by
    rw [unscaledMAD_def, ProbabilityTheory.centralSampleMedian_two_mul_add_one 1]
    let dev : Fin 3 → ℝ := fun i ↦ |r i - medianEst r|
    have hdev : dev 0 = 20 ∧ dev 1 = 0 ∧ dev 2 = 880 := by
      dsimp [dev]
      rw [hmed, hr_eq.1, hr_eq.2.1, hr_eq.2.2]
      norm_num
    apply le_antisymm
    · rw [TauCeti.orderStatistic_le_iff]
      have hsub : ({0, 1} : Finset (Fin 3)) ⊆ Finset.univ.filter fun i ↦ dev i ≤ 20 := by
        intro i hi
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ i, ?_⟩
        fin_cases i <;> simp at hi ⊢ <;> linarith [hdev.1, hdev.2.1]
      have hcard : ({0, 1} : Finset (Fin 3)).card = 2 := by decide
      linarith [Finset.card_le_card hsub]
    · by_contra hlt
      rw [not_le, TauCeti.orderStatistic_lt_iff] at hlt
      have hsub : (Finset.univ.filter fun i : Fin 3 ↦ dev i < 20) ⊆ {1} := by
        intro i hi
        rw [Finset.mem_filter] at hi
        fin_cases i
        · exfalso; dsimp at hi; linarith [hi.2, hdev.1]
        · simp
        · exfalso; dsimp at hi; linarith [hi.2, hdev.2.2]
      have hcard : ({1} : Finset (Fin 3)).card = 1 := by decide
      linarith [Finset.card_le_card hsub]
  have hσ_eq : scaledMAD r = 14826 / 500 := by
    rw [scaledMAD_def, madScaleFactor_def, hmad]; norm_num
  have hmax : maxCleanRowNorm B S_clean = 119 := by
    apply le_antisymm
    · rw [maxCleanRowNorm_le_iff B ⟨0, by decide⟩]
      intro i hi
      rw [hrowB]
      fin_cases i <;> simp [S_clean] at hi ⊢ <;> norm_num [bVec]
    · have h1 : (1 : Fin 3) ∈ S_clean := by decide
      have hle := rowNorm_le_maxCleanRowNorm B h1
      rw [hrowB] at hle
      simpa [bVec] using hle
  have hcard : ((advRows S_clean).card : ℝ) = (1 / 3 : ℝ) * (3 : ℝ) := by
    have hc : (advRows S_clean).card = 1 := by rw [advRows_def]; decide
    rw [hc]; norm_num
  have hJL_dist : IsCleanRowJLDistortion B N Ψ S_clean (2 * (1 / 10 : ℝ) / 3) := by
    rw [isCleanRowJLDistortion_iff]
    intro i hi
    have hBi : rowNorm (sketchMatrix B Ψ) i = rowNorm B i := by
      rw [hsk B i, hrowB]
      have hb0 : 0 ≤ bVec i := by fin_cases i <;> norm_num [bVec]
      simpa [B] using abs_of_nonneg hb0
    have hNi : rowNorm (sketchMatrix N Ψ) i = rowNorm N i := by
      rw [hsk N i, hrowN]
      have hn0 : 0 ≤ nVec i := by fin_cases i <;> norm_num [nVec]
      simpa [N] using abs_of_nonneg hn0
    rw [hBi, hNi]
    exact ⟨⟨by nlinarith [sq_nonneg (rowNorm B i)], by nlinarith [sq_nonneg (rowNorm B i)]⟩,
      by nlinarith [sq_nonneg (rowNorm N i)]⟩
  have hJL_clean : ∀ i ∈ S_clean,
      rowNorm (sketchMatrix A Ψ) i ^ 2 ≤
        (1 + (1 / 10 : ℝ)) * rowNorm B i ^ 2 + crossTermConst (1 / 10) * (1 : ℝ) ^ 2 := by
    intro i hi
    have hN1 : ∀ k ∈ S_clean, rowNorm N k ≤ 1 := fun k _ ↦ by
      rw [hrowN]; fin_cases k <;> simp [S_clean] at * <;> norm_num [nVec]
    have hB64 : ∀ k ∈ S_clean, (64 : ℝ) * 1 ≤ rowNorm B k := fun k hk ↦ by
      rw [hrowB]; fin_cases k <;> simp [S_clean] at hk ⊢ <;> norm_num [bVec]
    exact (lem_row_concentration_rescaled rfl hJL_dist (by norm_num) (by norm_num) (by norm_num)
      hN1 hB64 hi).2
  have hJL_adv : ∀ j ∈ advRows S_clean,
      (1 - (1 / 10 : ℝ)) * rowNorm A j ^ 2 ≤ rowNorm (sketchMatrix A Ψ) j ^ 2 := fun j hj ↦ by
    have hAj : rowNorm (sketchMatrix A Ψ) j = rowNorm A j := by
      rw [hsk A j, hrowA, hA_col j 0]
      have ha0 : 0 ≤ bVec j + nVec j := by fin_cases j <;> norm_num [bVec, nVec]
      simpa using abs_of_nonneg ha0
    rw [hAj]
    nlinarith [sq_nonneg (rowNorm A j)]
  have hAdv : ∀ j ∈ advRows S_clean, maxCleanRowNorm B S_clean + 881 ≤ rowNorm A j := by
    intro j hj
    rw [mem_advRows] at hj
    have hj2 : j = 2 := by fin_cases j <;> simp [S_clean] at hj ⊢
    rw [hj2, hmax, hrowA]
    norm_num [bVec, nVec]
  have hclean_hi :
      √((1 + (1 / 10 : ℝ)) * maxCleanRowNorm B S_clean ^ 2 +
          crossTermConst (1 / 10) * (1 : ℝ) ^ 2) ≤
        120 + 3 * scaledMAD r -
          estimatorError (medianEst r) 120 (scaledMAD r) (scaledMAD r) 3 := by
    rw [estimatorError_def, hmed, sub_self, abs_zero, sub_self, abs_zero, mul_zero, add_zero,
      sub_zero, hmax, hσ_eq, crossTermConst_def]
    exact Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have hΔ :
      (120 + 3 * scaledMAD r +
          estimatorError (medianEst r) 120 (scaledMAD r) (scaledMAD r) 3) / (1 - (1 / 10 : ℝ)) -
        maxCleanRowNorm B S_clean < 881 := by
    rw [estimatorError_def, hmed, sub_self, abs_zero, sub_self, abs_zero, mul_zero, add_zero,
      add_zero, hmax, hσ_eq]
    norm_num
  have hret : retainedRows r (sampleThreshold r 3) = S_clean :=
    (lem_outlier_detection_repaired_of_sampleThreshold (by norm_num) (by norm_num) (by norm_num)
      hJL_clean hJL_adv hAdv hclean_hi hΔ).2.2
  refine ⟨B, N, A, Ψ, S_clean, 1 / 3, 1 / 10, 1, 64, 881, 3, 120, scaledMAD r,
    rfl, hrk, ⟨0, by decide⟩, ⟨2, by rw [mem_advRows]; decide⟩, by norm_num, by norm_num,
    hcard, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [hσ_eq]; norm_num, fun i _ ↦ ?_, fun i hi ↦ ?_, hAdv, hJL_dist, hJL_clean, hJL_adv,
    hclean_hi, hΔ, hret⟩
  · rw [hrowN]; fin_cases i <;> simp [S_clean] at * <;> norm_num [nVec]
  · rw [hrowB]; fin_cases i <;> simp [S_clean] at hi ⊢ <;> norm_num [bVec]

/-- **Probabilistic Gaussian JL Outlier Detection Guarantee**: under
`ProbabilityTheory.jlGaussianMatrixMeasure s n` with $s \ge 1$, $0 \le \varepsilon < 1$, and
$2 m \exp(-s(\varepsilon^2 / 2 - \varepsilon^3 / 3) / 2) \le \delta'$, if
$\sqrt{1 + \varepsilon}\|A_{i,:}\|_2 \le \tau$ for all $i \in S_{\mathrm{clean}}$ and
$\tau < (1 - \varepsilon)(\max_{i \in S_{\mathrm{clean}}} \|B_{i,:}\|_2 + \Delta)$, then with
probability at least $1 - \delta'$ all adversarial rows are rejected, all clean rows are retained,
and $\mathcal{S}_{\mathrm{retained}} = S_{\mathrm{clean}}$. -/
theorem lem_outlier_detection_gaussian_prob {A B : Matrix (Fin m) (Fin n) ℝ}
    {S_clean : Finset (Fin m)} {ε Δ τ δ' : ℝ} (hs : 1 ≤ s)
    (hε0 : 0 ≤ ε) (hε1 : ε < 1)
    (hclean_hi : ∀ i ∈ S_clean, √(1 + ε) * rowNorm A i ≤ τ)
    (hAdv : ∀ j ∈ advRows S_clean, maxCleanRowNorm B S_clean + Δ ≤ rowNorm A j)
    (hsep : τ < (1 - ε) * (maxCleanRowNorm B S_clean + Δ))
    (hprob : 2 * (m : ℝ) * Real.exp (-(s : ℝ) * (ε ^ 2 / 2 - ε ^ 3 / 3) / 2) ≤ δ') :
    1 - δ' ≤
      (ProbabilityTheory.jlGaussianMatrixMeasure s n).real
        {G : Fin s → Fin n → ℝ |
          (∀ j ∈ advRows S_clean,
            τ < rowNorm (sketchMatrix A (gaussianJLMatrix G)) j) ∧
          (∀ i ∈ S_clean,
            rowNorm (sketchMatrix A (gaussianJLMatrix G)) i ≤ τ) ∧
          retainedRows (projectedRowNorms A (gaussianJLMatrix G)) τ = S_clean} := by
  let μ := ProbabilityTheory.jlGaussianMatrixMeasure s n
  let bad : Fin m → Set (Fin s → Fin n → ℝ) := fun i ↦
    {G | ‖ProbabilityTheory.gaussianProjectionLinearMap G (rowVec A i)‖ ^ 2 <
        (1 - ε) * ‖rowVec A i‖ ^ 2 ∨
      (1 + ε) * ‖rowVec A i‖ ^ 2 <
        ‖ProbabilityTheory.gaussianProjectionLinearMap G (rowVec A i)‖ ^ 2}
  let good : Set (Fin s → Fin n → ℝ) :=
    {G | (∀ j ∈ advRows S_clean,
        τ < rowNorm (sketchMatrix A (gaussianJLMatrix G)) j) ∧
      (∀ i ∈ S_clean,
        rowNorm (sketchMatrix A (gaussianJLMatrix G)) i ≤ τ) ∧
      retainedRows (projectedRowNorms A (gaussianJLMatrix G)) τ = S_clean}
  have hcompl_sub : goodᶜ ⊆ ⋃ i ∈ (Finset.univ : Finset (Fin m)), bad i := by
    intro G hG
    by_contra hnot
    apply hG
    have hJL : ∀ i : Fin m,
        (1 - ε) * rowNorm A i ^ 2 ≤
          rowNorm (sketchMatrix A (gaussianJLMatrix G)) i ^ 2 ∧
        rowNorm (sketchMatrix A (gaussianJLMatrix G)) i ^ 2 ≤
          (1 + ε) * rowNorm A i ^ 2 := by
      intro i
      have hi : G ∉ bad i := fun hbi ↦
        hnot (Set.mem_iUnion₂.mpr ⟨i, Finset.mem_univ i, hbi⟩)
      simp only [bad, Set.mem_ofPred_eq, not_or, not_lt] at hi
      rw [rowNorm_sketchMatrix_gaussianJLMatrix, rowNorm_def]
      exact hi
    have hadv : ∀ j ∈ advRows S_clean,
        τ < rowNorm (sketchMatrix A (gaussianJLMatrix G)) j :=
      (lem_outlier_detection_adversarial hε0 hε1.le hAdv
        (fun j _ ↦ (hJL j).1) hsep).1
    have hclean : ∀ i ∈ S_clean,
        rowNorm (sketchMatrix A (gaussianJLMatrix G)) i ≤ τ := by
      intro i hi
      have hsq : rowNorm (sketchMatrix A (gaussianJLMatrix G)) i ^ 2 ≤
          (√(1 + ε) * rowNorm A i) ^ 2 := by
        calc rowNorm (sketchMatrix A (gaussianJLMatrix G)) i ^ 2
            ≤ (1 + ε) * rowNorm A i ^ 2 := (hJL i).2
          _ = (√(1 + ε) * rowNorm A i) ^ 2 := by
              rw [mul_pow, Real.sq_sqrt (by linarith)]
      have h1 : rowNorm (sketchMatrix A (gaussianJLMatrix G)) i ≤
          √(1 + ε) * rowNorm A i := by
        have hA0 : 0 ≤ rowNorm A i := rowNorm_nonneg A i
        have hrhs : 0 ≤ √(1 + ε) * rowNorm A i := by positivity
        rw [← Real.sqrt_sq (rowNorm_nonneg _ _), ← Real.sqrt_sq hrhs]
        exact Real.sqrt_le_sqrt hsq
      exact h1.trans (hclean_hi i hi)
    refine ⟨hadv, hclean, ?_⟩
    ext i
    rw [mem_retainedRows, projectedRowNorms_apply]
    constructor
    · intro hle
      by_contra hi
      exact not_lt_of_ge hle (hadv i (mem_advRows.mpr hi))
    · exact fun hi ↦ hclean i hi
  have hbad_le : μ.real (⋃ i ∈ (Finset.univ : Finset (Fin m)), bad i) ≤ δ' := by
    calc μ.real (⋃ i ∈ (Finset.univ : Finset (Fin m)), bad i)
        ≤ ∑ i ∈ (Finset.univ : Finset (Fin m)), μ.real (bad i) :=
          measureReal_biUnion_finset_le Finset.univ bad
      _ ≤ ∑ _i ∈ (Finset.univ : Finset (Fin m)),
            (2 * Real.exp (-(s : ℝ) * (ε ^ 2 / 2 - ε ^ 3 / 3) / 2)) :=
          Finset.sum_le_sum fun i _ ↦
            ProbabilityTheory.measureReal_norm_sq_gaussianProjectionLinearMap_two_sided_le
              hs hε0 hε1 (rowVec A i)
      _ = 2 * (m : ℝ) * Real.exp (-(s : ℝ) * (ε ^ 2 / 2 - ε ^ 3 / 3) / 2) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
      _ ≤ δ' := hprob
  have hcompl_le : μ.real goodᶜ ≤ δ' :=
    (measureReal_mono hcompl_sub (measure_ne_top μ _)).trans hbad_le
  have huniv : (1 : ℝ) ≤ μ.real good + μ.real goodᶜ := by
    have h1 : μ.real Set.univ = 1 := probReal_univ
    rw [← h1, ← Set.union_compl_self good]
    exact measureReal_union_le good goodᶜ
  linarith

/-- **Gaussian JL Outlier Detection Combining Lemma 3.1 Clean Concentration and 50%-Breakdown**
(`main.tex:372–437`): under `1 ≤ s`, `0 < ε < 1`, `κ ≥ (6 + 4*ε)/ε`, `α < 1/2`, `0 ≤ c`, and
clean/adversarial failure sub-budgets each at most `δ' / 2`, if the clean-row concentration band
`[lo, hi]` with `lo = √(1 - ε) * minCleanRowNorm B S_clean` and
`hi = √((1 + ε) * maxCleanRowNorm B S_clean ^ 2 + crossTermConst ε * δ ^ 2)` satisfies
`(lo + hi) / 2 + (1 + 2 * c * madScaleFactor) * ((hi - lo) / 2) <
(1 - ε) * (maxCleanRowNorm B S_clean + Δ)`, then with `jlGaussianMatrixMeasure s n` probability
at least `1 - δ'`, all clean rows concentrate in `[lo, hi]`, `sampleThreshold r c` obeys the
50%-breakdown upper bound and rejects every adversarial row `j ∈ advRows S_clean`, and any
threshold `τ ∈ [hi, (1 - ε) * (maxCleanRowNorm B S_clean + Δ))` recovers
`retainedRows r τ = S_clean`. -/
theorem lem_outlier_detection_gaussian_prob_of_concentration [NeZero m]
    {A B N : Matrix (Fin m) (Fin n) ℝ} {S_clean : Finset (Fin m)}
    {α ε δ δ' κ Δ c : ℝ} (hs : 1 ≤ s) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hκ : (6 + 4 * ε) / ε ≤ κ) (hδ : 0 ≤ δ) (hα : α < 1 / 2) (hc : 0 ≤ c)
    (hA : A = B + N) (hadv : ((advRows S_clean).card : ℝ) ≤ α * (m : ℝ))
    (hN : ∀ i ∈ S_clean, rowNorm N i ≤ δ) (hB : ∀ i ∈ S_clean, κ * δ ≤ rowNorm B i)
    (hAdv : ∀ j ∈ advRows S_clean, maxCleanRowNorm B S_clean + Δ ≤ rowNorm A j)
    (hsep :
      let lo := √(1 - ε) * minCleanRowNorm B S_clean
      let hi := √((1 + ε) * maxCleanRowNorm B S_clean ^ 2 + crossTermConst ε * δ ^ 2)
      (lo + hi) / 2 + (1 + 2 * c * madScaleFactor) * ((hi - lo) / 2) <
        (1 - ε) * (maxCleanRowNorm B S_clean + Δ))
    (hclean_fail :
      4 * (S_clean.card : ℝ) *
        Real.exp (-(s : ℝ) * ((2 * ε / 3) ^ 2 / 2 - (2 * ε / 3) ^ 3 / 3) / 2) ≤ δ' / 2)
    (hadv_fail :
      2 * ((advRows S_clean).card : ℝ) *
        Real.exp (-(s : ℝ) * (ε ^ 2 / 2 - ε ^ 3 / 3) / 2) ≤ δ' / 2) :
    1 - δ' ≤
      (ProbabilityTheory.jlGaussianMatrixMeasure s n).real
        {G : Fin s → Fin n → ℝ |
          let Ψ := gaussianJLMatrix G
          let r := projectedRowNorms A Ψ
          let lo := √(1 - ε) * minCleanRowNorm B S_clean
          let hi := √((1 + ε) * maxCleanRowNorm B S_clean ^ 2 + crossTermConst ε * δ ^ 2)
          (∀ i ∈ S_clean,
            (1 - ε) * rowNorm B i ^ 2 ≤ r i ^ 2 ∧
            r i ^ 2 ≤ (1 + ε) * rowNorm B i ^ 2 + crossTermConst ε * δ ^ 2 ∧
            r i ∈ Set.Icc lo hi) ∧
          sampleThreshold r c ≤
            (lo + hi) / 2 + (1 + 2 * c * madScaleFactor) * ((hi - lo) / 2) ∧
          (∀ j ∈ advRows S_clean,
            sampleThreshold r c < r j ∧ j ∉ retainedRows r (sampleThreshold r c)) ∧
          (∀ τ : ℝ, hi ≤ τ → τ < (1 - ε) * (maxCleanRowNorm B S_clean + Δ) →
            retainedRows r τ = S_clean)} := by
  let μ := ProbabilityTheory.jlGaussianMatrixMeasure s n
  let lo : ℝ := √(1 - ε) * minCleanRowNorm B S_clean
  let hi : ℝ := √((1 + ε) * maxCleanRowNorm B S_clean ^ 2 + crossTermConst ε * δ ^ 2)
  let bad_clean : Set (Fin s → Fin n → ℝ) :=
    {G | ¬ IsCleanRowJLDistortion B N (gaussianJLMatrix G) S_clean (2 * ε / 3)}
  let bad_adv : Fin m → Set (Fin s → Fin n → ℝ) := fun j ↦
    {G | ‖ProbabilityTheory.gaussianProjectionLinearMap G (rowVec A j)‖ ^ 2 <
        (1 - ε) * ‖rowVec A j‖ ^ 2 ∨
      (1 + ε) * ‖rowVec A j‖ ^ 2 <
        ‖ProbabilityTheory.gaussianProjectionLinearMap G (rowVec A j)‖ ^ 2}
  let good : Set (Fin s → Fin n → ℝ) :=
    {G |
      let Ψ := gaussianJLMatrix G
      let r := projectedRowNorms A Ψ
      (∀ i ∈ S_clean,
        (1 - ε) * rowNorm B i ^ 2 ≤ r i ^ 2 ∧
        r i ^ 2 ≤ (1 + ε) * rowNorm B i ^ 2 + crossTermConst ε * δ ^ 2 ∧
        r i ∈ Set.Icc lo hi) ∧
      sampleThreshold r c ≤ (lo + hi) / 2 + (1 + 2 * c * madScaleFactor) * ((hi - lo) / 2) ∧
      (∀ j ∈ advRows S_clean,
        sampleThreshold r c < r j ∧ j ∉ retainedRows r (sampleThreshold r c)) ∧
      (∀ τ : ℝ, hi ≤ τ → τ < (1 - ε) * (maxCleanRowNorm B S_clean + Δ) →
        retainedRows r τ = S_clean)}
  have hcompl_sub : goodᶜ ⊆ bad_clean ∪ ⋃ j ∈ advRows S_clean, bad_adv j := by
    intro G hG
    by_contra hnot
    apply hG
    have hnot_clean : G ∉ bad_clean := fun h ↦ hnot (Or.inl h)
    have hJL_clean : IsCleanRowJLDistortion B N (gaussianJLMatrix G) S_clean (2 * ε / 3) := by
      by_contra hbad
      exact hnot_clean hbad
    have hJL_adv : ∀ j ∈ advRows S_clean,
        (1 - ε) * rowNorm A j ^ 2 ≤
          rowNorm (sketchMatrix A (gaussianJLMatrix G)) j ^ 2 := by
      intro j hj
      have hj_not : G ∉ bad_adv j := fun h ↦ hnot (Or.inr (Set.mem_iUnion₂.mpr ⟨j, hj, h⟩))
      simp only [bad_adv, Set.mem_ofPred_eq, not_or, not_lt] at hj_not
      rw [rowNorm_sketchMatrix_gaussianJLMatrix, rowNorm_def]
      exact hj_not.1
    let Ψ := gaussianJLMatrix G
    let r := projectedRowNorms A Ψ
    have hconc : ∀ i ∈ S_clean,
        (1 - ε) * rowNorm B i ^ 2 ≤ r i ^ 2 ∧
        r i ^ 2 ≤ (1 + ε) * rowNorm B i ^ 2 + crossTermConst ε * δ ^ 2 ∧
        r i ∈ Set.Icc lo hi := by
      intro i hiS
      obtain ⟨hlo_sq, hhi_sq⟩ :=
        lem_row_concentration_rescaled hA hJL_clean hε0 hκ hδ hN hB hiS
      have hlo_sq' : (1 - ε) * rowNorm B i ^ 2 ≤ r i ^ 2 := by
        dsimp only [r]; rwa [projectedRowNorms_apply]
      have hhi_sq' : r i ^ 2 ≤ (1 + ε) * rowNorm B i ^ 2 + crossTermConst ε * δ ^ 2 := by
        dsimp only [r]; rwa [projectedRowNorms_apply]
      have hlo_i : lo ≤ r i := by
        have hr0 : 0 ≤ r i := by
          dsimp only [r]; rw [projectedRowNorms_apply]; exact rowNorm_nonneg _ i
        have hlo_sq'' : lo ^ 2 ≤ r i ^ 2 := by
          have hmin : minCleanRowNorm B S_clean ≤ rowNorm B i := minCleanRowNorm_le_rowNorm B hiS
          have hmin_sq : minCleanRowNorm B S_clean ^ 2 ≤ rowNorm B i ^ 2 :=
            pow_le_pow_left₀ (minCleanRowNorm_nonneg B S_clean) hmin 2
          calc lo ^ 2 = √(1 - ε) ^ 2 * minCleanRowNorm B S_clean ^ 2 := by dsimp [lo]; ring
            _ = (1 - ε) * minCleanRowNorm B S_clean ^ 2 := by rw [Real.sq_sqrt (by linarith)]
            _ ≤ (1 - ε) * rowNorm B i ^ 2 := mul_le_mul_of_nonneg_left hmin_sq (by linarith)
            _ ≤ r i ^ 2 := hlo_sq'
        have hlo0 : 0 ≤ lo :=
          mul_nonneg (Real.sqrt_nonneg _) (minCleanRowNorm_nonneg B S_clean)
        exact (pow_le_pow_iff_left₀ hlo0 hr0 two_ne_zero).mp hlo_sq''
      have hhi_i : r i ≤ hi := by
        dsimp only [r]
        rw [projectedRowNorms_apply]
        exact rowNorm_sketchMatrix_le_sqrt_maxCleanRowNorm hiS hhi_sq (by linarith)
      exact ⟨hlo_sq', hhi_sq', hlo_i, hhi_i⟩
    have hIcc_abs : ∀ i ∈ S_clean, |r i - (lo + hi) / 2| ≤ (hi - lo) / 2 := fun i hiS ↦ by
      rcases (hconc i hiS).2.2 with ⟨hlo_i, hhi_i⟩
      rw [abs_le]
      constructor <;> linarith
    have hthresh_le :
        sampleThreshold r c ≤ (lo + hi) / 2 + (1 + 2 * c * madScaleFactor) * ((hi - lo) / 2) :=
      sampleThreshold_le_of_clean_mem_Icc hα hc hadv hIcc_abs
    have hthresh_lt : sampleThreshold r c < (1 - ε) * (maxCleanRowNorm B S_clean + Δ) :=
      hthresh_le.trans_lt hsep
    have hadv_det :=
      lem_outlier_detection_adversarial hε0.le hε1.le hAdv hJL_adv hthresh_lt
    refine ⟨hconc, hthresh_le, ?_, fun τ hτ_lo hτ_hi ↦ ?_⟩
    · intro j hj
      refine ⟨?_, hadv_det.2 j hj⟩
      change sampleThreshold (projectedRowNorms A Ψ) c < projectedRowNorms A Ψ j
      rw [projectedRowNorms_apply]
      exact hadv_det.1 j hj
    · exact (lem_outlier_detection_repaired hε0.le hε1.le
        (fun i hiS ↦ by
          have h := (hconc i hiS).2.1
          dsimp only [r] at h
          rwa [projectedRowNorms_apply] at h)
        hJL_adv hAdv hτ_lo hτ_hi).2.2
  have hclean_le : μ.real bad_clean ≤ δ' / 2 :=
    (measureReal_not_isCleanRowJLDistortion_le B N S_clean hs
      (by linarith) (by linarith)).trans hclean_fail
  have hadv_le : μ.real (⋃ j ∈ advRows S_clean, bad_adv j) ≤ δ' / 2 := by
    calc μ.real (⋃ j ∈ advRows S_clean, bad_adv j)
        ≤ ∑ j ∈ advRows S_clean, μ.real (bad_adv j) :=
          measureReal_biUnion_finset_le (advRows S_clean) bad_adv
      _ ≤ ∑ _j ∈ advRows S_clean, (2 * Real.exp (-(s : ℝ) * (ε ^ 2 / 2 - ε ^ 3 / 3) / 2)) :=
          Finset.sum_le_sum fun j _ ↦
            ProbabilityTheory.measureReal_norm_sq_gaussianProjectionLinearMap_two_sided_le
              hs hε0.le hε1 (rowVec A j)
      _ = 2 * ((advRows S_clean).card : ℝ) *
            Real.exp (-(s : ℝ) * (ε ^ 2 / 2 - ε ^ 3 / 3) / 2) := by
          simp only [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ δ' / 2 := hadv_fail
  have hcompl_le : μ.real goodᶜ ≤ δ' := by
    have h1 := measureReal_mono hcompl_sub (measure_ne_top μ _)
    have h2 := measureReal_union_le (μ := μ) bad_clean (⋃ j ∈ advRows S_clean, bad_adv j)
    linarith
  have huniv : (1 : ℝ) ≤ μ.real good + μ.real goodᶜ := by
    have h1 : μ.real Set.univ = 1 := probReal_univ
    rw [← h1, ← Set.union_compl_self good]
    exact measureReal_union_le good goodᶜ
  linarith

end RepairedOutlierDetection

/-! ### 6. Counterexample to literal clean-row retention without a clean-row spread bound -/

section Counterexample

private lemma rowNorm_fin_one {m : ℕ} (M : Matrix (Fin m) (Fin 1) ℝ) (i : Fin m) :
    rowNorm M i = |M i 0| := by
  have hsq : rowNorm M i ^ 2 = M i 0 ^ 2 := by rw [rowNorm_sq_eq_sum, Fin.sum_univ_one]
  rw [← Real.sqrt_sq (rowNorm_nonneg M i), hsq, Real.sqrt_sq_eq_abs]

private def odCounterVec : Fin 5 → ℝ := ![100, 100, 100, 500, 1000]

private def odCounterLeft : Matrix (Fin 5) (Fin 1) ℝ := Matrix.of fun i _ ↦ odCounterVec i

private def odCounterRight : Matrix (Fin 1) (Fin 2) ℝ :=
  Matrix.of fun _ j ↦ if j = 0 then 1 else 0

private def odCounterB : Matrix (Fin 5) (Fin 2) ℝ := odCounterLeft * odCounterRight

private def odCounterClean : Finset (Fin 5) := {0, 1, 2, 3}

private lemma odCounterB_apply (i : Fin 5) (j : Fin 2) :
    odCounterB i j = if j = 0 then odCounterVec i else 0 := by
  simp [odCounterB, odCounterLeft, odCounterRight, Matrix.mul_apply]

private lemma rowNorm_odCounterB (i : Fin 5) : rowNorm odCounterB i = odCounterVec i := by
  have hnonneg : 0 ≤ odCounterVec i := by fin_cases i <;> norm_num [odCounterVec]
  have hsq : rowNorm odCounterB i ^ 2 = odCounterVec i ^ 2 := by
    rw [rowNorm_sq_eq_sum, Fin.sum_univ_two]
    simp [odCounterB_apply]
  nlinarith [rowNorm_nonneg odCounterB i]

private lemma sampleThreshold_eq_of_clean_const {m : ℕ} [NeZero m] {r : Fin m → ℝ}
    {S₀ : Finset (Fin m)} {x c α : ℝ} (hα : α < 1 / 2)
    (hadv : ((advRows S₀).card : ℝ) ≤ α * (m : ℝ)) (hconst : ∀ i ∈ S₀, r i = x) :
    sampleThreshold r c = x := by
  have hclean : ∀ i ∈ S₀, |r i - x| ≤ 0 := fun i hi ↦ by rw [hconst i hi, sub_self, abs_zero]
  have hmed_abs := abs_medianEst_sub_le hα hadv hclean
  have hmed : medianEst r = x := by linarith [(abs_le.mp hmed_abs).1, (abs_le.mp hmed_abs).2]
  have hmad_le := unscaledMAD_le_of_clean_mem_Icc hα hadv hclean
  have hmad : unscaledMAD r = 0 := by linarith [unscaledMAD_nonneg r]
  rw [sampleThreshold_def, scaledMAD_def, hmed, hmad]
  ring

private lemma odCounter_thresholds {s : ℕ} (Ψ : Matrix (Fin 2) (Fin s) ℝ) :
    let r := projectedRowNorms odCounterB Ψ
    let r_clean : Fin 4 → ℝ := fun i ↦ r i.castSucc
    sampleThreshold r 3 = r 0 ∧ sampleThreshold r_clean 3 = r 0 := by
  intro r r_clean
  have hrow_eq : ∀ i ∈ ({0, 1, 2} : Finset (Fin 5)), r i = r 0 := by
    intro i hi
    have hvec : rowVec (sketchMatrix odCounterB Ψ) i = rowVec (sketchMatrix odCounterB Ψ) 0 := by
      ext l
      simp only [rowVec_apply, sketchMatrix_apply, odCounterB_apply]
      have hvi : odCounterVec i = odCounterVec 0 := by
        fin_cases i <;> simp at hi ⊢ <;> norm_num [odCounterVec]
      simp [hvi]
    dsimp only [r]
    rw [projectedRowNorms_apply, projectedRowNorms_apply, rowNorm_def, rowNorm_def, hvec]
  have hadv5 : ((advRows ({0, 1, 2} : Finset (Fin 5))).card : ℝ) ≤ (2 / 5 : ℝ) * (5 : ℝ) := by
    have hcard : (advRows ({0, 1, 2} : Finset (Fin 5))).card = 2 := by rw [advRows_def]; decide
    rw [hcard]; norm_num
  have hadv4 : ((advRows ({0, 1, 2} : Finset (Fin 4))).card : ℝ) ≤ (1 / 4 : ℝ) * (4 : ℝ) := by
    have hcard : (advRows ({0, 1, 2} : Finset (Fin 4))).card = 1 := by rw [advRows_def]; decide
    rw [hcard]; norm_num
  have hclean4 : ∀ i ∈ ({0, 1, 2} : Finset (Fin 4)), r_clean i = r 0 := fun i hi ↦ by
    apply hrow_eq
    fin_cases i <;> simp at hi ⊢
  exact ⟨sampleThreshold_eq_of_clean_const (by norm_num) hadv5 hrow_eq,
    sampleThreshold_eq_of_clean_const (by norm_num) hadv4 hclean4⟩

/-- **Counterexample to Literal Clean-Row Retention in Lemma 3.2 (`lem:outlier_detection`,
`main.tex:372–378`)**: under the literal hypotheses of Lemma 3.2 (and even
$\kappa \ge (6 + 4\varepsilon)/\varepsilon$) without an upper bound on the clean-row norm spread
around the median, there exists a rank-$1$ matrix $A = B + N \in \mathbb{R}^{5 \times 2}$ with
$N = 0$, $S_{\mathrm{clean}} = \{0, 1, 2, 3\}$, $S_{\mathrm{adv}} = \{4\}$, clean rows $(100, 0)$
(repeated three times) and $(500, 0)$, adversarial row $(1000, 0)$, $\alpha = 1/5$, $\delta = 1$,
$\kappa = 100 \ge (6+4\varepsilon)/\varepsilon$, $\Delta = 500$, $\varepsilon = 1/10$, and
$c = 3$, admitting an exact JL projection $\Psi_0$, such that for **every** sketch dimension $s$
and **every** projection $\Psi \in \mathbb{R}^{2 \times s}$ satisfying $(1 \pm \varepsilon)$ JL
distortion on $A$, both the full-sample threshold $\tau(r, c)$ and the clean-only threshold
$\tau(r_{\mathrm{clean}}, c)$ satisfy the separation bound and reject every adversarial row,
yet fail clean-row retention on row $3 \in S_{\mathrm{clean}}$. -/
theorem lem_outlier_detection_counterexample :
    ∃ (B N A : Matrix (Fin 5) (Fin 2) ℝ) (S_clean : Finset (Fin 5))
      (α δ κ Δ ε c : ℝ),
      A = B + N ∧
      B.rank ≤ 1 ∧
      B ≠ 0 ∧
      S_clean.Nonempty ∧
      (advRows S_clean).Nonempty ∧
      0 < α ∧ α < 1 / 2 ∧
      ((advRows S_clean).card : ℝ) ≤ α * (5 : ℝ) ∧
      0 < δ ∧ 1 < κ ∧ (6 + 4 * ε) / ε ≤ κ ∧ 0 < Δ ∧ 0 < ε ∧ ε < 1 ∧ 0 < c ∧
      (∀ i ∈ S_clean, rowNorm N i ≤ δ) ∧
      (∀ i ∈ S_clean, κ * δ ≤ rowNorm B i) ∧
      (∀ j ∈ advRows S_clean, maxCleanRowNorm B S_clean + Δ ≤ rowNorm A j) ∧
      (∃ Ψ₀ : Matrix (Fin 2) (Fin 1) ℝ,
        ∀ i : Fin 5, rowNorm (sketchMatrix A Ψ₀) i = rowNorm A i) ∧
      (∀ (s : ℕ) (Ψ : Matrix (Fin 2) (Fin s) ℝ),
        (∀ i : Fin 5,
          (1 - ε) * rowNorm A i ^ 2 ≤ rowNorm (sketchMatrix A Ψ) i ^ 2 ∧
          rowNorm (sketchMatrix A Ψ) i ^ 2 ≤ (1 + ε) * rowNorm A i ^ 2) →
        let r := projectedRowNorms A Ψ
        let r_clean : Fin 4 → ℝ := fun i ↦ r i.castSucc
        sampleThreshold r c < (1 - ε) * (maxCleanRowNorm B S_clean + Δ) ∧
        sampleThreshold r_clean c < (1 - ε) * (maxCleanRowNorm B S_clean + Δ) ∧
        (∀ j ∈ advRows S_clean,
          sampleThreshold r c < r j ∧
          sampleThreshold r_clean c < r j ∧
          j ∉ retainedRows r (sampleThreshold r c) ∧
          j ∉ retainedRows r (sampleThreshold r_clean c)) ∧
        ¬ (∀ i ∈ S_clean, r i ≤ sampleThreshold r c) ∧
        ¬ (∀ i ∈ S_clean, r i ≤ sampleThreshold r_clean c)) := by
  have hrank : odCounterB.rank ≤ 1 :=
    (Matrix.rank_mul_le_left odCounterLeft odCounterRight).trans
      (Matrix.rank_le_width odCounterLeft)
  have hBne : odCounterB ≠ 0 := by
    intro h
    have h00 := congr_arg (fun M : Matrix (Fin 5) (Fin 2) ℝ ↦ M 0 0) h
    simp [odCounterB_apply, odCounterVec] at h00
  have hSne : odCounterClean.Nonempty := ⟨0, by decide⟩
  have hAne : (advRows odCounterClean).Nonempty := ⟨4, by rw [mem_advRows]; decide⟩
  have hcard : ((advRows odCounterClean).card : ℝ) ≤ (1 / 5 : ℝ) * (5 : ℝ) := by
    have hc : (advRows odCounterClean).card = 1 := by rw [advRows_def]; decide
    rw [hc]; norm_num
  have hmax : maxCleanRowNorm odCounterB odCounterClean = 500 := by
    apply le_antisymm
    · rw [maxCleanRowNorm_le_iff odCounterB hSne]
      intro i hi
      rw [rowNorm_odCounterB]
      fin_cases i <;> simp [odCounterClean, odCounterVec] at hi ⊢ <;> norm_num
    · have h3 : (3 : Fin 5) ∈ odCounterClean := by decide
      have hle := rowNorm_le_maxCleanRowNorm odCounterB h3
      rw [rowNorm_odCounterB] at hle
      simpa [odCounterVec] using hle
  refine ⟨odCounterB, 0, odCounterB + 0, odCounterClean, 1 / 5, 1, 100, 500, 1 / 10, 3,
    rfl, hrank, hBne, hSne, hAne, by norm_num, by norm_num, hcard,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    fun i _ ↦ by simp, ?_, ?_, ⟨odCounterRight.transpose, fun i ↦ ?_⟩, ?_⟩
  · intro i hi
    rw [rowNorm_odCounterB]
    (fin_cases i <;> simp [odCounterClean, odCounterVec] at hi ⊢); norm_num
  · intro j hj
    rw [mem_advRows] at hj
    rw [add_zero, rowNorm_odCounterB, hmax]
    (fin_cases j <;> simp [odCounterClean, odCounterVec] at hj ⊢); norm_num
  · rw [add_zero, rowNorm_fin_one, rowNorm_odCounterB]
    have hnonneg : 0 ≤ odCounterVec i := by fin_cases i <;> norm_num [odCounterVec]
    have hent : sketchMatrix odCounterB odCounterRight.transpose i 0 = odCounterVec i := by
      simp [sketchMatrix_apply, odCounterB_apply, odCounterRight]
    rw [hent, abs_of_nonneg hnonneg]
  · intro s Ψ hJL
    rw [add_zero] at hJL ⊢
    dsimp only
    obtain ⟨ht1, ht2⟩ := odCounter_thresholds Ψ
    have hr0_lt : projectedRowNorms odCounterB Ψ 0 < 110 := by
      have hhi := (hJL 0).2
      rw [rowNorm_odCounterB] at hhi
      have hsq : projectedRowNorms odCounterB Ψ 0 ^ 2 < 110 ^ 2 := by
        rw [projectedRowNorms_apply]
        calc rowNorm (sketchMatrix odCounterB Ψ) 0 ^ 2
            ≤ (1 + 1 / 10 : ℝ) * odCounterVec 0 ^ 2 := hhi
          _ = 11000 := by norm_num [odCounterVec]
          _ < 110 ^ 2 := by norm_num
      nlinarith [rowNorm_nonneg (sketchMatrix odCounterB Ψ) 0]
    have hr3_gt : 110 < projectedRowNorms odCounterB Ψ 3 := by
      rw [projectedRowNorms_apply]
      have hlo := (hJL 3).1
      rw [rowNorm_odCounterB] at hlo
      have hsq : (110 : ℝ) ^ 2 < rowNorm (sketchMatrix odCounterB Ψ) 3 ^ 2 := by
        have h0 : (110 : ℝ) ^ 2 < (1 - 1 / 10 : ℝ) * odCounterVec 3 ^ 2 := by
          norm_num [odCounterVec]
        linarith
      nlinarith [rowNorm_nonneg (sketchMatrix odCounterB Ψ) 3]
    have hsep1 : sampleThreshold (projectedRowNorms odCounterB Ψ) 3 <
        (1 - 1 / 10 : ℝ) * (maxCleanRowNorm odCounterB odCounterClean + 500) := by
      rw [ht1, hmax]; linarith
    have hsep2 :
        sampleThreshold (fun i : Fin 4 ↦ projectedRowNorms odCounterB Ψ i.castSucc) 3 <
          (1 - 1 / 10 : ℝ) * (maxCleanRowNorm odCounterB odCounterClean + 500) := by
      rw [ht2, hmax]; linarith
    have hAdv' : ∀ j ∈ advRows odCounterClean,
        maxCleanRowNorm odCounterB odCounterClean + 500 ≤ rowNorm odCounterB j := fun j hj ↦ by
      rw [mem_advRows] at hj
      rw [rowNorm_odCounterB, hmax]
      (fin_cases j <;> simp [odCounterClean, odCounterVec] at hj ⊢); norm_num
    have hadv1 := lem_outlier_detection_adversarial (by norm_num) (by norm_num)
      hAdv' (fun j _ ↦ (hJL j).1) hsep1
    have hadv2 := lem_outlier_detection_adversarial (by norm_num) (by norm_num)
      hAdv' (fun j _ ↦ (hJL j).1) hsep2
    refine ⟨hsep1, hsep2, fun j hj ↦ ?_, ?_, ?_⟩
    · exact ⟨by simpa only [projectedRowNorms_apply] using hadv1.1 j hj,
        by simpa only [projectedRowNorms_apply] using hadv2.1 j hj, hadv1.2 j hj, hadv2.2 j hj⟩
    · intro hall
      have h3le := hall 3 (by decide)
      rw [ht1] at h3le
      linarith
    · intro hall
      have h3le := hall 3 (by decide)
      rw [ht2] at h3le
      linarith

end Counterexample

end Papers.arxiv_2504_02432

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anh Duc Nguyen, Ilia Markov, Frank
   Zhengqing Wu, Ali Ramezani-Kebrya, Kimon Antonakopoulos, Dan Alistarh, Volkan Cevher,
   "Layer-wise Quantization for Quantized Optimistic Dual Averaging", arXiv:2505.14371 (v1),
   https://arxiv.org/abs/2505.14371v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2505_14371.Defs

import Mathlib.Analysis.MeanInequalities
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Layer-Wise Quantization Variance Bounds and Unbiased Compression Under Noise

Formalization of the layer-wise quantization variance bounds and unbiased compression second-moment
bounds under absolute and relative noise for `arXiv:2505.14371v1` (*Layer-wise Quantization for
Quantized Optimistic Dual Averaging*):

1. **Layer-wise quantization variance bound**: upper-bin level ratios $\bar{\ell}^m, \bar{\ell}^M$
   (`QuantLevelSeq.maxUpperRatio`, `LayerQuantScheme.maxLevelRatio`), maximum first level
   $\bar{\ell}_1^M$ (`QuantLevelSeq.firstLevel`, `LayerQuantScheme.maxFirstLevel`), dimension
   threshold $d_{th}$ (`LayerQuantScheme.dimThreshold`), variance bound factor $\varepsilon_Q$
   (`LayerQuantScheme.varianceBoundCoeff`), upper-bin quadratic envelope
   (`upper_bin_quadratic_envelope`, `quadRatioCoeff_mono`, `coordQuantVar_le_of_one_le_binIndex`),
   $\ell^p$-$\ell^q$ norm comparisons (`vecLpNorm_le_vecLpNorm_of_le`,
   `vecLpNorm_le_card_rpow_mul_vecLpNorm`), lower-bin envelope (`kpCoeff`,
   `mul_sub_le_kpCoeff_mul_rpow`), parametric variance bound (`layerQuantVariance_le_parametric`),
   and main variance bound (`layerQuantVariance_le_varianceBoundCoeff`,
   `expected_sq_dist_layerQuantVec_le_varianceBoundCoeff`).
2. **Unbiased compression under absolute and relative noise**: Euclidean layer-wise quantization
   (`layerQuantEuclidean`, `expected_layerQuantEuclidean`, `norm_layerQuantEuclidean_le`) and
   second-moment bounds under `IsAbsoluteNoise` (`IsAbsoluteNoise.expected_compression_error_le`,
   `IsAbsoluteNoise.expected_compression_error_le_of_isLipschitzOperator`,
   `IsAbsoluteNoise.expected_layerQuantEuclidean_sub_le_of_lipschitz`) and
   `IsRelativeNoise` (`IsRelativeNoise.expected_compression_error_le`,
   `IsRelativeNoise.expected_layerQuantEuclidean_sub_operator_le`).

## Main declarations

- **Level ratios and variance bound coefficient**:
  `Papers.arxiv_2505_14371.QuantLevelSeq.upperBinRatio`,
  `Papers.arxiv_2505_14371.QuantLevelSeq.maxUpperRatio`,
  `Papers.arxiv_2505_14371.QuantLevelSeq.firstLevel`,
  `Papers.arxiv_2505_14371.LayerQuantScheme.maxLevelRatio`,
  `Papers.arxiv_2505_14371.LayerQuantScheme.maxFirstLevel`,
  `Papers.arxiv_2505_14371.LayerQuantScheme.dimThreshold`,
  `Papers.arxiv_2505_14371.LayerQuantScheme.varianceBoundCoeff`.
- **Analytic envelopes and variance bound**:
  `Papers.arxiv_2505_14371.upper_bin_quadratic_envelope`,
  `Papers.arxiv_2505_14371.vecLpNorm_le_vecLpNorm_of_le`,
  `Papers.arxiv_2505_14371.vecLpNorm_le_card_rpow_mul_vecLpNorm`,
  `Papers.arxiv_2505_14371.kpCoeff`,
  `Papers.arxiv_2505_14371.mul_sub_le_kpCoeff_mul_rpow`,
  `Papers.arxiv_2505_14371.layerQuantVariance_le_parametric`,
  `Papers.arxiv_2505_14371.layerQuantVariance_le_varianceBoundCoeff`,
  `Papers.arxiv_2505_14371.expected_sq_dist_layerQuantVec_le_varianceBoundCoeff`.
- **Euclidean quantization and compression under noise**:
  `Papers.arxiv_2505_14371.layerQuantEuclidean`,
  `Papers.arxiv_2505_14371.expected_layerQuantEuclidean`,
  `Papers.arxiv_2505_14371.norm_layerQuantEuclidean_le_sqrt_mul_vecLpNorm`,
  `Papers.arxiv_2505_14371.norm_layerQuantEuclidean_le`,
  `Papers.arxiv_2505_14371.expected_norm_sq_layerQuantEuclidean_sub_operator`,
  `Papers.arxiv_2505_14371.expected_norm_sq_layerQuantEuclidean_sub_le`,
  `Papers.arxiv_2505_14371.IsLipschitzOperator.norm_sq_le_two_mul_add_two_mul`,
  `Papers.arxiv_2505_14371.IsAbsoluteNoise.expected_compression_error_le`,
  `Papers.arxiv_2505_14371.IsAbsoluteNoise.expected_compression_error_le_of_isLipschitzOperator`,
  `Papers.arxiv_2505_14371.IsRelativeNoise.expected_compression_error_le`,
  `Papers.arxiv_2505_14371.IsAbsoluteNoise.expected_layerQuantEuclidean_sub_operator_le`,
  `Papers.arxiv_2505_14371.IsAbsoluteNoise.expected_layerQuantEuclidean_sub_le_of_lipschitz`,
  `Papers.arxiv_2505_14371.IsRelativeNoise.expected_layerQuantEuclidean_sub_operator_le`,
  `Papers.arxiv_2505_14371.unitIocMeasure`,
  `Papers.arxiv_2505_14371.CoinSpace`,
  `Papers.arxiv_2505_14371.coinMeasure`,
  `Papers.arxiv_2505_14371.coinBits`,
  `Papers.arxiv_2505_14371.quantSample`,
  `Papers.arxiv_2505_14371.stronglyMeasurable_quantSample_comp`,
  `Papers.arxiv_2505_14371.integral_coinMeasure_quantSample`,
  `Papers.arxiv_2505_14371.expected_quantSample`,
  `Papers.arxiv_2505_14371.norm_quantSample_le`.

## Source correspondence

- `guarantees.tex`: `\label{sec:quant_bounds}`,
  `\label{eq:quant_var_bound}`.
- `appendix.tex`: `\label{sec:pf_quant_var_bound}`,
  `\label{lemma:compression_relative}`.

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped BigOperators RealInnerProductSpace Topology
open MeasureTheory

namespace Papers.arxiv_2505_14371

/-! ### 1. Level Ratios, Upper-Bin Quadratic Envelope, and $\ell^p$-$\ell^q$ Norm Comparisons -/

section QuantizationVarianceBound

namespace QuantLevelSeq

variable {α : ℕ} (L : QuantLevelSeq α)
/-- For any bin index $j \in \mathrm{Fin}(\alpha + 1)$ with $1 \le j$, $\ell_j > 0$. -/
lemma level_castSucc_pos_of_one_le {j : Fin (α + 1)} (hj : 1 ≤ j.val) : 0 < L.level j.castSucc := by
  rw [← L.level_zero]; exact L.strictMono (Fin.lt_def.mpr hj)
/-- For any bin index $j \in \mathrm{Fin}(\alpha + 1)$ with $1 \le j$, $\ell_{j+1} / \ell_j > 1$. -/
lemma one_lt_level_succ_div_castSucc {j : Fin (α + 1)} (hj : 1 ≤ j.val) :
    1 < L.level j.succ / L.level j.castSucc :=
  (one_lt_div (L.level_castSucc_pos_of_one_le hj)).mpr (L.strictMono Fin.castSucc_lt_succ)
/-- Effective upper-bin ratio at bin index $j \in \mathrm{Fin}(\alpha + 1)$: equals $\ell_{j+1} /
\ell_j$ for $1 \le j$ and $1$ at the bottom bin $j = 0$. -/
@[expose] def upperBinRatio (j : Fin (α + 1)) : ℝ :=
  if 1 ≤ j.val then L.level j.succ / L.level j.castSucc else 1
/-- At the bottom bin $j = 0$, `upperBinRatio` evaluates to $1$. -/
@[simp, grind =]
lemma upperBinRatio_zero : L.upperBinRatio 0 = 1 := by simp [upperBinRatio]
/-- Every upper-bin ratio is at least $1$. -/
lemma one_le_upperBinRatio (j : Fin (α + 1)) : 1 ≤ L.upperBinRatio j := by
  rw [upperBinRatio]; split_ifs with hj
  · exact (L.one_lt_level_succ_div_castSucc hj).le
  · exact le_rfl
/-- Evaluation of `upperBinRatio` on upper bins $1 \le j$. -/
lemma upperBinRatio_of_one_le {j : Fin (α + 1)} (hj : 1 ≤ j.val) :
    L.upperBinRatio j = L.level j.succ / L.level j.castSucc := by simp [upperBinRatio, hj]
/-- Maximum upper-bin level ratio $\bar{\ell} = \max_{1 \le j \le \alpha} \ell_{j+1} / \ell_j$
(defaulting to $1$ when $\alpha = 0$). -/
@[expose] def maxUpperRatio : ℝ := Finset.univ.sup' Finset.univ_nonempty L.upperBinRatio
/-- Every bin ratio is bounded by `L.maxUpperRatio`. -/
lemma upperBinRatio_le_maxUpperRatio (j : Fin (α + 1)) : L.upperBinRatio j ≤ L.maxUpperRatio :=
  Finset.le_sup' L.upperBinRatio (Finset.mem_univ j)
/-- The maximum upper-bin ratio satisfies $1 \le \bar{\ell}$. -/
lemma one_le_maxUpperRatio : 1 ≤ L.maxUpperRatio := by
  simpa using L.upperBinRatio_le_maxUpperRatio 0
/-- Positivity of `maxUpperRatio`. -/
lemma maxUpperRatio_pos : 0 < L.maxUpperRatio := lt_of_lt_of_le zero_lt_one L.one_le_maxUpperRatio
/-- For every upper bin $1 \le j$, $\ell_{j+1} / \ell_j \le \bar{\ell}$. -/
lemma level_succ_div_castSucc_le_maxUpperRatio {j : Fin (α + 1)} (hj : 1 ≤ j.val) :
    L.level j.succ / L.level j.castSucc ≤ L.maxUpperRatio := by
  rw [← L.upperBinRatio_of_one_le hj]; exact L.upperBinRatio_le_maxUpperRatio j
/-- When $\alpha = 0$, `maxUpperRatio` equals $1$. -/
@[simp, grind =]
lemma maxUpperRatio_zero (L0 : QuantLevelSeq 0) : L0.maxUpperRatio = 1 := by
  refine le_antisymm (Finset.sup'_le Finset.univ_nonempty L0.upperBinRatio fun j _ ↦ ?_)
    L0.one_le_maxUpperRatio
  fin_cases j; simp
/-- First positive quantization level $\ell_1 \in (0, 1]$ of a level sequence. -/
@[expose] def firstLevel : ℝ := L.level ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ α)⟩
/-- `firstLevel` coincides with `L.level (0 : Fin (α + 1)).succ`. -/
lemma firstLevel_eq_level_zero_succ : L.firstLevel = L.level (0 : Fin (α + 1)).succ := rfl
/-- Strict positivity $0 < \ell_1$. -/
lemma firstLevel_pos : 0 < L.firstLevel := L.level_succ_pos 0
/-- Upper bound $\ell_1 \le 1$. -/
lemma firstLevel_le_one : L.firstLevel ≤ 1 := L.level_le_one _

end QuantLevelSeq

namespace LayerQuantScheme

variable {d M : ℕ} (S : LayerQuantScheme d M)
/-- Maximum upper-bin level ratio $\bar{\ell}^M = \max_{1 \le m \le M} \bar{\ell}^m$ across all
$M$ layer quantization sequences (defaulting to $1$ when $M = 0$). -/
@[expose] def maxLevelRatio : ℝ :=
  if hM : 0 < M then
    Finset.univ.sup' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hM))
      fun m : Fin M ↦ (S.seq m).maxUpperRatio
  else 1
/-- For every layer type $m \in \mathrm{Fin}\ M$, $\bar{\ell}^m \le \bar{\ell}^M$. -/
lemma maxUpperRatio_le_maxLevelRatio (m : Fin M) : (S.seq m).maxUpperRatio ≤ S.maxLevelRatio := by
  have hM : 0 < M := Fin.pos m; rw [maxLevelRatio]; split_ifs
  exact Finset.le_sup' (fun k : Fin M ↦ (S.seq k).maxUpperRatio) (Finset.mem_univ m)
/-- The maximum level ratio satisfies $1 \le \bar{\ell}^M$. -/
lemma one_le_maxLevelRatio : 1 ≤ S.maxLevelRatio := by
  by_cases hM : 0 < M
  · exact le_trans (S.seq ⟨0, hM⟩).one_le_maxUpperRatio (S.maxUpperRatio_le_maxLevelRatio ⟨0, hM⟩)
  · simp [maxLevelRatio, hM]
/-- Strict positivity $0 < \bar{\ell}^M$. -/
lemma maxLevelRatio_pos : 0 < S.maxLevelRatio := lt_of_lt_of_le zero_lt_one S.one_le_maxLevelRatio
/-- For every layer type $m \in \mathrm{Fin}\ M$ and upper bin $1 \le j$, $\ell_{j+1}^m /
\ell_j^m \le \bar{\ell}^M$. -/
lemma level_succ_div_castSucc_le_maxLevelRatio (m : Fin M) {j : Fin (S.numLevels m + 1)}
    (hj : 1 ≤ j.val) : (S.seq m).level j.succ / (S.seq m).level j.castSucc ≤ S.maxLevelRatio :=
  le_trans ((S.seq m).level_succ_div_castSucc_le_maxUpperRatio hj)
    (S.maxUpperRatio_le_maxLevelRatio m)
/-- Maximum first quantization level $\bar{\ell}_1^M = \max_{1 \le m \le M} \ell_1^m$ across all
$M$ layer types (defaulting to $1$ when $M = 0$). -/
@[expose] def maxFirstLevel : ℝ :=
  if hM : 0 < M then
    Finset.univ.sup' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hM))
      fun m : Fin M ↦ (S.seq m).firstLevel
  else 1
/-- For every layer type $m \in \mathrm{Fin}\ M$, $\ell_1^m \le \bar{\ell}_1^M$. -/
lemma firstLevel_le_maxFirstLevel (m : Fin M) : (S.seq m).firstLevel ≤ S.maxFirstLevel := by
  have hM : 0 < M := Fin.pos m; rw [maxFirstLevel]; split_ifs
  exact Finset.le_sup' (fun k : Fin M ↦ (S.seq k).firstLevel) (Finset.mem_univ m)
/-- Strict positivity $0 < \bar{\ell}_1^M$. -/
lemma maxFirstLevel_pos : 0 < S.maxFirstLevel := by
  by_cases hM : 0 < M
  · exact lt_of_lt_of_le (S.seq ⟨0, hM⟩).firstLevel_pos (S.firstLevel_le_maxFirstLevel ⟨0, hM⟩)
  · simp [maxFirstLevel, hM]
/-- Upper bound $\bar{\ell}_1^M \le 1$. -/
lemma maxFirstLevel_le_one : S.maxFirstLevel ≤ 1 := by
  rw [maxFirstLevel]; split_ifs with hM
  · exact Finset.sup'_le _ _ fun m _ ↦ (S.seq m).firstLevel_le_one
  · exact le_rfl
/-- Dimension threshold $d_{th} = (2 / \bar{\ell}_1^M)^{\min\{2, q\}}$. -/
@[expose] def dimThreshold (q : ℝ) : ℝ := (2 / S.maxFirstLevel) ^ (min 2 q)
/-- Strict positivity of `dimThreshold`. -/
lemma dimThreshold_pos (q : ℝ) : 0 < S.dimThreshold q :=
  Real.rpow_pos_of_pos (div_pos zero_lt_two S.maxFirstLevel_pos) (min 2 q)
/-- Quantization variance bound factor $\varepsilon_Q$. -/
@[expose] def varianceBoundCoeff (q : ℝ) : ℝ :=
  (S.maxLevelRatio - 1) ^ 2 / (4 * S.maxLevelRatio) +
    if S.dimThreshold q ≤ (d : ℝ) then S.maxFirstLevel * (d : ℝ) ^ (1 / min q 2) - 1
    else S.maxFirstLevel ^ 2 / 4 * (d : ℝ) ^ (2 / min q 2)
/-- Definitional unfolding of `varianceBoundCoeff`. -/
lemma varianceBoundCoeff_def (q : ℝ) : S.varianceBoundCoeff q =
      (S.maxLevelRatio - 1) ^ 2 / (4 * S.maxLevelRatio) +
        if S.dimThreshold q ≤ (d : ℝ) then S.maxFirstLevel * (d : ℝ) ^ (1 / min q 2) - 1
        else S.maxFirstLevel ^ 2 / 4 * (d : ℝ) ^ (2 / min q 2) := rfl

end LayerQuantScheme

/-- Upper-bin quadratic envelope inequality: for $0 < a \le u \le b$, $(b - u)(u - a) \le
\frac{(b / a - 1)^2}{4 (b / a)} u^2$. -/
theorem upper_bin_quadratic_envelope {a u b : ℝ} (ha : 0 < a) (hau : a ≤ u) (hub : u ≤ b) :
    (b - u) * (u - a) ≤ ((b / a - 1) ^ 2 / (4 * (b / a))) * u ^ 2 := by
  have hb : 0 < b := lt_of_lt_of_le ha (le_trans hau hub)
  have hratio : (b / a - 1) ^ 2 / (4 * (b / a)) = (b - a) ^ 2 / (4 * a * b) := by
    field_simp [ha.ne', hb.ne']
  rw [hratio, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  linarith [sq_nonneg (2 * a * b - (a + b) * u)]
/-- Monotonicity of $r \mapsto \frac{(r - 1)^2}{4 r}$ on $[1, \infty)$. -/
theorem quadRatioCoeff_mono {r₁ r₂ : ℝ} (hr₁ : 1 ≤ r₁) (hle : r₁ ≤ r₂) :
    (r₁ - 1) ^ 2 / (4 * r₁) ≤ (r₂ - 1) ^ 2 / (4 * r₂) := by
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  have hprod : 0 ≤ 4 * (r₂ - r₁) * (r₁ * r₂ - 1) := mul_nonneg (by linarith) (by nlinarith)
  linarith
/-- Upper-bin single-coordinate quantization variance bound when $1 \le \tau^{m(i)}(u_i)$. -/
theorem coordQuantVar_le_of_one_le_binIndex {d M : ℕ} (S : LayerQuantScheme d M) {q : ℝ}
    (hq : 0 < q) (v : Fin d → ℝ) (i : Fin d)
    (hbin : 1 ≤ ((S.seq (S.layerOf i)).binIndex (normCoord q v i)).val) :
    coordQuantVar (S.seq (S.layerOf i)) (normCoord q v i) ≤
      ((S.maxLevelRatio - 1) ^ 2 / (4 * S.maxLevelRatio)) * (normCoord q v i) ^ 2 := by
  let L := S.seq (S.layerOf i)
  let u := normCoord q v i
  have hu0 : 0 ≤ u := normCoord_nonneg q v i
  have hu1 : u ≤ 1 := normCoord_le_one hq v i
  have henv := upper_bin_quadratic_envelope (L.level_castSucc_pos_of_one_le hbin)
    (L.level_binIndex_le hu0 hu1) (L.le_level_binIndex_succ hu0 hu1)
  have hmono := quadRatioCoeff_mono (L.one_lt_level_succ_div_castSucc hbin).le
    (S.level_succ_div_castSucc_le_maxLevelRatio (S.layerOf i) hbin)
  exact le_trans henv (mul_le_mul_of_nonneg_right hmono (sq_nonneg u))
private lemma rpow_le_rpow_of_exponent_ge_of_mem_Icc {t p q : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hp : 0 < p) (hpq : p ≤ q) : t ^ q ≤ t ^ p := by
  rcases eq_or_lt_of_le ht0 with rfl | ht_pos
  · simp [Real.zero_rpow hp.ne', Real.zero_rpow (lt_of_lt_of_le hp hpq).ne']
  · have hdecomp : q = p + (q - p) := by ring
    rw [hdecomp, Real.rpow_add ht_pos p (q - p)]
    have hdiff : t ^ (q - p) ≤ 1 := by
      simpa using Real.rpow_le_rpow ht0 ht1 (sub_nonneg.mpr hpq)
    exact mul_le_of_le_one_right (Real.rpow_nonneg ht0 p) hdiff
/-- Monotonicity of $\ell^p$ vector norms: for $0 < p \le q$ and $v \in \mathbb{R}^d$, $\|v\|_q
\le \|v\|_p$. -/
theorem vecLpNorm_le_vecLpNorm_of_le {d : ℕ} {p q : ℝ} (hp : 0 < p) (hpq : p ≤ q)
    (v : Fin d → ℝ) : vecLpNorm q v ≤ vecLpNorm p v := by
  have hq : 0 < q := lt_of_lt_of_le hp hpq
  by_cases h0 : vecLpNorm p v = 0
  · rw [(vecLpNorm_eq_zero_iff hp v).mp h0, vecLpNorm_zero hq, vecLpNorm_zero hp]
  · have hpos : 0 < vecLpNorm p v := lt_of_le_of_ne (vecLpNorm_nonneg p v) (Ne.symm h0)
    have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦
      rpow_le_rpow_of_exponent_ge_of_mem_Icc (div_nonneg (abs_nonneg (v i)) hpos.le)
        ((div_le_one hpos).mpr (abs_le_vecLpNorm hp v i)) hp hpq
    simp_rw [Real.div_rpow (abs_nonneg _) hpos.le, ← Finset.sum_div] at hsum
    rw [← vecLpNorm_rpow hp v, div_self (Real.rpow_pos_of_pos hpos p).ne',
      div_le_one (Real.rpow_pos_of_pos hpos q)] at hsum
    have hrpow := Real.rpow_le_rpow
      (Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (abs_nonneg _) q) hsum (one_div_pos.mpr hq).le
    rwa [← vecLpNorm_def, ← Real.rpow_mul hpos.le, mul_one_div_cancel hq.ne',
      Real.rpow_one] at hrpow
/-- Reverse $\ell^p$-$\ell^q$ vector norm comparison: for $0 < p \le q$ and $v \in \mathbb{R}^d$,
$\|v\|_p \le d^{1 / p - 1 / q} \|v\|_q$. -/
theorem vecLpNorm_le_card_rpow_mul_vecLpNorm {d : ℕ} {p q : ℝ} (hp : 0 < p) (hpq : p ≤ q)
    (v : Fin d → ℝ) : vecLpNorm p v ≤ (d : ℝ) ^ (1 / p - 1 / q) * vecLpNorm q v := by
  have hq : 0 < q := lt_of_lt_of_le hp hpq
  by_cases hd : d = 0
  · subst hd; rw [Subsingleton.elim v 0, vecLpNorm_zero hp, vecLpNorm_zero hq, mul_zero]
  · have hd_pos : 0 < (d : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd)
    by_cases h0 : vecLpNorm q v = 0
    · rw [(vecLpNorm_eq_zero_iff hq v).mp h0, vecLpNorm_zero hp, vecLpNorm_zero hq, mul_zero]
    · have hpos : 0 < vecLpNorm q v := lt_of_le_of_ne (vecLpNorm_nonneg q v) (Ne.symm h0)
      have hNq_pos : 0 < vecLpNorm q v ^ q := Real.rpow_pos_of_pos hpos q
      let r : ℝ := p / q
      have hr0 : 0 ≤ r := div_nonneg hp.le hq.le
      have hr1 : 0 ≤ 1 - r := sub_nonneg.mpr ((div_le_one hq).mpr hpq)
      let x : Fin d → ℝ := fun i ↦ (d : ℝ) * |v i| ^ q / vecLpNorm q v ^ q
      have hx_nonneg : ∀ i : Fin d, 0 ≤ x i := fun i ↦
        div_nonneg (mul_nonneg hd_pos.le (Real.rpow_nonneg (abs_nonneg _) q)) hNq_pos.le
      have h_amgm : ∀ i : Fin d, x i ^ r ≤ r * x i + (1 - r) := fun i ↦ by
        simpa using Real.geom_mean_le_arith_mean2_weighted hr0 hr1 (hx_nonneg i) zero_le_one
          (add_sub_cancel r 1)
      have hsum_x : (∑ i : Fin d, x i) = (d : ℝ) := by
        simp only [x, ← Finset.sum_div, ← Finset.mul_sum, ← vecLpNorm_rpow hq v]
        exact mul_div_cancel_right₀ (d : ℝ) hNq_pos.ne'
      have hsum_le : (∑ i : Fin d, x i ^ r) ≤ (d : ℝ) := by
        calc (∑ i : Fin d, x i ^ r)
            ≤ ∑ i : Fin d, (r * x i + (1 - r)) := Finset.sum_le_sum fun i _ ↦ h_amgm i
          _ = r * (∑ i : Fin d, x i) + (d : ℝ) * (1 - r) := by
              rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
                Fintype.card_fin, nsmul_eq_mul]
          _ = (d : ℝ) := by rw [hsum_x]; ring
      have hxr : ∀ i : Fin d, x i ^ r = ((d : ℝ) ^ r / vecLpNorm q v ^ p) * |v i| ^ p := by
        intro i; simp only [x, r]
        rw [Real.div_rpow (mul_nonneg hd_pos.le (Real.rpow_nonneg (abs_nonneg _) q)) hNq_pos.le,
          Real.mul_rpow hd_pos.le (Real.rpow_nonneg (abs_nonneg _) q),
          ← Real.rpow_mul (abs_nonneg _), ← Real.rpow_mul hpos.le, mul_div_cancel₀ p hq.ne']
        ring
      simp_rw [hxr, ← Finset.mul_sum] at hsum_le
      have hsum_p : (∑ i : Fin d, |v i| ^ p) ≤ (d : ℝ) ^ (1 - r) * vecLpNorm q v ^ p := by
        have hdr_pos : 0 < (d : ℝ) ^ r := Real.rpow_pos_of_pos hd_pos r
        have hNp_pos : 0 < vecLpNorm q v ^ p := Real.rpow_pos_of_pos hpos p
        have hmul := mul_le_mul_of_nonneg_left hsum_le (div_nonneg hNp_pos.le hdr_pos.le)
        have hlhs : (vecLpNorm q v ^ p / (d : ℝ) ^ r) *
            ((d : ℝ) ^ r / vecLpNorm q v ^ p * ∑ i : Fin d, |v i| ^ p) =
            ∑ i : Fin d, |v i| ^ p := by field_simp [hdr_pos.ne', hNp_pos.ne']
        have hd_split : (d : ℝ) ^ (1 - r) * (d : ℝ) ^ r = (d : ℝ) := by
          rw [← Real.rpow_add hd_pos (1 - r) r, sub_add_cancel, Real.rpow_one]
        have hrhs : (vecLpNorm q v ^ p / (d : ℝ) ^ r) * (d : ℝ) =
            (d : ℝ) ^ (1 - r) * vecLpNorm q v ^ p := by
          calc (vecLpNorm q v ^ p / (d : ℝ) ^ r) * (d : ℝ)
              = (vecLpNorm q v ^ p / (d : ℝ) ^ r) * ((d : ℝ) ^ (1 - r) * (d : ℝ) ^ r) := by
                rw [hd_split]
            _ = (d : ℝ) ^ (1 - r) * vecLpNorm q v ^ p := by field_simp [hdr_pos.ne']
        linarith
      have hrpow := Real.rpow_le_rpow
        (Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (abs_nonneg _) p)
        hsum_p (one_div_pos.mpr hp).le
      rw [← vecLpNorm_def,
        Real.mul_rpow (Real.rpow_nonneg hd_pos.le _) (Real.rpow_nonneg hpos.le p),
        ← Real.rpow_mul hd_pos.le, ← Real.rpow_mul hpos.le, mul_one_div_cancel hp.ne',
        Real.rpow_one] at hrpow
      have hexp : (1 - r) * (1 / p) = 1 / p - 1 / q := by
        simp only [r]; field_simp [hp.ne', hq.ne']
      rwa [hexp] at hrpow
/-- Unified $\ell^q$-to-$\ell^2$ vector norm bound: for $q > 0$, $\|v\|_q \le d^{1 / \min\{2, q\}
- 1 / 2} \|v\|_2$. -/
theorem vecLpNorm_le_card_rpow_min_two_mul_vecLpNorm_two {d : ℕ} {q : ℝ}
    (hq : 0 < q) (v : Fin d → ℝ) :
    vecLpNorm q v ≤ (d : ℝ) ^ (1 / min 2 q - 1 / 2) * vecLpNorm 2 v := by
  rcases le_total q 2 with hq2 | h2q
  · rw [min_eq_right hq2]; exact vecLpNorm_le_card_rpow_mul_vecLpNorm hq hq2 v
  · rw [min_eq_left h2q, sub_self, Real.rpow_zero, one_mul]
    exact vecLpNorm_le_vecLpNorm_of_le zero_lt_two h2q v
/-- Lower-bin envelope coefficient $K_p = \frac{1}{2 - p} \left(\frac{1 - p}{2 - p}\right)^{1 -
p}$. -/
@[expose] def kpCoeff (p : ℝ) : ℝ := (1 / (2 - p)) * ((1 - p) / (2 - p)) ^ (1 - p)
/-- Definitional unfolding of `kpCoeff`. -/
lemma kpCoeff_def (p : ℝ) : kpCoeff p = (1 / (2 - p)) * ((1 - p) / (2 - p)) ^ (1 - p) := rfl
/-- Positivity of $K_p$ for $p < 1$. -/
lemma kpCoeff_pos {p : ℝ} (hp1 : p < 1) : 0 < kpCoeff p :=
  mul_pos (one_div_pos.mpr (by linarith))
    (Real.rpow_pos_of_pos (div_pos (by linarith) (by linarith)) (1 - p))
/-- Algebraic equivalence of `kpCoeff p` with the reciprocal form $\frac{1/p}{2/p - 1}
\left(\frac{1/p - 1}{2/p - 1}\right)^{1 - p}$ for $p \ne 0$. -/
theorem kpCoeff_eq_inv_form {p : ℝ} (hp : p ≠ 0) :
    kpCoeff p = ((1 / p) / (2 / p - 1)) * ((1 / p - 1) / (2 / p - 1)) ^ (1 - p) := by
  have h1 : (1 / p) / (2 / p - 1) = 1 / (2 - p) := by field_simp [hp]
  have h2 : (1 / p - 1) / (2 / p - 1) = (1 - p) / (2 - p) := by field_simp [hp]
  rw [kpCoeff_def, h1, h2]
/-- Unit-interval lower-bin envelope inequality: for $p \in (0, 1)$ and $t \in [0, 1]$, $t (1 -
t) \le K_p t^p$. -/
theorem mul_one_sub_le_kpCoeff_mul_rpow {p t : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : t * (1 - t) ≤ kpCoeff p * t ^ p := by
  rcases eq_or_lt_of_le ht0 with rfl | ht_pos
  · simp [Real.zero_rpow hp0.ne']
  · rcases eq_or_lt_of_le ht1 with rfl | ht_lt1
    · simp [(kpCoeff_pos hp1).le]
    · have h2p : 0 < 2 - p := by linarith
      have h1p : 0 < 1 - p := by linarith
      let w₁ : ℝ := 1 / (2 - p)
      let w₂ : ℝ := (1 - p) / (2 - p)
      let x₁ : ℝ := (2 - p) * (1 - t)
      let x₂ : ℝ := ((2 - p) / (1 - p)) * t
      have hx₁ : 0 < x₁ := mul_pos h2p (by linarith)
      have hx₂ : 0 < x₂ := mul_pos (div_pos h2p h1p) ht_pos
      have hw_sum : w₁ + w₂ = 1 := by simp only [w₁, w₂]; field_simp [h2p.ne']; ring
      have hx_sum : w₁ * x₁ + w₂ * x₂ = 1 := by
        simp only [w₁, w₂, x₁, x₂]; field_simp [h2p.ne', h1p.ne']; ring
      have hamgm := Real.geom_mean_le_arith_mean2_weighted
        (div_nonneg zero_le_one h2p.le) (div_nonneg h1p.le h2p.le) hx₁.le hx₂.le hw_sum
      rw [hx_sum] at hamgm
      have hrpow := Real.rpow_le_rpow
        (mul_nonneg (Real.rpow_nonneg hx₁.le w₁) (Real.rpow_nonneg hx₂.le w₂)) hamgm h2p.le
      rw [Real.one_rpow,
        Real.mul_rpow (Real.rpow_nonneg hx₁.le w₁) (Real.rpow_nonneg hx₂.le w₂),
        ← Real.rpow_mul hx₁.le, ← Real.rpow_mul hx₂.le,
        one_div_mul_cancel h2p.ne', div_mul_cancel₀ (1 - p) h2p.ne', Real.rpow_one] at hrpow
      have hmul := mul_le_mul_of_nonneg_right hrpow
        (mul_pos (kpCoeff_pos hp1) (Real.rpow_pos_of_pos ht_pos p)).le
      rw [one_mul] at hmul
      have hprod_eq : x₁ * x₂ ^ (1 - p) * (kpCoeff p * t ^ p) = t * (1 - t) := by
        simp only [x₁, x₂, kpCoeff_def]; rw [Real.mul_rpow (div_nonneg h2p.le h1p.le) ht_pos.le]
        have hratio_cancel : ((2 - p) / (1 - p)) ^ (1 - p) * ((1 - p) / (2 - p)) ^ (1 - p) = 1 := by
          rw [← Real.mul_rpow (div_nonneg h2p.le h1p.le) (div_nonneg h1p.le h2p.le)]
          have hdiv_mul : ((2 - p) / (1 - p)) * ((1 - p) / (2 - p)) = 1 := by
            field_simp [h2p.ne', h1p.ne']
          rw [hdiv_mul, Real.one_rpow]
        have ht_cancel : t ^ (1 - p) * t ^ p = t := by
          rw [← Real.rpow_add ht_pos (1 - p) p, sub_add_cancel, Real.rpow_one]
        calc (2 - p) * (1 - t) * (((2 - p) / (1 - p)) ^ (1 - p) * t ^ (1 - p)) *
              (1 / (2 - p) * ((1 - p) / (2 - p)) ^ (1 - p) * t ^ p) = ((2 - p) * (1 / (2 - p))) *
                (((2 - p) / (1 - p)) ^ (1 - p) * ((1 - p) / (2 - p)) ^ (1 - p)) *
                (t ^ (1 - p) * t ^ p) * (1 - t) := by ring
          _ = 1 * 1 * t * (1 - t) := by rw [mul_one_div_cancel h2p.ne', hratio_cancel, ht_cancel]
          _ = t * (1 - t) := by ring
      linarith
/-- Lower-bin envelope inequality: for $p \in (0, 1)$, $\ell_1 > 0$, and $u \in [0, \ell_1]$, $u
(\ell_1 - u) \le K_p \ell_1^{2 - p} u^p$. -/
theorem mul_sub_le_kpCoeff_mul_rpow {p l₁ u : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hl₁ : 0 < l₁) (hu0 : 0 ≤ u) (hul₁ : u ≤ l₁) :
    u * (l₁ - u) ≤ kpCoeff p * l₁ ^ (2 - p) * u ^ p := by
  let t : ℝ := u / l₁
  have hunit := mul_one_sub_le_kpCoeff_mul_rpow hp0 hp1 (div_nonneg hu0 hl₁.le)
    ((div_le_one hl₁).mpr hul₁)
  have hmul := mul_le_mul_of_nonneg_left hunit (sq_nonneg l₁)
  have hlhs : l₁ ^ 2 * (t * (1 - t)) = u * (l₁ - u) := by simp only [t]; field_simp [hl₁.ne']
  have hrhs : l₁ ^ 2 * (kpCoeff p * t ^ p) = kpCoeff p * l₁ ^ (2 - p) * u ^ p := by
    simp only [t]; rw [Real.div_rpow hu0 hl₁.le]
    have hpow : l₁ ^ 2 = l₁ ^ (2 - p) * l₁ ^ p := by
      rw [← Real.rpow_add hl₁ (2 - p) p, sub_add_cancel, Real.rpow_two]
    rw [hpow]; field_simp [(Real.rpow_pos_of_pos hl₁ p).ne']
  linarith
/-- Lower-bin bound on `coordQuantVar` when $\tau(u_i) = 0$. -/
theorem coordQuantVar_le_kpCoeff_of_binIndex_eq_zero {d M : ℕ} (S : LayerQuantScheme d M)
    {p q : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hq : 0 < q) (v : Fin d → ℝ) (i : Fin d)
    (hbin : (S.seq (S.layerOf i)).binIndex (normCoord q v i) = 0) :
    coordQuantVar (S.seq (S.layerOf i)) (normCoord q v i) ≤
      kpCoeff p * S.maxFirstLevel ^ (2 - p) * (normCoord q v i) ^ p := by
  have hu0 : 0 ≤ normCoord q v i := normCoord_nonneg q v i
  have hu1 : normCoord q v i ≤ 1 := normCoord_le_one hq v i
  have hul₁ : normCoord q v i ≤ (S.seq (S.layerOf i)).firstLevel := by
    have h := (S.seq (S.layerOf i)).le_level_binIndex_succ hu0 hu1
    rwa [hbin, ← QuantLevelSeq.firstLevel_eq_level_zero_succ] at h
  have hvar : coordQuantVar (S.seq (S.layerOf i)) (normCoord q v i) =
      normCoord q v i * ((S.seq (S.layerOf i)).firstLevel - normCoord q v i) := by
    rw [coordQuantVar_def, hbin, ← QuantLevelSeq.firstLevel_eq_level_zero_succ]
    change ((S.seq (S.layerOf i)).firstLevel - normCoord q v i) *
      (normCoord q v i - (S.seq (S.layerOf i)).level 0) = _
    rw [(S.seq (S.layerOf i)).level_zero, sub_zero, mul_comm]
  rw [hvar]
  have h1 := mul_sub_le_kpCoeff_mul_rpow hp0 hp1 (S.seq (S.layerOf i)).firstLevel_pos hu0 hul₁
  have h2 : (S.seq (S.layerOf i)).firstLevel ^ (2 - p) ≤ S.maxFirstLevel ^ (2 - p) :=
    Real.rpow_le_rpow (S.seq (S.layerOf i)).firstLevel_pos.le
      (S.firstLevel_le_maxFirstLevel (S.layerOf i)) (by linarith)
  exact le_trans h1 (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left h2 (kpCoeff_pos hp1).le) (Real.rpow_nonneg hu0 p))
/-- Lower-bin uniform bound on `coordQuantVar` when $\tau(u_i) = 0$. -/
theorem coordQuantVar_le_quarter_sq_of_binIndex_eq_zero {d M : ℕ} (S : LayerQuantScheme d M)
    {q : ℝ} (v : Fin d → ℝ) (i : Fin d)
    (hbin : (S.seq (S.layerOf i)).binIndex (normCoord q v i) = 0) :
    coordQuantVar (S.seq (S.layerOf i)) (normCoord q v i) ≤ S.maxFirstLevel ^ 2 / 4 := by
  have hvar : coordQuantVar (S.seq (S.layerOf i)) (normCoord q v i) =
      ((S.seq (S.layerOf i)).firstLevel - normCoord q v i) * normCoord q v i := by
    rw [coordQuantVar_def, hbin, ← QuantLevelSeq.firstLevel_eq_level_zero_succ]
    change ((S.seq (S.layerOf i)).firstLevel - normCoord q v i) *
      (normCoord q v i - (S.seq (S.layerOf i)).level 0) = _
    rw [(S.seq (S.layerOf i)).level_zero, sub_zero]
  rw [hvar]
  have h1 : ((S.seq (S.layerOf i)).firstLevel - normCoord q v i) * normCoord q v i ≤
      (S.seq (S.layerOf i)).firstLevel ^ 2 / 4 := by
    linarith [sq_nonneg (normCoord q v i - (S.seq (S.layerOf i)).firstLevel / 2)]
  have hle := S.firstLevel_le_maxFirstLevel (S.layerOf i)
  have hpos := (S.seq (S.layerOf i)).firstLevel_pos.le; nlinarith
private lemma coordQuantVar_le_add_parametric {d M : ℕ} (S : LayerQuantScheme d M) {p q : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hq : 0 < q) (v : Fin d → ℝ) (i : Fin d) :
    coordQuantVar (S.seq (S.layerOf i)) (normCoord q v i) ≤
      ((S.maxLevelRatio - 1) ^ 2 / (4 * S.maxLevelRatio)) * (normCoord q v i) ^ 2 +
        kpCoeff p * S.maxFirstLevel ^ (2 - p) * (normCoord q v i) ^ p := by
  have h1 : 0 ≤ ((S.maxLevelRatio - 1) ^ 2 / (4 * S.maxLevelRatio)) * (normCoord q v i) ^ 2 :=
    mul_nonneg (div_nonneg (sq_nonneg _) (mul_pos zero_lt_four S.maxLevelRatio_pos).le)
      (sq_nonneg _)
  have h2 : 0 ≤ kpCoeff p * S.maxFirstLevel ^ (2 - p) * (normCoord q v i) ^ p :=
    mul_nonneg (mul_nonneg (kpCoeff_pos hp1).le (Real.rpow_nonneg S.maxFirstLevel_pos.le _))
      (Real.rpow_nonneg (normCoord_nonneg q v i) p)
  by_cases hbin0 : (S.seq (S.layerOf i)).binIndex (normCoord q v i) = 0
  · linarith [coordQuantVar_le_kpCoeff_of_binIndex_eq_zero S hp0 hp1 hq v i hbin0]
  · have hbin1 : 1 ≤ ((S.seq (S.layerOf i)).binIndex (normCoord q v i)).val :=
      Nat.pos_of_ne_zero fun hval ↦ hbin0 (Fin.ext hval)
    linarith [coordQuantVar_le_of_one_le_binIndex S hq v i hbin1]
private lemma coordQuantVar_le_add_quarter_sq {d M : ℕ} (S : LayerQuantScheme d M) {q : ℝ}
    (hq : 0 < q) (v : Fin d → ℝ) (i : Fin d) :
    coordQuantVar (S.seq (S.layerOf i)) (normCoord q v i) ≤
      ((S.maxLevelRatio - 1) ^ 2 / (4 * S.maxLevelRatio)) * (normCoord q v i) ^ 2 +
        S.maxFirstLevel ^ 2 / 4 := by
  have h1 : 0 ≤ ((S.maxLevelRatio - 1) ^ 2 / (4 * S.maxLevelRatio)) * (normCoord q v i) ^ 2 :=
    mul_nonneg (div_nonneg (sq_nonneg _) (mul_pos zero_lt_four S.maxLevelRatio_pos).le)
      (sq_nonneg _)
  have h2 : 0 ≤ S.maxFirstLevel ^ 2 / 4 := by positivity
  by_cases hbin0 : (S.seq (S.layerOf i)).binIndex (normCoord q v i) = 0
  · linarith [coordQuantVar_le_quarter_sq_of_binIndex_eq_zero S v i hbin0]
  · have hbin1 : 1 ≤ ((S.seq (S.layerOf i)).binIndex (normCoord q v i)).val :=
      Nat.pos_of_ne_zero fun hval ↦ hbin0 (Fin.ext hval)
    linarith [coordQuantVar_le_of_one_le_binIndex S hq v i hbin1]
private lemma vecLpNorm_sq_mul_sum_normCoord_sq {d : ℕ} {q : ℝ} (v : Fin d → ℝ)
    (hNq : vecLpNorm q v ≠ 0) :
    vecLpNorm q v ^ 2 * (∑ i : Fin d, (normCoord q v i) ^ 2) = ∑ i : Fin d, (v i) ^ 2 := by
  simp only [normCoord_apply, div_pow, ← Finset.sum_div, sq_abs]
  exact mul_div_cancel₀ _ (pow_ne_zero 2 hNq)
/-- Parametric layer-wise quantization variance bound: for any $p \in (0, 1)$ and $q \ge 1$,
$\mathbb{E}_{q_{\mathbb{L}^M}}[\|Q_{\mathbb{L}^M}(v) - v\|_2^2] \le (\frac{(\bar{\ell}^M -
1)^2}{4 \bar{\ell}^M} + K_p (\bar{\ell}_1^M)^{2 - p} d^{(2 - p) / \min\{2, q\}}) \|v\|_2^2$. -/
theorem layerQuantVariance_le_parametric {d M : ℕ} (S : LayerQuantScheme d M) {p q : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hq : 1 ≤ q) (v : Fin d → ℝ) : layerQuantVariance S q v ≤
      ((S.maxLevelRatio - 1) ^ 2 / (4 * S.maxLevelRatio) +
        kpCoeff p * S.maxFirstLevel ^ (2 - p) * (d : ℝ) ^ ((2 - p) / min 2 q)) *
        (∑ i : Fin d, (v i) ^ 2) := by
  have hq_pos : 0 < q := lt_of_lt_of_le zero_lt_one hq
  by_cases hd : d = 0
  · subst hd; simp [layerQuantVariance_eq_sum_univ]
  · have hd_rpos : 0 < (d : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd)
    by_cases hv0 : vecLpNorm q v = 0
    · rw [layerQuantVariance_eq_sum_univ, hv0, (vecLpNorm_eq_zero_iff hq_pos v).mp hv0]; simp
    · have hNq_pos : 0 < vecLpNorm q v := lt_of_le_of_ne (vecLpNorm_nonneg q v) (Ne.symm hv0)
      rw [layerQuantVariance_eq_sum_univ]
      have hsum_coord : (∑ i : Fin d, coordQuantVar (S.seq (S.layerOf i)) (normCoord q v i)) ≤
            ((S.maxLevelRatio - 1) ^ 2 / (4 * S.maxLevelRatio)) *
              (∑ i : Fin d, (normCoord q v i) ^ 2) +
            kpCoeff p * S.maxFirstLevel ^ (2 - p) * (∑ i : Fin d, (normCoord q v i) ^ p) := by
        calc (∑ i : Fin d, coordQuantVar (S.seq (S.layerOf i)) (normCoord q v i))
            ≤ ∑ i : Fin d,
                (((S.maxLevelRatio - 1) ^ 2 / (4 * S.maxLevelRatio)) * (normCoord q v i) ^ 2 +
                  kpCoeff p * S.maxFirstLevel ^ (2 - p) * (normCoord q v i) ^ p) :=
              Finset.sum_le_sum fun i _ ↦ coordQuantVar_le_add_parametric S hp0 hp1 hq_pos v i
          _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      have hsum_up : vecLpNorm q v ^ 2 * (∑ i : Fin d, (normCoord q v i) ^ p) =
            vecLpNorm q v ^ (2 - p) * vecLpNorm p v ^ p := by
        simp only [normCoord_apply]
        have hdiv : ∀ i : Fin d, (|v i| / vecLpNorm q v) ^ p = |v i| ^ p / vecLpNorm q v ^ p :=
          fun i ↦ Real.div_rpow (abs_nonneg _) hNq_pos.le p
        simp_rw [hdiv, ← Finset.sum_div, ← vecLpNorm_rpow hp0 v]
        have hpow : vecLpNorm q v ^ 2 = vecLpNorm q v ^ (2 - p) * vecLpNorm q v ^ p := by
          rw [← Real.rpow_add hNq_pos (2 - p) p, sub_add_cancel, Real.rpow_two]
        rw [hpow]; field_simp [(Real.rpow_pos_of_pos hNq_pos p).ne']
      have hnorm_p : vecLpNorm p v ^ p ≤ (d : ℝ) ^ (1 - p / 2) * vecLpNorm 2 v ^ p := by
        have hrpow := Real.rpow_le_rpow (vecLpNorm_nonneg p v)
          (vecLpNorm_le_card_rpow_mul_vecLpNorm hp0 (by linarith : p ≤ 2) v) hp0.le
        rw [Real.mul_rpow (Real.rpow_nonneg hd_rpos.le _) (vecLpNorm_nonneg 2 v),
          ← Real.rpow_mul hd_rpos.le] at hrpow
        have hexp : (1 / p - 1 / 2) * p = 1 - p / 2 := by field_simp [hp0.ne']
        rwa [hexp] at hrpow
      have hnorm_q : vecLpNorm q v ^ (2 - p) ≤
            (d : ℝ) ^ ((2 - p) / min 2 q - (1 - p / 2)) * vecLpNorm 2 v ^ (2 - p) := by
        have hrpow := Real.rpow_le_rpow (vecLpNorm_nonneg q v)
          (vecLpNorm_le_card_rpow_min_two_mul_vecLpNorm_two hq_pos v) (by linarith : 0 ≤ 2 - p)
        rw [Real.mul_rpow (Real.rpow_nonneg hd_rpos.le _) (vecLpNorm_nonneg 2 v),
          ← Real.rpow_mul hd_rpos.le] at hrpow
        have hexp : (1 / min 2 q - 1 / 2) * (2 - p) = (2 - p) / min 2 q - (1 - p / 2) := by ring
        rwa [hexp] at hrpow
      have hprod_norm : vecLpNorm q v ^ (2 - p) * vecLpNorm p v ^ p ≤
            (d : ℝ) ^ ((2 - p) / min 2 q) * (∑ i : Fin d, (v i) ^ 2) := by
        have hmul := mul_le_mul hnorm_q hnorm_p (Real.rpow_nonneg (vecLpNorm_nonneg p v) p)
          (mul_nonneg (Real.rpow_nonneg hd_rpos.le _) (Real.rpow_nonneg (vecLpNorm_nonneg 2 v) _))
        have hd_c : (d : ℝ) ^ ((2 - p) / min 2 q - (1 - p / 2)) * (d : ℝ) ^ (1 - p / 2) =
            (d : ℝ) ^ ((2 - p) / min 2 q) := by rw [← Real.rpow_add hd_rpos, sub_add_cancel]
        have hv2_c : vecLpNorm 2 v ^ (2 - p) * vecLpNorm 2 v ^ p = ∑ i : Fin d, (v i) ^ 2 := by
          rw [← Real.rpow_add' (vecLpNorm_nonneg 2 v) (by linarith), sub_add_cancel,
            Real.rpow_two, vecLpNorm_two_sq]
        have hrhs_eq : ((d : ℝ) ^ ((2 - p) / min 2 q - (1 - p / 2)) * vecLpNorm 2 v ^ (2 - p)) *
              ((d : ℝ) ^ (1 - p / 2) * vecLpNorm 2 v ^ p) =
            (d : ℝ) ^ ((2 - p) / min 2 q) * (∑ i : Fin d, (v i) ^ 2) := by
          calc _ = ((d : ℝ) ^ ((2 - p) / min 2 q - (1 - p / 2)) * (d : ℝ) ^ (1 - p / 2)) *
                (vecLpNorm 2 v ^ (2 - p) * vecLpNorm 2 v ^ p) := by ring
            _ = _ := by rw [hd_c, hv2_c]
        linarith
      have hstep1 := mul_le_mul_of_nonneg_left hsum_coord (sq_nonneg (vecLpNorm q v))
      have hstep2 : vecLpNorm q v ^ 2 * (((S.maxLevelRatio - 1) ^ 2 / (4 * S.maxLevelRatio)) *
              (∑ i : Fin d, (normCoord q v i) ^ 2) +
            kpCoeff p * S.maxFirstLevel ^ (2 - p) * (∑ i : Fin d, (normCoord q v i) ^ p)) =
          ((S.maxLevelRatio - 1) ^ 2 / (4 * S.maxLevelRatio)) *
            (vecLpNorm q v ^ 2 * ∑ i : Fin d, (normCoord q v i) ^ 2) +
          kpCoeff p * S.maxFirstLevel ^ (2 - p) *
            (vecLpNorm q v ^ 2 * ∑ i : Fin d, (normCoord q v i) ^ p) := by ring
      rw [hstep2, vecLpNorm_sq_mul_sum_normCoord_sq v hv0, hsum_up] at hstep1
      have hstep3 := mul_le_mul_of_nonneg_left hprod_norm
        (mul_nonneg (kpCoeff_pos hp1).le (Real.rpow_nonneg S.maxFirstLevel_pos.le (2 - p)))
      linarith
/-- Small-dimension ($d \le d_{th}$) quantization variance bound for $q \ge 1$. -/
theorem layerQuantVariance_le_quarter_sq_bound {d M : ℕ} (S : LayerQuantScheme d M) {q : ℝ}
    (hq : 1 ≤ q) (v : Fin d → ℝ) : layerQuantVariance S q v ≤
      ((S.maxLevelRatio - 1) ^ 2 / (4 * S.maxLevelRatio) +
        S.maxFirstLevel ^ 2 / 4 * (d : ℝ) ^ (2 / min q 2)) * (∑ i : Fin d, (v i) ^ 2) := by
  have hq_pos : 0 < q := lt_of_lt_of_le zero_lt_one hq
  by_cases hd : d = 0
  · subst hd; simp [layerQuantVariance_eq_sum_univ]
  · have hd_rpos : 0 < (d : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd)
    by_cases hv0 : vecLpNorm q v = 0
    · rw [layerQuantVariance_eq_sum_univ, hv0, (vecLpNorm_eq_zero_iff hq_pos v).mp hv0]; simp
    · rw [layerQuantVariance_eq_sum_univ]
      have hsum_coord : (∑ i : Fin d, coordQuantVar (S.seq (S.layerOf i)) (normCoord q v i)) ≤
            ((S.maxLevelRatio - 1) ^ 2 / (4 * S.maxLevelRatio)) *
              (∑ i : Fin d, (normCoord q v i) ^ 2) + (d : ℝ) * (S.maxFirstLevel ^ 2 / 4) := by
        calc (∑ i : Fin d, coordQuantVar (S.seq (S.layerOf i)) (normCoord q v i))
            ≤ ∑ i : Fin d,
                (((S.maxLevelRatio - 1) ^ 2 / (4 * S.maxLevelRatio)) * (normCoord q v i) ^ 2 +
                  S.maxFirstLevel ^ 2 / 4) :=
              Finset.sum_le_sum fun i _ ↦ coordQuantVar_le_add_quarter_sq S hq_pos v i
          _ = _ := by
              rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
                Fintype.card_fin, nsmul_eq_mul]
      have hnorm_q2 :
          vecLpNorm q v ^ 2 * (d : ℝ) ≤ (d : ℝ) ^ (2 / min q 2) * (∑ i : Fin d, (v i) ^ 2) := by
        have h1 := vecLpNorm_le_card_rpow_min_two_mul_vecLpNorm_two hq_pos v
        have hsq : vecLpNorm q v ^ 2 ≤ ((d : ℝ) ^ (1 / min 2 q - 1 / 2) * vecLpNorm 2 v) ^ 2 :=
          sq_le_sq.mpr (by
            rw [abs_of_nonneg (vecLpNorm_nonneg q v),
              abs_of_nonneg (mul_nonneg (Real.rpow_nonneg hd_rpos.le _) (vecLpNorm_nonneg 2 v))]
            exact h1)
        have hmul := mul_le_mul_of_nonneg_right hsq hd_rpos.le
        have hrhs : ((d : ℝ) ^ (1 / min 2 q - 1 / 2) * vecLpNorm 2 v) ^ 2 * (d : ℝ) =
              (d : ℝ) ^ (2 / min q 2) * (∑ i : Fin d, (v i) ^ 2) := by
          rw [mul_pow, ← Real.rpow_two ((d : ℝ) ^ _), ← Real.rpow_mul hd_rpos.le,
            vecLpNorm_two_sq, mul_right_comm, ← Real.rpow_add_one hd_rpos.ne', min_comm 2 q]
          have hexp : (1 / min q 2 - 1 / 2) * 2 + 1 = 2 / min q 2 := by ring
          rw [hexp]
        linarith
      have hstep1 := mul_le_mul_of_nonneg_left hsum_coord (sq_nonneg (vecLpNorm q v))
      have hstep2 : vecLpNorm q v ^ 2 * (((S.maxLevelRatio - 1) ^ 2 / (4 * S.maxLevelRatio)) *
              (∑ i : Fin d, (normCoord q v i) ^ 2) + (d : ℝ) * (S.maxFirstLevel ^ 2 / 4)) =
          ((S.maxLevelRatio - 1) ^ 2 / (4 * S.maxLevelRatio)) *
            (vecLpNorm q v ^ 2 * ∑ i : Fin d, (normCoord q v i) ^ 2) +
          (S.maxFirstLevel ^ 2 / 4) * (vecLpNorm q v ^ 2 * (d : ℝ)) := by ring
      rw [hstep2, vecLpNorm_sq_mul_sum_normCoord_sq v hv0] at hstep1
      have hstep3 := mul_le_mul_of_nonneg_left hnorm_q2
        (by positivity : 0 ≤ S.maxFirstLevel ^ 2 / 4)
      linarith
/-- Characterization of $d_{th} \le d$ as $\bar{\ell}_1^M d^{1 / \min\{q, 2\}} \ge 2$. -/
lemma dimThreshold_le_iff_two_le {d M : ℕ} (S : LayerQuantScheme d M) (hd : 0 < d) {q : ℝ}
    (hq : 1 ≤ q) : S.dimThreshold q ≤ (d : ℝ) ↔ 2 ≤ S.maxFirstLevel * (d : ℝ) ^ (1 / min q 2) := by
  have hd_pos : 0 < (d : ℝ) := Nat.cast_pos.mpr hd
  have hmin_pos : 0 < min 2 q := lt_min zero_lt_two (lt_of_lt_of_le zero_lt_one hq)
  have hl1_pos : 0 < S.maxFirstLevel := S.maxFirstLevel_pos
  have h2l1_pos : 0 < 2 / S.maxFirstLevel := div_pos zero_lt_two hl1_pos
  rw [LayerQuantScheme.dimThreshold, min_comm q 2]
  constructor
  · intro h
    have hrpow := Real.rpow_le_rpow (Real.rpow_nonneg h2l1_pos.le _) h (one_div_pos.mpr hmin_pos).le
    rwa [← Real.rpow_mul h2l1_pos.le, mul_one_div_cancel hmin_pos.ne', Real.rpow_one,
      div_le_iff₀' hl1_pos] at hrpow
  · intro h
    rw [← div_le_iff₀' hl1_pos] at h
    have hrpow := Real.rpow_le_rpow h2l1_pos.le h hmin_pos.le
    rwa [← Real.rpow_mul hd_pos.le, one_div_mul_cancel hmin_pos.ne', Real.rpow_one] at hrpow
/-- Nonnegativity of `varianceBoundCoeff` when $d > 0$ and $q \ge 1$. -/
lemma LayerQuantScheme.varianceBoundCoeff_nonneg {d M : ℕ} (S : LayerQuantScheme d M) (hd : 0 < d)
    {q : ℝ} (hq : 1 ≤ q) : 0 ≤ S.varianceBoundCoeff q := by
  rw [LayerQuantScheme.varianceBoundCoeff_def]
  have h1 : 0 ≤ (S.maxLevelRatio - 1) ^ 2 / (4 * S.maxLevelRatio) :=
    div_nonneg (sq_nonneg _) (mul_pos zero_lt_four S.maxLevelRatio_pos).le
  split_ifs with hth
  · linarith [(dimThreshold_le_iff_two_le S hd hq).mp hth]
  · have h2 : 0 ≤ S.maxFirstLevel ^ 2 / 4 * (d : ℝ) ^ (2 / min q 2) :=
      mul_nonneg (by positivity) (Real.rpow_nonneg (Nat.cast_nonneg d) _)
    linarith
/-- Layer-wise quantization variance bound: for $q \ge 1$ and $v \in \mathbb{R}^d$,
$\mathbb{E}_{q_{\mathbb{L}^M}}[\|Q_{\mathbb{L}^M}(v) - v\|_2^2] \le \varepsilon_Q \|v\|_2^2$. -/
theorem layerQuantVariance_le_varianceBoundCoeff {d M : ℕ} (S : LayerQuantScheme d M)
    {q : ℝ} (hq : 1 ≤ q) (v : Fin d → ℝ) :
    layerQuantVariance S q v ≤ S.varianceBoundCoeff q * (∑ i : Fin d, (v i) ^ 2) := by
  by_cases hd : d = 0
  · subst hd; simp [layerQuantVariance_eq_sum_univ]
  · have hd_pos : 0 < d := Nat.pos_of_ne_zero hd
    have hd_rpos : 0 < (d : ℝ) := Nat.cast_pos.mpr hd_pos
    rw [LayerQuantScheme.varianceBoundCoeff_def]; split_ifs with hth
    · have hυ : 2 ≤ S.maxFirstLevel * (d : ℝ) ^ (1 / min q 2) :=
        (dimThreshold_le_iff_two_le S hd_pos hq).mp hth
      set υ : ℝ := S.maxFirstLevel * (d : ℝ) ^ (1 / min q 2)
      rcases eq_or_lt_of_le hυ with hυ_eq | hυ_gt
      · have hq_bound := layerQuantVariance_le_quarter_sq_bound S hq v
        have hυ2 : S.maxFirstLevel ^ 2 / 4 * (d : ℝ) ^ (2 / min q 2) = υ - 1 := by
          have hpow : (d : ℝ) ^ (2 / min q 2) = ((d : ℝ) ^ (1 / min q 2)) ^ 2 := by
            rw [← Real.rpow_two ((d : ℝ) ^ _), ← Real.rpow_mul hd_rpos.le]; ring_nf
          have hrew : S.maxFirstLevel ^ 2 / 4 * (d : ℝ) ^ (2 / min q 2) = υ ^ 2 / 4 := by
            simp only [υ, hpow]; ring
          have hυ_val : υ = 2 := hυ_eq.symm; rw [hrew, hυ_val]; norm_num
        rwa [hυ2] at hq_bound
      · let pStar : ℝ := (υ - 2) / (υ - 1)
        have hυ1_pos : 0 < υ - 1 := by linarith
        have hp0 : 0 < pStar := div_pos (by linarith) hυ1_pos
        have hp1 : pStar < 1 := (div_lt_one hυ1_pos).mpr (by linarith)
        have hparam := layerQuantVariance_le_parametric S hp0 hp1 hq v
        have h1p : 1 - pStar = 1 / (υ - 1) := by
          simp only [pStar]; field_simp [hυ1_pos.ne']; ring
        have h2p : 2 - pStar = υ / (υ - 1) := by
          simp only [pStar]; field_simp [hυ1_pos.ne']; ring
        have hυ_pos : 0 < υ := by linarith
        have hkp_eval : kpCoeff pStar * S.maxFirstLevel ^ (2 - pStar) *
              (d : ℝ) ^ ((2 - pStar) / min 2 q) = υ - 1 := by
          have hυ_rpow : S.maxFirstLevel ^ (2 - pStar) * (d : ℝ) ^ ((2 - pStar) / min 2 q) =
                υ ^ (2 - pStar) := by
            simp only [υ]; rw [Real.mul_rpow S.maxFirstLevel_pos.le (Real.rpow_nonneg hd_rpos.le _),
              ← Real.rpow_mul hd_rpos.le, min_comm 2 q]
            have hexp : 1 / min q 2 * (2 - pStar) = (2 - pStar) / min q 2 := by ring
            rw [hexp]
          rw [mul_assoc, hυ_rpow, kpCoeff_def]
          have hdiv1 : 1 / (2 - pStar) = (υ - 1) / υ := by rw [h2p, one_div_div]
          have hdiv2 : (1 - pStar) / (2 - pStar) = 1 / υ := by
            rw [h1p, h2p]; field_simp [hυ1_pos.ne', hυ_pos.ne']
          have hpow_split : υ ^ (2 - pStar) = υ * υ ^ (1 - pStar) := by
            have h21 : 2 - pStar = 1 + (1 - pStar) := by ring
            rw [h21, Real.rpow_add hυ_pos 1 (1 - pStar), Real.rpow_one]
          rw [hdiv1, hdiv2, hpow_split]
          have hcancel : (1 / υ) ^ (1 - pStar) * υ ^ (1 - pStar) = 1 := by
            rw [← Real.mul_rpow (one_div_nonneg.mpr hυ_pos.le) hυ_pos.le,
              one_div_mul_cancel hυ_pos.ne', Real.one_rpow]
          calc (υ - 1) / υ * (1 / υ) ^ (1 - pStar) * (υ * υ ^ (1 - pStar))
              = ((υ - 1) / υ * υ) * ((1 / υ) ^ (1 - pStar) * υ ^ (1 - pStar)) := by ring
            _ = (υ - 1) * 1 := by rw [div_mul_cancel₀ _ hυ_pos.ne', hcancel]
            _ = υ - 1 := mul_one _
        rwa [hkp_eval] at hparam
    · exact layerQuantVariance_le_quarter_sq_bound S hq v
/-- Expectation form of the layer-wise quantization variance bound for $q \ge 1$. -/
theorem expected_sq_dist_layerQuantVec_le_varianceBoundCoeff {d M : ℕ}
    (S : LayerQuantScheme d M) {q : ℝ} (hq : 1 ≤ q) (v : Fin d → ℝ) : (∑ ε : Fin d → Bool,
      layerQuantProb S q v ε * (∑ i : Fin d, (layerQuantVec S q v ε i - v i) ^ 2)) ≤
    S.varianceBoundCoeff q * (∑ i : Fin d, (v i) ^ 2) := by
  rw [expected_sq_dist_layerQuantVec S (lt_of_lt_of_le zero_lt_one hq) v]
  exact layerQuantVariance_le_varianceBoundCoeff S hq v

end QuantizationVarianceBound

/-! ### 2. Unbiased Compression Under Absolute and Relative Noise -/

section CompressionUnderNoise

/-- Layer-wise random quantization $Q_{\mathbb{L}^M}(v, \varepsilon)$ on
$\mathrm{EuclideanSpace}\ \mathbb{R}\ (\mathrm{Fin}\ d)$. -/
@[expose] def layerQuantEuclidean {d M : ℕ} (S : LayerQuantScheme d M) (q : ℝ)
    (v : EuclideanSpace ℝ (Fin d)) (ε : Fin d → Bool) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (layerQuantVec S q v.ofLp ε)
/-- Coordinate evaluation of `layerQuantEuclidean`. -/
@[simp, grind =]
lemma layerQuantEuclidean_ofLp {d M : ℕ} (S : LayerQuantScheme d M) (q : ℝ)
    (v : EuclideanSpace ℝ (Fin d)) (ε : Fin d → Bool) (i : Fin d) :
    (layerQuantEuclidean S q v ε).ofLp i = layerQuantVec S q v.ofLp ε i := rfl

/-- Vector unbiasedness of `layerQuantEuclidean` on
$\mathrm{EuclideanSpace}\ \mathbb{R}\ (\mathrm{Fin}\ d)$ for $q > 0$. -/
theorem expected_layerQuantEuclidean {d M : ℕ} (S : LayerQuantScheme d M) {q : ℝ} (hq : 0 < q)
    (v : EuclideanSpace ℝ (Fin d)) :
    (∑ ε : Fin d → Bool, layerQuantProb S q v.ofLp ε • layerQuantEuclidean S q v ε) = v := by
  ext i
  have hsum : (∑ ε : Fin d → Bool,
      layerQuantProb S q v.ofLp ε • layerQuantEuclidean S q v ε).ofLp i =
      ∑ ε : Fin d → Bool, layerQuantProb S q v.ofLp ε * layerQuantVec S q v.ofLp ε i := by
    simp
  rw [hsum, expected_layerQuantVec S hq v.ofLp i]

/-- Pointwise Euclidean norm bound on `layerQuantEuclidean`: for every outcome $\varepsilon$,
$\|Q_{\mathbb{L}^M}(v, \varepsilon)\|_2 \le \sqrt{d} \|v\|_q$. -/
theorem norm_layerQuantEuclidean_le_sqrt_mul_vecLpNorm {d M : ℕ} (S : LayerQuantScheme d M)
    (q : ℝ) (v : EuclideanSpace ℝ (Fin d)) (ε : Fin d → Bool) :
    ‖layerQuantEuclidean S q v ε‖ ≤ Real.sqrt (d : ℝ) * vecLpNorm q v.ofLp := by
  have hsq : ‖layerQuantEuclidean S q v ε‖ ^ 2 ≤ (Real.sqrt (d : ℝ) * vecLpNorm q v.ofLp) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
    have hcoord : ∀ i : Fin d, ‖(layerQuantEuclidean S q v ε).ofLp i‖ ^ 2 ≤
        vecLpNorm q v.ofLp ^ 2 := by
      intro i
      rw [layerQuantEuclidean_ofLp, layerQuantVec_apply, Real.norm_eq_abs, sq_abs]
      have hqval_nonneg : 0 ≤ (S.seq (S.layerOf i)).quantVal (normCoord q v.ofLp i) (ε i) := by
        cases ε i <;> simp [(S.seq (S.layerOf i)).level_nonneg]
      have hqval_le : (S.seq (S.layerOf i)).quantVal (normCoord q v.ofLp i) (ε i) ≤ 1 := by
        cases ε i <;> simp [(S.seq (S.layerOf i)).level_le_one]
      have hsign_sq : signReal (v.ofLp i) ^ 2 ≤ 1 := by
        by_cases hpos : 0 < v.ofLp i
        · simp [signReal_def, hpos]
        · by_cases hneg : v.ofLp i < 0 <;> simp [signReal_def, hpos, hneg]
      have hqval_sq : (S.seq (S.layerOf i)).quantVal (normCoord q v.ofLp i) (ε i) ^ 2 ≤ 1 := by
        nlinarith
      calc (vecLpNorm q v.ofLp * signReal (v.ofLp i) *
              (S.seq (S.layerOf i)).quantVal (normCoord q v.ofLp i) (ε i)) ^ 2
          = vecLpNorm q v.ofLp ^ 2 * (signReal (v.ofLp i) ^ 2 *
              (S.seq (S.layerOf i)).quantVal (normCoord q v.ofLp i) (ε i) ^ 2) := by ring
        _ ≤ vecLpNorm q v.ofLp ^ 2 * 1 := by
            refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
            nlinarith [sq_nonneg (signReal (v.ofLp i)),
              sq_nonneg ((S.seq (S.layerOf i)).quantVal (normCoord q v.ofLp i) (ε i))]
        _ = vecLpNorm q v.ofLp ^ 2 := mul_one _
    calc (∑ i : Fin d, ‖(layerQuantEuclidean S q v ε).ofLp i‖ ^ 2)
        ≤ ∑ _ : Fin d, vecLpNorm q v.ofLp ^ 2 := Finset.sum_le_sum fun i _ ↦ hcoord i
      _ = (d : ℝ) * vecLpNorm q v.ofLp ^ 2 := by simp
  have hrhs_nn : 0 ≤ Real.sqrt (d : ℝ) * vecLpNorm q v.ofLp :=
    mul_nonneg (Real.sqrt_nonneg _) (vecLpNorm_nonneg q v.ofLp)
  nlinarith [norm_nonneg (layerQuantEuclidean S q v ε)]

/-- Uniform Euclidean norm bound on `layerQuantEuclidean` for $q \ge 1$:
$\|Q_{\mathbb{L}^M}(v, \varepsilon)\|_2 \le d \cdot \|v\|_2$ for every outcome $\varepsilon$. -/
theorem norm_layerQuantEuclidean_le {d M : ℕ} (S : LayerQuantScheme d M) {q : ℝ} (hq : 1 ≤ q)
    (v : EuclideanSpace ℝ (Fin d)) (ε : Fin d → Bool) :
    ‖layerQuantEuclidean S q v ε‖ ≤ (d : ℝ) * ‖v‖ := by
  rcases eq_or_lt_of_le (Nat.zero_le d) with rfl | hd
  · simp [Subsingleton.elim (layerQuantEuclidean S q v ε) 0]
  · have hv2 : vecLpNorm 2 v.ofLp = ‖v‖ := by
      rw [vecLpNorm_def, EuclideanSpace.norm_eq]
      have hsum : (∑ i : Fin d, |v.ofLp i| ^ (2 : ℝ)) = ∑ i : Fin d, ‖v.ofLp i‖ ^ 2 := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Real.norm_eq_abs, Real.rpow_two]
      rw [hsum, Real.sqrt_eq_rpow]
    have hl1 : vecLpNorm q v.ofLp ≤ vecLpNorm 1 v.ofLp :=
      vecLpNorm_le_vecLpNorm_of_le zero_lt_one hq v.ofLp
    have hl12 : vecLpNorm 1 v.ofLp ≤
        (d : ℝ) ^ (1 / (1 : ℝ) - 1 / (2 : ℝ)) * vecLpNorm 2 v.ofLp :=
      vecLpNorm_le_card_rpow_mul_vecLpNorm zero_lt_one (by norm_num) v.ofLp
    have hexp : (1 : ℝ) / 1 - 1 / 2 = 1 / 2 := by norm_num
    rw [hexp, ← Real.sqrt_eq_rpow, hv2] at hl12
    calc ‖layerQuantEuclidean S q v ε‖
        ≤ Real.sqrt (d : ℝ) * vecLpNorm q v.ofLp :=
          norm_layerQuantEuclidean_le_sqrt_mul_vecLpNorm S q v ε
      _ ≤ Real.sqrt (d : ℝ) * (Real.sqrt (d : ℝ) * ‖v‖) :=
          mul_le_mul_of_nonneg_left (le_trans hl1 hl12) (Real.sqrt_nonneg _)
      _ = (Real.sqrt (d : ℝ) ^ 2) * ‖v‖ := by ring
      _ = (d : ℝ) * ‖v‖ := by rw [Real.sq_sqrt (Nat.cast_nonneg d)]
/-- Squared Euclidean distance between `layerQuantEuclidean S q v ε` and $a$. -/
lemma norm_sq_layerQuantEuclidean_sub {d M : ℕ} (S : LayerQuantScheme d M) (q : ℝ)
    (v a : EuclideanSpace ℝ (Fin d)) (ε : Fin d → Bool) : ‖layerQuantEuclidean S q v ε - a‖ ^ 2 =
      ∑ i : Fin d, (layerQuantVec S q v.ofLp ε i - a.ofLp i) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs]
/-- Euclidean bias-variance decomposition for `layerQuantEuclidean` for $q > 0$. -/
theorem expected_norm_sq_layerQuantEuclidean_sub_operator {d M : ℕ} (S : LayerQuantScheme d M)
    {q : ℝ} (hq : 0 < q) (g a : EuclideanSpace ℝ (Fin d)) : (∑ ε : Fin d → Bool,
      layerQuantProb S q g.ofLp ε * ‖layerQuantEuclidean S q g ε - a‖ ^ 2) =
    layerQuantVariance S q g.ofLp + ‖g - a‖ ^ 2 := by
  simp_rw [norm_sq_layerQuantEuclidean_sub,
    expected_sq_dist_layerQuantVec_sub_operator S hq g.ofLp a.ofLp]
  congr 1; rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs]
/-- Pointwise upper bound on the conditional quantization error
$\mathbb{E}_{q_{\mathbb{L}^M}}[\|Q_{\mathbb{L}^M}(g) - a\|_2^2] \le \varepsilon_Q \|g\|_2^2 + \|g
- a\|_2^2$ for $q \ge 1$. -/
theorem expected_norm_sq_layerQuantEuclidean_sub_le {d M : ℕ} (S : LayerQuantScheme d M)
    {q : ℝ} (hq : 1 ≤ q) (g a : EuclideanSpace ℝ (Fin d)) : (∑ ε : Fin d → Bool,
      layerQuantProb S q g.ofLp ε * ‖layerQuantEuclidean S q g ε - a‖ ^ 2) ≤
    S.varianceBoundCoeff q * ‖g‖ ^ 2 + ‖g - a‖ ^ 2 := by
  rw [expected_norm_sq_layerQuantEuclidean_sub_operator S (lt_of_lt_of_le zero_lt_one hq) g a]
  have hnorm : (∑ i : Fin d, (g.ofLp i) ^ 2) = ‖g‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs]
  have hvar := layerQuantVariance_le_varianceBoundCoeff S hq g.ofLp; rw [hnorm] at hvar; linarith
variable {E : Type*} [NormedAddCommGroup E]
/-- Squared operator norm growth bound under $L$-Lipschitz continuity: if $A$ is $L$-Lipschitz
and $\|X_1 - x\|^2 \le D^2$, then $\|A(x)\|^2 \le 2 L^2 D^2 + 2 \|A(X_1)\|^2$. -/
theorem IsLipschitzOperator.norm_sq_le_two_mul_add_two_mul {L D : ℝ} {A : E → E}
    (hL : IsLipschitzOperator L A) {X₁ x : E} (hD : ‖X₁ - x‖ ^ 2 ≤ D ^ 2) :
    ‖A x‖ ^ 2 ≤ 2 * L ^ 2 * D ^ 2 + 2 * ‖A X₁‖ ^ 2 := by
  have htri : ‖A x‖ ≤ ‖A X₁ - A x‖ + ‖A X₁‖ := by
    calc ‖A x‖ = ‖A X₁ - (A X₁ - A x)‖ := by rw [sub_sub_cancel]
      _ ≤ ‖A X₁‖ + ‖A X₁ - A x‖ := _root_.norm_sub_le (A X₁) (A X₁ - A x)
      _ = ‖A X₁ - A x‖ + ‖A X₁‖ := add_comm _ _
  have hsq1 : ‖A x‖ ^ 2 ≤ (‖A X₁ - A x‖ + ‖A X₁‖) ^ 2 := sq_le_sq.mpr (by
      rw [abs_of_nonneg (norm_nonneg _),
        abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
      exact htri)
  have hsq2 : (‖A X₁ - A x‖ + ‖A X₁‖) ^ 2 ≤ 2 * ‖A X₁ - A x‖ ^ 2 + 2 * ‖A X₁‖ ^ 2 := by
    linarith [sq_nonneg (‖A X₁ - A x‖ - ‖A X₁‖)]
  have hlip : ‖A X₁ - A x‖ ^ 2 ≤ L ^ 2 * D ^ 2 :=
    le_trans (hL.norm_sub_sq_le X₁ x) (mul_le_mul_of_nonneg_left hD (sq_nonneg L))
  linarith

section InnerCompression

variable [InnerProductSpace ℝ E] [CompleteSpace E]
omit [CompleteSpace E] in
private lemma expected_compression_error_le_integral {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {A : E → E} {U : E → Ω → E} {x : E}
    (hint : Integrable (U x) μ) (hint_sq : Integrable (fun ω ↦ ‖U x ω‖ ^ 2) μ)
    {εQ : ℝ} {errQ : Ω → ℝ} (herr_nonneg : ∀ ω : Ω, 0 ≤ errQ ω)
    (herr_le : ∀ ω : Ω, errQ ω ≤ εQ * ‖stochasticDualVector A U x ω‖ ^ 2 + ‖U x ω‖ ^ 2) :
    (∫ ω, errQ ω ∂μ) ≤ εQ * (∫ ω, ‖stochasticDualVector A U x ω‖ ^ 2 ∂μ) + ∫ ω, ‖U x ω‖ ^ 2 ∂μ := by
  have hint_inner : Integrable (fun ω ↦ ⟪A x, U x ω⟫) μ := (innerSL ℝ (A x)).integrable_comp hint
  have hint_g : Integrable (fun ω ↦ ‖stochasticDualVector A U x ω‖ ^ 2) μ := by
    have hdecomp : (fun ω ↦ ‖stochasticDualVector A U x ω‖ ^ 2) =
        fun ω ↦ (‖A x‖ ^ 2 + 2 * ⟪A x, U x ω⟫) + ‖U x ω‖ ^ 2 := by
      ext ω; simp only [stochasticDualVector_apply, norm_add_sq_real]
    rw [hdecomp]; exact ((integrable_const _).add (hint_inner.const_mul 2)).add hint_sq
  have hint_rhs : Integrable (fun ω ↦ εQ * ‖stochasticDualVector A U x ω‖ ^ 2 + ‖U x ω‖ ^ 2) μ :=
    (hint_g.const_mul εQ).add hint_sq
  have hmono := integral_mono_of_nonneg (Filter.Eventually.of_forall herr_nonneg) hint_rhs
    (Filter.Eventually.of_forall herr_le)
  rwa [integral_add (hint_g.const_mul εQ) hint_sq, integral_const_mul] at hmono
/-- Unbiased compression variance bound under absolute noise, local form. -/
theorem IsAbsoluteNoise.expected_compression_error_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {U : E → Ω → E} {σ : ℝ}
    (h : IsAbsoluteNoise μ U σ) (A : E → E) (x : E) {εQ : ℝ} (hεQ : 0 ≤ εQ)
    {errQ : Ω → ℝ} (herr_nonneg : ∀ ω : Ω, 0 ≤ errQ ω) (herr_le : ∀ ω : Ω,
      errQ ω ≤ εQ * ‖stochasticDualVector A U x ω‖ ^ 2 + ‖U x ω‖ ^ 2) :
    (∫ ω, errQ ω ∂μ) ≤ εQ * ‖A x‖ ^ 2 + (εQ + 1) * σ ^ 2 := by
  have hmono := expected_compression_error_le_integral (h.integrable x) (h.integrable_norm_sq x)
    herr_nonneg herr_le
  have hg_le := mul_le_mul_of_nonneg_left (h.expected_norm_sq_stochasticDualVector_le A x) hεQ
  have hu_le := h.variance_le x; linarith
/-- Unbiased compression variance bound under absolute noise and $L$-Lipschitz continuity on a
domain of radius $D$ around $X_1$. -/
theorem IsAbsoluteNoise.expected_compression_error_le_of_isLipschitzOperator {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {U : E → Ω → E} {σ L D : ℝ}
    (h : IsAbsoluteNoise μ U σ) {A : E → E} (hL : IsLipschitzOperator L A) {X₁ x : E}
    (hD : ‖X₁ - x‖ ^ 2 ≤ D ^ 2) {εQ : ℝ} (hεQ : 0 ≤ εQ) {errQ : Ω → ℝ}
    (herr_nonneg : ∀ ω : Ω, 0 ≤ errQ ω) (herr_le : ∀ ω : Ω,
      errQ ω ≤ εQ * ‖stochasticDualVector A U x ω‖ ^ 2 + ‖U x ω‖ ^ 2) :
    (∫ ω, errQ ω ∂μ) ≤ εQ * (2 * L ^ 2 * D ^ 2 + 2 * ‖A X₁‖ ^ 2 + σ ^ 2) + σ ^ 2 := by
  have h1 := h.expected_compression_error_le A x hεQ herr_nonneg herr_le
  have h2 := mul_le_mul_of_nonneg_left (hL.norm_sq_le_two_mul_add_two_mul hD) hεQ; linarith
/-- Unbiased compression variance bound under relative noise. -/
theorem IsRelativeNoise.expected_compression_error_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {A : E → E} {U : E → Ω → E} {σR : ℝ}
    (h : IsRelativeNoise μ A U σR) (x : E) {εQ : ℝ} (hεQ : 0 ≤ εQ)
    {errQ : Ω → ℝ} (herr_nonneg : ∀ ω : Ω, 0 ≤ errQ ω) (herr_le : ∀ ω : Ω,
      errQ ω ≤ εQ * ‖stochasticDualVector A U x ω‖ ^ 2 + ‖U x ω‖ ^ 2) :
    (∫ ω, errQ ω ∂μ) ≤ (εQ * σR + εQ + σR) * ‖A x‖ ^ 2 := by
  have hmono := expected_compression_error_le_integral (h.integrable x) (h.integrable_norm_sq x)
    herr_nonneg herr_le
  have hg_le := mul_le_mul_of_nonneg_left (h.expected_norm_sq_stochasticDualVector_le x) hεQ
  have hu_le := h.variance_le x; linarith

end InnerCompression

private lemma expected_norm_sq_layerQuantEuclidean_sub_nonneg {d M : ℕ} (S : LayerQuantScheme d M)
    {q : ℝ} (hq : 1 ≤ q) (g a : EuclideanSpace ℝ (Fin d)) : 0 ≤ ∑ ε : Fin d → Bool,
      layerQuantProb S q g.ofLp ε * ‖layerQuantEuclidean S q g ε - a‖ ^ 2 := by
  have hq_pos : 0 < q := lt_of_lt_of_le zero_lt_one hq
  rw [expected_norm_sq_layerQuantEuclidean_sub_operator S hq_pos g a]
  refine add_nonneg ?_ (sq_nonneg _)
  rw [layerQuantVariance_eq_sum_univ]; exact mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun i _ ↦
    coordQuantVar_nonneg _ (normCoord_nonneg q _ i) (normCoord_le_one hq_pos _ i))
/-- Specialization of the local absolute-noise compression bound to concrete layer-wise
quantization `layerQuantEuclidean` on $\mathrm{EuclideanSpace}\ \mathbb{R}\ (\mathrm{Fin}\ d)$. -/
theorem IsAbsoluteNoise.expected_layerQuantEuclidean_sub_operator_le {d M : ℕ} (hd : 0 < d)
    (S : LayerQuantScheme d M) {q : ℝ} (hq : 1 ≤ q) {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {U : EuclideanSpace ℝ (Fin d) → Ω → EuclideanSpace ℝ (Fin d)} {σ : ℝ}
    (h : IsAbsoluteNoise μ U σ) (A : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : (∫ ω, (∑ ε : Fin d → Bool,
        layerQuantProb S q (stochasticDualVector A U x ω).ofLp ε *
          ‖layerQuantEuclidean S q (stochasticDualVector A U x ω) ε - A x‖ ^ 2) ∂μ) ≤
    S.varianceBoundCoeff q * ‖A x‖ ^ 2 + (S.varianceBoundCoeff q + 1) * σ ^ 2 :=
  h.expected_compression_error_le A x (S.varianceBoundCoeff_nonneg hd hq)
    (fun ω ↦ expected_norm_sq_layerQuantEuclidean_sub_nonneg S hq _ _) (fun ω ↦ by
      simpa [stochasticDualVector_sub_operator] using
        expected_norm_sq_layerQuantEuclidean_sub_le S hq (stochasticDualVector A U x ω) (A x))
/-- Specialization of the Lipschitz absolute-noise compression bound to concrete layer-wise
quantization `layerQuantEuclidean` on $\mathrm{EuclideanSpace}\ \mathbb{R}\ (\mathrm{Fin}\ d)$. -/
theorem IsAbsoluteNoise.expected_layerQuantEuclidean_sub_le_of_lipschitz
    {d M : ℕ} (hd : 0 < d) (S : LayerQuantScheme d M) {q : ℝ} (hq : 1 ≤ q) {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {U : EuclideanSpace ℝ (Fin d) → Ω → EuclideanSpace ℝ (Fin d)} {σ L D : ℝ}
    (h : IsAbsoluteNoise μ U σ) {A : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hL : IsLipschitzOperator L A) {X₁ x : EuclideanSpace ℝ (Fin d)} (hD : ‖X₁ - x‖ ^ 2 ≤ D ^ 2) :
    (∫ ω, (∑ ε : Fin d → Bool, layerQuantProb S q (stochasticDualVector A U x ω).ofLp ε *
          ‖layerQuantEuclidean S q (stochasticDualVector A U x ω) ε - A x‖ ^ 2) ∂μ) ≤
    S.varianceBoundCoeff q * (2 * L ^ 2 * D ^ 2 + 2 * ‖A X₁‖ ^ 2 + σ ^ 2) + σ ^ 2 := by
  have h1 := h.expected_layerQuantEuclidean_sub_operator_le hd S hq A x
  have h2 := mul_le_mul_of_nonneg_left (hL.norm_sq_le_two_mul_add_two_mul hD)
    (S.varianceBoundCoeff_nonneg hd hq)
  linarith
/-- Specialization of the relative-noise compression bound to concrete layer-wise quantization
`layerQuantEuclidean` on $\mathrm{EuclideanSpace}\ \mathbb{R}\ (\mathrm{Fin}\ d)$. -/
theorem IsRelativeNoise.expected_layerQuantEuclidean_sub_operator_le {d M : ℕ} (hd : 0 < d)
    (S : LayerQuantScheme d M) {q : ℝ} (hq : 1 ≤ q) {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {A : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {U : EuclideanSpace ℝ (Fin d) → Ω → EuclideanSpace ℝ (Fin d)} {σR : ℝ}
    (h : IsRelativeNoise μ A U σR) (x : EuclideanSpace ℝ (Fin d)) : (∫ ω, (∑ ε : Fin d → Bool,
        layerQuantProb S q (stochasticDualVector A U x ω).ofLp ε *
          ‖layerQuantEuclidean S q (stochasticDualVector A U x ω) ε - A x‖ ^ 2) ∂μ) ≤
    (S.varianceBoundCoeff q * σR + S.varianceBoundCoeff q + σR) * ‖A x‖ ^ 2 :=
  h.expected_compression_error_le x (S.varianceBoundCoeff_nonneg hd hq)
    (fun ω ↦ expected_norm_sq_layerQuantEuclidean_sub_nonneg S hq _ _) (fun ω ↦ by
      simpa [stochasticDualVector_sub_operator] using
        expected_norm_sq_layerQuantEuclidean_sub_le S hq (stochasticDualVector A U x ω) (A x))

/-! ### 3. State-Independent Uniform Coin Realization of Layer-Wise Quantization -/

/-- Uniform probability measure on $(0, 1] \subset \mathbb{R}$. -/
@[expose] def unitIocMeasure : Measure ℝ := Measure.restrict volume (Set.Ioc (0 : ℝ) 1)

/-- `unitIocMeasure` is a probability measure. -/
scoped instance instIsProbabilityMeasureUnitIoc :
    IsProbabilityMeasure unitIocMeasure where
  measure_univ := by simp [unitIocMeasure, Real.volume_Ioc]

open scoped Papers.arxiv_2505_14371 in
private lemma integral_unitIocMeasure_decide {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (f : Bool → F) :
    (∫ u, f (decide (u ≤ p)) ∂unitIocMeasure) = p • f true + (1 - p) • f false := by
  have hrew : ∀ u : ℝ, f (decide (u ≤ p)) =
      (Set.Iic p).indicator (fun _ ↦ f true) u + (Set.Ioi p).indicator (fun _ ↦ f false) u := by
    intro u
    by_cases hu : u ≤ p
    · have hnot : u ∉ Set.Ioi p := not_lt.mpr hu
      simp [hu, hnot]
    · have hgt : u ∈ Set.Ioi p := not_le.mp hu
      simp [hu, hgt]
  have hint1 : Integrable ((Set.Iic p).indicator (fun _ : ℝ ↦ f true)) unitIocMeasure :=
    (integrable_const (f true)).indicator measurableSet_Iic
  have hint2 : Integrable ((Set.Ioi p).indicator (fun _ : ℝ ↦ f false)) unitIocMeasure :=
    (integrable_const (f false)).indicator measurableSet_Ioi
  simp_rw [hrew]
  rw [integral_add hint1 hint2, integral_indicator measurableSet_Iic,
    integral_indicator measurableSet_Ioi, setIntegral_const, setIntegral_const]
  have hm1 : unitIocMeasure.real (Set.Iic p) = p := by
    have hset : Set.Iic p ∩ Set.Ioc (0 : ℝ) 1 = Set.Ioc (0 : ℝ) p := by
      ext u; simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Ioc]
      exact ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h2, h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h2, h1, le_trans h2 hp1⟩⟩
    rw [Measure.real, unitIocMeasure, Measure.restrict_apply measurableSet_Iic, hset,
      Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal hp0]
  have hm2 : unitIocMeasure.real (Set.Ioi p) = 1 - p := by
    have hset : Set.Ioi p ∩ Set.Ioc (0 : ℝ) 1 = Set.Ioc p 1 := by
      ext u; simp only [Set.mem_inter_iff, Set.mem_Ioi, Set.mem_Ioc]
      exact ⟨fun ⟨h1, _, h3⟩ ↦ ⟨h1, h3⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, lt_of_le_of_lt hp0 h1, h2⟩⟩
    rw [Measure.real, unitIocMeasure, Measure.restrict_apply measurableSet_Ioi, hset,
      Real.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.mpr hp1)]
  rw [hm1, hm2]

/-- Iterated $d$-dimensional coin sample space $(0, 1]^d$ for independent coordinate rounding. -/
@[expose] def CoinSpace : ℕ → Type
  | 0 => PUnit
  | d + 1 => CoinSpace d × ℝ

/-- Product measurable space on `CoinSpace d`. -/
scoped instance instMeasurableSpaceCoinSpace :
    ∀ d : ℕ, MeasurableSpace (CoinSpace d)
  | 0 => inferInstanceAs (MeasurableSpace PUnit)
  | d + 1 => @Prod.instMeasurableSpace (CoinSpace d) ℝ (instMeasurableSpaceCoinSpace d) _

/-- Product uniform probability measure on `CoinSpace d`. -/
@[expose] def coinMeasure : ∀ d : ℕ, Measure (CoinSpace d)
  | 0 => Measure.dirac PUnit.unit
  | d + 1 => @Measure.prod (CoinSpace d) ℝ (instMeasurableSpaceCoinSpace d) _
      (coinMeasure d) unitIocMeasure

/-- `coinMeasure d` is a probability measure for every $d \in \mathbb{N}$. -/
scoped instance instIsProbabilityMeasureCoinMeasure :
    ∀ d : ℕ, IsProbabilityMeasure (coinMeasure d)
  | 0 => inferInstanceAs (IsProbabilityMeasure (Measure.dirac PUnit.unit))
  | d + 1 => @Measure.prod.instIsProbabilityMeasure (CoinSpace d) ℝ
      (instMeasurableSpaceCoinSpace d) _ (coinMeasure d) unitIocMeasure
      (instIsProbabilityMeasureCoinMeasure d) instIsProbabilityMeasureUnitIoc

open scoped Papers.arxiv_2505_14371

/-- Threshold rounding map converting $p \in [0, 1]^d$ and $\theta \in \mathrm{CoinSpace}\ d$ into
$\varepsilon \in \mathrm{Fin}\ d \to \mathrm{Bool}$. -/
@[expose] def coinBits : ∀ {d : ℕ}, (Fin d → ℝ) → CoinSpace d → (Fin d → Bool)
  | 0, _, _ => Fin.elim0
  | d + 1, p, θ => Fin.snoc (α := fun _ : Fin (d + 1) ↦ Bool)
      (coinBits (Fin.init p) θ.1) (decide (θ.2 ≤ p (Fin.last d)))

private lemma measurable_coinBits_joint :
    ∀ {d : ℕ} {X : Type*} [MeasurableSpace X] {p : X → Fin d → ℝ}
      (_hp : ∀ i : Fin d, Measurable fun x ↦ p x i),
      Measurable (fun xθ : X × CoinSpace d ↦ coinBits (p xθ.1) xθ.2)
  | 0, _, _, _, _ => measurable_of_subsingleton_codomain _
  | d + 1, X, _, p, hp => by
      have ih := measurable_coinBits_joint (d := d) (X := X) (p := fun x ↦ Fin.init (p x))
        (fun i ↦ hp i.castSucc)
      have h1 : Measurable (fun xθ : X × (CoinSpace d × ℝ) ↦
          coinBits (Fin.init (p xθ.1)) xθ.2.1) :=
        ih.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
      have hlast : Measurable (fun xθ : X × (CoinSpace d × ℝ) ↦
          decide (xθ.2.2 ≤ p xθ.1 (Fin.last d))) := by
        have hdec : (fun xθ : X × (CoinSpace d × ℝ) ↦ decide (xθ.2.2 ≤ p xθ.1 (Fin.last d))) =
            fun xθ ↦ if xθ.2.2 ≤ p xθ.1 (Fin.last d) then true else false := by
          ext xθ; by_cases h : xθ.2.2 ≤ p xθ.1 (Fin.last d) <;> simp [h]
        rw [hdec]
        have hset : MeasurableSet {xθ : X × (CoinSpace d × ℝ) | xθ.2.2 ≤ p xθ.1 (Fin.last d)} :=
          measurableSet_le (measurable_snd.comp measurable_snd)
            ((hp (Fin.last d)).comp measurable_fst)
        exact Measurable.ite hset measurable_const measurable_const
      have hsnoc : Measurable (fun qb : (Fin d → Bool) × Bool ↦
          Fin.snoc (α := fun _ : Fin (d + 1) ↦ Bool) qb.1 qb.2) :=
        measurable_of_countable _
      exact hsnoc.comp (h1.prodMk hlast)

private lemma integrable_comp_coinBits {d : ℕ} {F : Type*} [NormedAddCommGroup F]
    (p : Fin d → ℝ) (f : (Fin d → Bool) → F) :
    Integrable (fun θ : CoinSpace d ↦ f (coinBits p θ)) (coinMeasure d) := by
  have hmeas : Measurable (fun θ : CoinSpace d ↦ coinBits p θ) := by
    have h := measurable_coinBits_joint (d := d) (X := PUnit.{1}) (p := fun _ ↦ p)
      (fun _ ↦ measurable_const)
    have hprod : Measurable (fun θ : CoinSpace d ↦ (PUnit.unit, θ)) :=
      (measurable_const : Measurable fun _ : CoinSpace d ↦ PUnit.unit).prodMk measurable_id
    exact h.comp hprod
  have hf_meas : AEStronglyMeasurable (fun θ : CoinSpace d ↦ f (coinBits p θ)) (coinMeasure d) := by
    refine (SimpleFunc.aestronglyMeasurable
      { toFun := fun θ ↦ f (coinBits p θ)
        measurableSet_fiber' := fun y ↦ ?_
        finite_range' := (Set.finite_range f).subset (Set.range_comp_subset_range _ f) })
    have hsub : (fun θ : CoinSpace d ↦ f (coinBits p θ)) ⁻¹' {y} =
        coinBits p ⁻¹' (f ⁻¹' {y}) := rfl
    rw [hsub]
    exact hmeas (DiscreteMeasurableSpace.forall_measurableSet _)
  let C : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun ε : Fin d → Bool ↦ ‖f ε‖)
  exact Integrable.of_bound hf_meas C (Filter.Eventually.of_forall fun θ ↦
    Finset.le_sup' (fun ε : Fin d → Bool ↦ ‖f ε‖) (Finset.mem_univ (coinBits p θ)))

private lemma integral_coinMeasure_coinBits :
    ∀ {d : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
      {p : Fin d → ℝ} (_hp0 : ∀ i : Fin d, 0 ≤ p i) (_hp1 : ∀ i : Fin d, p i ≤ 1)
      (f : (Fin d → Bool) → F),
      (∫ θ, f (coinBits p θ) ∂coinMeasure d) =
        ∑ ε : Fin d → Bool, (∏ i : Fin d, if ε i then p i else 1 - p i) • f ε
  | 0, F, _, _, _, p, _, _, f => by
      change (∫ _ : PUnit, f Fin.elim0 ∂Measure.dirac PUnit.unit) = _
      rw [integral_dirac]
      have huniv : (Finset.univ : Finset (Fin 0 → Bool)) = {Fin.elim0} := by
        ext ε
        simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
        exact Subsingleton.elim ε Fin.elim0
      rw [huniv, Finset.sum_singleton, Finset.univ_eq_empty, Finset.prod_empty, one_smul]
  | d + 1, F, _, _, _, p, hp0, hp1, f => by
      have hint : Integrable (fun θ : CoinSpace d × ℝ ↦ f (coinBits p θ))
          ((coinMeasure d).prod unitIocMeasure) := integrable_comp_coinBits p f
      change (∫ θ : CoinSpace d × ℝ, f (coinBits p θ) ∂(coinMeasure d).prod unitIocMeasure) = _
      rw [integral_prod _ hint]
      dsimp only [coinBits]
      have hinner : ∀ θ₁ : CoinSpace d,
          (∫ u : ℝ, f (Fin.snoc (α := fun _ : Fin (d + 1) ↦ Bool)
              (coinBits (Fin.init p) θ₁) (decide (u ≤ p (Fin.last d))))
            ∂unitIocMeasure) =
          p (Fin.last d) • f (Fin.snoc (α := fun _ : Fin (d + 1) ↦ Bool)
              (coinBits (Fin.init p) θ₁) true) +
            (1 - p (Fin.last d)) • f (Fin.snoc (α := fun _ : Fin (d + 1) ↦ Bool)
              (coinBits (Fin.init p) θ₁) false) := fun θ₁ ↦
        integral_unitIocMeasure_decide (hp0 (Fin.last d)) (hp1 (Fin.last d))
          (fun b ↦ f (Fin.snoc (α := fun _ : Fin (d + 1) ↦ Bool) (coinBits (Fin.init p) θ₁) b))
      simp_rw [hinner]
      have ih := integral_coinMeasure_coinBits (d := d) (F := F) (p := Fin.init p)
        (fun i ↦ hp0 i.castSucc) (fun i ↦ hp1 i.castSucc)
        (fun ε₀ ↦ p (Fin.last d) • f (Fin.snoc (α := fun _ : Fin (d + 1) ↦ Bool) ε₀ true) +
          (1 - p (Fin.last d)) • f (Fin.snoc (α := fun _ : Fin (d + 1) ↦ Bool) ε₀ false))
      rw [ih]
      let e : Bool × (Fin d → Bool) ≃ (Fin (d + 1) → Bool) :=
        Fin.snocEquiv (fun _ : Fin (d + 1) ↦ Bool)
      rw [← e.sum_comp]
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      refine Finset.sum_congr rfl fun ε₀ _ ↦ ?_
      rw [Fintype.sum_bool, smul_add, smul_smul, smul_smul]
      congr 1 <;>
      · congr 1
        simp only [e, Fin.snocEquiv, Equiv.coe_fn_mk, Fin.prod_univ_castSucc, Fin.snoc_castSucc,
          Fin.snoc_last, Fin.init, ite_true, Bool.false_eq_true, ite_false]

private lemma measurable_binIndex {α : ℕ} (L : QuantLevelSeq α) : Measurable L.binIndex := by
  classical
  have hfilt : ∀ s : Finset (Fin (α + 1)),
      Measurable (fun u : ℝ ↦ s.filter fun j : Fin (α + 1) ↦ L.level j.castSucc ≤ u) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [measurable_const]
    | @insert j s hj ih =>
      have hrew : (fun u : ℝ ↦ (insert j s).filter fun k : Fin (α + 1) ↦ L.level k.castSucc ≤ u) =
          fun u : ℝ ↦ if L.level j.castSucc ≤ u then
            insert j (s.filter fun k : Fin (α + 1) ↦ L.level k.castSucc ≤ u)
          else s.filter fun k : Fin (α + 1) ↦ L.level k.castSucc ≤ u := by
        ext u; simp [Finset.filter_insert]
      rw [hrew]
      exact Measurable.ite (measurableSet_le measurable_const measurable_id)
        ((measurable_of_countable (insert j)).comp ih) ih
  let pickMax : Finset (Fin (α + 1)) → Fin (α + 1) :=
    fun T ↦ if hT : T.Nonempty then T.max' hT else 0
  have hmax : Measurable (fun u : ℝ ↦
      pickMax (Finset.univ.filter fun j : Fin (α + 1) ↦ L.level j.castSucc ≤ u)) :=
    (measurable_of_countable pickMax).comp (hfilt Finset.univ)
  have heq : L.binIndex = fun u : ℝ ↦ if 0 ≤ u ∧ u ≤ 1 then
      pickMax (Finset.univ.filter fun j : Fin (α + 1) ↦ L.level j.castSucc ≤ u) else 0 := by
    ext u
    by_cases hu : 0 ≤ u ∧ u ≤ 1
    · have hne : (Finset.univ.filter fun j : Fin (α + 1) ↦ L.level j.castSucc ≤ u).Nonempty :=
        ⟨0, by simp [L.level_zero, hu.1]⟩
      simp [QuantLevelSeq.binIndex_def, hu, pickMax, hne]
    · simp [QuantLevelSeq.binIndex_def, hu]
  rw [heq]
  exact Measurable.ite (measurableSet_Icc : MeasurableSet {u : ℝ | 0 ≤ u ∧ u ≤ 1})
    hmax measurable_const

private lemma measurable_relDist {α : ℕ} (L : QuantLevelSeq α) : Measurable L.relDist := by
  have h1 : Measurable (fun u : ℝ ↦ L.level (L.binIndex u).castSucc) :=
    (measurable_of_countable fun j : Fin (α + 1) ↦ L.level j.castSucc).comp (measurable_binIndex L)
  have h2 : Measurable (fun u : ℝ ↦ L.level (L.binIndex u).succ) :=
    (measurable_of_countable fun j : Fin (α + 1) ↦ L.level j.succ).comp (measurable_binIndex L)
  exact (measurable_id.sub h1).div (h2.sub h1)

private lemma measurable_signReal : Measurable signReal := by
  have hrew : signReal = fun r : ℝ ↦ if 0 < r then (1 : ℝ) else if r < 0 then -1 else 0 := rfl
  rw [hrew]
  exact Measurable.ite measurableSet_Ioi measurable_const
    (Measurable.ite measurableSet_Iio measurable_const measurable_const)

/-- State-independent random quantization realization $Q_{\mathbb{L}^M}(v; \theta)$ on
`CoinSpace d`. -/
@[expose] def quantSample {d M : ℕ} (S : LayerQuantScheme d M) (q : ℝ)
    (v : EuclideanSpace ℝ (Fin d)) (θ : CoinSpace d) : EuclideanSpace ℝ (Fin d) :=
  layerQuantEuclidean S q v
    (coinBits (fun i : Fin d ↦ (S.seq (S.layerOf i)).relDist (normCoord q v.ofLp i)) θ)

/-- Strong measurability of `(x, θ) ↦ quantSample S q (g x) θ` whenever `g` is
`StronglyMeasurable`. -/
theorem stronglyMeasurable_quantSample_comp {d M : ℕ} {X : Type*} [MeasurableSpace X]
    (S : LayerQuantScheme d M) (q : ℝ) {g : X → EuclideanSpace ℝ (Fin d)}
    (hg : StronglyMeasurable g) :
    StronglyMeasurable (fun xθ : X × CoinSpace d ↦ quantSample S q (g xθ.1) xθ.2) := by
  have hproj : ∀ j : Fin d, Measurable (fun x : X ↦ (g x).ofLp j) := fun j ↦
    ((EuclideanSpace.proj j).continuous.comp_stronglyMeasurable hg).measurable
  have hlp : Measurable (fun x : X ↦ vecLpNorm q (g x).ofLp) :=
    (Finset.measurable_sum Finset.univ fun j _ ↦
      (continuous_abs.measurable.comp (hproj j)).pow_const q).pow_const (1 / q)
  have hnorm_coord : ∀ i : Fin d, Measurable (fun x : X ↦ normCoord q (g x).ofLp i) :=
    fun i ↦ (continuous_abs.measurable.comp (hproj i)).div hlp
  have hbits : Measurable (fun xθ : X × CoinSpace d ↦
      coinBits (fun i : Fin d ↦ (S.seq (S.layerOf i)).relDist (normCoord q (g xθ.1).ofLp i))
        xθ.2) :=
    measurable_coinBits_joint fun i ↦
      (measurable_relDist (S.seq (S.layerOf i))).comp (hnorm_coord i)
  have hcoord : ∀ i : Fin d, Measurable (fun xθ : X × CoinSpace d ↦
      (quantSample S q (g xθ.1) xθ.2).ofLp i) := by
    intro i
    have hbit_i : Measurable (fun xθ : X × CoinSpace d ↦
        coinBits (fun k ↦ (S.seq (S.layerOf k)).relDist (normCoord q (g xθ.1).ofLp k))
          xθ.2 i) := (measurable_pi_apply i).comp hbits
    have hqv_true : Measurable (fun u : ℝ ↦ (S.seq (S.layerOf i)).quantVal u true) :=
      (measurable_of_countable fun j : Fin (S.numLevels (S.layerOf i) + 1) ↦
        (S.seq (S.layerOf i)).level j.succ).comp (measurable_binIndex (S.seq (S.layerOf i)))
    have hqv_false : Measurable (fun u : ℝ ↦ (S.seq (S.layerOf i)).quantVal u false) :=
      (measurable_of_countable fun j : Fin (S.numLevels (S.layerOf i) + 1) ↦
        (S.seq (S.layerOf i)).level j.castSucc).comp (measurable_binIndex (S.seq (S.layerOf i)))
    have hqv_joint : Measurable (fun xθ : X × CoinSpace d ↦
        (S.seq (S.layerOf i)).quantVal (normCoord q (g xθ.1).ofLp i)
          (coinBits (fun k ↦ (S.seq (S.layerOf k)).relDist (normCoord q (g xθ.1).ofLp k))
            xθ.2 i)) := by
      have hite : (fun xθ : X × CoinSpace d ↦
          (S.seq (S.layerOf i)).quantVal (normCoord q (g xθ.1).ofLp i)
            (coinBits (fun k ↦ (S.seq (S.layerOf k)).relDist (normCoord q (g xθ.1).ofLp k))
              xθ.2 i)) =
          fun xθ ↦ if coinBits
            (fun k ↦ (S.seq (S.layerOf k)).relDist (normCoord q (g xθ.1).ofLp k)) xθ.2 i = true
          then (S.seq (S.layerOf i)).quantVal (normCoord q (g xθ.1).ofLp i) true
          else (S.seq (S.layerOf i)).quantVal (normCoord q (g xθ.1).ofLp i) false := by
        ext xθ
        cases coinBits (fun k ↦ (S.seq (S.layerOf k)).relDist (normCoord q (g xθ.1).ofLp k))
          xθ.2 i <;> rfl
      rw [hite]
      exact Measurable.ite (hbit_i (measurableSet_singleton true))
        (hqv_true.comp ((hnorm_coord i).comp measurable_fst))
        (hqv_false.comp ((hnorm_coord i).comp measurable_fst))
    exact ((hlp.comp measurable_fst).mul
      ((measurable_signReal.comp (hproj i)).comp measurable_fst)).mul hqv_joint
  have hbasis : (fun xθ : X × CoinSpace d ↦ quantSample S q (g xθ.1) xθ.2) =
      ∑ i : Fin d, fun xθ : X × CoinSpace d ↦
        (quantSample S q (g xθ.1) xθ.2).ofLp i • EuclideanSpace.single i (1 : ℝ) := by
    ext xθ j
    simp [Finset.sum_apply, Pi.single_apply]
  rw [hbasis]
  exact Finset.stronglyMeasurable_sum Finset.univ fun i _ ↦
    (hcoord i).stronglyMeasurable.smul_const _

/-- Integrating any function of `quantSample S q v θ` over `coinMeasure d` coincides with the
finite `layerQuantProb` expectation over `ε : Fin d → Bool`. -/
theorem integral_coinMeasure_quantSample {d M : ℕ} {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] (S : LayerQuantScheme d M) {q : ℝ} (hq : 0 < q)
    (v : EuclideanSpace ℝ (Fin d)) (f : EuclideanSpace ℝ (Fin d) → F) :
    (∫ θ, f (quantSample S q v θ) ∂coinMeasure d) =
      ∑ ε : Fin d → Bool, layerQuantProb S q v.ofLp ε • f (layerQuantEuclidean S q v ε) := by
  let p : Fin d → ℝ := fun i ↦ (S.seq (S.layerOf i)).relDist (normCoord q v.ofLp i)
  have hp0 : ∀ i : Fin d, 0 ≤ p i := fun i ↦
    (S.seq (S.layerOf i)).relDist_nonneg (normCoord_nonneg q v.ofLp i)
      (normCoord_le_one hq v.ofLp i)
  have hp1 : ∀ i : Fin d, p i ≤ 1 := fun i ↦
    (S.seq (S.layerOf i)).relDist_le_one (normCoord_nonneg q v.ofLp i)
      (normCoord_le_one hq v.ofLp i)
  change (∫ θ, f (layerQuantEuclidean S q v (coinBits p θ)) ∂coinMeasure d) = _
  rw [integral_coinMeasure_coinBits hp0 hp1 (fun ε ↦ f (layerQuantEuclidean S q v ε))]
  refine Finset.sum_congr rfl fun ε _ ↦ ?_
  have hp_eq : (∏ i : Fin d, if ε i then p i else 1 - p i) = layerQuantProb S q v.ofLp ε := by
    rw [layerQuantProb_def]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    cases ε i <;> simp [p]
  rw [hp_eq]

/-- `quantSample` is an unbiased estimator of $v$ on `coinMeasure d` for $q > 0$. -/
theorem expected_quantSample {d M : ℕ} (S : LayerQuantScheme d M) {q : ℝ} (hq : 0 < q)
    (v : EuclideanSpace ℝ (Fin d)) :
    (∫ θ, quantSample S q v θ ∂coinMeasure d) = v :=
  (integral_coinMeasure_quantSample S hq v fun w ↦ w).trans (expected_layerQuantEuclidean S hq v)

/-- Pointwise Euclidean norm bound on `quantSample` for $q \ge 1$:
$\|Q_{\mathbb{L}^M}(v; \theta)\|_2 \le d \cdot \|v\|_2$. -/
theorem norm_quantSample_le {d M : ℕ} (S : LayerQuantScheme d M) {q : ℝ} (hq : 1 ≤ q)
    (v : EuclideanSpace ℝ (Fin d)) (θ : CoinSpace d) :
    ‖quantSample S q v θ‖ ≤ (d : ℝ) * ‖v‖ :=
  norm_layerQuantEuclidean_le S hq v _

end CompressionUnderNoise

end Papers.arxiv_2505_14371

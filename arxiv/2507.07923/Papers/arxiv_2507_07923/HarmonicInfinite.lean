module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prabhat Tamrakar, Bismark Bimpong, S. K.
   Katiyar, Sayandip Pandit, Mrinal Kanti Roychowdhury, "Optimal Sets and Quantization Errors
   under Geometric Constraints for Discrete Distributions", arXiv:2507.07923v2,
   https://arxiv.org/abs/2507.07923v2. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2507_07923.Basic
public import Papers.arxiv_2507_07923.RealQuantization

import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.AbelLimit
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.NumberTheory.ZetaValues

/-!
# Constrained Quantization for the Dyadic Harmonic Distribution (`arXiv:2507.07923v2`, §5, Part 1)

This module formalizes the dyadic harmonic probability distribution supported on
`{1 / n : n ∈ ℕ \ {0}}` with point masses `1 / 2^n`, together with its series and dilogarithm
identities, semicircular arc optimal sets (`§5.1`), and equilateral-triangle side coordinates and
pullback map (`§5.2`) from Section 5 of Tamrakar, Bimpong, Katiyar, Pandit, and
Roychowdhury (`arXiv:2507.07923v2`). Subsequent Section 5.2 modules (`HarmonicInfiniteTail`,
`HarmonicInfiniteCluster`, `HarmonicInfiniteOpt`, `HarmonicInfiniteMain`, and
`HarmonicInfiniteResults`) establish the orthogonal distortion decomposition, `n = 1` optimality,
cluster/tail bounds, universal unconstrained `n`-means, repaired projection bridge, and
universal constrained `n`-means (`\label{propD2}`–`\label{theo1}`).

## Main declarations

- **Exact series and dilogarithm identities**:
  `Papers.arxiv_2507_07923.hasSum_geom_half`,
  `Papers.arxiv_2507_07923.hasSum_harm_log2`,
  `Papers.arxiv_2507_07923.hasSum_harm_dilog`.
- **Dyadic harmonic measure, cluster/tail moments, and 1D distortion series**:
  `Papers.arxiv_2507_07923.harmMeasureℝ`,
  `Papers.arxiv_2507_07923.harmMeasure`,
  `Papers.arxiv_2507_07923.summable_harm_tail_div`,
  `Papers.arxiv_2507_07923.harmClusterAv`,
  `Papers.arxiv_2507_07923.harmTailAv`,
  `Papers.arxiv_2507_07923.harmClusterEr`,
  `Papers.arxiv_2507_07923.harmTailEr`,
  `Papers.arxiv_2507_07923.harmTailAv_one`,
  `Papers.arxiv_2507_07923.harmTailEr_one`,
  `Papers.arxiv_2507_07923.realDistortionError_harmMeasureℝ`.
- **Semicircular arc constraint (`§5.1`)**:
  `Papers.arxiv_2507_07923.harmSemicircle`,
  `Papers.arxiv_2507_07923.harmSemicircle_paper_eq_typo`,
  `Papers.arxiv_2507_07923.harmSemicircle_singleton_distortion`,
  `Papers.arxiv_2507_07923.harmSemicircle_opt_one`,
  `Papers.arxiv_2507_07923.harmSemicircle_error_one`,
  `Papers.arxiv_2507_07923.harmSemicircle_opt_two`,
  `Papers.arxiv_2507_07923.harmSemicircle_error_two`,
  `Papers.arxiv_2507_07923.harmSemicircle_not_opt_ge3`.
- **Equilateral triangle constraint coordinates (`§5.2`)**:
  `Papers.arxiv_2507_07923.harmTriSet`,
  `Papers.arxiv_2507_07923.sqDistReal_harmU2`,
  `Papers.arxiv_2507_07923.sqDistReal_harmU1`,
  `Papers.arxiv_2507_07923.harmTriPullback`,
  `Papers.arxiv_2507_07923.eq_triRightPt_of_mem_harmTriSet`,
  `Papers.arxiv_2507_07923.eq_triLeftPt_of_mem_harmTriSet`.

## Source correspondence

- `Pbt.tex` (Section 5):
  - Section 5.1 (`semicircleSet (1 / 2) (1 / 2)`): `harmSemicircle_singleton_distortion`,
    `harmSemicircle_opt_one`, Proposition `\label{prop11}` (`harmSemicircle_opt_two`),
    `harmSemicircle_not_opt_ge3`.
  - Section 5.2 (`triRightSide 0 1 ∪ triLeftSide 0 1`): `harmTriSet`, `harmTriPullback`, and
    orthogonal reductions `sqDistReal_harmU1`, `sqDistReal_harmU2` (further results in
    `HarmonicInfiniteTail`, `HarmonicInfiniteCluster`, `HarmonicInfiniteOpt`,
    `HarmonicInfiniteMain`, and `HarmonicInfiniteResults`).

## Formalization Notes

- In `Pbt.tex` Section 5.1 (line 692), the display definition of `R` writes
  `(x - 1/2)^2 + y^2 = 1/2`, a typographical slip for `1/4` (matching the preceding sentence and
  the parameterization `((1 + cos θ)/2, (sin θ)/2)`; witnessed by `harmSemicircle_paper_eq_typo`).
- For Section 5.2 errata (repaired `\label{propim}`, `\label{propD3}`/`\label{lemmaIm}`
  clarification, and repaired `\label{theo1}` across all `n ≥ 1`), see
  `Papers/arxiv_2507_07923/HarmonicInfiniteResults.lean` and `README.md#formalization-notes`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace Papers.arxiv_2507_07923

/-! ### 1. Exact series and dilogarithm identities -/

/-- Geometric series `∑_{k=0}^∞ (1 / 2)^{k + 1} = 1`. -/
theorem hasSum_geom_half : HasSum (fun k : ℕ ↦ (1 / 2 : ℝ) ^ (k + 1)) 1 := by
  have h := (hasSum_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)).mul_left
    (1 / 2 : ℝ)
  convert h using 1
  · ext k
    ring
  · norm_num

/-- Summability of `k ↦ (1 / 2) ^ (k + 1)`. -/
theorem summable_geom_half : Summable (fun k : ℕ ↦ (1 / 2 : ℝ) ^ (k + 1)) :=
  hasSum_geom_half.summable

/-- Dyadic harmonic series `∑_{k=0}^∞ (1 / 2)^{k + 1} / (k + 1) = log 2`. -/
theorem hasSum_harm_log2 :
    HasSum (fun k : ℕ ↦ (1 / 2 : ℝ) ^ (k + 1) / ((k : ℝ) + 1)) (Real.log 2) := by
  have h := Real.hasSum_pow_div_log_of_abs_lt_one (by norm_num : |(1 / 2 : ℝ)| < 1)
  rwa [show (1 : ℝ) - 1 / 2 = (2 : ℝ)⁻¹ by norm_num, Real.log_inv, neg_neg] at h

/-- Summability of `k ↦ (1 / 2) ^ (k + 1) / (k + 1)`. -/
theorem summable_harm_log2 :
    Summable (fun k : ℕ ↦ (1 / 2 : ℝ) ^ (k + 1) / ((k : ℝ) + 1)) :=
  hasSum_harm_log2.summable

private theorem summable_dilog_succ {x : ℝ} (hx : |x| < 1) :
    Summable (fun k : ℕ ↦ x ^ (k + 1) / ((k : ℝ) + 1) ^ 2) := by
  refine .of_norm_bounded
    ((summable_geometric_of_lt_one (abs_nonneg x) hx).mul_left |x|) fun k ↦ ?_
  rw [Real.norm_eq_abs, abs_div, abs_pow, abs_sq, pow_succ']
  have hk1 : (1 : ℝ) ≤ ((k : ℝ) + 1) ^ 2 := by
    have : (1 : ℝ) ≤ k + 1 := by linarith
    nlinarith
  exact div_le_self (by positivity) hk1

private def realDilog (x : ℝ) : ℝ :=
  ∑' n : ℕ, (1 / (n : ℝ) ^ 2) * x ^ n

private theorem summable_realDilog {x : ℝ} (hx : |x| < 1) :
    Summable (fun n : ℕ ↦ (1 / (n : ℝ) ^ 2) * x ^ n) := by
  rw [← summable_nat_add_iff 1]
  refine (summable_dilog_succ hx).congr fun k ↦ ?_
  simp only [Nat.cast_add, Nat.cast_one]
  ring

private theorem realDilog_eq_tsum_succ {x : ℝ} (hx : |x| < 1) :
    realDilog x = ∑' k : ℕ, x ^ (k + 1) / ((k : ℝ) + 1) ^ 2 := by
  rw [realDilog, (summable_realDilog hx).tsum_eq_zero_add]
  simp only [CharP.cast_eq_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    div_zero, pow_zero, mul_one, zero_add, Nat.cast_add, Nat.cast_one]
  refine tsum_congr fun k ↦ ?_
  ring

private theorem hasDerivAt_realDilog {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    HasDerivAt realDilog (-Real.log (1 - x) / x) x := by
  let r : ℝ := (x + 1) / 2
  have hr_def : r = (x + 1) / 2 := rfl
  have hr0 : 0 < r := by rw [hr_def]; linarith
  have hxr : x < r := by rw [hr_def]; linarith
  have hr1 : r < 1 := by rw [hr_def]; linarith
  let g : ℕ → ℝ → ℝ := fun n z ↦ (1 / (n : ℝ) ^ 2) * z ^ n
  let g' : ℕ → ℝ → ℝ := fun n z ↦ if n = 0 then 0 else (1 / (n : ℝ)) * z ^ (n - 1)
  let u : ℕ → ℝ := fun n ↦ if n = 0 then 0 else r ^ (n - 1)
  have hu : Summable u := by
    rw [← summable_nat_add_iff 1]
    simpa [u] using summable_geometric_of_lt_one hr0.le hr1
  have hg : ∀ n y, y ∈ Set.Ioo (-r) r → HasDerivAt (g n) (g' n y) y := by
    intro n y _
    rcases n with _ | k
    · simpa [g, g'] using hasDerivAt_const y (0 : ℝ)
    · have hd := ((hasDerivAt_pow (k + 1) y).const_mul (1 / ((k : ℝ) + 1) ^ 2))
      convert hd using 1
      · ext z
        simp [g]
      · simp only [g', Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.cast_add,
          Nat.cast_one, add_tsub_cancel_right]
        have hk : (k : ℝ) + 1 ≠ 0 := by positivity
        field_simp [hk]
  have hg' : ∀ n y, y ∈ Set.Ioo (-r) r → ‖g' n y‖ ≤ u n := by
    intro n y hy
    rcases n with _ | k
    · simp [g', u]
    · simp only [g', u, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.cast_add,
        Nat.cast_one, add_tsub_cancel_right, Real.norm_eq_abs, abs_mul, abs_div, abs_one, abs_pow]
      have hk1 : (1 : ℝ) ≤ |(k : ℝ) + 1| := by
        rw [abs_of_pos (by positivity)]
        exact le_add_of_nonneg_left (Nat.cast_nonneg k)
      have hyr : |y| ≤ r := (abs_lt.2 hy).le
      calc (1 / |(k : ℝ) + 1|) * |y| ^ k
          ≤ 1 * |y| ^ k :=
            mul_le_mul_of_nonneg_right (div_le_one_of_le₀ hk1 (abs_nonneg _)) (by positivity)
        _ ≤ r ^ k := by
            rw [one_mul]
            exact pow_le_pow_left₀ (abs_nonneg y) hyr k
  have hx_mem : x ∈ Set.Ioo (-r) r := ⟨by linarith, hxr⟩
  have hderiv := hasDerivAt_tsum_of_isPreconnected hu isOpen_Ioo isPreconnected_Ioo hg hg'
    hx_mem (summable_realDilog (abs_lt.2 ⟨by linarith, hx1⟩)) hx_mem
  have hsum_deriv : (∑' n : ℕ, g' n x) = -Real.log (1 - x) / x := by
    have hs : HasSum (fun k : ℕ ↦ (1 / ((k : ℝ) + 1)) * x ^ k) (-Real.log (1 - x) / x) := by
      have hlog := (Real.hasSum_pow_div_log_of_abs_lt_one (abs_lt.2 ⟨by linarith, hx1⟩)).div_const x
      convert hlog using 1
      ext k
      have hxne : x ≠ 0 := hx0.ne'
      field_simp [hxne]
      ring
    have hs' : Summable (fun n : ℕ ↦ g' n x) := by
      rw [← summable_nat_add_iff 1]
      refine hs.summable.congr fun k ↦ ?_
      simp [g']
    rw [hs'.tsum_eq_zero_add]
    simp only [g', ↓reduceIte, Nat.cast_add, Nat.cast_one, add_tsub_cancel_right, zero_add]
    exact hs.tsum_eq
  rw [hsum_deriv] at hderiv
  exact hderiv

private theorem tendsto_realDilog_one_sub :
    Tendsto (fun x : ℝ ↦ realDilog (1 - x)) (𝓝[<] 1) (𝓝 0) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  refine ⟨min (1 / 2) (ε / 4), lt_min (by norm_num) (by linarith), fun x hx1 hdist ↦ ?_⟩
  have hxlt : x < 1 := hx1
  have hu0 : 0 < 1 - x := sub_pos.2 hxlt
  have hu_half : 1 - x < 1 / 2 := by linarith [abs_lt.1 (lt_of_lt_of_le hdist (min_le_left _ _))]
  have hu_eps : 1 - x < ε / 4 := by linarith [abs_lt.1 (lt_of_lt_of_le hdist (min_le_right _ _))]
  have hux : |1 - x| < 1 := abs_lt.2 ⟨by linarith, by linarith⟩
  rw [Real.dist_eq, sub_zero, realDilog_eq_tsum_succ hux]
  have hsum := summable_dilog_succ hux
  have hbd : ∀ k : ℕ, ‖(1 - x) ^ (k + 1) / ((k : ℝ) + 1) ^ 2‖ ≤
      (1 - x) * (1 / 2 : ℝ) ^ k := fun k ↦ by
    rw [Real.norm_of_nonneg (by positivity), pow_succ']
    have hk1 : (1 : ℝ) ≤ ((k : ℝ) + 1) ^ 2 := by
      have : (1 : ℝ) ≤ k + 1 := by linarith
      nlinarith
    calc (1 - x) * (1 - x) ^ k / ((k : ℝ) + 1) ^ 2
        ≤ (1 - x) * (1 - x) ^ k / 1 := div_le_div_of_nonneg_left (by positivity) zero_lt_one hk1
      _ = (1 - x) * (1 - x) ^ k := div_one _
      _ ≤ (1 - x) * (1 / 2 : ℝ) ^ k :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu0.le hu_half.le k) hu0.le
  have hgeom : Summable (fun k : ℕ ↦ (1 - x) * (1 / 2 : ℝ) ^ k) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left (1 - x)
  have hle : |∑' k : ℕ, (1 - x) ^ (k + 1) / ((k : ℝ) + 1) ^ 2| ≤
      ∑' k : ℕ, (1 - x) * (1 / 2 : ℝ) ^ k := by
    simpa [Real.norm_eq_abs] using (norm_tsum_le_tsum_norm hsum.norm).trans
      (hsum.norm.tsum_le_tsum hbd hgeom)
  have htsum : (∑' k : ℕ, (1 - x) * (1 / 2 : ℝ) ^ k) = 2 * (1 - x) := by
    rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; ring
  linarith

private theorem tendsto_log_mul_log_one_sub :
    Tendsto (fun x : ℝ ↦ Real.log x * Real.log (1 - x)) (𝓝[<] 1) (𝓝 0) := by
  have hmul : Tendsto (fun x : ℝ ↦ (1 - x) * Real.log (1 - x)) (𝓝[<] (1 : ℝ)) (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ ↦ 1 - x) (𝓝[<] (1 : ℝ)) (𝓝 (1 - 1)) :=
      tendsto_const_nhds.sub (tendsto_id.mono_left nhdsWithin_le_nhds)
    rw [sub_self] at h1
    have h2 : Tendsto (fun x : ℝ ↦ (1 - x) * Real.log (1 - x)) (𝓝[<] (1 : ℝ))
        (𝓝 (0 * Real.log 0)) := Real.continuous_mul_log.continuousAt.tendsto.comp h1
    simpa using h2
  refine tendsto_zero_iff_norm_tendsto_zero.2 ?_
  refine squeeze_zero' (Eventually.of_forall fun x ↦ norm_nonneg _) ?_
    (by simpa using hmul.norm.const_mul (2 : ℝ))
  filter_upwards [Ioo_mem_nhdsLT (by norm_num : (1 / 2 : ℝ) < 1)] with x hx
  have hx_pos : 0 < x := by linarith [hx.1]
  have hu_pos : 0 < 1 - x := sub_pos.2 hx.2
  have hlog_le : Real.log x ≤ 0 := Real.log_nonpos hx_pos.le hx.2.le
  have hlog_ge : -(2 * (1 - x)) ≤ Real.log x := by
    have hinv : Real.log x⁻¹ ≤ x⁻¹ - 1 := Real.log_le_sub_one_of_pos (inv_pos.2 hx_pos)
    rw [Real.log_inv] at hinv
    have hdiv : x⁻¹ - 1 ≤ 2 * (1 - x) := by
      rw [inv_eq_one_div, div_sub_one hx_pos.ne']
      linarith [div_le_div_of_nonneg_left hu_pos.le (by norm_num : (0 : ℝ) < 1 / 2) hx.1.le]
    linarith
  have habs_logx : |Real.log x| ≤ 2 * (1 - x) := abs_le.2 ⟨hlog_ge, by linarith⟩
  simp only [Real.norm_eq_abs, abs_mul, abs_of_pos hu_pos]
  calc |Real.log x| * |Real.log (1 - x)|
      ≤ (2 * (1 - x)) * |Real.log (1 - x)| := mul_le_mul_of_nonneg_right habs_logx (abs_nonneg _)
    _ = 2 * ((1 - x) * |Real.log (1 - x)|) := by ring

/-- Dyadic dilogarithm identity:
`∑_{k=0}^∞ (1 / 2)^{k + 1} / (k + 1)^2 = π^2 / 12 - (log 2)^2 / 2`. -/
theorem hasSum_harm_dilog :
    HasSum (fun k : ℕ ↦ (1 / 2 : ℝ) ^ (k + 1) / ((k : ℝ) + 1) ^ 2)
      (Real.pi ^ 2 / 12 - (Real.log 2) ^ 2 / 2) := by
  let g : ℝ → ℝ := fun x ↦ realDilog x + realDilog (1 - x) + Real.log x * Real.log (1 - x)
  have hg_hasDeriv : ∀ x ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt g 0 x := by
    intro x hx
    have h1x0 : 0 < 1 - x := sub_pos.2 hx.2
    have hsum := ((hasDerivAt_realDilog hx.1 hx.2).add
      ((hasDerivAt_realDilog h1x0 (by linarith [hx.1])).comp x
        ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)))).add
      ((Real.hasDerivAt_log hx.1.ne').mul ((Real.hasDerivAt_log h1x0.ne').comp x
        ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x))))
    dsimp only [Function.comp_apply] at hsum
    have hzero : (-Real.log (1 - x) / x + -Real.log (1 - (1 - x)) / (1 - x) * (0 - 1)) +
        (x⁻¹ * Real.log (1 - x) + Real.log x * ((1 - x)⁻¹ * (0 - 1))) = 0 := by
      field_simp [hx.1.ne', h1x0.ne']; ring_nf
    rwa [hzero] at hsum
  have hg_const : ∀ x ∈ Set.Ioo (0 : ℝ) 1, g x = g (1 / 2) := fun x hx ↦
    isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
      (fun y hy ↦ (hg_hasDeriv y hy).differentiableAt.differentiableWithinAt)
      (fun y hy ↦ (hg_hasDeriv y hy).deriv) hx ⟨by norm_num, by norm_num⟩
  have htend_dilog : Tendsto realDilog (𝓝[<] 1) (𝓝 (Real.pi ^ 2 / 6)) :=
    Real.tendsto_tsum_powerSeries_nhdsWithin_lt hasSum_zeta_two.tendsto_sum_nat
  have htend_g : Tendsto g (𝓝[<] 1) (𝓝 (Real.pi ^ 2 / 6)) := by
    simpa [g] using (htend_dilog.add tendsto_realDilog_one_sub).add tendsto_log_mul_log_one_sub
  have htend_const : Tendsto g (𝓝[<] 1) (𝓝 (g (1 / 2))) :=
    tendsto_const_nhds.congr' (by
      filter_upwards [Ioo_mem_nhdsLT (by norm_num : (0 : ℝ) < 1)] with x hx
      exact (hg_const x hx).symm)
  have hval : g (1 / 2) = Real.pi ^ 2 / 6 := tendsto_nhds_unique htend_const htend_g
  have hg_half : g (1 / 2) = 2 * realDilog (1 / 2) + (Real.log 2) ^ 2 := by
    simp only [g]
    rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, one_div, Real.log_inv]
    ring
  have hdilog_half : realDilog (1 / 2) = Real.pi ^ 2 / 12 - (Real.log 2) ^ 2 / 2 := by linarith
  have hhalf_lt : |(1 / 2 : ℝ)| < 1 := by norm_num
  rw [realDilog_eq_tsum_succ hhalf_lt] at hdilog_half
  rw [← hdilog_half]
  exact (summable_dilog_succ hhalf_lt).hasSum

/-- Summability of `k ↦ (1 / 2) ^ (k + 1) / (k + 1) ^ 2`. -/
theorem summable_harm_dilog :
    Summable (fun k : ℕ ↦ (1 / 2 : ℝ) ^ (k + 1) / ((k : ℝ) + 1) ^ 2) :=
  hasSum_harm_dilog.summable

/-! ### 2. Dyadic harmonic measure and cluster/tail moments -/

/-- Dyadic harmonic probability measure on `ℝ` assigning mass `1 / 2^{k+1}` to `1 / (k + 1)`. -/
def harmMeasureℝ : Measure ℝ :=
  Measure.sum fun k : ℕ ↦ ENNReal.ofReal ((1 / 2 : ℝ) ^ (k + 1)) • Measure.dirac (1 / ((k : ℝ) + 1))

/-- Definitional equation for `harmMeasureℝ`. -/
theorem harmMeasureℝ_def :
    harmMeasureℝ =
      Measure.sum fun k : ℕ ↦
        ENNReal.ofReal ((1 / 2 : ℝ) ^ (k + 1)) • Measure.dirac (1 / ((k : ℝ) + 1)) :=
  rfl

/-- `harmMeasureℝ` is a probability measure. -/
instance : IsProbabilityMeasure harmMeasureℝ where
  measure_univ := by
    rw [harmMeasureℝ_def, Measure.sum_apply _ MeasurableSet.univ]
    simp only [smul_apply, smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.univ,
      indicator_univ, Pi.one_apply, mul_one]
    have htsum : (∑' k : ℕ, ENNReal.ofReal ((1 / 2 : ℝ) ^ (k + 1))) = ENNReal.ofReal 1 :=
      (ENNReal.ofReal_tsum_of_nonneg (fun k ↦ by positivity) summable_geom_half).symm.trans
        (congrArg ENNReal.ofReal hasSum_geom_half.tsum_eq)
    simpa using htsum

/-- Planar pushforward of `harmMeasureℝ` onto the horizontal axis `ℝ × {0} ⊆ ℝ²`. -/
def harmMeasure : Measure (EuclideanSpace ℝ (Fin 2)) :=
  harmMeasureℝ.map toPlane

/-- Definitional equation for `harmMeasure`. -/
theorem harmMeasure_def : harmMeasure = harmMeasureℝ.map toPlane :=
  rfl

/-- `harmMeasure` is a probability measure. -/
instance : IsProbabilityMeasure harmMeasure :=
  ⟨by rw [harmMeasure_def, Measure.map_apply measurable_toPlane MeasurableSet.univ,
    preimage_univ, measure_univ]⟩

/-- `harmMeasure` is supported on the horizontal axis `Set.range toPlane`. -/
theorem harmMeasure_compl_range_toPlane : harmMeasure (Set.range toPlane)ᶜ = 0 := by
  have hrange : Set.range toPlane = {p : EuclideanSpace ℝ (Fin 2) | p.ofLp 1 = 0} := by
    ext p
    constructor
    · rintro ⟨x, rfl⟩
      simp
    · intro hp
      exact ⟨p.ofLp 0, by rw [← mkPlane_ofLp p, hp]; rfl⟩
  have hcont : Continuous (fun p : EuclideanSpace ℝ (Fin 2) ↦ p.ofLp 1) :=
    (continuous_apply 1).comp continuous_induced_dom
  have hmeas : MeasurableSet (Set.range toPlane)ᶜ := by
    rw [hrange]
    exact (isClosed_eq hcont continuous_const).measurableSet.compl
  rw [harmMeasure_def, Measure.map_apply measurable_toPlane hmeas]
  have hempty : toPlane ⁻¹' (Set.range toPlane)ᶜ = ∅ := by
    ext x
    simp
  rw [hempty, measure_empty]

/-- Series formula for `distortionError harmMeasure β` on any nonempty finite codebook `β`. -/
theorem distortionError_harmMeasure {β : Finset (EuclideanSpace ℝ (Fin 2))} (hβ : β.Nonempty) :
    distortionError harmMeasure (β : Set (EuclideanSpace ℝ (Fin 2))) =
      ∑' k : ℕ, (1 / 2 : ℝ) ^ (k + 1) *
        pointSqDistToSet (toPlane (1 / ((k : ℝ) + 1))) (β : Set (EuclideanSpace ℝ (Fin 2))) := by
  rw [harmMeasure_def, distortionError_map_toPlane harmMeasureℝ hβ, harmMeasureℝ_def,
    integral_sum_dirac (fun _ ↦ ENNReal.ofReal_ne_top)]
  refine tsum_congr fun k ↦ ?_
  rw [ENNReal.toReal_ofReal (by positivity), smul_eq_mul]

/-- Total probability mass of the finite cluster `{1 / n : lo ≤ n ≤ hi}` under `harmMeasureℝ`. -/
def harmClusterWeight (lo hi : ℕ) : ℝ :=
  ∑ n ∈ Finset.Icc lo hi, (1 / 2 : ℝ) ^ n

/-- Definitional equation for `harmClusterWeight`. -/
theorem harmClusterWeight_def (lo hi : ℕ) :
    harmClusterWeight lo hi = ∑ n ∈ Finset.Icc lo hi, (1 / 2 : ℝ) ^ n :=
  rfl

/-- Conditional expectation `Av[lo, hi]` on `{1 / n : lo ≤ n ≤ hi}`. -/
def harmClusterAv (lo hi : ℕ) : ℝ :=
  (∑ n ∈ Finset.Icc lo hi, (1 / 2 : ℝ) ^ n / (n : ℝ)) / harmClusterWeight lo hi

/-- Definitional equation for `harmClusterAv`. -/
theorem harmClusterAv_def (lo hi : ℕ) :
    harmClusterAv lo hi =
      (∑ n ∈ Finset.Icc lo hi, (1 / 2 : ℝ) ^ n / (n : ℝ)) / harmClusterWeight lo hi :=
  rfl

/-- Cluster distortion `Er[lo, hi]` on `{1 / n : lo ≤ n ≤ hi}`. -/
def harmClusterEr (lo hi : ℕ) : ℝ :=
  ∑ n ∈ Finset.Icc lo hi, (1 / 2 : ℝ) ^ n * (1 / (n : ℝ) - harmClusterAv lo hi) ^ 2

/-- Definitional equation for `harmClusterEr`. -/
theorem harmClusterEr_def (lo hi : ℕ) :
    harmClusterEr lo hi =
      ∑ n ∈ Finset.Icc lo hi, (1 / 2 : ℝ) ^ n * (1 / (n : ℝ) - harmClusterAv lo hi) ^ 2 :=
  rfl

/-- Total probability mass of the tail `{1 / n : n ≥ k}` under `harmMeasureℝ`. -/
def harmTailWeight (k : ℕ) : ℝ :=
  ∑' j : ℕ, (1 / 2 : ℝ) ^ (j + k)

/-- Definitional equation for `harmTailWeight`. -/
theorem harmTailWeight_def (k : ℕ) :
    harmTailWeight k = ∑' j : ℕ, (1 / 2 : ℝ) ^ (j + k) :=
  rfl

/-- Conditional expectation `Av[k, ∞)` on `{1 / n : n ≥ k}`. -/
def harmTailAv (k : ℕ) : ℝ :=
  (∑' j : ℕ, (1 / 2 : ℝ) ^ (j + k) / ((j : ℝ) + k)) / harmTailWeight k

/-- Definitional equation for `harmTailAv`. -/
theorem harmTailAv_def (k : ℕ) :
    harmTailAv k = (∑' j : ℕ, (1 / 2 : ℝ) ^ (j + k) / ((j : ℝ) + k)) / harmTailWeight k :=
  rfl

/-- Tail distortion `Er[k, ∞)` on `{1 / n : n ≥ k}`. -/
def harmTailEr (k : ℕ) : ℝ :=
  ∑' j : ℕ, (1 / 2 : ℝ) ^ (j + k) * (1 / ((j : ℝ) + k) - harmTailAv k) ^ 2

/-- Definitional equation for `harmTailEr`. -/
theorem harmTailEr_def (k : ℕ) :
    harmTailEr k = ∑' j : ℕ, (1 / 2 : ℝ) ^ (j + k) * (1 / ((j : ℝ) + k) - harmTailAv k) ^ 2 :=
  rfl

/-- Positivity of `harmClusterWeight lo hi` when `lo ≤ hi`. -/
theorem harmClusterWeight_pos {lo hi : ℕ} (h : lo ≤ hi) : 0 < harmClusterWeight lo hi :=
  Finset.sum_pos (fun _ _ ↦ by positivity) ⟨lo, Finset.mem_Icc.2 ⟨le_rfl, h⟩⟩

/-- Singleton cluster weight `harmClusterWeight k k = (1 / 2) ^ k`. -/
@[simp]
theorem harmClusterWeight_singleton (k : ℕ) : harmClusterWeight k k = (1 / 2 : ℝ) ^ k := by
  simp [harmClusterWeight_def]

/-- Singleton cluster average `Av[k, k] = 1 / k` for `k ≥ 1`. -/
@[simp]
theorem harmClusterAv_singleton {k : ℕ} (hk : 1 ≤ k) : harmClusterAv k k = 1 / (k : ℝ) := by
  have hk0 : (k : ℝ) ≠ 0 := by positivity
  simp only [harmClusterAv_def, harmClusterWeight_def, Finset.Icc_self, Finset.sum_singleton]
  field_simp [hk0]

/-- Singleton cluster distortion `Er[k, k] = 0`. -/
@[simp]
theorem harmClusterEr_singleton (k : ℕ) : harmClusterEr k k = 0 := by
  rw [harmClusterEr_def, Finset.Icc_self, Finset.sum_singleton]
  rcases eq_or_ne k 0 with rfl | hk
  · simp [harmClusterAv_def]
  · rw [harmClusterAv_singleton (Nat.pos_of_ne_zero hk), sub_self, sq, mul_zero, mul_zero]

/-- Two-point cluster weight `harmClusterWeight k (k + 1) = 3 * (1 / 2) ^ (k + 1)`. -/
theorem harmClusterWeight_pair (k : ℕ) :
    harmClusterWeight k (k + 1) = 3 * (1 / 2 : ℝ) ^ (k + 1) := by
  rw [harmClusterWeight_def, show Finset.Icc k (k + 1) = {k, k + 1} by ext n; simp; omega,
    Finset.sum_pair (by omega)]
  ring

/-- Two-point cluster average `Av[k, k + 1] = (3k + 2) / (3k(k + 1))` for `k ≥ 1`. -/
theorem harmClusterAv_pair {k : ℕ} (hk : 1 ≤ k) :
    harmClusterAv k (k + 1) = (3 * (k : ℝ) + 2) / (3 * (k : ℝ) * ((k : ℝ) + 1)) := by
  rw [harmClusterAv_def, harmClusterWeight_pair,
    show Finset.Icc k (k + 1) = {k, k + 1} by ext n; simp; omega, Finset.sum_pair (by omega)]
  have hk0 : (k : ℝ) ≠ 0 := by positivity
  have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
  push_cast
  field_simp [hk0, hk1]
  ring

/-- Two-point cluster distortion `Er[k, k + 1] = (1 / 2)^k / (3 k^2 (k + 1)^2)` for `k ≥ 1`. -/
theorem harmClusterEr_pair {k : ℕ} (hk : 1 ≤ k) :
    harmClusterEr k (k + 1) = (1 / 2 : ℝ) ^ k / (3 * (k : ℝ) ^ 2 * ((k : ℝ) + 1) ^ 2) := by
  rw [harmClusterEr_def, harmClusterAv_pair hk,
    show Finset.Icc k (k + 1) = {k, k + 1} by ext n; simp; omega, Finset.sum_pair (by omega)]
  have hk0 : (k : ℝ) ≠ 0 := by positivity
  have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
  push_cast
  field_simp [hk0, hk1]
  ring

/-- Exact formula `harmTailWeight k = (1 / 2) ^ (k - 1)` for `k ≥ 1`. -/
theorem harmTailWeight_eq {k : ℕ} (hk : 1 ≤ k) :
    harmTailWeight k = (1 / 2 : ℝ) ^ (k - 1) := by
  rw [harmTailWeight_def]
  have h := hasSum_geom_half.mul_left ((1 / 2 : ℝ) ^ (k - 1))
  have heq : (fun j : ℕ ↦ (1 / 2 : ℝ) ^ (k - 1) * (1 / 2 : ℝ) ^ (j + 1)) =
      fun j : ℕ ↦ (1 / 2 : ℝ) ^ (j + k) := by
    ext j
    rw [← pow_add]
    congr 1
    omega
  rw [heq] at h
  simpa using h.tsum_eq

private theorem summable_harm_tail_div_pow (k p : ℕ) (hp1 : 1 ≤ p) (hp2 : p ≤ 2) :
    Summable (fun j : ℕ ↦ (1 / 2 : ℝ) ^ (j + k) / ((j : ℝ) + k) ^ p) := by
  rcases eq_or_ne k 0 with rfl | hk
  · rw [← summable_nat_add_iff 1]
    have hpow : p = 1 ∨ p = 2 := by omega
    rcases hpow with rfl | rfl
    · exact summable_harm_log2.congr fun j ↦ by simp
    · exact summable_harm_dilog.congr fun j ↦ by simp
  · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk
    refine .of_norm_bounded (summable_geom_half.mul_left ((1 / 2 : ℝ) ^ (k - 1))) fun j ↦ ?_
    rw [Real.norm_of_nonneg (by positivity)]
    have hjk1 : (1 : ℝ) ≤ (j : ℝ) + k := by
      have : (1 : ℝ) ≤ k := by exact_mod_cast hk1
      linarith [Nat.cast_nonneg (α := ℝ) j]
    have hjkp : (1 : ℝ) ≤ ((j : ℝ) + k) ^ p := one_le_pow₀ hjk1
    calc (1 / 2 : ℝ) ^ (j + k) / ((j : ℝ) + k) ^ p
        ≤ (1 / 2 : ℝ) ^ (j + k) / 1 := div_le_div_of_nonneg_left (by positivity) zero_lt_one hjkp
      _ = (1 / 2 : ℝ) ^ (k - 1) * (1 / 2 : ℝ) ^ (j + 1) := by
          rw [div_one, ← pow_add]
          congr 1
          omega

/-- Summability of `j ↦ (1 / 2) ^ (j + k) / (j + k)` for all `k`. -/
theorem summable_harm_tail_div (k : ℕ) :
    Summable (fun j : ℕ ↦ (1 / 2 : ℝ) ^ (j + k) / ((j : ℝ) + k)) := by
  simpa using summable_harm_tail_div_pow k 1 le_rfl (by norm_num)

/-- Summability of `j ↦ (1 / 2) ^ (j + k) / (j + k) ^ 2` for all `k`. -/
theorem summable_harm_tail_div_sq (k : ℕ) :
    Summable (fun j : ℕ ↦ (1 / 2 : ℝ) ^ (j + k) / ((j : ℝ) + k) ^ 2) :=
  summable_harm_tail_div_pow k 2 (by norm_num) le_rfl

/-- Exact identity `harmTailAv 1 = log 2`. -/
theorem harmTailAv_one : harmTailAv 1 = Real.log 2 := by
  rw [harmTailAv_def, harmTailWeight_eq le_rfl]
  simp only [tsub_self, pow_zero, div_one, Nat.cast_one]
  exact hasSum_harm_log2.tsum_eq

/-- Exact identity `harmTailEr 1 = (π^2 - 18 (log 2)^2) / 12`. -/
theorem harmTailEr_one :
    harmTailEr 1 = (Real.pi ^ 2 - 18 * (Real.log 2) ^ 2) / 12 := by
  rw [harmTailEr_def, harmTailAv_one]
  have h2 : Summable (fun j : ℕ ↦ (1 / 2 : ℝ) ^ (j + 1) / ((j : ℝ) + 1) ^ 2) :=
    summable_harm_dilog
  have h1 : Summable (fun j : ℕ ↦ 2 * Real.log 2 * ((1 / 2 : ℝ) ^ (j + 1) / ((j : ℝ) + 1))) :=
    summable_harm_log2.mul_left (2 * Real.log 2)
  have h0 : Summable (fun j : ℕ ↦ (Real.log 2) ^ 2 * (1 / 2 : ℝ) ^ (j + 1)) :=
    summable_geom_half.mul_left ((Real.log 2) ^ 2)
  have hexp : (fun j : ℕ ↦ (1 / 2 : ℝ) ^ (j + 1) * (1 / ((j : ℝ) + 1) - Real.log 2) ^ 2) =
      fun j : ℕ ↦ ((1 / 2 : ℝ) ^ (j + 1) / ((j : ℝ) + 1) ^ 2 -
        2 * Real.log 2 * ((1 / 2 : ℝ) ^ (j + 1) / ((j : ℝ) + 1))) +
        (Real.log 2) ^ 2 * (1 / 2 : ℝ) ^ (j + 1) := by
    ext j
    have hj1 : (j : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hj1]
    ring
  simp only [Nat.cast_one]
  rw [hexp, (h2.sub h1).tsum_add h0, h2.tsum_sub h1, tsum_mul_left, tsum_mul_left,
    hasSum_harm_dilog.tsum_eq, hasSum_harm_log2.tsum_eq, hasSum_geom_half.tsum_eq]
  ring

/-- Recursive relation `harmTailAv k = (1 / 2) * (1 / k + harmTailAv (k + 1))` for `k ≥ 1`. -/
theorem harmTailAv_eq_succ {k : ℕ} (hk : 1 ≤ k) :
    harmTailAv k = (1 / 2 : ℝ) * (1 / (k : ℝ) + harmTailAv (k + 1)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  rw [harmTailAv_def, harmTailAv_def, harmTailWeight_eq hk, harmTailWeight_eq (by omega)]
  rw [(summable_harm_tail_div (m + 1)).tsum_eq_zero_add]
  have hshift : (∑' j : ℕ, (1 / 2 : ℝ) ^ (j + 1 + (m + 1)) / (((j + 1 : ℕ) : ℝ) + ↑(m + 1))) =
      ∑' j : ℕ, (1 / 2 : ℝ) ^ (j + (m + 1 + 1)) / ((j : ℝ) + ↑(m + 1 + 1)) :=
    tsum_congr fun j ↦ by push_cast; ring_nf
  rw [hshift]
  simp only [Nat.succ_sub_one, zero_add]
  rw [pow_succ']
  have hw_ne : (1 / 2 : ℝ) ^ m ≠ 0 := pow_ne_zero _ (by norm_num)
  push_cast
  field_simp [hw_ne]
  ring

/-- Exact identity `harmTailAv 2 = 2 * log 2 - 1`. -/
theorem harmTailAv_two : harmTailAv 2 = 2 * Real.log 2 - 1 := by
  have h := harmTailAv_eq_succ (k := 1) le_rfl
  rw [harmTailAv_one] at h
  linarith

/-- Exact identity `harmTailAv 3 = (8 * log 2 - 5) / 2`. -/
theorem harmTailAv_three : harmTailAv 3 = (8 * Real.log 2 - 5) / 2 := by
  have h := harmTailAv_eq_succ (k := 2) (by omega)
  rw [harmTailAv_two] at h
  linarith

/-- Parallel-axis identity for finite clusters `[lo, hi]` (`lo ≤ hi`). -/
theorem sum_harm_cluster_sq_sub {lo hi : ℕ} (h : lo ≤ hi) (t : ℝ) :
    (∑ n ∈ Finset.Icc lo hi, (1 / 2 : ℝ) ^ n * (1 / (n : ℝ) - t) ^ 2) =
      harmClusterEr lo hi + harmClusterWeight lo hi * (harmClusterAv lo hi - t) ^ 2 := by
  have hw : (∑ n ∈ Finset.Icc lo hi, (1 / 2 : ℝ) ^ n) ≠ 0 := (harmClusterWeight_pos h).ne'
  have hpa := sum_weighted_sq_sub_eq (Finset.Icc lo hi) (fun n ↦ (1 / 2 : ℝ) ^ n)
    (fun n ↦ 1 / (n : ℝ)) hw t
  dsimp only at hpa
  have hm : (∑ n ∈ Finset.Icc lo hi, (1 / 2 : ℝ) ^ n * (1 / (n : ℝ))) /
      (∑ n ∈ Finset.Icc lo hi, (1 / 2 : ℝ) ^ n) = harmClusterAv lo hi := by
    rw [harmClusterAv_def, harmClusterWeight_def]
    congr 1
    exact Finset.sum_congr rfl fun n _ ↦ by ring
  rw [hm] at hpa
  exact hpa

private theorem summable_half_pow_add (k : ℕ) :
    Summable (fun j : ℕ ↦ (1 / 2 : ℝ) ^ (j + k)) := by
  refine ((summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)).mul_left
    ((1 / 2 : ℝ) ^ k)).congr fun j ↦ ?_
  rw [← pow_add]
  ring_nf

/-- Summability of `j ↦ (1 / 2) ^ (j + k) * (1 / (j + k) - t) ^ 2` for all `k, t`. -/
theorem summable_harm_tail_sq_sub (k : ℕ) (t : ℝ) :
    Summable (fun j : ℕ ↦ (1 / 2 : ℝ) ^ (j + k) * (1 / ((j : ℝ) + k) - t) ^ 2) := by
  have hexp : (fun j : ℕ ↦ (1 / 2 : ℝ) ^ (j + k) * (1 / ((j : ℝ) + k) - t) ^ 2) =
      fun j : ℕ ↦ ((1 / 2 : ℝ) ^ (j + k) / ((j : ℝ) + k) ^ 2 -
        2 * t * ((1 / 2 : ℝ) ^ (j + k) / ((j : ℝ) + k))) +
        t ^ 2 * (1 / 2 : ℝ) ^ (j + k) := by
    ext j
    rcases eq_or_ne ((j : ℝ) + k) 0 with hjk | hjk
    · simp [hjk, mul_comm]
    · field_simp [hjk]
      ring
  rw [hexp]
  exact ((summable_harm_tail_div_sq k).sub ((summable_harm_tail_div k).mul_left (2 * t))).add
    ((summable_half_pow_add k).mul_left (t ^ 2))

/-- Parallel-axis identity for infinite tail clusters `[k, ∞)` (`k ≥ 1`). -/
theorem tsum_harm_tail_sq_sub {k : ℕ} (hk : 1 ≤ k) (t : ℝ) :
    (∑' j : ℕ, (1 / 2 : ℝ) ^ (j + k) * (1 / ((j : ℝ) + k) - t) ^ 2) =
      harmTailEr k + harmTailWeight k * (harmTailAv k - t) ^ 2 := by
  have hs1 := summable_harm_tail_div k
  have hs0 := summable_half_pow_add k
  have hs_sub : Summable (fun j : ℕ ↦ (1 / 2 : ℝ) ^ (j + k) * (1 / ((j : ℝ) + k) - harmTailAv k)) :=
    (hs1.sub (hs0.mul_left (harmTailAv k))).congr fun j ↦ by ring
  have hcross : (∑' j : ℕ, (1 / 2 : ℝ) ^ (j + k) * (1 / ((j : ℝ) + k) - harmTailAv k)) = 0 := by
    have hsub_eq : (fun j : ℕ ↦ (1 / 2 : ℝ) ^ (j + k) * (1 / ((j : ℝ) + k) - harmTailAv k)) =
        fun j : ℕ ↦ (1 / 2 : ℝ) ^ (j + k) / ((j : ℝ) + k) -
          harmTailAv k * (1 / 2 : ℝ) ^ (j + k) := funext fun j ↦ by ring
    rw [hsub_eq, hs1.tsum_sub (hs0.mul_left _), tsum_mul_left]
    have hw_ne : harmTailWeight k ≠ 0 := by rw [harmTailWeight_eq hk]; positivity
    have hnum : (∑' j : ℕ, (1 / 2 : ℝ) ^ (j + k) / ((j : ℝ) + k)) =
        harmTailAv k * harmTailWeight k := by rw [harmTailAv_def, div_mul_cancel₀ _ hw_ne]
    rw [hnum, harmTailWeight_def, sub_self]
  have hsA := summable_harm_tail_sq_sub k (harmTailAv k)
  have hsB := hs_sub.mul_left (2 * (harmTailAv k - t))
  have hsC := hs0.mul_left ((harmTailAv k - t) ^ 2)
  have hexp : (fun j : ℕ ↦ (1 / 2 : ℝ) ^ (j + k) * (1 / ((j : ℝ) + k) - t) ^ 2) =
      fun j : ℕ ↦ ((1 / 2 : ℝ) ^ (j + k) * (1 / ((j : ℝ) + k) - harmTailAv k) ^ 2 +
        2 * (harmTailAv k - t) *
          ((1 / 2 : ℝ) ^ (j + k) * (1 / ((j : ℝ) + k) - harmTailAv k))) +
        (harmTailAv k - t) ^ 2 * (1 / 2 : ℝ) ^ (j + k) := by ext j; ring
  rw [hexp, (hsA.add hsB).tsum_add hsC, hsA.tsum_add hsB, tsum_mul_left, tsum_mul_left,
    hcross, mul_zero, add_zero, ← harmTailEr_def, ← harmTailWeight_def, mul_comm]

/-- Exact variance recursion `Er[k, ∞) = Er[k + 1, ∞) + (1 / 2)^{k + 1} (1 / k - Av[k + 1, ∞))^2`
for `k ≥ 1`. -/
theorem harmTailEr_eq_succ {k : ℕ} (hk : 1 ≤ k) :
    harmTailEr k =
      harmTailEr (k + 1) + (1 / 2 : ℝ) ^ (k + 1) * (1 / (k : ℝ) - harmTailAv (k + 1)) ^ 2 := by
  rw [harmTailEr_def, (summable_harm_tail_sq_sub k (harmTailAv k)).tsum_eq_zero_add]
  have hshift : (∑' j : ℕ, (1 / 2 : ℝ) ^ (j + 1 + k) *
      (1 / (((j + 1 : ℕ) : ℝ) + k) - harmTailAv k) ^ 2) =
      ∑' j : ℕ, (1 / 2 : ℝ) ^ (j + (k + 1)) *
        (1 / ((j : ℝ) + ↑(k + 1)) - harmTailAv k) ^ 2 :=
    tsum_congr fun j ↦ by push_cast; ring_nf
  rw [hshift, tsum_harm_tail_sq_sub (by omega : 1 ≤ k + 1) (harmTailAv k),
    harmTailWeight_eq (by omega : 1 ≤ k + 1), harmTailAv_eq_succ hk]
  simp only [zero_add, add_tsub_cancel_right]
  ring

/-! ### 3. 1D distortion series for `harmMeasureℝ` -/

/-- Series formula for `realDistortionError harmMeasureℝ β` on nonempty finite `β : Finset ℝ`. -/
theorem realDistortionError_harmMeasureℝ {β : Finset ℝ} (hβ : β.Nonempty) :
    realDistortionError harmMeasureℝ (β : Set ℝ) =
      ∑' k : ℕ, (1 / 2 : ℝ) ^ (k + 1) *
        realPointSqDistToSet (1 / ((k : ℝ) + 1)) (β : Set ℝ) := by
  have himg : (β.image toPlane).Nonempty := hβ.image toPlane
  have h1 : realDistortionError harmMeasureℝ (β : Set ℝ) =
      distortionError harmMeasure
        ((β.image toPlane : Finset _) : Set (EuclideanSpace ℝ (Fin 2))) := by
    rw [realDistortionError_def, harmMeasure_def, distortionError_map_toPlane harmMeasureℝ himg]
    exact integral_congr_ae (ae_of_all _ fun x ↦ realPointSqDistToSet_eq_pointSqDistToSet x β)
  rw [h1, distortionError_harmMeasure himg]
  exact tsum_congr fun k ↦ by rw [realPointSqDistToSet_eq_pointSqDistToSet]

/-! ### 4. Semicircular arc constraint (`§5.1`) -/

/-- Upper semicircular arc `{(x, y) : (x - 1/2)^2 + y^2 = 1/4, y ≥ 0}` with base `[0, 1]`. -/
def harmSemicircle : Set (EuclideanSpace ℝ (Fin 2)) :=
  semicircleSet (1 / 2) (1 / 2)

/-- Definitional equation for `harmSemicircle`. -/
theorem harmSemicircle_def : harmSemicircle = semicircleSet (1 / 2) (1 / 2) :=
  rfl

/-- Endpoint `(1, 0) = ((1 + cos 0)/2, sin 0 / 2)` lies on `harmSemicircle` with squared radius
`(1 - 1/2)^2 + 0^2 = 1/4 ≠ 1/2`. -/
theorem harmSemicircle_paper_eq_typo :
    mkPlane 1 0 ∈ harmSemicircle ∧ ((1 : ℝ) - 1 / 2) ^ 2 + (0 : ℝ) ^ 2 ≠ 1 / 2 := by
  refine ⟨?_, by norm_num⟩
  rw [harmSemicircle_def, semicircleSet_def]
  simp only [Set.mem_ofPred_eq, mkPlane_ofLp_zero, mkPlane_ofLp_one]
  norm_num

private theorem half_lt_log2 : (1 / 2 : ℝ) < Real.log 2 := by
  have hexp : Real.exp 1 < (2 : ℝ) ^ 2 := by linarith [Real.exp_one_lt_d9]
  have hlog : (1 : ℝ) < 2 * Real.log 2 := by
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ < Real.log ((2 : ℝ) ^ 2) := Real.log_lt_log (Real.exp_pos 1) hexp
      _ = 2 * Real.log 2 := by rw [Real.log_pow]; norm_num
  linarith

private theorem two_mul_log2_lt_three_halves : 2 * Real.log 2 < 3 / 2 := by
  have hexp : (2 : ℝ) ^ 4 < Real.exp 3 := by
    have h1 : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
    have h2 : (2 : ℝ) ^ 4 < (2.7182818283 : ℝ) ^ (3 : ℕ) := by norm_num
    have h3 : (2.7182818283 : ℝ) ^ (3 : ℕ) < Real.exp 3 := by
      rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
      exact pow_lt_pow_left₀ h1 (by norm_num) (by decide : 3 ≠ 0)
    linarith
  have hlog : 4 * Real.log 2 < 3 := by
    calc 4 * Real.log 2 = Real.log ((2 : ℝ) ^ 4) := by rw [Real.log_pow]; norm_num
      _ < Real.log (Real.exp 3) := Real.log_lt_log (by positivity) hexp
      _ = 3 := Real.log_exp 3
  linarith

/-- Singleton distortion error on `semicircleSet (1 / 2) (1 / 2)`. -/
theorem harmSemicircle_singleton_distortion {p : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ semicircleSet (1 / 2) (1 / 2)) :
    distortionError harmMeasure ({p} : Finset (EuclideanSpace ℝ (Fin 2))) =
      (Real.pi ^ 2 - 6 * (-1 + (Real.log 2) ^ 2 + Real.log 4) +
        (6 - 12 * Real.log 2) * (2 * p.ofLp 0 - 1)) / 12 := by
  rw [distortionError_harmMeasure (Finset.singleton_nonempty p)]
  have hterm : (fun k : ℕ ↦ (1 / 2 : ℝ) ^ (k + 1) *
      pointSqDistToSet (toPlane (1 / ((k : ℝ) + 1)))
        (({p} : Finset _) : Set (EuclideanSpace ℝ (Fin 2)))) =
      fun k : ℕ ↦ ((1 / 2 : ℝ) ^ (k + 1) / ((k : ℝ) + 1) ^ 2 -
        2 * p.ofLp 0 * ((1 / 2 : ℝ) ^ (k + 1) / ((k : ℝ) + 1))) +
        p.ofLp 0 * (1 / 2 : ℝ) ^ (k + 1) := by
    ext k
    rw [pointSqDistToSet_finset_eq_inf' _ (Finset.singleton_nonempty p), Finset.inf'_singleton,
      ← sqDistReal_def, sqDistReal_mem_semicircleSet hp]
    have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hk1]
    ring
  have h2 := summable_harm_dilog
  have h1 := summable_harm_log2.mul_left (2 * p.ofLp 0)
  have h0 := summable_geom_half.mul_left (p.ofLp 0)
  rw [hterm, (h2.sub h1).tsum_add h0, h2.tsum_sub h1, tsum_mul_left, tsum_mul_left,
    hasSum_harm_dilog.tsum_eq, hasSum_harm_log2.tsum_eq, hasSum_geom_half.tsum_eq]
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.log_pow]
    norm_num
  rw [hlog4]
  ring

private theorem mem_harmSemicircle_x_bounds {p : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ semicircleSet (1 / 2) (1 / 2)) : 0 ≤ p.ofLp 0 ∧ p.ofLp 0 ≤ 1 := by
  rw [mem_semicircleSet_iff] at hp
  have hsq : (p.ofLp 0 - 1 / 2) ^ 2 ≤ (1 / 2) ^ 2 := by linarith [sq_nonneg (p.ofLp 1)]
  have habs := abs_le_of_sq_le_sq' hsq (by norm_num)
  exact ⟨by linarith [habs.1], by linarith [habs.2]⟩

private theorem mkPlane_one_zero_mem_harmSemicircle :
    mkPlane 1 0 ∈ semicircleSet (1 / 2) (1 / 2) := by
  rw [mem_semicircleSet_iff]; norm_num

private theorem mkPlane_zero_zero_mem_harmSemicircle :
    mkPlane 0 0 ∈ semicircleSet (1 / 2) (1 / 2) := by
  rw [mem_semicircleSet_iff]; norm_num

/-- First constrained quantization error `Q_1` on `semicircleSet (1 / 2) (1 / 2)`. -/
theorem harmSemicircle_error_one :
    constrainedQuantizationError harmMeasure (semicircleSet (1 / 2) (1 / 2)) 1 =
      (Real.pi ^ 2 - 6 * (-2 + (Real.log 2) ^ 2 + Real.log 16)) / 12 := by
  have hR : (semicircleSet (1 / 2) (1 / 2)).Nonempty :=
    ⟨mkPlane 1 0, mkPlane_one_zero_mem_harmSemicircle⟩
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.log_pow]; norm_num
  have hlog16 : Real.log 16 = 4 * Real.log 2 := by
    rw [show (16 : ℝ) = (2 : ℝ) ^ 4 by norm_num, Real.log_pow]; norm_num
  have hval : distortionError harmMeasure ({mkPlane 1 0} : Finset (EuclideanSpace ℝ (Fin 2))) =
      (Real.pi ^ 2 - 6 * (-2 + (Real.log 2) ^ 2 + Real.log 16)) / 12 := by
    rw [harmSemicircle_singleton_distortion mkPlane_one_zero_mem_harmSemicircle,
      mkPlane_ofLp_zero, hlog4, hlog16]
    ring
  refine le_antisymm ?_ ?_
  · rw [← hval]
    exact constrainedQuantizationError_le (by simpa using mkPlane_one_zero_mem_harmSemicircle)
      le_rfl le_rfl
  · refine le_constrainedQuantizationError hR le_rfl fun β hsub h1 hle ↦ ?_
    obtain ⟨p, rfl⟩ := Finset.card_eq_one.1 (le_antisymm hle h1)
    have hp := hsub (Finset.mem_singleton_self p)
    rw [harmSemicircle_singleton_distortion hp, hlog4, hlog16]
    have hx1 : p.ofLp 0 ≤ 1 := (mem_harmSemicircle_x_bounds hp).2
    have hcoeff : 6 - 12 * Real.log 2 < 0 := by linarith [half_lt_log2]
    nlinarith

/-- Constrained optimal `1`-point set on `semicircleSet (1 / 2) (1 / 2)`. -/
theorem harmSemicircle_opt_one (β : Finset (EuclideanSpace ℝ (Fin 2))) :
    IsConstrainedOptimalSet harmMeasure (semicircleSet (1 / 2) (1 / 2)) 1 β ↔
      β = {mkPlane 1 0} := by
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.log_pow]; norm_num
  have hlog16 : Real.log 16 = 4 * Real.log 2 := by
    rw [show (16 : ℝ) = (2 : ℝ) ^ 4 by norm_num, Real.log_pow]; norm_num
  constructor
  · rintro ⟨hsub, _, hcard, hq, _⟩
    obtain ⟨p, rfl⟩ := Finset.card_eq_one.1 hcard
    have hp := hsub (Finset.mem_singleton_self p)
    rw [harmSemicircle_singleton_distortion hp, harmSemicircle_error_one, hlog4, hlog16] at hq
    have hcoeff : 6 - 12 * Real.log 2 < 0 := by linarith [half_lt_log2]
    have hx_eq : p.ofLp 0 = 1 := by
      have hprod : (6 - 12 * Real.log 2) * (2 * p.ofLp 0 - 2) = 0 := by linarith
      rcases mul_eq_zero.1 hprod with h0 | h0 <;> linarith
    obtain rfl := mem_semicircleSet_inj_ofLp_zero hp mkPlane_one_zero_mem_harmSemicircle
      (by simp [hx_eq])
    rfl
  · rintro rfl
    refine isConstrainedOptimalSet_singleton mkPlane_one_zero_mem_harmSemicircle ?_
    rw [harmSemicircle_singleton_distortion mkPlane_one_zero_mem_harmSemicircle,
      harmSemicircle_error_one, hlog4, hlog16]
    simp only [mkPlane_ofLp_zero]; ring

private theorem summable_shift_one {f : ℕ → ℝ} (hf : Summable f) :
    Summable (fun m : ℕ ↦ f (m + 1)) :=
  (summable_nat_add_iff 1).2 hf

private theorem tsum_shift_one {f : ℕ → ℝ} (hf : Summable f) :
    (∑' m : ℕ, f (m + 1)) = (∑' k : ℕ, f k) - f 0 :=
  eq_sub_of_add_eq' hf.tsum_eq_zero_add.symm

private theorem harmSemicircle_pair_distortion {p₁ p₂ : EuclideanSpace ℝ (Fin 2)}
    (hp₁ : p₁ ∈ semicircleSet (1 / 2) (1 / 2)) (hp₂ : p₂ ∈ semicircleSet (1 / 2) (1 / 2))
    (hle : p₁.ofLp 0 ≤ p₂.ofLp 0) :
    distortionError harmMeasure ({p₁, p₂} : Finset (EuclideanSpace ℝ (Fin 2))) =
      (Real.pi ^ 2 - 6 * (Real.log 2) ^ 2 - 6 * p₂.ofLp 0 +
        (18 - 24 * Real.log 2) * p₁.ofLp 0) / 12 := by
  have hne : ({p₁, p₂} : Finset (EuclideanSpace ℝ (Fin 2))).Nonempty :=
    ⟨p₁, Finset.mem_insert_self _ _⟩
  rw [distortionError_harmMeasure hne]
  let f : ℕ → ℝ := fun k ↦ (1 / 2 : ℝ) ^ (k + 1) *
    pointSqDistToSet (toPlane (1 / ((k : ℝ) + 1)))
      (({p₁, p₂} : Finset _) : Set (EuclideanSpace ℝ (Fin 2)))
  have hpt : ∀ x : ℝ,
      pointSqDistToSet (toPlane x) (({p₁, p₂} : Finset _) : Set (EuclideanSpace ℝ (Fin 2))) =
        min (sqDistReal x p₁) (sqDistReal x p₂) := fun x ↦ by
    rw [pointSqDistToSet_finset_eq_inf' _ hne,
      Finset.inf'_insert (H := Finset.singleton_nonempty p₂), Finset.inf'_singleton,
      ← sqDistReal_def, ← sqDistReal_def]
  have hf_ge : ∀ m : ℕ, f (m + 1) =
      (1 / 2 : ℝ) ^ (m + 2) * sqDistReal (1 / ((m : ℝ) + 2)) p₁ := fun m ↦ by
    simp only [f, hpt, Nat.cast_add, Nat.cast_one]
    rw [show (m : ℝ) + 1 + 1 = (m : ℝ) + 2 by ring]
    have hmin : sqDistReal (1 / ((m : ℝ) + 2)) p₁ ≤ sqDistReal (1 / ((m : ℝ) + 2)) p₂ := by
      rw [sqDistReal_mem_semicircleSet hp₁, sqDistReal_mem_semicircleSet hp₂]
      have hm2 : (1 / ((m : ℝ) + 2)) ≤ 1 / 2 :=
        one_div_le_one_div_of_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) m])
      nlinarith
    rw [min_eq_left hmin]
  have hf0 : f 0 = (1 / 2 : ℝ) * (1 - p₂.ofLp 0) := by
    simp only [f, hpt, CharP.cast_eq_zero, zero_add, pow_one, div_one]
    have hmin : sqDistReal 1 p₂ ≤ sqDistReal 1 p₁ := by
      rw [sqDistReal_mem_semicircleSet hp₁, sqDistReal_mem_semicircleSet hp₂]; nlinarith
    rw [min_eq_right hmin, sqDistReal_mem_semicircleSet hp₂]; ring
  have htail_eq : (fun m : ℕ ↦ f (m + 1)) = fun m : ℕ ↦
      ((1 / 2 : ℝ) ^ (m + 2) / ((m : ℝ) + 2) ^ 2 -
        2 * p₁.ofLp 0 * ((1 / 2 : ℝ) ^ (m + 2) / ((m : ℝ) + 2))) +
        p₁.ofLp 0 * (1 / 2 : ℝ) ^ (m + 2) := by
    ext m
    rw [hf_ge m, sqDistReal_mem_semicircleSet hp₁]
    have hm2 : (m : ℝ) + 2 ≠ 0 := by positivity
    field_simp [hm2]; ring
  have hs2 : Summable (fun m : ℕ ↦ (1 / 2 : ℝ) ^ (m + 2) / ((m : ℝ) + 2) ^ 2) :=
    (summable_shift_one summable_harm_dilog).congr fun m ↦ by push_cast; ring_nf
  have hs1 : Summable (fun m : ℕ ↦ 2 * p₁.ofLp 0 * ((1 / 2 : ℝ) ^ (m + 2) / ((m : ℝ) + 2))) :=
    (summable_shift_one (summable_harm_log2.mul_left (2 * p₁.ofLp 0))).congr fun m ↦ by
      push_cast; ring_nf
  have hs0 : Summable (fun m : ℕ ↦ p₁.ofLp 0 * (1 / 2 : ℝ) ^ (m + 2)) :=
    (summable_shift_one (summable_geom_half.mul_left (p₁.ofLp 0))).congr fun m ↦ by ring_nf
  have hsum_f : Summable f := (summable_nat_add_iff 1).1 (htail_eq ▸ (hs2.sub hs1).add hs0)
  have ht2 : (∑' m : ℕ, (1 / 2 : ℝ) ^ (m + 2) / ((m : ℝ) + 2) ^ 2) =
      Real.pi ^ 2 / 12 - (Real.log 2) ^ 2 / 2 - 1 / 2 := by
    have h := tsum_shift_one summable_harm_dilog
    rw [hasSum_harm_dilog.tsum_eq] at h
    rw [show (∑' m : ℕ, (1 / 2 : ℝ) ^ (m + 2) / ((m : ℝ) + 2) ^ 2) =
      ∑' m : ℕ, (1 / 2 : ℝ) ^ (m + 1 + 1) / (((m + 1 : ℕ) : ℝ) + 1) ^ 2 from
      tsum_congr fun m ↦ by push_cast; ring_nf, h]
    norm_num
  have ht1 : (∑' m : ℕ, 2 * p₁.ofLp 0 * ((1 / 2 : ℝ) ^ (m + 2) / ((m : ℝ) + 2))) =
      2 * p₁.ofLp 0 * (Real.log 2 - 1 / 2) := by
    rw [tsum_mul_left]
    have h := tsum_shift_one summable_harm_log2
    rw [hasSum_harm_log2.tsum_eq] at h
    rw [show (∑' m : ℕ, (1 / 2 : ℝ) ^ (m + 2) / ((m : ℝ) + 2)) =
      ∑' m : ℕ, (1 / 2 : ℝ) ^ (m + 1 + 1) / (((m + 1 : ℕ) : ℝ) + 1) from
      tsum_congr fun m ↦ by push_cast; ring_nf, h]
    norm_num
  have ht0 : (∑' m : ℕ, p₁.ofLp 0 * (1 / 2 : ℝ) ^ (m + 2)) = p₁.ofLp 0 * (1 / 2) := by
    rw [tsum_mul_left]
    have h := tsum_shift_one summable_geom_half
    rw [hasSum_geom_half.tsum_eq] at h
    rw [show (∑' m : ℕ, (1 / 2 : ℝ) ^ (m + 2)) = ∑' m : ℕ, (1 / 2 : ℝ) ^ (m + 1 + 1) from
      tsum_congr fun m ↦ by ring_nf, h]
    norm_num
  change ∑' k : ℕ, f k = _
  rw [hsum_f.tsum_eq_zero_add, hf0, htail_eq, (hs2.sub hs1).tsum_add hs0, hs2.tsum_sub hs1,
    ht2, ht1, ht0]
  ring

private theorem harmSemicircle_pair_ge {a b : EuclideanSpace ℝ (Fin 2)}
    (ha : a ∈ semicircleSet (1 / 2) (1 / 2)) (hb : b ∈ semicircleSet (1 / 2) (1 / 2)) :
    (Real.pi ^ 2 - 6 - 6 * (Real.log 2) ^ 2) / 12 ≤
      distortionError harmMeasure ({a, b} : Finset (EuclideanSpace ℝ (Fin 2))) := by
  have hcoeff2 : 0 < 18 - 24 * Real.log 2 := by linarith [two_mul_log2_lt_three_halves]
  have ha_bd := mem_harmSemicircle_x_bounds ha
  have hb_bd := mem_harmSemicircle_x_bounds hb
  rcases le_total (a.ofLp 0) (b.ofLp 0) with hle | hle
  · rw [harmSemicircle_pair_distortion ha hb hle]; nlinarith [hb_bd.2, ha_bd.1]
  · rw [Finset.pair_comm, harmSemicircle_pair_distortion hb ha hle]; nlinarith [ha_bd.2, hb_bd.1]

/-- Second constrained quantization error `Q_2` on `semicircleSet (1 / 2) (1 / 2)`. -/
theorem harmSemicircle_error_two :
    constrainedQuantizationError harmMeasure (semicircleSet (1 / 2) (1 / 2)) 2 =
      (Real.pi ^ 2 - 6 - 6 * (Real.log 2) ^ 2 - 12 * Real.log 2 + 6 * Real.log 4) / 12 := by
  have hR : (semicircleSet (1 / 2) (1 / 2)).Nonempty :=
    ⟨mkPlane 1 0, mkPlane_one_zero_mem_harmSemicircle⟩
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.log_pow]; norm_num
  have hsub2 : (({mkPlane 1 0, mkPlane 0 0} : Finset _) : Set (EuclideanSpace ℝ (Fin 2))) ⊆
      semicircleSet (1 / 2) (1 / 2) := by
    intro p hp
    simp only [Finset.coe_insert, Finset.coe_singleton, mem_insert_iff, mem_singleton_iff] at hp
    rcases hp with rfl | rfl <;>
      first | exact mkPlane_one_zero_mem_harmSemicircle | exact mkPlane_zero_zero_mem_harmSemicircle
  have hval : distortionError harmMeasure
      (({mkPlane 1 0, mkPlane 0 0} : Finset _) : Set (EuclideanSpace ℝ (Fin 2))) =
      (Real.pi ^ 2 - 6 - 6 * (Real.log 2) ^ 2 - 12 * Real.log 2 + 6 * Real.log 4) / 12 := by
    rw [Finset.pair_comm, harmSemicircle_pair_distortion mkPlane_zero_zero_mem_harmSemicircle
      mkPlane_one_zero_mem_harmSemicircle (by norm_num), hlog4]
    simp only [mkPlane_ofLp_zero]; ring
  refine le_antisymm ?_ ?_
  · rw [← hval]
    exact constrainedQuantizationError_le hsub2
      (Finset.card_pos.2 ⟨mkPlane 1 0, Finset.mem_insert_self _ _⟩) Finset.card_le_two
  · refine le_constrainedQuantizationError hR (by norm_num) fun β hsub h1 hle ↦ ?_
    rcases Nat.lt_trichotomy β.card 2 with hc1 | hc2 | hc3
    · have hcard1 : β.card = 1 := le_antisymm (Nat.lt_succ_iff.1 hc1) h1
      have h1_le : constrainedQuantizationError harmMeasure (semicircleSet (1 / 2) (1 / 2)) 1 ≤
          distortionError harmMeasure (β : Set (EuclideanSpace ℝ (Fin 2))) :=
        constrainedQuantizationError_le hsub h1 hcard1.le
      have hlog16 : Real.log 16 = 4 * Real.log 2 := by
        rw [show (16 : ℝ) = (2 : ℝ) ^ 4 by norm_num, Real.log_pow]; norm_num
      have hcoeff2 : 0 < 18 - 24 * Real.log 2 := by linarith [two_mul_log2_lt_three_halves]
      rw [harmSemicircle_error_one, hlog16] at h1_le
      rw [hlog4]; linarith
    · obtain ⟨a, b, _, rfl⟩ := Finset.card_eq_two.1 hc2
      have hge := harmSemicircle_pair_ge (hsub (Finset.mem_insert_self a {b}))
        (hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self b)))
      rw [hlog4]; linarith
    · exact absurd hle (not_le_of_gt hc3)

/-- Constrained optimal `2`-point set on `semicircleSet (1 / 2) (1 / 2)`. -/
theorem harmSemicircle_opt_two (β : Finset (EuclideanSpace ℝ (Fin 2))) :
    IsConstrainedOptimalSet harmMeasure (semicircleSet (1 / 2) (1 / 2)) 2 β ↔
      β = {mkPlane 1 0, mkPlane 0 0} := by
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.log_pow]; norm_num
  have hlog16 : Real.log 16 = 4 * Real.log 2 := by
    rw [show (16 : ℝ) = (2 : ℝ) ^ 4 by norm_num, Real.log_pow]; norm_num
  have hcoeff2 : 0 < 18 - 24 * Real.log 2 := by linarith [two_mul_log2_lt_three_halves]
  have hlt : constrainedQuantizationError harmMeasure (semicircleSet (1 / 2) (1 / 2)) 2 <
      constrainedQuantizationError harmMeasure (semicircleSet (1 / 2) (1 / 2)) 1 := by
    rw [harmSemicircle_error_two, harmSemicircle_error_one, hlog4, hlog16]; linarith
  constructor
  · rintro ⟨hsub, _, hcard, hq, _⟩
    obtain ⟨a, b, _, rfl⟩ := Finset.card_eq_two.1 hcard
    have ha := hsub (Finset.mem_insert_self a {b})
    have hb := hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self b))
    have ha_bd := mem_harmSemicircle_x_bounds ha
    have hb_bd := mem_harmSemicircle_x_bounds hb
    rw [harmSemicircle_error_two, hlog4] at hq
    rcases le_total (a.ofLp 0) (b.ofLp 0) with hle_ab | hle_ba
    · rw [harmSemicircle_pair_distortion ha hb hle_ab] at hq
      obtain rfl := mem_semicircleSet_inj_ofLp_zero ha mkPlane_zero_zero_mem_harmSemicircle
        (by simp; nlinarith [hb_bd.2, ha_bd.1])
      obtain rfl := mem_semicircleSet_inj_ofLp_zero hb mkPlane_one_zero_mem_harmSemicircle
        (by simp; nlinarith [hb_bd.2, ha_bd.1])
      exact Finset.pair_comm _ _
    · rw [Finset.pair_comm, harmSemicircle_pair_distortion hb ha hle_ba] at hq
      obtain rfl := mem_semicircleSet_inj_ofLp_zero hb mkPlane_zero_zero_mem_harmSemicircle
        (by simp; nlinarith [ha_bd.2, hb_bd.1])
      obtain rfl := mem_semicircleSet_inj_ofLp_zero ha mkPlane_one_zero_mem_harmSemicircle
        (by simp; nlinarith [ha_bd.2, hb_bd.1])
      rfl
  · rintro rfl
    have hsub2 : (({mkPlane 1 0, mkPlane 0 0} : Finset _) : Set (EuclideanSpace ℝ (Fin 2))) ⊆
        semicircleSet (1 / 2) (1 / 2) := by
      intro p hp
      simp only [Finset.coe_insert, Finset.coe_singleton, mem_insert_iff, mem_singleton_iff] at hp
      rcases hp with rfl | rfl <;> first
        | exact mkPlane_one_zero_mem_harmSemicircle
        | exact mkPlane_zero_zero_mem_harmSemicircle
    refine isConstrainedOptimalSet_of_lt_prev le_rfl hlt hsub2
      (Finset.card_pos.2 ⟨mkPlane 1 0, Finset.mem_insert_self _ _⟩) Finset.card_le_two ?_
    rw [Finset.pair_comm, harmSemicircle_pair_distortion mkPlane_zero_zero_mem_harmSemicircle
      mkPlane_one_zero_mem_harmSemicircle (by norm_num), harmSemicircle_error_two, hlog4]
    simp only [mkPlane_ofLp_zero]; ring

/-- Non-existence of constrained optimal `n`-point sets on `semicircleSet (1 / 2) (1 / 2)` for
all `n ≥ 3`. -/
theorem harmSemicircle_not_opt_ge3 {n : ℕ} (hn : 3 ≤ n) :
    ¬ ∃ β : Finset (EuclideanSpace ℝ (Fin 2)),
      IsConstrainedOptimalSet harmMeasure (semicircleSet (1 / 2) (1 / 2)) n β :=
  not_exists_isConstrainedOptimalSet_semicircleSet
    harmMeasure_compl_range_toPlane (1 / 2) (1 / 2) hn

/-! ### 5. Equilateral triangle constraint geometry (`§5.2`) -/

/-- Union of the two lateral sides `R₁ ∪ R₂` of the unit-base equilateral triangle on `[0, 1]`. -/
def harmTriSet : Set (EuclideanSpace ℝ (Fin 2)) :=
  triRightSide 0 1 ∪ triLeftSide 0 1

/-- Definitional equation for `harmTriSet`. -/
theorem harmTriSet_def : harmTriSet = triRightSide 0 1 ∪ triLeftSide 0 1 :=
  rfl

/-- Orthogonal decomposition along `R₂` (`U₂(t) = triLeftPt 0 t`). -/
theorem sqDistReal_harmU2 (t x : ℝ) :
    sqDistReal x (triLeftPt 0 t) = (3 / 4 : ℝ) * x ^ 2 + (1 / 4 : ℝ) * (x - t) ^ 2 := by
  rw [sqDistReal_triLeftPt]
  ring

/-- Orthogonal decomposition along `R₁` (`U₁(t) = triRightPt 1 t`). -/
theorem sqDistReal_harmU1 (t x : ℝ) :
    sqDistReal x (triRightPt 1 t) =
      (3 / 4 : ℝ) * x ^ 2 + (1 / 4 : ℝ) * (x - t) ^ 2 + (3 / 4 : ℝ) * (1 - 2 * x) := by
  rw [sqDistReal_triRightPt]
  ring

/-- Membership of `triLeftPt 0 t` in `harmTriSet` for `t ∈ [0, 2]`. -/
theorem triLeftPt_mem_harmTriSet {t : ℝ} (h0 : 0 ≤ t) (h2 : t ≤ 2) :
    triLeftPt 0 t ∈ harmTriSet :=
  Or.inr (triLeftPt_mem_triLeftSide h0 (by linarith))

/-- Membership of `triRightPt 1 t` in `harmTriSet` for `t ∈ [-1, 1]`. -/
theorem triRightPt_mem_harmTriSet {t : ℝ} (h1 : -1 ≤ t) (h2 : t ≤ 1) :
    triRightPt 1 t ∈ harmTriSet :=
  Or.inl (triRightPt_mem_triRightSide (by linarith) h2)

/-- Pullback map `harmTriSet → ℝ` inverting `triRightPt 1` on `x ≥ 1/2` and `triLeftPt 0` on
`x < 1/2`. -/
def harmTriPullback (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  if 1 / 2 ≤ p.ofLp 0 then 4 * p.ofLp 0 - 3 else 4 * p.ofLp 0

/-- Definitional equation for `harmTriPullback`. -/
theorem harmTriPullback_def (p : EuclideanSpace ℝ (Fin 2)) :
    harmTriPullback p = if 1 / 2 ≤ p.ofLp 0 then 4 * p.ofLp 0 - 3 else 4 * p.ofLp 0 :=
  rfl

/-- Pullback value on `triLeftPt 0 t` for `t < 2`. -/
@[simp]
theorem harmTriPullback_triLeftPt {t : ℝ} (hlt : t < 2) :
    harmTriPullback (triLeftPt 0 t) = t := by
  rw [harmTriPullback_def, triLeftPt_ofLp_zero]
  split_ifs <;> linarith

/-- Pullback value on `triRightPt 1 t` for `-1 ≤ t`. -/
@[simp]
theorem harmTriPullback_triRightPt {t : ℝ} (hge : -1 ≤ t) :
    harmTriPullback (triRightPt 1 t) = t := by
  rw [harmTriPullback_def, triRightPt_ofLp_zero]
  split_ifs <;> linarith

/-- Reconstruction of `p ∈ harmTriSet` when `1 / 2 ≤ p.ofLp 0`. -/
theorem eq_triRightPt_of_mem_harmTriSet {p : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ harmTriSet) (hge : 1 / 2 ≤ p.ofLp 0) :
    p = triRightPt 1 (harmTriPullback p) := by
  rw [harmTriPullback_def]
  split_ifs
  rcases hp with ⟨h1, h2, h3⟩ | ⟨_, h2, h3⟩
  · obtain ⟨t, _, rfl⟩ := exists_eq_triRightPt_of_mem (a := 0) (b := 1) ⟨h1, h2, h3⟩
    simp only [triRightPt_ofLp_zero]
    congr 1; ring
  · have hx : p.ofLp 0 = 1 / 2 := by linarith
    rw [← mkPlane_ofLp p, triRightPt_def, mkPlane_eq_iff]
    simp only [mkPlane_ofLp_zero]
    refine ⟨by linarith, ?_⟩
    rw [h3, hx]; ring

/-- Reconstruction of `p ∈ harmTriSet` when `p.ofLp 0 < 1 / 2`. -/
theorem eq_triLeftPt_of_mem_harmTriSet {p : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ harmTriSet) (hlt : p.ofLp 0 < 1 / 2) :
    p = triLeftPt 0 (harmTriPullback p) := by
  rw [harmTriPullback_def]
  split_ifs
  · exact absurd hlt (not_lt.2 ‹_›)
  · rcases hp with ⟨h1, _, _⟩ | ⟨h1, h2, h3⟩
    · exact absurd hlt (not_lt.2 (by linarith))
    · obtain ⟨t, _, rfl⟩ := exists_eq_triLeftPt_of_mem (a := 0) (b := 1) ⟨h1, h2, h3⟩
      simp only [triLeftPt_ofLp_zero]
      congr 1; ring

end Papers.arxiv_2507_07923

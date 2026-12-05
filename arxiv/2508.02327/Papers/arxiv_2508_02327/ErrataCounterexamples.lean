module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4
formalization) from: Jean-Marcel T. Dje, Eyram A. K. Schwinger, and Benoit F.
Sehba, "Some inequalities for the beta function and its ratios", arXiv:2508.02327,
https://arxiv.org/abs/2508.02327. Original paper copyright (c) 2026 the authors,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in
Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2508_02327/README.md. -/

public import Mathlib.NumberTheory.Harmonic.EulerMascheroni
public import Mathlib.Probability.Distributions.Beta

import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.Analysis.SpecialFunctions.Beta.Basic

/-!
# Counterexamples for Statement Discrepancies

Concrete counterexamples on genuine real-analytic and `ProbabilityTheory.beta` objects documenting
four statement discrepancies in Dje–Schwinger–Sehba (*Some inequalities for the beta function and
its ratios*, `arXiv:2508.02327`, `1_Revision_2_bis_final.tex`),
satisfying every standing and local hypothesis of the corresponding source statements.

## Main declarations

- **Generating integration-by-parts lemma convergence hypotheses**:
  - `Papers.arxiv_2508_02327.generating_lemma_lhs_not_integrable`: without `0 < x + k - l`, the
    first left-hand integral `∫ t in 0..1, t ^ (x + k - l - 1) * (1 - t) ^ (y - h)` can fail to
    be interval-integrable even when `0 < k`, `0 < x`, `0 < y`, and `-1 < y - h`.
  - `Papers.arxiv_2508_02327.generating_lemma_rhs_not_integrable`: without `-1 < y - h`, the
    right-hand integral `∫ t in 0..1, t ^ (x + k - l) * (1 - t) ^ (y - h - 1) * Real.log t` can
    fail to be interval-integrable even when `0 < k`, `0 < x`, `0 < y`, and `0 < x + k - l`.
- **Upper-bound comparison threshold for `y > 2`**:
  - `Papers.arxiv_2508_02327.compare1c_counterexample`: concrete parameters `2 < y` and
    `0 < a < b < y / (y - 2)` reversing the claimed strict upper-bound comparison.
  - `Papers.arxiv_2508_02327.compare1c_deriv_neg_at_threshold`: for every `2 < y`, the auxiliary
    derivative `f'(x) = Real.log (x / (x + y)) + 1 / x + (y - 1) / (x + y)` evaluated at the
    inflection threshold `x = y / (y - 2)` is strictly negative rather than nonnegative.
- **Concave-tangent upper bound for `B(b, y) / B(a, y)`**:
  - `Papers.arxiv_2508_02327.main6_counterexample`: concrete parameters `0 < a < b` and `0 < y`
    for which `B(b, y) / B(a, y)` strictly exceeds the stated upper bound.
- **Digamma upper-bound comparison between Guo–Qi and Alzer**:
  - `Papers.arxiv_2508_02327.guo_upper_gt_alzer_upper_counterexample`: concrete parameter `0 < x`
    (`x = 100`) where the Guo–Qi upper bound `Real.log (x + Real.exp (-γ)) - 1 / x` strictly
    exceeds the Alzer upper bound `Real.log x - 1 / (2 * x)`.

## Source correspondence

Discrepancy witnesses for `1_Revision_2_bis_final.tex`:
- `\label{lem:keylem}`, `\label{eq:integparts1}` (lines 302–306):
  `Papers.arxiv_2508_02327.generating_lemma_lhs_not_integrable`,
  `Papers.arxiv_2508_02327.generating_lemma_rhs_not_integrable`.
- `\label{lem:compare1}` item (c), `\label{eq:compare14}` (lines 376–377 and proof line 406):
  `Papers.arxiv_2508_02327.compare1c_counterexample`,
  `Papers.arxiv_2508_02327.compare1c_deriv_neg_at_threshold`.
- `\label{thm:main6}`, `\label{eq:main6}` (lines 594–601):
  `Papers.arxiv_2508_02327.main6_counterexample`.
- Section 4, remark comparing `\label{eq:Guo}` and `\label{eq:Alzerpsi}` (line 881):
  `Papers.arxiv_2508_02327.guo_upper_gt_alzer_upper_counterexample`.

## Formalization Notes

1. **`\label{lem:keylem}` (`\label{eq:integparts1}`, lines 302–306)**: The statement allows
   arbitrary `h, l : ℝ` with `k : ℕ` (`0 < k`) and `x, y > 0`, omitting the endpoint convergence
   conditions `0 < x + k - l` (at `t = 0`) and `-1 < y - h` (at `t = 1`). Every downstream
   specialization in the paper satisfies both conditions (`l = k` or `l = 0`, and `h ∈ {0, 1}`
   with `y > 0` or `y > 1`).
2. **`\label{lem:compare1}` item (c) (`\label{eq:compare14}`, lines 376–377 and line 406)**: For
   `2 < y`, `x₀ = y / (y - 2)` is the zero of `f''(x)`, not of `f'(x)`; in fact
   `f'(x₀) = 2 - 4 / y - Real.log (y - 1) < 0`, so `f'` changes sign strictly inside `(0, x₀)` and
   the inequality reverses near `x₀` (for instance at `a = 1`, `b = 3 / 2`, `y = 5`).
3. **`\label{thm:main6}` (`\label{eq:main6}`, lines 594–601)**: Passing from
   `\label{eq:integparts6}` to `\label{eq:diffmain6}` (lines 614–618) writes `+ y / (x + y)`
   instead of `+ 1 / (x + y)` when relating `∂_x B(x, y + 1) / B(x, y + 1)` to
   `∂_x B(x, y) / B(x, y)`, placing exponent `y` rather than `1` on `(b + y) / (a + y)`. When
   `0 < y < 1`, this makes the stated upper bound strictly smaller than `B(b, y) / B(a, y)` (for
   instance at `a = 1`, `b = 2`, `y = 1 / 2`).
4. **Section 4 remark comparing `\label{eq:Guo}` and `\label{eq:Alzerpsi}` (line 881)**: The text
   asserts that the Guo–Qi upper bound `Real.log (x + Real.exp (-γ)) - 1 / x` is smaller than the
   Alzer upper bound `Real.log x - 1 / (2 * x)` for `x > 0`. Because `γ < 2 / 3`, we have
   `Real.exp (-γ) > 20 / 39 > 1 / 2`, so for large `x > 0` (for instance `x = 100`) the Guo–Qi
   upper bound strictly exceeds the Alzer upper bound.
-/

public section

namespace Papers.arxiv_2508_02327

open MeasureTheory

/-! ### Counterexamples for the Generating Integration-by-Parts Lemma -/

/-- Witness `k = 1`, `h = 0`, `l = 2`, `x = 1`, `y = 1` showing that without `0 < x + k - l`, the
first integral `∫ t in 0..1, t ^ (x + k - l - 1) * (1 - t) ^ (y - h)` in the generating lemma fails
to be interval-integrable on `[0, 1]` despite satisfying `0 < k`, `0 < x`, `0 < y`, and
`-1 < y - h`. -/
theorem generating_lemma_lhs_not_integrable :
    ∃ (k : ℕ) (h l x y : ℝ), 0 < k ∧ 0 < x ∧ 0 < y ∧ -1 < y - h ∧
      ¬ IntervalIntegrable
        (fun t : ℝ ↦ t ^ (x + (k : ℝ) - l - 1) * (1 - t) ^ (y - h)) volume 0 1 := by
  refine ⟨1, 0, 2, 1, 1, Nat.zero_lt_one, zero_lt_one, zero_lt_one, by norm_num, fun hint ↦ ?_⟩
  have hIoo : IntegrableOn
      (fun t : ℝ ↦ t ^ ((0 : ℝ) - 1) * (1 - t) ^ ((2 : ℝ) - 1)) (Set.Ioo 0 1) volume := by
    refine ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp hint).congr_fun
      (fun t _ ↦ ?_) measurableSet_Ioo
    norm_num
  exact lt_irrefl (0 : ℝ) (TauCeti.integrableOn_rpow_mul_one_sub_rpow_iff.mp hIoo).1

/-- Witness `k = 1`, `h = 2`, `l = 1`, `x = 1`, `y = 1` showing that without `-1 < y - h`, the
right-hand integral `∫ t in 0..1, t ^ (x + k - l) * (1 - t) ^ (y - h - 1) * Real.log t` in the
generating lemma fails to be interval-integrable on `[0, 1]` despite satisfying `0 < k`, `0 < x`,
`0 < y`, and `0 < x + k - l`. -/
theorem generating_lemma_rhs_not_integrable :
    ∃ (k : ℕ) (h l x y : ℝ), 0 < k ∧ 0 < x ∧ 0 < y ∧ 0 < x + (k : ℝ) - l ∧
      ¬ IntervalIntegrable
        (fun t : ℝ ↦ t ^ (x + (k : ℝ) - l) * (1 - t) ^ (y - h - 1) * Real.log t) volume 0 1 := by
  refine ⟨1, 2, 1, 1, 1, Nat.zero_lt_one, zero_lt_one, zero_lt_one, by norm_num, fun hint ↦ ?_⟩
  have hhalf : IntervalIntegrable
      (fun t : ℝ ↦ t ^ ((1 : ℝ) + (1 : ℕ) - 1) * (1 - t) ^ ((1 : ℝ) - 2 - 1) * Real.log t)
      volume (1 / 2) 1 :=
    hint.mono_set (by
      rw [Set.uIcc_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1), Set.uIcc_of_le zero_le_one]
      exact Set.Icc_subset_Icc_left (by norm_num))
  have hrefl : IntervalIntegrable
      (fun u : ℝ ↦ (1 - u) * (u ^ 2)⁻¹ * Real.log (1 - u)) volume 0 (1 / 2) := by
    have h := (hhalf.comp_sub_left 1).symm
    norm_num at h
    exact h
  have hg_int : IntegrableOn
      (fun u : ℝ ↦ (1 - u) * (u ^ 2)⁻¹ * Real.log (1 - u))
      (Set.Ioo (0 : ℝ) (1 / 2)) volume :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)).mp hrefl
  have hmeas : AEStronglyMeasurable (fun u : ℝ ↦ (1 / 2 : ℝ) * u ^ (-1 : ℝ))
      (volume.restrict (Set.Ioo (0 : ℝ) (1 / 2))) :=
    (continuousOn_const.mul (continuousOn_id.rpow_const fun u (hu : u ∈ Set.Ioo (0 : ℝ) (1 / 2)) ↦
      Or.inl hu.1.ne')).aestronglyMeasurable measurableSet_Ioo
  have hdom : IntegrableOn (fun u : ℝ ↦ (1 / 2 : ℝ) * u ^ (-1 : ℝ))
      (Set.Ioo (0 : ℝ) (1 / 2)) volume := by
    refine Integrable.mono hg_int hmeas (ae_restrict_of_forall_mem measurableSet_Ioo fun u hu ↦ ?_)
    have hu0 : 0 < u := hu.1
    have hu1 : u < 1 / 2 := hu.2
    have h1u : 1 / 2 < 1 - u := by linarith
    have hlog_le : Real.log (1 - u) ≤ -u := by
      linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < 1 - u)]
    have hlog_abs : u ≤ |Real.log (1 - u)| := by
      rw [abs_of_nonpos (by linarith)]
      linarith
    have hpow_mul : (u ^ 2)⁻¹ * u = u ^ (-1 : ℝ) := by
      rw [Real.rpow_neg_one]
      field_simp [hu0.ne']
    simp only [Real.norm_eq_abs]
    rw [abs_of_nonneg (by positivity), abs_mul, abs_mul,
      abs_of_nonneg (by linarith : 0 ≤ 1 - u), abs_of_nonneg (by positivity)]
    calc
      (1 / 2 : ℝ) * u ^ (-1 : ℝ)
          = (1 / 2 : ℝ) * ((u ^ 2)⁻¹ * u) := by rw [hpow_mul]
        _ ≤ (1 - u) * ((u ^ 2)⁻¹ * |Real.log (1 - u)|) := by gcongr
        _ = (1 - u) * (u ^ 2)⁻¹ * |Real.log (1 - u)| := by ring
  have hrpow : IntegrableOn (fun u : ℝ ↦ u ^ (-1 : ℝ)) (Set.Ioo (0 : ℝ) (1 / 2)) volume :=
    IntegrableOn.congr_fun (hdom.const_mul 2) (fun u _ ↦ by ring) measurableSet_Ioo
  have hlt := (intervalIntegral.integrableOn_Ioo_rpow_iff (by norm_num : (0 : ℝ) < 1 / 2)).mp hrpow
  exact lt_irrefl (-1 : ℝ) hlt

/-! ### Counterexample and Threshold Derivative Sign for the `y > 2` Bound Comparison -/

/-- Witness `a = 1`, `b = 3 / 2`, `y = 5` satisfying `2 < y` and `0 < a < b < y / (y - 2)` for
which `b ^ b * (a + y) ^ (a + y) / (a ^ a * (b + y) ^ (b + y))` is strictly smaller than
`((b + y) / (a + y)) ^ (1 - y) * (a / b)`. -/
theorem compare1c_counterexample :
    ∃ a b y : ℝ, 2 < y ∧ 0 < a ∧ a < b ∧ b < y / (y - 2) ∧
      b ^ b * (a + y) ^ (a + y) / (a ^ a * (b + y) ^ (b + y)) <
        ((b + y) / (a + y)) ^ (1 - y) * (a / b) := by
  refine ⟨1, 3 / 2, 5, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  let lhs : ℝ := (3 / 2 : ℝ) ^ (3 / 2 : ℝ) * (1 + 5 : ℝ) ^ (1 + 5 : ℝ) /
    ((1 : ℝ) ^ (1 : ℝ) * (3 / 2 + 5 : ℝ) ^ (3 / 2 + 5 : ℝ))
  let rhs : ℝ := ((3 / 2 + 5 : ℝ) / (1 + 5 : ℝ)) ^ (1 - 5 : ℝ) * ((1 : ℝ) / (3 / 2 : ℝ))
  change lhs < rhs
  refine lt_of_pow_lt_pow_left₀ 2 (by dsimp [rhs]; positivity) ?_
  have hlhs : lhs ^ 2 = (3 / 2 : ℝ) ^ 3 * (6 : ℝ) ^ 12 / (13 / 2 : ℝ) ^ 13 := by
    dsimp [lhs]
    rw [div_pow, mul_pow, mul_pow, ← Real.rpow_natCast ((3 / 2 : ℝ) ^ (3 / 2 : ℝ)) 2,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3 / 2),
      ← Real.rpow_natCast ((3 / 2 + 5 : ℝ) ^ (3 / 2 + 5 : ℝ)) 2,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3 / 2 + 5)]
    norm_num
  have hrhs : rhs ^ 2 = (12 / 13 : ℝ) ^ 8 * (4 / 9 : ℝ) := by
    dsimp [rhs]
    norm_num
  rw [hlhs, hrhs]
  norm_num

/-- For every `2 < y`, at the inflection point `x = y / (y - 2)` of `(x + 1) * log (x / (x + y))`,
its first derivative `Real.log (x / (x + y)) + 1 / x + (y - 1) / (x + y)` equals
`2 - 4 / y - Real.log (y - 1)` and is strictly negative. -/
theorem compare1c_deriv_neg_at_threshold {y : ℝ} (hy : 2 < y) :
    let x := y / (y - 2)
    Real.log (x / (x + y)) + 1 / x + (y - 1) / (x + y) < 0 := by
  intro x
  have hy0 : 0 < y := by linarith
  have hy1 : 0 < y - 1 := by linarith
  have hy2 : 0 < y - 2 := by linarith
  have hx_div : x / (x + y) = (y - 1)⁻¹ := by
    dsimp [x]
    field_simp
    ring
  have hrat : 1 / x + (y - 1) / (x + y) = 2 - 4 / y := by
    dsimp [x]
    field_simp
    ring
  rw [hx_div, Real.log_inv, add_assoc, hrat]
  let g : ℝ → ℝ := fun t ↦ 2 - 4 / t - Real.log (t - 1)
  have hg_deriv : ∀ t ∈ Set.Ici (2 : ℝ), HasDerivAt g (4 / t ^ 2 - 1 / (t - 1)) t := fun t ht ↦ by
    have ht0 : 0 < t := lt_of_lt_of_le zero_lt_two ht
    have ht1 : 0 < t - 1 := by linarith [Set.mem_Ici.mp ht]
    have hd_inv : HasDerivAt (fun u : ℝ ↦ 4 / u) (-(4 / t ^ 2)) t := by
      simpa [div_eq_mul_inv] using ((hasDerivAt_id t).inv ht0.ne').const_mul 4
    have hd_log : HasDerivAt (fun u : ℝ ↦ Real.log (u - 1)) (1 / (t - 1)) t := by
      simpa [one_div] using ((hasDerivAt_id t).sub_const 1).log ht1.ne'
    exact (((hasDerivAt_const t (2 : ℝ)).sub hd_inv).sub hd_log).congr_deriv (by ring)
  have hanti : StrictAntiOn g (Set.Ici 2) :=
    strictAntiOn_of_hasDerivWithinAt_neg (convex_Ici 2)
      (fun t ht ↦ (hg_deriv t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hg_deriv t (interior_subset ht)).hasDerivWithinAt)
      (fun t ht ↦ by
        have ht2 : 2 < t := by simpa [interior_Ici] using ht
        have ht0 : 0 < t := lt_trans zero_lt_two ht2
        have ht1 : 0 < t - 1 := by linarith
        have hrew : 4 / t ^ 2 - 1 / (t - 1) = -((t - 2) ^ 2 / (t ^ 2 * (t - 1))) := by
          field_simp
          ring
        rw [hrew, neg_lt_zero]
        have hsub : 0 < t - 2 := sub_pos.mpr ht2
        positivity)
  have hlt : g y < g 2 := hanti (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hy.le) hy
  have hg2 : g 2 = 0 := by
    dsimp [g]
    norm_num
  rw [hg2] at hlt
  dsimp [g] at hlt
  linarith

/-! ### Counterexample for the Concave-Tangent Beta-Ratio Upper Bound -/

/-- Witness `a = 1`, `b = 2`, `y = 1 / 2` showing that `ProbabilityTheory.beta b y /
ProbabilityTheory.beta a y` can strictly exceed
`exp ((α + β) * (b - a)) * ((a + y + 1) / (b + y + 1)) ^ (y * β) * (a / b) *
((b + y) / (a + y)) ^ y` for `0 < a < b` and `0 < y`. -/
theorem main6_counterexample :
    ∃ a b y : ℝ, 0 < a ∧ a < b ∧ 0 < y ∧
      let c := 1 - y / (b - a) * Real.log ((b + y + 1) / (a + y + 1))
      let α := Real.log c - 1
      let β := 1 / c
      Real.exp ((α + β) * (b - a)) * ((a + y + 1) / (b + y + 1)) ^ (y * β) *
          (a / b) * ((b + y) / (a + y)) ^ y <
        ProbabilityTheory.beta b y / ProbabilityTheory.beta a y := by
  refine ⟨1, 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
  intro c α β
  have hbeta_pos : 0 < ProbabilityTheory.beta 1 (1 / 2) :=
    ProbabilityTheory.beta_pos zero_lt_one (by norm_num)
  have hbeta_ratio :
      ProbabilityTheory.beta 2 (1 / 2) / ProbabilityTheory.beta 1 (1 / 2) = 2 / 3 := by
    have hstep : ProbabilityTheory.beta 2 (1 / 2) =
        (2 / 3) * ProbabilityTheory.beta 1 (1 / 2) := by
      have h1 := ProbabilityTheory.beta_add_one_left (a := (1 : ℝ)) (b := (1 / 2 : ℝ))
        one_ne_zero (by norm_num)
      rw [show (1 : ℝ) + 1 = 2 by norm_num, show (1 : ℝ) / (1 + 1 / 2) = 2 / 3 by norm_num] at h1
      exact h1
    rw [hstep, mul_div_cancel_right₀ _ hbeta_pos.ne']
  have hc_eq : c = 1 - (1 / 2 : ℝ) * Real.log (7 / 5) := by
    dsimp [c]
    norm_num
  have hlog75_le : Real.log (7 / 5) ≤ 2 / 5 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 7 / 5)]
  have hlog75_ge : 2 / 7 ≤ Real.log (7 / 5) := by
    have hinv : Real.log (7 / 5) = -Real.log (5 / 7) := by
      rw [← Real.log_inv]
      norm_num
    have h57 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 5 / 7)
    linarith
  have hc_ge : 4 / 5 ≤ c := by linarith
  have hc_le : c ≤ 6 / 7 := by linarith
  have hc_pos : 0 < c := by linarith
  have hab_le : (α + β) * ((2 : ℝ) - 1) ≤ 1 / 20 := by
    have hlogc : Real.log c ≤ c - 1 := Real.log_le_sub_one_of_pos hc_pos
    have hnum : (1 - c) ^ 2 ≤ (1 / 5 : ℝ) ^ 2 := by nlinarith
    have hdiv : (1 - c) ^ 2 / c ≤ (1 / 5 : ℝ) ^ 2 / (4 / 5) :=
      div_le_div₀ (by positivity) hnum (by norm_num) hc_ge
    calc
      (α + β) * ((2 : ℝ) - 1)
          = Real.log c - 1 + 1 / c := by dsimp [α, β]; ring
        _ ≤ (c - 1) - 1 + 1 / c := by linarith
        _ = (1 - c) ^ 2 / c := by field_simp [hc_pos.ne']; ring
        _ ≤ (1 / 5 : ℝ) ^ 2 / (4 / 5) := hdiv
        _ = 1 / 20 := by norm_num
  have hexp_le : Real.exp ((α + β) * ((2 : ℝ) - 1)) ≤ 20 / 19 := by
    have hexp20 : Real.exp (1 / 20) ≤ 20 / 19 := by
      have h1 := Real.add_one_le_exp (-1 / 20 : ℝ)
      rw [show (-1 / 20 : ℝ) = -(1 / 20) by norm_num, Real.exp_neg] at h1
      have h19 : (19 / 20 : ℝ) ≤ (Real.exp (1 / 20))⁻¹ := by linarith
      have hexp_pos : 0 < Real.exp (1 / 20) := Real.exp_pos _
      rw [le_inv_comm₀ (by norm_num) hexp_pos] at h19
      norm_num at h19
      exact h19
    exact (Real.exp_le_exp.mpr hab_le).trans hexp20
  have hyβ_ge : (1 / 2 : ℝ) ≤ (1 / 2 : ℝ) * β := by
    have hβ_ge : 1 ≤ β := by
      dsimp [β]
      exact one_le_one_div hc_pos (by linarith)
    linarith
  have hrpow1_le : ((1 + 1 / 2 + 1 : ℝ) / (2 + 1 / 2 + 1)) ^ ((1 / 2 : ℝ) * β) ≤
      (5 / 7 : ℝ) ^ (1 / 2 : ℝ) := by
    rw [show ((1 + 1 / 2 + 1 : ℝ) / (2 + 1 / 2 + 1)) = 5 / 7 by norm_num]
    exact Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hyβ_ge
  have hrpow_prod_lt :
      (5 / 7 : ℝ) ^ (1 / 2 : ℝ) * ((1 : ℝ) / 2) * ((2 + 1 / 2 : ℝ) / (1 + 1 / 2)) ^ (1 / 2 : ℝ) <
        5 / 9 := by
    rw [show ((2 + 1 / 2 : ℝ) / (1 + 1 / 2)) = 5 / 3 by norm_num]
    have hmul : (5 / 7 : ℝ) ^ (1 / 2 : ℝ) * (5 / 3 : ℝ) ^ (1 / 2 : ℝ) =
        (25 / 21 : ℝ) ^ (1 / 2 : ℝ) := by
      rw [← Real.mul_rpow (by norm_num) (by norm_num)]
      norm_num
    have h25 : (25 / 21 : ℝ) ^ (1 / 2 : ℝ) < 10 / 9 := by
      have hlt : (25 / 21 : ℝ) ^ (1 / 2 : ℝ) < (100 / 81 : ℝ) ^ (1 / 2 : ℝ) :=
        Real.rpow_lt_rpow (by norm_num) (by norm_num) (by norm_num)
      have h109 : (100 / 81 : ℝ) ^ (1 / 2 : ℝ) = 10 / 9 := by
        rw [show (100 / 81 : ℝ) = (10 / 9 : ℝ) ^ (2 : ℝ) by norm_num,
          ← Real.rpow_mul (by norm_num)]
        norm_num
      linarith
    calc
      (5 / 7 : ℝ) ^ (1 / 2 : ℝ) * ((1 : ℝ) / 2) * (5 / 3 : ℝ) ^ (1 / 2 : ℝ)
          = ((5 / 7 : ℝ) ^ (1 / 2 : ℝ) * (5 / 3 : ℝ) ^ (1 / 2 : ℝ)) * (1 / 2) := by ring
        _ = (25 / 21 : ℝ) ^ (1 / 2 : ℝ) * (1 / 2) := by rw [hmul]
        _ < (10 / 9 : ℝ) * (1 / 2) := by linarith
        _ = 5 / 9 := by norm_num
  rw [hbeta_ratio]
  have hexp_nonneg : 0 ≤ Real.exp ((α + β) * ((2 : ℝ) - 1)) := (Real.exp_pos _).le
  have hrpow1_nonneg : 0 ≤ ((1 + 1 / 2 + 1 : ℝ) / (2 + 1 / 2 + 1)) ^ ((1 / 2 : ℝ) * β) :=
    Real.rpow_nonneg (by norm_num) _
  have hrpow2_nonneg : 0 ≤ ((2 + 1 / 2 : ℝ) / (1 + 1 / 2)) ^ (1 / 2 : ℝ) :=
    Real.rpow_nonneg (by norm_num) _
  calc
    Real.exp ((α + β) * ((2 : ℝ) - 1)) *
        ((1 + 1 / 2 + 1 : ℝ) / (2 + 1 / 2 + 1)) ^ ((1 / 2 : ℝ) * β) *
        ((1 : ℝ) / 2) * ((2 + 1 / 2 : ℝ) / (1 + 1 / 2)) ^ (1 / 2 : ℝ)
        ≤ (20 / 19 : ℝ) * (5 / 7 : ℝ) ^ (1 / 2 : ℝ) * ((1 : ℝ) / 2) *
            ((2 + 1 / 2 : ℝ) / (1 + 1 / 2)) ^ (1 / 2 : ℝ) := by gcongr
      _ = (20 / 19 : ℝ) * ((5 / 7 : ℝ) ^ (1 / 2 : ℝ) * ((1 : ℝ) / 2) *
            ((2 + 1 / 2 : ℝ) / (1 + 1 / 2)) ^ (1 / 2 : ℝ)) := by ring
      _ < (20 / 19 : ℝ) * (5 / 9) := by linarith
      _ < 2 / 3 := by norm_num

/-! ### Counterexample for the Guo–Qi vs. Alzer Digamma Upper-Bound Comparison -/

/-- Witness `x = 100` showing that the Guo–Qi upper bound
`Real.log (x + Real.exp (-Real.eulerMascheroniConstant)) - 1 / x` can strictly exceed the Alzer
upper bound `Real.log x - 1 / (2 * x)` for `0 < x`. -/
theorem guo_upper_gt_alzer_upper_counterexample :
    ∃ x : ℝ, 0 < x ∧
      Real.log x - 1 / (2 * x) <
        Real.log (x + Real.exp (-Real.eulerMascheroniConstant)) - 1 / x := by
  refine ⟨100, by norm_num, ?_⟩
  have hexp_pow : Real.exp (2 / 3 : ℝ) ^ 3 < (39 / 20 : ℝ) ^ 3 := by
    have h2 : Real.exp (2 / 3 : ℝ) ^ 3 = Real.exp 1 ^ 2 := by
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
      norm_num
    have h1 : Real.exp 1 ^ 2 < (2.7182818286 : ℝ) ^ 2 :=
      pow_lt_pow_left₀ Real.exp_one_lt_d9 (Real.exp_pos 1).le two_ne_zero
    have h3 : (2.7182818286 : ℝ) ^ 2 < (39 / 20 : ℝ) ^ 3 := by norm_num
    linarith
  have hexp23_lt : Real.exp (2 / 3 : ℝ) < 39 / 20 :=
    lt_of_pow_lt_pow_left₀ 3 (by norm_num) hexp_pow
  have h2039_lt : (20 / 39 : ℝ) < Real.exp (-(2 / 3 : ℝ)) := by
    rw [Real.exp_neg]
    have h := inv_strictAnti₀ (Real.exp_pos (2 / 3 : ℝ)) hexp23_lt
    norm_num at h
    exact h
  have hexp_gamma : (20 / 39 : ℝ) < Real.exp (-Real.eulerMascheroniConstant) :=
    h2039_lt.trans (Real.exp_lt_exp.mpr (neg_lt_neg Real.eulerMascheroniConstant_lt_two_thirds))
  have hlog_lt :
      Real.log (100 + 20 / 39 : ℝ) < Real.log (100 + Real.exp (-Real.eulerMascheroniConstant)) :=
    Real.log_lt_log (by norm_num) (by linarith)
  have hlog_split :
      Real.log (100 + 20 / 39 : ℝ) = Real.log 100 + Real.log (1 + 1 / 195 : ℝ) := by
    rw [show (100 + 20 / 39 : ℝ) = 100 * (1 + 1 / 195) by norm_num,
      Real.log_mul (by norm_num) (by norm_num)]
  have hlog_lb : (1 / 196 : ℝ) ≤ Real.log (1 + 1 / 195 : ℝ) :=
    (by norm_num : (1 / 196 : ℝ) ≤ 1 - (1 + 1 / 195 : ℝ)⁻¹).trans
      (Real.one_sub_inv_le_log_of_pos (by norm_num))
  linarith

end Papers.arxiv_2508_02327

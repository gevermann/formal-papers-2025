module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shaocong Ma, Heng Huang, "On the Optimal
   Construction of Unbiased Gradient Estimators for Zeroth-Order Optimization", arXiv:2510.19953
   (v1), https://arxiv.org/abs/2510.19953. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_19953.Defs
public import PaperLib.Analysis.SpecificLimits.RiemannRearrangement
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Prod
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.NumberTheory.LSeries.RiemannZeta

/-!
# Bias Analysis and Unbiasedness of Zeroth-Order Gradient Estimators

This module formalizes the telescoping series derivation, absolute convergence theory,
expectation representation, unbiasedness theorems, specific estimator family memberships, and
unrescaled selection bias counterexamples for Shaocong Ma and Heng Huang, "On the Optimal
Construction of Unbiased Gradient Estimators for Zeroth-Order Optimization", `arXiv:2510.19953v1`,
verified under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2510_19953.telescoping_partialSum_eq`,
  `Papers.arxiv_2510_19953.tendsto_telescoping_partialSum`: finite telescoping partial-sum
  identity for directional difference quotients and convergence to `lineDeriv ℝ f x v`.
* `Papers.arxiv_2510_19953.IsPNatSeriesConvergent`,
  `Papers.arxiv_2510_19953.IsPNatAbsolutelyConvergent`,
  `Papers.arxiv_2510_19953.IsPNatConditionallyConvergent`,
  `Papers.arxiv_2510_19953.riemann_series_theorem`,
  `Papers.arxiv_2510_19953.hasSum_pmf_expectation_perm`: positive-integer series convergence
  predicates, the Riemann series rearrangement theorem on `ℕ+`, and permutation invariance of
  discrete expectations.
* `Papers.arxiv_2510_19953.abs_diffQuotient_sub_le`,
  `Papers.arxiv_2510_19953.summable_diffQuotient_sub`,
  `Papers.arxiv_2510_19953.prop_abs_conv`,
  `Papers.arxiv_2510_19953.example_exponential_decay`,
  `Papers.arxiv_2510_19953.example_polynomial_decay`: smoothness remainder bounds, absolute
  convergence and expectation representation of the telescoping series, and summable exponential
  and polynomial stepsize schedules.
* `Papers.arxiv_2510_19953.thm_unbiased_directional`,
  `Papers.arxiv_2510_19953.thm_unbiased_gradient`,
  `Papers.arxiv_2510_19953.thm_unbiased_gradient_joint`: directional and full-gradient
  unbiasedness for any estimator in `InUnbiasedFamily`.
* `Papers.arxiv_2510_19953.inUnbiasedFamily_estimatorP4`,
  `Papers.arxiv_2510_19953.inUnbiasedFamily_estimatorP3`,
  `Papers.arxiv_2510_19953.inUnbiasedFamily_estimatorP2`,
  `Papers.arxiv_2510_19953.inUnbiasedFamily_estimatorP1`,
  `Papers.arxiv_2510_19953.counterexample_rawEstimatorP3_biased`,
  `Papers.arxiv_2510_19953.counterexample_rawEstimatorP2_biased`,
  `Papers.arxiv_2510_19953.counterexample_rawEstimatorP1_biased`: unbiasedness of the rescaled
  four-, three-, two-, and one-evaluation estimators and explicit genuine-carrier counterexamples
  establishing the constant-factor bias of the unrescaled selection formulas.

## Source correspondence

* `tex/main.tex`: `telescoping_partialSum_eq`, `tendsto_telescoping_partialSum`,
  `tendsto_telescoping_partialSum_inner`, `hasSum_diffQuotient_sub`, `hasSum_telescopingSummand`,
  `expectation_telescopingTerm_of_absolutelyConvergent`.
* `tex/appendix.tex` (Appendix B,
  definitions of convergent / absolutely convergent series and Riemann series theorem):
  `IsPNatSeriesConvergent`, `IsPNatAbsolutelyConvergent`, `isPNatAbsolutelyConvergent_iff_abs`,
  `isPNatAbsolutelyConvergent_iff_summable`, `IsPNatAbsolutelyConvergent.isPNatSeriesConvergent`,
  `IsPNatConditionallyConvergent`, `riemann_series_theorem`,
  `isPNatConditionallyConvergent_alternating_harmonic`, `integrable_pmf_toMeasure_iff_abs`,
  `integrable_pmf_toMeasure_iff`, `integrable_pmf_toMeasure_iff_absolutelyConvergent`,
  `hasSum_pmf_expectation`, `hasSum_pmf_expectation_perm`, `tendsto_sum_pmf_expectation_perm`.
* `tex/main.tex` and `tex/appendix.tex` (Proposition 2.1, Proposition B.4,
  decay examples): `abs_diffQuotient_sub_le`, `summable_diffQuotient_sub`,
  `prop_abs_conv_of_hasLipschitzGrad`, `prop_abs_conv`, `expectation_telescopingTerm_of_smooth`,
  `example_exponential_decay`, `example_polynomial_decay`.
* `tex/main.tex` and `tex/appendix.tex`:
  `inUnbiasedFamily_iff_absolutelyConvergent`, `thm_unbiased_directional`,
  `thm_unbiased_directional_prod`, `thm_unbiased_gradient`, `thm_unbiased_gradient_joint`.
* `tex/main.tex`: `inUnbiasedFamily_estimatorP4`, `inUnbiasedFamily_estimatorP3`,
  `inUnbiasedFamily_estimatorP2`, `inUnbiasedFamily_estimatorP1`, `integral_rawEstimatorP3`,
  `integral_rawEstimatorP2`, `integral_rawEstimatorP1`, `integral_gradient_rawEstimatorP3`,
  `integral_gradient_rawEstimatorP2`, `integral_gradient_rawEstimatorP1`,
  `counterexample_rawEstimatorP3_biased`, `counterexample_rawEstimatorP2_biased`,
  `counterexample_rawEstimatorP1_biased`.

## Formalization Notes

* In `tex/main.tex` and the
  corresponding displays in `tex/appendix.tex` of `arXiv:2510.19953v1`, the selection formulas
  using uniform random variables over `{0, 1}`, `{0, 1, 2}`, and `{0, 1, 2, 3}` omit the
  inverse selection-probability rescaling factors `2`, `3`, and `4`, respectively. Without this
  rescaling (`rawEstimatorP3`, `rawEstimatorP2`, `rawEstimatorP1`), the conditional expectations
  equal `(1/2)`, `(1/3)`, and `(1/4)` times `telescopingTerm` (`integral_rawEstimatorP3`,
  `integral_rawEstimatorP2`, `integral_rawEstimatorP1`), and the resulting gradient estimators
  have expectation `(1/2) • ∇ f x`, `(1/3) • ∇ f x`, and `(1/4) • ∇ f x`. The theorems
  `counterexample_rawEstimatorP3_biased`, `counterexample_rawEstimatorP2_biased`, and
  `counterexample_rawEstimatorP1_biased` establish explicit genuine-carrier counterexamples on
  `EuclideanSpace ℝ (Fin 1)` satisfying all standing assumptions, while `estimatorP3`,
  `estimatorP2`, and `estimatorP1` restore the missing factors `2`, `3`, and `4` to belong to
  `InUnbiasedFamily`.
-/

public section

namespace Papers.arxiv_2510_19953

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal InnerProductSpace Gradient

/-! ### 1. Telescoping Partial Sums & Directional Derivative -/

private lemma lineDeriv_eq_inner_gradient {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hf : DifferentiableAt ℝ f x)
    (v : EuclideanSpace ℝ (Fin d)) :
    lineDeriv ℝ f x v = ⟪∇ f x, v⟫_ℝ := by
  rw [hf.lineDeriv_eq_fderiv, inner_gradient_left]

/-- Finite telescoping identity for forward directional difference quotients along any sequence
`μ : ℕ+ → ℝ`. -/
theorem telescoping_partialSum_eq {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x v : EuclideanSpace ℝ (Fin d)) (μ : ℕ+ → ℝ) (N : ℕ) :
    diffQuotient f x v (μ 1) +
      ∑ k ∈ Finset.range N,
        (diffQuotient f x v (μ ⟨k + 2, by omega⟩) -
          diffQuotient f x v (μ ⟨k + 1, by omega⟩)) =
      diffQuotient f x v (μ ⟨N + 1, by omega⟩) := by
  induction N with
  | zero =>
    rw [Finset.sum_range_zero, add_zero]
    rfl
  | succ m ih =>
    have hm2 : (⟨m + 1 + 1, by omega⟩ : ℕ+) = ⟨m + 2, by omega⟩ :=
      Subtype.ext (show m + 1 + 1 = m + 2 by omega)
    rw [Finset.sum_range_succ, ← add_assoc, ih, hm2]
    ring

/-- Along any positive vanishing stepsize sequence `μ`, the telescoping partial sums of forward
difference quotients converge to `lineDeriv ℝ f x v`. -/
theorem tendsto_telescoping_partialSum {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hf : DifferentiableAt ℝ f x)
    (v : EuclideanSpace ℝ (Fin d)) {μ : ℕ+ → ℝ} (hμ : IsStepsizeSeq μ) :
    Tendsto
      (fun N : ℕ ↦ diffQuotient f x v (μ 1) +
        ∑ k ∈ Finset.range N,
          (diffQuotient f x v (μ ⟨k + 2, by omega⟩) -
            diffQuotient f x v (μ ⟨k + 1, by omega⟩)))
      atTop (𝓝 (lineDeriv ℝ f x v)) := by
  have hcomp : Tendsto (fun N : ℕ ↦ diffQuotient f x v (μ ⟨N + 1, Nat.succ_pos N⟩))
      atTop (𝓝 (lineDeriv ℝ f x v)) :=
    (tendsto_diffQuotient_stepsizeSeq hf v hμ).comp OrderIso.pnatIsoNat.symm.tendsto_atTop
  exact hcomp.congr fun N ↦ (telescoping_partialSum_eq f x v μ N).symm

/-- Along any positive vanishing stepsize sequence `μ`, the telescoping partial sums of forward
difference quotients converge to `⟪∇ f x, v⟫_ℝ`. -/
theorem tendsto_telescoping_partialSum_inner {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hf : DifferentiableAt ℝ f x)
    (v : EuclideanSpace ℝ (Fin d)) {μ : ℕ+ → ℝ} (hμ : IsStepsizeSeq μ) :
    Tendsto
      (fun N : ℕ ↦ diffQuotient f x v (μ 1) +
        ∑ k ∈ Finset.range N,
          (diffQuotient f x v (μ ⟨k + 2, by omega⟩) -
            diffQuotient f x v (μ ⟨k + 1, by omega⟩)))
      atTop (𝓝 ⟪∇ f x, v⟫_ℝ) := by
  rw [← lineDeriv_eq_inner_gradient hf v]
  exact tendsto_telescoping_partialSum hf v hμ

/-! ### 2. `ℕ+`-Series Convergence, Riemann Series Theorem & Discrete Expectations -/

/-- Ordinary ordered partial-sum convergence of a `1`-indexed real series `∑_{n=1}^∞ a_n`, backed
by `Filter.IsSeriesConvergent`. -/
@[nolint defsWithUnderscore]
def IsPNatSeriesConvergent (a : ℕ+ → ℝ) : Prop :=
  Filter.IsSeriesConvergent (fun k : ℕ ↦ a ⟨k + 1, Nat.succ_pos k⟩)

theorem isPNatSeriesConvergent_def (a : ℕ+ → ℝ) :
    IsPNatSeriesConvergent a =
      Filter.IsSeriesConvergent (fun k : ℕ ↦ a ⟨k + 1, Nat.succ_pos k⟩) := by
  rfl

@[simp, grind =]
theorem isPNatSeriesConvergent_iff {a : ℕ+ → ℝ} :
    IsPNatSeriesConvergent a ↔
      ∃ l : ℝ, Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N, a ⟨k + 1, Nat.succ_pos k⟩)
        atTop (𝓝 l) := by
  rw [isPNatSeriesConvergent_def, Filter.isSeriesConvergent_iff]

/-- Absolute convergence of a `1`-indexed real series `∑_{n=1}^∞ a_n`, requiring convergence of
the norm series `∑_{n=1}^∞ |a_n|` via `Filter.IsAbsolutelyConvergent`. -/
@[nolint defsWithUnderscore]
def IsPNatAbsolutelyConvergent (a : ℕ+ → ℝ) : Prop :=
  Filter.IsAbsolutelyConvergent (fun k : ℕ ↦ a ⟨k + 1, Nat.succ_pos k⟩)

theorem isPNatAbsolutelyConvergent_def (a : ℕ+ → ℝ) :
    IsPNatAbsolutelyConvergent a =
      Filter.IsAbsolutelyConvergent (fun k : ℕ ↦ a ⟨k + 1, Nat.succ_pos k⟩) := by
  rfl

@[simp, grind =]
theorem isPNatAbsolutelyConvergent_iff {a : ℕ+ → ℝ} :
    IsPNatAbsolutelyConvergent a ↔
      ∃ l : ℝ, Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N, |a ⟨k + 1, Nat.succ_pos k⟩|)
        atTop (𝓝 l) := by
  simp only [isPNatAbsolutelyConvergent_def, Filter.isAbsolutelyConvergent_iff, Real.norm_eq_abs]

/-- A `1`-indexed real series is absolutely convergent if and only if the series of absolute
values `n ↦ |a n|` converges in the sense of partial sums. -/
theorem isPNatAbsolutelyConvergent_iff_abs {a : ℕ+ → ℝ} :
    IsPNatAbsolutelyConvergent a ↔ IsPNatSeriesConvergent (fun n : ℕ+ ↦ |a n|) := by
  simp

/-- A `1`-indexed real series is absolutely convergent if and only if it is unconditionally
`Summable` on `ℕ+`. -/
theorem isPNatAbsolutelyConvergent_iff_summable {a : ℕ+ → ℝ} :
    IsPNatAbsolutelyConvergent a ↔ Summable a := by
  rw [isPNatAbsolutelyConvergent_def, Filter.isAbsolutelyConvergent_iff_summable]
  exact Equiv.pnatEquivNat.symm.summable_iff

/-- Every absolutely convergent `1`-indexed real series converges in the ordered partial-sum
sense. -/
theorem IsPNatAbsolutelyConvergent.isPNatSeriesConvergent {a : ℕ+ → ℝ}
    (ha : IsPNatAbsolutelyConvergent a) : IsPNatSeriesConvergent a := by
  rw [isPNatSeriesConvergent_def]
  rw [isPNatAbsolutelyConvergent_def] at ha
  exact ha.isSeriesConvergent

/-- Conditional convergence of a `1`-indexed real series `∑_{n=1}^∞ a_n` (convergent in partial
sums but not absolutely convergent), backed by `Filter.IsConditionallyConvergent`. -/
@[nolint defsWithUnderscore]
def IsPNatConditionallyConvergent (a : ℕ+ → ℝ) : Prop :=
  Filter.IsConditionallyConvergent (fun k : ℕ ↦ a ⟨k + 1, Nat.succ_pos k⟩)

theorem isPNatConditionallyConvergent_def (a : ℕ+ → ℝ) :
    IsPNatConditionallyConvergent a =
      Filter.IsConditionallyConvergent (fun k : ℕ ↦ a ⟨k + 1, Nat.succ_pos k⟩) := by
  rfl

@[simp, grind =]
theorem isPNatConditionallyConvergent_iff {a : ℕ+ → ℝ} :
    IsPNatConditionallyConvergent a ↔
      IsPNatSeriesConvergent a ∧ ¬ IsPNatAbsolutelyConvergent a := by
  rw [isPNatConditionallyConvergent_def, Filter.isConditionallyConvergent_def,
    isPNatSeriesConvergent_def, isPNatAbsolutelyConvergent_def]

/-- Riemann series rearrangement theorem for `1`-indexed conditionally convergent real series:
for every `r : ℝ` some bijection `σ : Equiv.Perm ℕ+` makes the rearranged partial sums converge to
`r`, and there exist bijections diverging to `+∞`, diverging to `-∞`, and oscillating without a
limit in `ℝ` or `±∞`. -/
theorem riemann_series_theorem {a : ℕ+ → ℝ} (ha : IsPNatConditionallyConvergent a) :
    (∀ r : ℝ, ∃ σ : Equiv.Perm ℕ+,
      Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N, a (σ ⟨k + 1, Nat.succ_pos k⟩)) atTop (𝓝 r)) ∧
      (∃ σ : Equiv.Perm ℕ+,
        Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N, a (σ ⟨k + 1, Nat.succ_pos k⟩)) atTop atTop) ∧
      (∃ σ : Equiv.Perm ℕ+,
        Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N, a (σ ⟨k + 1, Nat.succ_pos k⟩)) atTop atBot) ∧
      (∃ σ : Equiv.Perm ℕ+,
        (∀ r : ℝ,
          ¬ Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N, a (σ ⟨k + 1, Nat.succ_pos k⟩))
            atTop (𝓝 r)) ∧
          ¬ Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N, a (σ ⟨k + 1, Nat.succ_pos k⟩))
            atTop atTop ∧
          ¬ Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N, a (σ ⟨k + 1, Nat.succ_pos k⟩))
            atTop atBot) := by
  rw [isPNatConditionallyConvergent_def] at ha
  exact ha.riemann_rearrangement_pnat

/-- The `1`-indexed alternating harmonic series `n ↦ (-1)^(n - 1) / n` is conditionally
convergent, witnessing the hypothesis of `riemann_series_theorem`. -/
theorem isPNatConditionallyConvergent_alternating_harmonic :
    IsPNatConditionallyConvergent (fun n : ℕ+ ↦ (-1 : ℝ) ^ ((n : ℕ) - 1) / (n : ℝ)) := by
  rw [isPNatConditionallyConvergent_def]
  have hfun : (fun k : ℕ ↦ (-1 : ℝ) ^ (((⟨k + 1, Nat.succ_pos k⟩ : ℕ+) : ℕ) - 1) /
      (((⟨k + 1, Nat.succ_pos k⟩ : ℕ+) : ℕ) : ℝ)) =
      fun k : ℕ ↦ (-1 : ℝ) ^ k / (k + 1 : ℝ) := by
    ext k
    simp
  exact hfun.symm ▸ Filter.isConditionallyConvergent_alternating_harmonic

/-- A real random variable `X : ℕ+ → ℝ` is integrable under `p.toMeasure` if and only if
`∑' n, p_n * |X n| < ∞`. -/
theorem integrable_pmf_toMeasure_iff_abs (p : PMF ℕ+) (X : ℕ+ → ℝ) :
    Integrable X p.toMeasure ↔ Summable (fun n : ℕ+ ↦ (p n).toReal * |X n|) := by
  have hdecomp : p.toMeasure = Measure.sum (fun n : ℕ+ ↦ p n • Measure.dirac n) := by
    rw [← Measure.sum_smul_dirac p.toMeasure]
    refine congrArg Measure.sum (funext fun n ↦ ?_)
    rw [p.toMeasure_apply_singleton n MeasurableSet.of_discrete]
  rw [hdecomp, integrable_sum_measure_iff]
  have hall : ∀ n : ℕ+, Integrable X (p n • Measure.dirac n) := fun n ↦
    (integrable_dirac (by simp [eNorm_lt_top])).smul_measure (p.apply_ne_top n)
  have hint_norm : (fun n : ℕ+ ↦ ∫ m, ‖X m‖ ∂(p n • Measure.dirac n)) =
      fun n : ℕ+ ↦ (p n).toReal * |X n| := by
    ext n
    rw [integral_smul_measure, integral_dirac, Real.norm_eq_abs, smul_eq_mul]
  rw [hint_norm]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨hall, h⟩⟩

/-- A real random variable `X : ℕ+ → ℝ` is integrable under `p.toMeasure` if and only if the
weighted series `n ↦ (p n).toReal * X n` is unconditionally `Summable`. -/
theorem integrable_pmf_toMeasure_iff (p : PMF ℕ+) (X : ℕ+ → ℝ) :
    Integrable X p.toMeasure ↔ Summable (fun n : ℕ+ ↦ (p n).toReal * X n) := by
  rw [integrable_pmf_toMeasure_iff_abs,
    ← summable_norm_iff (f := fun n : ℕ+ ↦ (p n).toReal * X n)]
  refine summable_congr fun n ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]

/-- A real random variable `X : ℕ+ → ℝ` has a well-defined expectation under `p.toMeasure` if and
only if the probability-weighted series `n ↦ (p n).toReal * X n` is absolutely convergent. -/
theorem integrable_pmf_toMeasure_iff_absolutelyConvergent (p : PMF ℕ+) (X : ℕ+ → ℝ) :
    Integrable X p.toMeasure ↔
      IsPNatAbsolutelyConvergent (fun n : ℕ+ ↦ (p n).toReal * X n) := by
  rw [integrable_pmf_toMeasure_iff, isPNatAbsolutelyConvergent_iff_summable]

/-- When `X : ℕ+ → ℝ` is integrable under `p.toMeasure`, the weighted series
`n ↦ (p n).toReal * X n` sums unconditionally to `∫ n, X n ∂p.toMeasure`. -/
theorem hasSum_pmf_expectation (p : PMF ℕ+) {X : ℕ+ → ℝ} (hX : Integrable X p.toMeasure) :
    HasSum (fun n : ℕ+ ↦ (p n).toReal * X n) (∫ n, X n ∂p.toMeasure) := by
  have hsum : Summable (fun n : ℕ+ ↦ (p n).toReal * X n) :=
    (integrable_pmf_toMeasure_iff p X).mp hX
  rw [p.integral_eq_tsum X hX]
  simpa only [smul_eq_mul] using hsum.hasSum

/-- Permutation invariance of discrete expectation: when `X : ℕ+ → ℝ` is integrable under
`p.toMeasure`, for every bijection `σ : Equiv.Perm ℕ+` the rearranged series
`n ↦ (p (σ n)).toReal * X (σ n)` sums unconditionally to `∫ n, X n ∂p.toMeasure`. -/
theorem hasSum_pmf_expectation_perm (p : PMF ℕ+) {X : ℕ+ → ℝ}
    (hX : Integrable X p.toMeasure) (σ : Equiv.Perm ℕ+) :
    HasSum (fun n : ℕ+ ↦ (p (σ n)).toReal * X (σ n)) (∫ n, X n ∂p.toMeasure) :=
  σ.hasSum_iff.mpr (hasSum_pmf_expectation p hX)

/-- Partial-sum form of permutation invariance for discrete expectations on `ℕ+`: for every
bijection `σ : Equiv.Perm ℕ+`, the rearranged partial sums converge to `∫ n, X n ∂p.toMeasure`. -/
theorem tendsto_sum_pmf_expectation_perm (p : PMF ℕ+) {X : ℕ+ → ℝ}
    (hX : Integrable X p.toMeasure) (σ : Equiv.Perm ℕ+) :
    Tendsto
      (fun N : ℕ ↦ ∑ k ∈ Finset.range N,
        (p (σ ⟨k + 1, Nat.succ_pos k⟩)).toReal * X (σ ⟨k + 1, Nat.succ_pos k⟩))
      atTop (𝓝 (∫ n, X n ∂p.toMeasure)) :=
  (Equiv.pnatEquivNat.symm.hasSum_iff.mpr (hasSum_pmf_expectation_perm p hX σ)).tendsto_sum_nat

/-! ### 3. Absolute Convergence & Expectation Representation of the Telescoping Series -/

/-- Whenever the difference series `n ↦ diffQuotient f x v (μ (n + 1)) - diffQuotient f x v (μ n)`
is `Summable`, it sums to `lineDeriv ℝ f x v - diffQuotient f x v (μ 1)`. -/
theorem hasSum_diffQuotient_sub {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hf : DifferentiableAt ℝ f x)
    (v : EuclideanSpace ℝ (Fin d)) {μ : ℕ+ → ℝ} (hμ : IsStepsizeSeq μ)
    (hsum : Summable (fun n : ℕ+ ↦ diffQuotient f x v (μ (n + 1)) - diffQuotient f x v (μ n))) :
    HasSum (fun n : ℕ+ ↦ diffQuotient f x v (μ (n + 1)) - diffQuotient f x v (μ n))
      (lineDeriv ℝ f x v - diffQuotient f x v (μ 1)) := by
  let dNat : ℕ → ℝ := fun k ↦
    diffQuotient f x v (μ ⟨k + 2, by omega⟩) - diffQuotient f x v (μ ⟨k + 1, by omega⟩)
  have hdNat_eq : dNat =
      (fun n : ℕ+ ↦ diffQuotient f x v (μ (n + 1)) - diffQuotient f x v (μ n)) ∘
        Equiv.pnatEquivNat.symm := by
    ext k
    have hsucc : Equiv.pnatEquivNat.symm k + 1 = ⟨k + 2, by omega⟩ := Subtype.ext (by
      change (k + 1) + 1 = k + 2
      omega)
    have hbase : Equiv.pnatEquivNat.symm k = ⟨k + 1, by omega⟩ := Subtype.ext rfl
    dsimp only [dNat, Function.comp_apply]
    rw [hsucc, hbase]
  have hdNat_sum : Summable dNat := by
    rw [hdNat_eq]
    exact Equiv.pnatEquivNat.symm.summable_iff.mpr hsum
  have htend1 : Tendsto (fun N : ℕ ↦ diffQuotient f x v (μ 1) + ∑ k ∈ Finset.range N, dNat k)
      atTop (𝓝 (diffQuotient f x v (μ 1) + ∑' k : ℕ, dNat k)) :=
    tendsto_const_nhds.add hdNat_sum.hasSum.tendsto_sum_nat
  have htend2 : Tendsto (fun N : ℕ ↦ diffQuotient f x v (μ 1) + ∑ k ∈ Finset.range N, dNat k)
      atTop (𝓝 (lineDeriv ℝ f x v)) :=
    tendsto_telescoping_partialSum hf v hμ
  have heq : diffQuotient f x v (μ 1) + ∑' k : ℕ, dNat k = lineDeriv ℝ f x v :=
    tendsto_nhds_unique htend1 htend2
  have htsum : ∑' k : ℕ, dNat k = lineDeriv ℝ f x v - diffQuotient f x v (μ 1) := by linarith
  have hhasSumNat : HasSum dNat (lineDeriv ℝ f x v - diffQuotient f x v (μ 1)) :=
    htsum ▸ hdNat_sum.hasSum
  rw [hdNat_eq] at hhasSumNat
  exact Equiv.pnatEquivNat.symm.hasSum_iff.mp hhasSumNat

/-- When `p` is a positive PMF on `ℕ+` and the finite-difference increments are `Summable`, the
probability-weighted telescoping summand sums unconditionally to `lineDeriv ℝ f x v`. -/
theorem hasSum_telescopingSummand {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hf : DifferentiableAt ℝ f x)
    (v : EuclideanSpace ℝ (Fin d)) {μ : ℕ+ → ℝ} (hμ : IsStepsizeSeq μ)
    {p : PMF ℕ+} (hp : IsPositivePMF p)
    (hsum : Summable (fun n : ℕ+ ↦ diffQuotient f x v (μ (n + 1)) - diffQuotient f x v (μ n))) :
    HasSum (telescopingSummand f μ p x v) (lineDeriv ℝ f x v) := by
  have h1 : HasSum (fun n : ℕ+ ↦ (p n).toReal * diffQuotient f x v (μ 1))
      (diffQuotient f x v (μ 1)) := by
    simpa only [one_mul] using (hasSum_pmf_toReal p).mul_right (diffQuotient f x v (μ 1))
  have h2 := hasSum_diffQuotient_sub hf v hμ hsum
  have hadd := h1.add h2
  rw [add_sub_cancel] at hadd
  refine hadd.congr_fun fun n ↦ ?_
  exact telescopingSummand_eq_of_ne_zero f μ p x v (isPositivePMF_iff.mp hp n)

/-- Under absolute convergence of the telescoping difference series, `telescopingTerm` is
integrable under `p.toMeasure` and its expectation equals `lineDeriv ℝ f x v`. -/
theorem expectation_telescopingTerm_of_absolutelyConvergent {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hf : DifferentiableAt ℝ f x) (v : EuclideanSpace ℝ (Fin d))
    {μ : ℕ+ → ℝ} (hμ : IsStepsizeSeq μ) {p : PMF ℕ+} (hp : IsPositivePMF p)
    (habs : IsPNatAbsolutelyConvergent
      (fun n : ℕ+ ↦ diffQuotient f x v (μ (n + 1)) - diffQuotient f x v (μ n))) :
    IsPNatAbsolutelyConvergent (telescopingSummand f μ p x v) ∧
      Integrable (fun n : ℕ+ ↦ telescopingTerm f μ p x n v) p.toMeasure ∧
      ∫ n, telescopingTerm f μ p x n v ∂p.toMeasure = lineDeriv ℝ f x v := by
  have hsum : Summable (fun n : ℕ+ ↦
      diffQuotient f x v (μ (n + 1)) - diffQuotient f x v (μ n)) :=
    isPNatAbsolutelyConvergent_iff_summable.mp habs
  have hhasSum := hasSum_telescopingSummand hf v hμ hp hsum
  have habs_tel : IsPNatAbsolutelyConvergent (telescopingSummand f μ p x v) :=
    isPNatAbsolutelyConvergent_iff_summable.mpr hhasSum.summable
  have hint : Integrable (fun n : ℕ+ ↦ telescopingTerm f μ p x n v) p.toMeasure := by
    rw [integrable_pmf_toMeasure_iff]
    simpa only [telescopingSummand_def] using hhasSum.summable
  have hexp : ∫ n, telescopingTerm f μ p x n v ∂p.toMeasure = lineDeriv ℝ f x v :=
    (hasSum_pmf_expectation p hint).unique (by simpa only [telescopingSummand_def] using hhasSum)
  exact ⟨habs_tel, hint, hexp⟩

/-- First-order smoothness bound on consecutive finite-difference quotients: if `f` has
`L`-Lipschitz gradient `∇ f` and `μ` is positive, then
`|diffQuotient f x v (μ (n + 1)) - diffQuotient f x v (μ n)| ≤ L / 2 * (μ (n + 1) + μ n) * ‖v‖^2`.
-/
theorem abs_diffQuotient_sub_le {d : ℕ} {L : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hfL : TauCeti.HasLipschitzGrad L f (∇ f)) (x v : EuclideanSpace ℝ (Fin d))
    {μ : ℕ+ → ℝ} (hμ_pos : ∀ n : ℕ+, 0 < μ n) (n : ℕ+) :
    |diffQuotient f x v (μ (n + 1)) - diffQuotient f x v (μ n)| ≤
      L / 2 * (μ (n + 1) + μ n) * ‖v‖ ^ 2 := by
  have hn : μ n ≠ 0 := (hμ_pos n).ne'
  have hn1 : μ (n + 1) ≠ 0 := (hμ_pos (n + 1)).ne'
  rw [diffQuotient_sub_diffQuotient f x v hn1 hn]
  calc |diffRemainder f x v (μ (n + 1)) - diffRemainder f x v (μ n)|
      ≤ |diffRemainder f x v (μ (n + 1))| + |diffRemainder f x v (μ n)| := abs_sub _ _
    _ ≤ L / 2 * |μ (n + 1)| * ‖v‖ ^ 2 + L / 2 * |μ n| * ‖v‖ ^ 2 :=
        add_le_add (abs_diffRemainder_le hfL x v hn1) (abs_diffRemainder_le hfL x v hn)
    _ = L / 2 * (μ (n + 1) + μ n) * ‖v‖ ^ 2 := by
        rw [abs_of_pos (hμ_pos (n + 1)), abs_of_pos (hμ_pos n)]
        ring

private lemma injective_pnat_add_one : Function.Injective (fun n : ℕ+ ↦ n + 1) := by
  intro a b hab
  have hval : ((a + 1 : ℕ+) : ℕ) = ((b + 1 : ℕ+) : ℕ) := congrArg (fun n : ℕ+ ↦ (n : ℕ)) hab
  rw [PNat.add_coe, PNat.add_coe] at hval
  exact PNat.coe_inj.mp (Nat.add_right_cancel hval)

/-- Under `L`-Lipschitz gradient smoothness and a positive summable stepsize sequence `μ`, the
finite-difference increments are unconditionally `Summable` for every `x` and `v`. -/
theorem summable_diffQuotient_sub {d : ℕ} {L : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hfL : TauCeti.HasLipschitzGrad L f (∇ f)) (x v : EuclideanSpace ℝ (Fin d))
    {μ : ℕ+ → ℝ} (hμ_pos : ∀ n : ℕ+, 0 < μ n) (hμ_sum : Summable μ) :
    Summable (fun n : ℕ+ ↦ diffQuotient f x v (μ (n + 1)) - diffQuotient f x v (μ n)) := by
  have hμ_shift : Summable (fun n : ℕ+ ↦ μ (n + 1)) :=
    hμ_sum.comp_injective injective_pnat_add_one
  have hdom : Summable (fun n : ℕ+ ↦ L / 2 * (μ (n + 1) + μ n) * ‖v‖ ^ 2) :=
    ((hμ_shift.add hμ_sum).mul_left (L / 2)).mul_right (‖v‖ ^ 2)
  refine Summable.of_norm_bounded hdom fun n ↦ ?_
  rw [Real.norm_eq_abs]
  exact abs_diffQuotient_sub_le hfL x v hμ_pos n

/-- First-order smoothness version of absolute convergence for the probability-weighted
telescoping series, requiring only `HasLipschitzGrad L f (∇ f)` without second-order continuous
differentiability. -/
theorem prop_abs_conv_of_hasLipschitzGrad {d : ℕ} {L : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hfL : TauCeti.HasLipschitzGrad L f (∇ f)) {μ : ℕ+ → ℝ}
    (hμ_pos : ∀ n : ℕ+, 0 < μ n) (hμ_sum : Summable μ)
    {p : PMF ℕ+} (hp : IsPositivePMF p) (x v : EuclideanSpace ℝ (Fin d)) :
    IsPNatAbsolutelyConvergent (telescopingSummand f μ p x v) ∧
      HasSum (telescopingSummand f μ p x v) (lineDeriv ℝ f x v) ∧
      Tendsto
        (fun N : ℕ ↦ ∑ k ∈ Finset.range N,
          telescopingSummand f μ p x v ⟨k + 1, Nat.succ_pos k⟩)
        atTop (𝓝 (lineDeriv ℝ f x v)) := by
  have hf_diff : DifferentiableAt ℝ f x := (hfL.hasFDerivAt x).differentiableAt
  have hμ : IsStepsizeSeq μ := isStepsizeSeq_of_summable hμ_pos hμ_sum
  have hsum := summable_diffQuotient_sub hfL x v hμ_pos hμ_sum
  have hhasSum := hasSum_telescopingSummand hf_diff v hμ hp hsum
  refine ⟨isPNatAbsolutelyConvergent_iff_summable.mpr hhasSum.summable, hhasSum, ?_⟩
  exact (Equiv.pnatEquivNat.symm.hasSum_iff.mpr hhasSum).tendsto_sum_nat

/-- If `f` is twice continuously differentiable with `L`-Lipschitz gradient and `μ` is a positive
summable stepsize sequence, then for every positive PMF `p` and every `x, v` the
probability-weighted telescoping series is absolutely convergent and converges to
`lineDeriv ℝ f x v`. -/
theorem prop_abs_conv {d : ℕ} {L : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hfC2 : ContDiff ℝ 2 f) (hfL : TauCeti.HasLipschitzGrad L f (∇ f)) {μ : ℕ+ → ℝ}
    (hμ_pos : ∀ n : ℕ+, 0 < μ n) (hμ_sum : Summable μ)
    {p : PMF ℕ+} (hp : IsPositivePMF p) (x v : EuclideanSpace ℝ (Fin d)) :
    IsPNatAbsolutelyConvergent (telescopingSummand f μ p x v) ∧
      HasSum (telescopingSummand f μ p x v) (lineDeriv ℝ f x v) ∧
      Tendsto
        (fun N : ℕ ↦ ∑ k ∈ Finset.range N,
          telescopingSummand f μ p x v ⟨k + 1, Nat.succ_pos k⟩)
        atTop (𝓝 (lineDeriv ℝ f x v)) := by
  have hf_diff : DifferentiableAt ℝ f x := (hfC2.of_le one_le_two).differentiable one_ne_zero x
  have hμ : IsStepsizeSeq μ := isStepsizeSeq_of_summable hμ_pos hμ_sum
  have hsum := summable_diffQuotient_sub hfL x v hμ_pos hμ_sum
  have hhasSum := hasSum_telescopingSummand hf_diff v hμ hp hsum
  refine ⟨isPNatAbsolutelyConvergent_iff_summable.mpr hhasSum.summable, hhasSum, ?_⟩
  exact (Equiv.pnatEquivNat.symm.hasSum_iff.mpr hhasSum).tendsto_sum_nat

/-- Expectation representation of the directional derivative under `ContDiff ℝ 2 f`,
`L`-Lipschitz gradient smoothness, and a positive summable stepsize sequence `μ`. -/
theorem expectation_telescopingTerm_of_smooth {d : ℕ} {L : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hfC2 : ContDiff ℝ 2 f)
    (hfL : TauCeti.HasLipschitzGrad L f (∇ f)) {μ : ℕ+ → ℝ}
    (hμ_pos : ∀ n : ℕ+, 0 < μ n) (hμ_sum : Summable μ)
    {p : PMF ℕ+} (hp : IsPositivePMF p) (x v : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun n : ℕ+ ↦ telescopingTerm f μ p x n v) p.toMeasure ∧
      ∫ n, telescopingTerm f μ p x n v ∂p.toMeasure = lineDeriv ℝ f x v ∧
      ∫ n, telescopingTerm f μ p x n v ∂p.toMeasure = ⟪∇ f x, v⟫_ℝ := by
  have hf_diff : DifferentiableAt ℝ f x := (hfC2.of_le one_le_two).differentiable one_ne_zero x
  have hμ : IsStepsizeSeq μ := isStepsizeSeq_of_summable hμ_pos hμ_sum
  have habs : IsPNatAbsolutelyConvergent
      (fun n : ℕ+ ↦ diffQuotient f x v (μ (n + 1)) - diffQuotient f x v (μ n)) :=
    isPNatAbsolutelyConvergent_iff_summable.mpr
      (summable_diffQuotient_sub hfL x v hμ_pos hμ_sum)
  rcases expectation_telescopingTerm_of_absolutelyConvergent hf_diff v hμ hp habs with
    ⟨_, hint, hexp⟩
  exact ⟨hint, hexp, hexp.trans (lineDeriv_eq_inner_gradient hf_diff v)⟩

/-! ### 4. Summable Stepsize Schedule Examples -/

/-- Exponential-decay stepsize schedule `μ_n = α^n` for `0 < α < 1`: every term is strictly
positive, the series is `Summable`, and `∑' n : ℕ+, α^n = α / (1 - α)`. -/
theorem example_exponential_decay {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    (∀ n : ℕ+, 0 < α ^ (n : ℕ)) ∧
      Summable (fun n : ℕ+ ↦ α ^ (n : ℕ)) ∧
      HasSum (fun n : ℕ+ ↦ α ^ (n : ℕ)) (α / (1 - α)) ∧
      ∑' n : ℕ+, α ^ (n : ℕ) = α / (1 - α) := by
  have hpos : ∀ n : ℕ+, 0 < α ^ (n : ℕ) := fun n ↦ pow_pos hα0 (n : ℕ)
  have hnat : HasSum (fun k : ℕ ↦ α ^ ((Equiv.pnatEquivNat.symm k : ℕ+) : ℕ)) (α / (1 - α)) := by
    have hgeom : HasSum (fun k : ℕ ↦ α * α ^ k) (α * (1 - α)⁻¹) :=
      (hasSum_geometric_of_lt_one hα0.le hα1).mul_left α
    rw [div_eq_mul_inv]
    refine hgeom.congr_fun fun k ↦ ?_
    change α ^ (k + 1) = α * α ^ k
    rw [pow_succ']
  have hhasSum : HasSum (fun n : ℕ+ ↦ α ^ (n : ℕ)) (α / (1 - α)) :=
    Equiv.pnatEquivNat.symm.hasSum_iff.mp hnat
  exact ⟨hpos, hhasSum.summable, hhasSum, hhasSum.tsum_eq⟩

/-- Polynomial-decay stepsize schedule `μ_n = 1 / n^s` for `s > 1`: every term is strictly
positive, the series is `Summable`, and `∑' n : ℕ+, 1 / n^s = (riemannZeta s).re`. -/
theorem example_polynomial_decay {s : ℝ} (hs : 1 < s) :
    (∀ n : ℕ+, 0 < 1 / ((n : ℕ) : ℝ) ^ s) ∧
      Summable (fun n : ℕ+ ↦ 1 / ((n : ℕ) : ℝ) ^ s) ∧
      HasSum (fun n : ℕ+ ↦ 1 / ((n : ℕ) : ℝ) ^ s) (riemannZeta s).re ∧
      ∑' n : ℕ+, (1 / ((n : ℕ) : ℝ) ^ s) = (riemannZeta s).re := by
  have hpos : ∀ n : ℕ+, 0 < 1 / ((n : ℕ) : ℝ) ^ s := fun n ↦
    one_div_pos.mpr (Real.rpow_pos_of_pos (Nat.cast_pos.mpr n.pos) s)
  have hnat : HasSum (fun k : ℕ ↦ 1 / (((Equiv.pnatEquivNat.symm k : ℕ+) : ℕ) : ℝ) ^ s)
      (riemannZeta s).re := by
    refine (TauCeti.hasSum_nat_add_one_rpow_neg_riemannZeta_re hs).congr_fun fun k ↦ ?_
    change 1 / (((k + 1 : ℕ) : ℝ) ^ s) = ((k : ℝ) + 1) ^ (-s)
    rw [Nat.cast_add, Nat.cast_one, Real.rpow_neg (by positivity), one_div]
  have hhasSum : HasSum (fun n : ℕ+ ↦ 1 / ((n : ℕ) : ℝ) ^ s) (riemannZeta s).re :=
    Equiv.pnatEquivNat.symm.hasSum_iff.mp hnat
  exact ⟨hpos, hhasSum.summable, hhasSum, hhasSum.tsum_eq⟩

/-! ### 5. Unbiasedness of Estimators in `InUnbiasedFamily` -/

/-- Characterization of `InUnbiasedFamily` directly in terms of `IsPNatAbsolutelyConvergent` of
the finite-difference increments. -/
theorem inUnbiasedFamily_iff_absolutelyConvergent {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {μ : ℕ+ → ℝ} {p : PMF ℕ+}
    {V : Measure (EuclideanSpace ℝ (Fin d))} {Q : Measure Ω}
    {x : EuclideanSpace ℝ (Fin d)} {P : ℕ+ → EuclideanSpace ℝ (Fin d) → Ω → ℝ} :
    InUnbiasedFamily f μ p V Q x P ↔
      ContDiff ℝ 1 f ∧ IsStepsizeSeq μ ∧ IsPositivePMF p ∧
        IsProbabilityMeasure V ∧ IsProbabilityMeasure Q ∧
        (∀ᵐ v ∂V, IsPNatAbsolutelyConvergent (fun n : ℕ+ ↦
          diffQuotient f x v (μ (n + 1)) - diffQuotient f x v (μ n))) ∧
        (∀ n : ℕ+, ∀ᵐ v ∂V, Integrable (P n v) Q ∧
          ∫ ω, P n v ω ∂Q = telescopingTerm f μ p x n v) := by
  simp_rw [inUnbiasedFamily_iff, isPNatAbsolutelyConvergent_iff_summable]

/-- Directional-derivative unbiasedness: for any estimator `P` in `InUnbiasedFamily f μ p V Q x`,
at `V`-almost every direction `v` the conditional expectation `n ↦ ∫ ω, P n v ω ∂Q` is integrable
with respect to `p.toMeasure` and its expectation equals `lineDeriv ℝ f x v = ⟪∇ f x, v⟫_ℝ`. -/
theorem thm_unbiased_directional {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {μ : ℕ+ → ℝ} {p : PMF ℕ+}
    {V : Measure (EuclideanSpace ℝ (Fin d))} {Q : Measure Ω}
    {x : EuclideanSpace ℝ (Fin d)} {P : ℕ+ → EuclideanSpace ℝ (Fin d) → Ω → ℝ}
    (hP : InUnbiasedFamily f μ p V Q x P) :
    ∀ᵐ v ∂V,
      Integrable (fun n : ℕ+ ↦ ∫ ω, P n v ω ∂Q) p.toMeasure ∧
        (∫ n, (∫ ω, P n v ω ∂Q) ∂p.toMeasure = lineDeriv ℝ f x v) ∧
        (∫ n, (∫ ω, P n v ω ∂Q) ∂p.toMeasure = ⟪∇ f x, v⟫_ℝ) := by
  rcases inUnbiasedFamily_iff.mp hP with ⟨hf, hμ, hp, _, _, hsum_ae, hcond_ae⟩
  have hf_diff : DifferentiableAt ℝ f x := (hf.differentiable one_ne_zero) x
  filter_upwards [hsum_ae, ae_all_iff.mpr hcond_ae] with v hv_sum hv_cond
  have hfun : (fun n : ℕ+ ↦ ∫ ω, P n v ω ∂Q) = fun n : ℕ+ ↦ telescopingTerm f μ p x n v :=
    funext fun n ↦ (hv_cond n).2
  have habs : IsPNatAbsolutelyConvergent
      (fun n : ℕ+ ↦ diffQuotient f x v (μ (n + 1)) - diffQuotient f x v (μ n)) :=
    isPNatAbsolutelyConvergent_iff_summable.mpr hv_sum
  rcases expectation_telescopingTerm_of_absolutelyConvergent hf_diff v hμ hp habs with
    ⟨_, hint, hexp⟩
  rw [hfun]
  exact ⟨hint, hexp, hexp.trans (lineDeriv_eq_inner_gradient hf_diff v)⟩

/-- Product-measure Fubini corollary for directional unbiasedness at a fixed direction `v`: when
`(n, ω) ↦ P n v ω` is integrable under `p.toMeasure.prod Q`, its joint expectation equals
`lineDeriv ℝ f x v`. -/
theorem thm_unbiased_directional_prod {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hf : DifferentiableAt ℝ f x) (v : EuclideanSpace ℝ (Fin d))
    {μ : ℕ+ → ℝ} (hμ : IsStepsizeSeq μ) {p : PMF ℕ+} (hp : IsPositivePMF p)
    {Q : Measure Ω} [SFinite Q]
    {P : ℕ+ → EuclideanSpace ℝ (Fin d) → Ω → ℝ}
    (hsum : Summable (fun n : ℕ+ ↦ diffQuotient f x v (μ (n + 1)) - diffQuotient f x v (μ n)))
    (hcond : ∀ n : ℕ+, ∫ ω, P n v ω ∂Q = telescopingTerm f μ p x n v)
    (hint : Integrable (fun nq : ℕ+ × Ω ↦ P nq.1 v nq.2) (p.toMeasure.prod Q)) :
    ∫ nq, P nq.1 v nq.2 ∂(p.toMeasure.prod Q) = lineDeriv ℝ f x v := by
  rw [integral_prod _ hint]
  have hfun : (fun n : ℕ+ ↦ ∫ ω, P n v ω ∂Q) = fun n : ℕ+ ↦ telescopingTerm f μ p x n v :=
    funext hcond
  have habs : IsPNatAbsolutelyConvergent
      (fun n : ℕ+ ↦ diffQuotient f x v (μ (n + 1)) - diffQuotient f x v (μ n)) :=
    isPNatAbsolutelyConvergent_iff_summable.mpr hsum
  rw [hfun]
  exact (expectation_telescopingTerm_of_absolutelyConvergent hf v hμ hp habs).2.2

/-- Full-gradient unbiasedness: for any estimator `P` in `InUnbiasedFamily f μ p V Q x` and any
direction distribution `V` with isotropic second moment `𝔼[v v^⊤] = I_d`, the vector integrand
`v ↦ (∫ n, (∫ ω, P n v ω ∂Q) ∂p.toMeasure) • v` is `V`-integrable with expectation `∇ f x`. -/
theorem thm_unbiased_gradient {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {μ : ℕ+ → ℝ} {p : PMF ℕ+}
    {V : Measure (EuclideanSpace ℝ (Fin d))} {Q : Measure Ω}
    {x : EuclideanSpace ℝ (Fin d)} {P : ℕ+ → EuclideanSpace ℝ (Fin d) → Ω → ℝ}
    (hP : InUnbiasedFamily f μ p V Q x P) (hV : HasIsotropicSecondMoment V) :
    Integrable (fun v ↦ (∫ n, (∫ ω, P n v ω ∂Q) ∂p.toMeasure) • v) V ∧
      ∫ v, (∫ n, (∫ ω, P n v ω ∂Q) ∂p.toMeasure) • v ∂V = ∇ f x := by
  have hae : (fun v ↦ (∫ n, (∫ ω, P n v ω ∂Q) ∂p.toMeasure) • v) =ᵐ[V]
      fun v ↦ ⟪∇ f x, v⟫_ℝ • v := by
    filter_upwards [thm_unbiased_directional hP] with v hv
    rw [hv.2.2]
  have hint : Integrable (fun v ↦ (∫ n, (∫ ω, P n v ω ∂Q) ∂p.toMeasure) • v) V :=
    (hV.integrable_inner_smul (∇ f x)).congr hae.symm
  refine ⟨hint, ?_⟩
  rw [integral_congr_ae hae, hV.integral_inner_smul (∇ f x)]

/-- Joint product-measure Fubini corollary for full-gradient unbiasedness: if `P` belongs to
`InUnbiasedFamily f μ p V Q x`, `V` has isotropic second moment, and `(n, v, ω) ↦ P n v ω • v` is
integrable under `estimatorJointMeasure p V Q`, then its joint expectation equals `∇ f x`. -/
theorem thm_unbiased_gradient_joint {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {μ : ℕ+ → ℝ} {p : PMF ℕ+}
    {V : Measure (EuclideanSpace ℝ (Fin d))} {Q : Measure Ω}
    {x : EuclideanSpace ℝ (Fin d)} {P : ℕ+ → EuclideanSpace ℝ (Fin d) → Ω → ℝ}
    (hP : InUnbiasedFamily f μ p V Q x P) (hV : HasIsotropicSecondMoment V)
    (hint : Integrable (fun q : ℕ+ × EuclideanSpace ℝ (Fin d) × Ω ↦ P q.1 q.2.1 q.2.2 • q.2.1)
      (estimatorJointMeasure p V Q)) :
    ∫ q, P q.1 q.2.1 q.2.2 • q.2.1 ∂estimatorJointMeasure p V Q = ∇ f x := by
  rcases inUnbiasedFamily_iff.mp hP with ⟨_, _, _, hV_prob, hQ_prob, _, _⟩
  let e : EuclideanSpace ℝ (Fin d) × (ℕ+ × Ω) ≃ᵐ ℕ+ × (EuclideanSpace ℝ (Fin d) × Ω) :=
    ((MeasurableEquiv.prodAssoc).symm.trans
      (MeasurableEquiv.prodCongr MeasurableEquiv.prodComm (MeasurableEquiv.refl Ω))).trans
      MeasurableEquiv.prodAssoc
  have hmp : MeasurePreserving e (V.prod (p.toMeasure.prod Q))
      (p.toMeasure.prod (V.prod Q)) := by
    have h1 : MeasurePreserving (MeasurableEquiv.prodAssoc).symm
        (V.prod (p.toMeasure.prod Q)) ((V.prod p.toMeasure).prod Q) :=
      (measurePreserving_prodAssoc V p.toMeasure Q).symm
    have h2 : MeasurePreserving
        (MeasurableEquiv.prodCongr MeasurableEquiv.prodComm (MeasurableEquiv.refl Ω))
        ((V.prod p.toMeasure).prod Q) ((p.toMeasure.prod V).prod Q) :=
      Measure.measurePreserving_swap.prod (MeasurePreserving.id Q)
    have h3 : MeasurePreserving MeasurableEquiv.prodAssoc
        ((p.toMeasure.prod V).prod Q) (p.toMeasure.prod (V.prod Q)) :=
      measurePreserving_prodAssoc p.toMeasure V Q
    exact h3.comp (h2.comp h1)
  let G : ℕ+ × (EuclideanSpace ℝ (Fin d) × Ω) → EuclideanSpace ℝ (Fin d) :=
    fun q ↦ P q.1 q.2.1 q.2.2 • q.2.1
  rw [estimatorJointMeasure_def] at hint ⊢
  have hint_e : Integrable (fun z ↦ G (e z)) (V.prod (p.toMeasure.prod Q)) :=
    (hmp.integrable_comp_emb e.measurableEmbedding).mpr hint
  rw [← hmp.integral_comp e.measurableEmbedding G, integral_prod (fun z ↦ G (e z)) hint_e]
  have hae : (fun v ↦ ∫ nω, G (e (v, nω)) ∂(p.toMeasure.prod Q)) =ᵐ[V]
      fun v ↦ (∫ n, (∫ ω, P n v ω ∂Q) ∂p.toMeasure) • v := by
    filter_upwards [hint_e.prod_right_ae] with v hv_int
    have hv_eq : (fun nω : ℕ+ × Ω ↦ G (e (v, nω))) =
        fun nω : ℕ+ × Ω ↦ P nω.1 v nω.2 • v := rfl
    rw [hv_eq] at hv_int ⊢
    rw [integral_prod _ hv_int]
    simp_rw [integral_smul_const]
  rw [integral_congr_ae hae]
  exact (thm_unbiased_gradient hP hV).2

/-! ### 6. Specific Constructions `P_1 .. P_4` & Unrescaled Selection Bias Counterexamples -/

section SpecificConstructions

variable {d : ℕ} {L : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}

/-- Membership of the four-evaluation estimator `estimatorP4` in `InUnbiasedFamily`. -/
theorem inUnbiasedFamily_estimatorP4 (hfC2 : ContDiff ℝ 2 f)
    (hfL : TauCeti.HasLipschitzGrad L f (∇ f)) {μ : ℕ+ → ℝ}
    (hμ_pos : ∀ n : ℕ+, 0 < μ n) (hμ_sum : Summable μ)
    {p : PMF ℕ+} (hp : IsPositivePMF p)
    (V : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure V]
    (x : EuclideanSpace ℝ (Fin d)) :
    InUnbiasedFamily f μ p V (uniformFinMeasure 1) x (estimatorP4 f μ p x) := by
  rw [inUnbiasedFamily_iff]
  refine ⟨hfC2.of_le one_le_two, isStepsizeSeq_of_summable hμ_pos hμ_sum, hp,
    inferInstance, inferInstance, ?_, ?_⟩
  · exact Filter.Eventually.of_forall fun v ↦
      summable_diffQuotient_sub hfL x v hμ_pos hμ_sum
  · exact fun n ↦ Filter.Eventually.of_forall fun v ↦
      ⟨integrable_uniformFinMeasure _, integral_estimatorP4 f μ p x n v⟩

/-- Membership of the rescaled three-evaluation estimator `estimatorP3` in `InUnbiasedFamily`. -/
theorem inUnbiasedFamily_estimatorP3 (hfC2 : ContDiff ℝ 2 f)
    (hfL : TauCeti.HasLipschitzGrad L f (∇ f)) {μ : ℕ+ → ℝ}
    (hμ_pos : ∀ n : ℕ+, 0 < μ n) (hμ_sum : Summable μ)
    {p : PMF ℕ+} (hp : IsPositivePMF p)
    (V : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure V]
    (x : EuclideanSpace ℝ (Fin d)) :
    InUnbiasedFamily f μ p V (uniformFinMeasure 2) x (estimatorP3 f μ p x) := by
  rw [inUnbiasedFamily_iff]
  refine ⟨hfC2.of_le one_le_two, isStepsizeSeq_of_summable hμ_pos hμ_sum, hp,
    inferInstance, inferInstance, ?_, ?_⟩
  · exact Filter.Eventually.of_forall fun v ↦
      summable_diffQuotient_sub hfL x v hμ_pos hμ_sum
  · exact fun n ↦ Filter.Eventually.of_forall fun v ↦
      ⟨integrable_uniformFinMeasure _, integral_estimatorP3 f μ p x n v⟩

/-- Membership of the rescaled two-evaluation estimator `estimatorP2` in `InUnbiasedFamily`. -/
theorem inUnbiasedFamily_estimatorP2 (hfC2 : ContDiff ℝ 2 f)
    (hfL : TauCeti.HasLipschitzGrad L f (∇ f)) {μ : ℕ+ → ℝ}
    (hμ_pos : ∀ n : ℕ+, 0 < μ n) (hμ_sum : Summable μ)
    {p : PMF ℕ+} (hp : IsPositivePMF p)
    (V : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure V]
    (x : EuclideanSpace ℝ (Fin d)) :
    InUnbiasedFamily f μ p V (uniformFinMeasure 3) x (estimatorP2 f μ p x) := by
  rw [inUnbiasedFamily_iff]
  refine ⟨hfC2.of_le one_le_two, isStepsizeSeq_of_summable hμ_pos hμ_sum, hp,
    inferInstance, inferInstance, ?_, ?_⟩
  · exact Filter.Eventually.of_forall fun v ↦
      summable_diffQuotient_sub hfL x v hμ_pos hμ_sum
  · exact fun n ↦ Filter.Eventually.of_forall fun v ↦
      ⟨integrable_uniformFinMeasure _, integral_estimatorP2 f μ p x n v⟩

/-- Membership of the rescaled single-evaluation estimator `estimatorP1` in `InUnbiasedFamily`. -/
theorem inUnbiasedFamily_estimatorP1 (hfC2 : ContDiff ℝ 2 f)
    (hfL : TauCeti.HasLipschitzGrad L f (∇ f)) {μ : ℕ+ → ℝ}
    (hμ_pos : ∀ n : ℕ+, 0 < μ n) (hμ_sum : Summable μ)
    {p : PMF ℕ+} (hp : IsPositivePMF p)
    (V : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure V]
    (x : EuclideanSpace ℝ (Fin d)) :
    InUnbiasedFamily f μ p V (uniformFinMeasure 4) x (estimatorP1 f μ p x) := by
  rw [inUnbiasedFamily_iff]
  refine ⟨hfC2.of_le one_le_two, isStepsizeSeq_of_summable hμ_pos hμ_sum, hp,
    inferInstance, inferInstance, ?_, ?_⟩
  · exact Filter.Eventually.of_forall fun v ↦
      summable_diffQuotient_sub hfL x v hμ_pos hμ_sum
  · exact fun n ↦ Filter.Eventually.of_forall fun v ↦
      ⟨integrable_uniformFinMeasure _, integral_estimatorP1 f μ p x n v⟩

/-- The literal unrescaled selection formula `rawEstimatorP3` over `uniformFinMeasure 2` has
conditional expectation `(1 / 2) * telescopingTerm f μ p x n v`. -/
theorem integral_rawEstimatorP3 (f : EuclideanSpace ℝ (Fin d) → ℝ) (μ : ℕ+ → ℝ) (p : PMF ℕ+)
    (x : EuclideanSpace ℝ (Fin d)) (n : ℕ+) (v : EuclideanSpace ℝ (Fin d)) :
    ∫ u, rawEstimatorP3 f μ p x n v u ∂uniformFinMeasure 2 =
      (1 / 2 : ℝ) * telescopingTerm f μ p x n v := by
  rw [integral_uniformFinMeasure, Fin.sum_univ_two]
  simp only [rawEstimatorP3_zero, rawEstimatorP3_one, Nat.cast_ofNat, smul_eq_mul,
    telescopingTerm_apply]
  ring

/-- The literal unrescaled selection formula `rawEstimatorP2` over `uniformFinMeasure 3` has
conditional expectation `(1 / 3) * telescopingTerm f μ p x n v`. -/
theorem integral_rawEstimatorP2 (f : EuclideanSpace ℝ (Fin d) → ℝ) (μ : ℕ+ → ℝ) (p : PMF ℕ+)
    (x : EuclideanSpace ℝ (Fin d)) (n : ℕ+) (v : EuclideanSpace ℝ (Fin d)) :
    ∫ u, rawEstimatorP2 f μ p x n v u ∂uniformFinMeasure 3 =
      (1 / 3 : ℝ) * telescopingTerm f μ p x n v := by
  rw [integral_uniformFinMeasure, Fin.sum_univ_three]
  simp only [rawEstimatorP2_zero, rawEstimatorP2_one, rawEstimatorP2_two, Nat.cast_ofNat,
    smul_eq_mul, telescopingTerm_apply]
  ring

/-- The literal unrescaled selection formula `rawEstimatorP1` over `uniformFinMeasure 4` has
conditional expectation `(1 / 4) * telescopingTerm f μ p x n v`. -/
theorem integral_rawEstimatorP1 (f : EuclideanSpace ℝ (Fin d) → ℝ) (μ : ℕ+ → ℝ) (p : PMF ℕ+)
    (x : EuclideanSpace ℝ (Fin d)) (n : ℕ+) (v : EuclideanSpace ℝ (Fin d)) :
    ∫ u, rawEstimatorP1 f μ p x n v u ∂uniformFinMeasure 4 =
      (1 / 4 : ℝ) * telescopingTerm f μ p x n v := by
  rw [integral_uniformFinMeasure, Fin.sum_univ_four]
  simp only [rawEstimatorP1_zero, rawEstimatorP1_one, rawEstimatorP1_two, rawEstimatorP1_three,
    Nat.cast_ofNat, smul_eq_mul, telescopingTerm_apply, diffQuotient_apply]
  ring

private lemma integral_gradient_scaled_telescoping {Ω : Type*} [MeasurableSpace Ω]
    (hfC2 : ContDiff ℝ 2 f) (hfL : TauCeti.HasLipschitzGrad L f (∇ f))
    {μ : ℕ+ → ℝ} (hμ_pos : ∀ n : ℕ+, 0 < μ n) (hμ_sum : Summable μ)
    {p : PMF ℕ+} (hp : IsPositivePMF p)
    {V : Measure (EuclideanSpace ℝ (Fin d))} (hV : HasIsotropicSecondMoment V)
    {Q : Measure Ω} (x : EuclideanSpace ℝ (Fin d)) (c : ℝ)
    (rawP : ℕ+ → EuclideanSpace ℝ (Fin d) → Ω → ℝ)
    (hraw : ∀ n v, ∫ ω, rawP n v ω ∂Q = c * telescopingTerm f μ p x n v) :
    ∫ v, (∫ n, (∫ ω, rawP n v ω ∂Q) ∂p.toMeasure) • v ∂V = c • ∇ f x := by
  have hterm : (fun v ↦ (∫ n, (∫ ω, rawP n v ω ∂Q) ∂p.toMeasure) • v) =
      fun v ↦ c • (⟪∇ f x, v⟫_ℝ • v) := by
    ext v
    have hexp := (expectation_telescopingTerm_of_smooth hfC2 hfL hμ_pos hμ_sum hp x v).2.2
    simp_rw [hraw, integral_const_mul, hexp, mul_smul]
  rw [hterm, integral_smul, hV.integral_inner_smul (∇ f x)]

/-- Under `HasIsotropicSecondMoment V`, the iterated gradient expectation of `rawEstimatorP3`
equals `(1 / 2) • ∇ f x`. -/
theorem integral_gradient_rawEstimatorP3 (hfC2 : ContDiff ℝ 2 f)
    (hfL : TauCeti.HasLipschitzGrad L f (∇ f)) {μ : ℕ+ → ℝ}
    (hμ_pos : ∀ n : ℕ+, 0 < μ n) (hμ_sum : Summable μ)
    {p : PMF ℕ+} (hp : IsPositivePMF p)
    {V : Measure (EuclideanSpace ℝ (Fin d))} (hV : HasIsotropicSecondMoment V)
    (x : EuclideanSpace ℝ (Fin d)) :
    ∫ v, (∫ n, (∫ u, rawEstimatorP3 f μ p x n v u ∂uniformFinMeasure 2) ∂p.toMeasure) • v ∂V =
      (1 / 2 : ℝ) • ∇ f x :=
  integral_gradient_scaled_telescoping hfC2 hfL hμ_pos hμ_sum hp hV x (1 / 2)
    (rawEstimatorP3 f μ p x) (integral_rawEstimatorP3 f μ p x)

/-- Under `HasIsotropicSecondMoment V`, the iterated gradient expectation of `rawEstimatorP2`
equals `(1 / 3) • ∇ f x`. -/
theorem integral_gradient_rawEstimatorP2 (hfC2 : ContDiff ℝ 2 f)
    (hfL : TauCeti.HasLipschitzGrad L f (∇ f)) {μ : ℕ+ → ℝ}
    (hμ_pos : ∀ n : ℕ+, 0 < μ n) (hμ_sum : Summable μ)
    {p : PMF ℕ+} (hp : IsPositivePMF p)
    {V : Measure (EuclideanSpace ℝ (Fin d))} (hV : HasIsotropicSecondMoment V)
    (x : EuclideanSpace ℝ (Fin d)) :
    ∫ v, (∫ n, (∫ u, rawEstimatorP2 f μ p x n v u ∂uniformFinMeasure 3) ∂p.toMeasure) • v ∂V =
      (1 / 3 : ℝ) • ∇ f x :=
  integral_gradient_scaled_telescoping hfC2 hfL hμ_pos hμ_sum hp hV x (1 / 3)
    (rawEstimatorP2 f μ p x) (integral_rawEstimatorP2 f μ p x)

/-- Under `HasIsotropicSecondMoment V`, the iterated gradient expectation of `rawEstimatorP1`
equals `(1 / 4) • ∇ f x`. -/
theorem integral_gradient_rawEstimatorP1 (hfC2 : ContDiff ℝ 2 f)
    (hfL : TauCeti.HasLipschitzGrad L f (∇ f)) {μ : ℕ+ → ℝ}
    (hμ_pos : ∀ n : ℕ+, 0 < μ n) (hμ_sum : Summable μ)
    {p : PMF ℕ+} (hp : IsPositivePMF p)
    {V : Measure (EuclideanSpace ℝ (Fin d))} (hV : HasIsotropicSecondMoment V)
    (x : EuclideanSpace ℝ (Fin d)) :
    ∫ v, (∫ n, (∫ u, rawEstimatorP1 f μ p x n v u ∂uniformFinMeasure 4) ∂p.toMeasure) • v ∂V =
      (1 / 4 : ℝ) • ∇ f x :=
  integral_gradient_scaled_telescoping hfC2 hfL hμ_pos hμ_sum hp hV x (1 / 4)
    (rawEstimatorP1 f μ p x) (integral_rawEstimatorP1 f μ p x)

end SpecificConstructions

section Counterexamples

private lemma contDiff_two_half_norm_sq_dim1 :
    ContDiff ℝ 2 (fun y : EuclideanSpace ℝ (Fin 1) ↦ ‖y‖ ^ 2 / 2) :=
  (contDiff_norm_sq ℝ).div_const 2

private lemma gradient_half_norm_sq_dim1 :
    ∇ (fun y : EuclideanSpace ℝ (Fin 1) ↦ ‖y‖ ^ 2 / 2) = id := by
  ext y i
  have hfun : (fun z : EuclideanSpace ℝ (Fin 1) ↦ ‖z‖ ^ 2 / 2) =
      fun z : EuclideanSpace ℝ (Fin 1) ↦ (1 : ℝ) / 2 * ‖z‖ ^ 2 + 0 := by
    ext z
    ring
  rw [hfun, TauCeti.gradient_mul_norm_sq_add 1 0 y, one_smul, id_eq]

private lemma hasLipschitzGrad_half_norm_sq_dim1 :
    TauCeti.HasLipschitzGrad 1 (fun y : EuclideanSpace ℝ (Fin 1) ↦ ‖y‖ ^ 2 / 2)
      (∇ (fun y : EuclideanSpace ℝ (Fin 1) ↦ ‖y‖ ^ 2 / 2)) := by
  rw [gradient_half_norm_sq_dim1]
  exact TauCeti.hasLipschitzGrad_half_norm_sq

private lemma gradient_half_norm_sq_single_ne_zero :
    ∇ (fun y : EuclideanSpace ℝ (Fin 1) ↦ ‖y‖ ^ 2 / 2) (EuclideanSpace.single 0 1) ≠ 0 := by
  rw [gradient_half_norm_sq_dim1, id_eq]
  intro h0
  have hval : (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)).ofLp 0 =
      (0 : EuclideanSpace ℝ (Fin 1)).ofLp 0 :=
    congrArg (fun v ↦ v.ofLp 0) h0
  simp at hval

private lemma pos_geometricStepsize {c : ℝ} (hc0 : 0 < c) (n : ℕ+) :
    0 < geometricStepsize 1 c n := by
  rw [geometricStepsize_apply]
  positivity

private lemma summable_geometricStepsize {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) :
    Summable (geometricStepsize 1 c) := by
  have hnat : Summable (fun k : ℕ ↦ geometricStepsize 1 c (Equiv.pnatEquivNat.symm k)) := by
    refine (summable_geometric_of_lt_one hc0.le hc1).congr fun k ↦ ?_
    rw [geometricStepsize_apply]
    change c ^ k = 1 * c ^ ((k + 1) - 1)
    simp
  exact Equiv.pnatEquivNat.symm.summable_iff.mp hnat

private lemma c_smul_ne_self_of_ne_one {E : Type*} [AddCommGroup E] [Module ℝ E]
    {c : ℝ} (hc : c ≠ 1) {g : E} (hg : g ≠ 0) : c • g ≠ g := by
  intro heq
  have hsub : (c - 1) • g = 0 := by
    rw [sub_smul, one_smul, heq, sub_self]
  rcases smul_eq_zero.mp hsub with hc0 | hg0
  · exact hc (sub_eq_zero.mp hc0)
  · exact hg hg0

private lemma counterexample_rawEstimator_biased_aux {k : ℕ}
    {c s : ℝ} (hc0 : 0 < c) (hc1 : c < 1) (hs : s ≠ 1)
    (rawP : ℕ+ → EuclideanSpace ℝ (Fin 1) → Fin k → ℝ)
    (hgrad :
      ∫ v, (∫ n, (∫ u, rawP n v u ∂uniformFinMeasure k)
        ∂(geometricPMF c hc0 hc1).toMeasure) • v ∂scaledSphereMeasure 1 =
        s • ∇ (fun y : EuclideanSpace ℝ (Fin 1) ↦ ‖y‖ ^ 2 / 2) (EuclideanSpace.single 0 1)) :
    ContDiff ℝ 2 (fun y : EuclideanSpace ℝ (Fin 1) ↦ ‖y‖ ^ 2 / 2) ∧
      TauCeti.HasLipschitzGrad 1 (fun y : EuclideanSpace ℝ (Fin 1) ↦ ‖y‖ ^ 2 / 2)
        (∇ (fun y : EuclideanSpace ℝ (Fin 1) ↦ ‖y‖ ^ 2 / 2)) ∧
      (∀ n : ℕ+, 0 < geometricStepsize 1 c n) ∧
      Summable (geometricStepsize 1 c) ∧
      IsPositivePMF (geometricPMF c hc0 hc1) ∧
      HasIsotropicSecondMoment (scaledSphereMeasure 1) ∧
      ¬ InUnbiasedFamily (fun y : EuclideanSpace ℝ (Fin 1) ↦ ‖y‖ ^ 2 / 2)
          (geometricStepsize 1 c) (geometricPMF c hc0 hc1) (scaledSphereMeasure 1)
          (uniformFinMeasure k) (EuclideanSpace.single 0 1) rawP ∧
      ∫ v, (∫ n, (∫ u, rawP n v u ∂uniformFinMeasure k)
        ∂(geometricPMF c hc0 hc1).toMeasure) • v ∂scaledSphereMeasure 1 ≠
        ∇ (fun y : EuclideanSpace ℝ (Fin 1) ↦ ‖y‖ ^ 2 / 2) (EuclideanSpace.single 0 1) := by
  have hbi :
      ∫ v, (∫ n, (∫ u, rawP n v u ∂uniformFinMeasure k)
        ∂(geometricPMF c hc0 hc1).toMeasure) • v ∂scaledSphereMeasure 1 ≠
        ∇ (fun y : EuclideanSpace ℝ (Fin 1) ↦ ‖y‖ ^ 2 / 2) (EuclideanSpace.single 0 1) := by
    rw [hgrad]
    exact c_smul_ne_self_of_ne_one hs gradient_half_norm_sq_single_ne_zero
  refine ⟨contDiff_two_half_norm_sq_dim1, hasLipschitzGrad_half_norm_sq_dim1,
    pos_geometricStepsize hc0, summable_geometricStepsize hc0 hc1,
    isPositivePMF_geometricPMF c hc0 hc1,
    hasIsotropicSecondMoment_scaledSphereMeasure, ?_, hbi⟩
  intro hmem
  exact hbi (thm_unbiased_gradient hmem hasIsotropicSecondMoment_scaledSphereMeasure).2

/-- Explicit genuine-carrier counterexample on `EuclideanSpace ℝ (Fin 1)` (`f y = ‖y‖^2 / 2`,
`x = e_0`, `V = scaledSphereMeasure 1`, `p = geometricPMF (1 / 2)`, `μ = geometricStepsize 1 (1/2)`)
satisfying all smoothness, summability, positivity, and isotropy assumptions, yet showing that
`rawEstimatorP3` is neither in `InUnbiasedFamily` nor an unbiased gradient estimator (missing the
factor `2`). -/
theorem counterexample_rawEstimatorP3_biased :
    let f : EuclideanSpace ℝ (Fin 1) → ℝ := fun y ↦ ‖y‖ ^ 2 / 2
    let x : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
    let V : Measure (EuclideanSpace ℝ (Fin 1)) := scaledSphereMeasure 1
    let p : PMF ℕ+ := geometricPMF (1 / 2) (by norm_num) (by norm_num)
    let μ : ℕ+ → ℝ := geometricStepsize 1 (1 / 2)
    ContDiff ℝ 2 f ∧ TauCeti.HasLipschitzGrad 1 f (∇ f) ∧ (∀ n : ℕ+, 0 < μ n) ∧
      Summable μ ∧ IsPositivePMF p ∧ HasIsotropicSecondMoment V ∧
      ¬ InUnbiasedFamily f μ p V (uniformFinMeasure 2) x (rawEstimatorP3 f μ p x) ∧
      ∫ v, (∫ n, (∫ u, rawEstimatorP3 f μ p x n v u ∂uniformFinMeasure 2) ∂p.toMeasure) • v ∂V ≠
        ∇ f x :=
  counterexample_rawEstimator_biased_aux (by norm_num) (by norm_num) (by norm_num : (1 / 2 : ℝ) ≠ 1)
    _ (integral_gradient_rawEstimatorP3 contDiff_two_half_norm_sq_dim1
      hasLipschitzGrad_half_norm_sq_dim1 (pos_geometricStepsize (by norm_num))
      (summable_geometricStepsize (by norm_num) (by norm_num))
      (isPositivePMF_geometricPMF (1 / 2) (by norm_num) (by norm_num))
      hasIsotropicSecondMoment_scaledSphereMeasure (EuclideanSpace.single 0 1))

/-- Explicit genuine-carrier counterexample on `EuclideanSpace ℝ (Fin 1)` (`f y = ‖y‖^2 / 2`,
`x = e_0`, `V = scaledSphereMeasure 1`, `p = geometricPMF (1 / 3)`, `μ = geometricStepsize 1 (1/3)`)
satisfying all standing assumptions, yet showing that `rawEstimatorP2` is neither in
`InUnbiasedFamily` nor an unbiased gradient estimator (missing the factor `3`). -/
theorem counterexample_rawEstimatorP2_biased :
    let f : EuclideanSpace ℝ (Fin 1) → ℝ := fun y ↦ ‖y‖ ^ 2 / 2
    let x : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
    let V : Measure (EuclideanSpace ℝ (Fin 1)) := scaledSphereMeasure 1
    let p : PMF ℕ+ := geometricPMF (1 / 3) (by norm_num) (by norm_num)
    let μ : ℕ+ → ℝ := geometricStepsize 1 (1 / 3)
    ContDiff ℝ 2 f ∧ TauCeti.HasLipschitzGrad 1 f (∇ f) ∧ (∀ n : ℕ+, 0 < μ n) ∧
      Summable μ ∧ IsPositivePMF p ∧ HasIsotropicSecondMoment V ∧
      ¬ InUnbiasedFamily f μ p V (uniformFinMeasure 3) x (rawEstimatorP2 f μ p x) ∧
      ∫ v, (∫ n, (∫ u, rawEstimatorP2 f μ p x n v u ∂uniformFinMeasure 3) ∂p.toMeasure) • v ∂V ≠
        ∇ f x :=
  counterexample_rawEstimator_biased_aux (by norm_num) (by norm_num) (by norm_num : (1 / 3 : ℝ) ≠ 1)
    _ (integral_gradient_rawEstimatorP2 contDiff_two_half_norm_sq_dim1
      hasLipschitzGrad_half_norm_sq_dim1 (pos_geometricStepsize (by norm_num))
      (summable_geometricStepsize (by norm_num) (by norm_num))
      (isPositivePMF_geometricPMF (1 / 3) (by norm_num) (by norm_num))
      hasIsotropicSecondMoment_scaledSphereMeasure (EuclideanSpace.single 0 1))

/-- Explicit genuine-carrier counterexample on `EuclideanSpace ℝ (Fin 1)` (`f y = ‖y‖^2 / 2`,
`x = e_0`, `V = scaledSphereMeasure 1`, `p = geometricPMF (1 / 4)`, `μ = geometricStepsize 1 (1/4)`)
satisfying all standing assumptions, yet showing that `rawEstimatorP1` is neither in
`InUnbiasedFamily` nor an unbiased gradient estimator (missing the factor `4`). -/
theorem counterexample_rawEstimatorP1_biased :
    let f : EuclideanSpace ℝ (Fin 1) → ℝ := fun y ↦ ‖y‖ ^ 2 / 2
    let x : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
    let V : Measure (EuclideanSpace ℝ (Fin 1)) := scaledSphereMeasure 1
    let p : PMF ℕ+ := geometricPMF (1 / 4) (by norm_num) (by norm_num)
    let μ : ℕ+ → ℝ := geometricStepsize 1 (1 / 4)
    ContDiff ℝ 2 f ∧ TauCeti.HasLipschitzGrad 1 f (∇ f) ∧ (∀ n : ℕ+, 0 < μ n) ∧
      Summable μ ∧ IsPositivePMF p ∧ HasIsotropicSecondMoment V ∧
      ¬ InUnbiasedFamily f μ p V (uniformFinMeasure 4) x (rawEstimatorP1 f μ p x) ∧
      ∫ v, (∫ n, (∫ u, rawEstimatorP1 f μ p x n v u ∂uniformFinMeasure 4) ∂p.toMeasure) • v ∂V ≠
        ∇ f x :=
  counterexample_rawEstimator_biased_aux (by norm_num) (by norm_num) (by norm_num : (1 / 4 : ℝ) ≠ 1)
    _ (integral_gradient_rawEstimatorP1 contDiff_two_half_norm_sq_dim1
      hasLipschitzGrad_half_norm_sq_dim1 (pos_geometricStepsize (by norm_num))
      (summable_geometricStepsize (by norm_num) (by norm_num))
      (isPositivePMF_geometricPMF (1 / 4) (by norm_num) (by norm_num))
      hasIsotropicSecondMoment_scaledSphereMeasure (EuclideanSpace.single 0 1))

end Counterexamples

end Papers.arxiv_2510_19953

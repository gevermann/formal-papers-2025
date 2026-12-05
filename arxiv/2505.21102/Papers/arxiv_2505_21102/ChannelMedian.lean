module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leighton P. Barnes, Alex Dytso, H. Vincent
   Poor, "Linearity-Inducing Priors for Poisson Parameter Estimation Under $L^{1}$ Loss",
   arXiv:2505.21102, https://arxiv.org/abs/2505.21102v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Probability.Decision.BayesEstimator
public import Mathlib.Probability.Distributions.Poisson.Basic
public import TauCeti.Probability.Distributions.Gamma.Quantile
public import TauCeti.Probability.Distributions.Poisson.Measurability
public import TauCeti.Probability.Quantile

import PaperLib.Probability.Distributions.GammaMedian.BergPedersen
import PaperLib.Probability.Distributions.GammaMedian.ChenRubin
import Mathlib.Probability.Decision.Risk.Basic
import TauCeti.Probability.Distributions.Gamma.Basic
import TauCeti.Probability.Distributions.Gamma.Poisson
import TauCeti.Probability.Distributions.Poisson.Basic
import TauCeti.Probability.Kernel.Disintegration.Countable

/-!
# Poisson Channel, Conditional Median, Gamma Conjugacy, and Exponential Tilting

This module formalizes under standard Lean axioms the foundational probabilistic objects and
structural results of Barnes, Dytso, and Poor (`arXiv:2505.21102v1`) on Bayesian parameter
estimation for the Poisson noise channel under $L^{1}$ loss:

1. **Poisson noise channel**: the Markov kernel `poissonChannel : Kernel ℝ ℕ` mapping a rate
   parameter `x` to `poissonMeasure x.toNNReal`, matching `exp (-x) * x ^ y / y !` on `[0, ∞)`
   with `0 ^ 0 = 1`.
2. **Posterior law and conditional median**: the posterior kernel `poissonCondLaw`, explicit Bayes
   rule at positive-probability observations via countable disintegration, and the left-continuous
   conditional median `poissonCondMedian P_X y = (poissonCondLaw P_X y).quantile (1 / 2)`.
3. **Bayesian $L^{1}$ optimality**: minimization of expected absolute deviation by the `(1 / 2)`
   quantile and Bayes optimality (`IsArgminEstimator`, `IsBayesEstimator`, and joint Bochner risk
   comparison) of `poissonCondMedian`.
4. **Structural properties of the conditional median**: bounded-support preservation on `[0, A]`
   and monotonicity `y ↦ poissonCondMedian P_X y` for priors supported on `[0, ∞)`.
5. **Gamma conjugate-prior comparison**: Gamma-Poisson posterior conjugacy
   `poissonCondLaw (gammaMeasure θ α) y = gammaMeasure (θ + y) (α + 1)`, affine posterior mean
   `a * y + b` under `(θ, α) = (b / a, (1 - a) / a)`, closed-form posterior median via
   `TauCeti.inverseRegularizedGamma`, sharp Chen–Rubin error bounds `(-a / 3, 0)`, and
   impossibility of an affine conditional median for any Gamma prior.
6. **Exponential tilting and moment characterization**: the normalized exponentially tilted law
   `expTiltMeasure P_W`, equivalence of `cdf = 1 / 2` with the moment-splitting identity
   `∫_{Iic m} w ^ y ∂P_W = ∫_{Ioi m} w ^ y ∂P_W`, and exact characterization of when the
   left-continuous conditional median equals `m`.

## Main declarations

- `Papers.arxiv_2505_21102.poissonChannel`, `Papers.arxiv_2505_21102.poissonCondLaw`,
  `Papers.arxiv_2505_21102.poissonCondMedian`, `Papers.arxiv_2505_21102.l1Loss`,
  `Papers.arxiv_2505_21102.expTiltMeasure`: core channel, posterior, median, loss, and
  exponentially tilted prior definitions.
- `Papers.arxiv_2505_21102.isArgminEstimator_poissonCondMedian`,
  `Papers.arxiv_2505_21102.isBayesEstimator_poissonCondMedian`,
  `Papers.arxiv_2505_21102.integral_abs_poissonCondMedian_sub_le`: Bayesian $L^{1}$ optimality.
- `Papers.arxiv_2505_21102.poissonCondMedian_mem_Icc_of_ae_mem`,
  `Papers.arxiv_2505_21102.monotone_poissonCondMedian`: bounded support and monotonicity.
- `Papers.arxiv_2505_21102.poissonCondLaw_gammaMeasure`,
  `Papers.arxiv_2505_21102.integral_poissonCondLaw_gammaMeasure_affine`,
  `Papers.arxiv_2505_21102.poissonCondMedian_gammaMeasure`,
  `Papers.arxiv_2505_21102.sub_lt_poissonCondMedian_gammaMeasure_and_lt`,
  `Papers.arxiv_2505_21102.not_exists_affine_poissonCondMedian_gammaMeasure`: Gamma conjugate
  prior analysis and non-affinity of the Gamma posterior median.
- `Papers.arxiv_2505_21102.cdf_poissonCondLaw_expTiltMeasure_eq_one_half_iff`,
  `Papers.arxiv_2505_21102.poissonCondMedian_expTiltMeasure_eq_iff_of_moment_eq`,
  `Papers.arxiv_2505_21102.poissonCondMedian_expTiltMeasure_eq_of_singleton_ne_zero`,
  `Papers.arxiv_2505_21102.poissonCondMedian_expTiltMeasure_eq_of_lt_of_le`: moment-splitting
  characterization of the conditional median under exponential tilting.

## Source correspondence

- Section I, eq. (1) and Footnote 1 (`arxiv.tex`, lines 287–291): `l1Loss`, `l1Loss_def`,
  `l1Loss_apply`, `poissonCondLaw`, `poissonCondLaw_def`, `poissonCondLaw_eq_posterior`,
  `poissonChannel_comp_singleton_eq_lintegral`, `poissonChannel_comp_singleton_ne_zero`,
  `poissonCondLaw_apply_of_ne_zero`, `poissonCondMedian`, `poissonCondMedian_def`,
  `poissonCondMedian_dirac`, `quantile_eq_iff_of_Ioo`, `integral_abs_sub_quantile_one_half_le`,
  `lintegral_l1Loss_quantile_one_half`, `isArgminEstimator_poissonCondMedian`,
  `isBayesEstimator_poissonCondMedian`, `integral_abs_poissonCondMedian_sub_le`.
- Section I, eq. (2) (`\label{eq:Poisson_pmf}`, `arxiv.tex`, lines 292–296): `poissonChannel`,
  `poissonChannel_def`, `poissonChannel_apply`, `poissonChannel_singleton_of_nonneg`,
  `poissonChannel_real_singleton_of_nonneg`, `poissonChannel_real_zero_zero`.
- Section I, eqs. (3)–(5), (7), and Fig. 1 (`\label{eq:linearconditionalmean}`, `arxiv.tex`,
  lines 300–329,
  `median_posson_gamma_error.tex`): `poissonCondLaw_gammaMeasure`,
  `integral_poissonCondLaw_gammaMeasure_affine`, `poissonCondMedian_gammaMeasure`,
  `sub_lt_poissonCondMedian_gammaMeasure_and_lt`,
  `not_exists_affine_poissonCondMedian_gammaMeasure`,
  `poissonCondMedian_gammaMeasure_one_one_zero_ne`.
- Section II, motivating remarks (`arxiv.tex`, lines 366–370):
  `poissonCondMedian_mem_Icc_of_ae_mem`, `monotone_poissonCondMedian`.
- Section III-A, Lemma 1 (`\label{lem:Moment_Version}`, `arxiv.tex`, lines 404–439):
  `expTiltMeasure`, `expTiltMeasure_def`, `expTiltMeasure_of_lintegral_eq_one`,
  `isProbabilityMeasure_expTiltMeasure`, `expTiltMeasure_null_iff`,
  `setOf_expTiltMeasure_singleton_ne_zero`, `integrable_pow_of_integrable_exp`,
  `cdf_poissonCondLaw_expTiltMeasure_eq_one_half_iff`,
  `poissonCondMedian_expTiltMeasure_le_of_moment_eq`,
  `poissonCondMedian_expTiltMeasure_eq_iff_of_moment_eq`,
  `poissonCondMedian_expTiltMeasure_eq_of_singleton_ne_zero`,
  `poissonCondMedian_expTiltMeasure_eq_of_lt_of_le`,
  `poissonCondMedian_expTiltMeasure_twoPoint_zero_ne`.

## Formalization Notes

- In `arXiv:2505.21102v1`, Section I, eq. (7) writes
  `α⁻¹ * γ⁻¹(1 / 2, θ + y)` with prefactor `1 / α` instead of `1 / (α + 1)` (where `γ⁻¹` denotes
  the inverse regularized lower incomplete gamma function; conditioning `Gamma(θ, α)` on
  `Poisson(X) = y` updates the rate from `α` to `α + 1`, matching Fig. 1 at `a = b = 1 / 2`,
  `θ = α = 1`, `y = 0`, where `(log 2) / 2 - 1 / 2 ≈ -0.15343`). Verified by
  `poissonCondMedian_gammaMeasure` and `poissonCondMedian_gammaMeasure_one_one_zero_ne`.
- In `arXiv:2505.21102v1`, Section III-A, Lemma 1, the moment
  identity `E[W ^ y 1_{W ≤ f(y)}] = E[W ^ y 1_{W > f(y)}]` is equivalent to
  `cdf (poissonCondLaw P_X y) (f y) = 1 / 2`; for the left-continuous quantile median of
  Footnote 1 to equal `f y` rather than the left endpoint of a flat plateau of `cdf` at level
  `1 / 2`, `P_W` must assign positive mass to `(x, f y]` for every `x < f y` (automatically
  satisfied when `P_W {f y} ≠ 0`, or with `≤` / `<` moment inequalities when `f` has a flat tail).
  Verified by `poissonCondMedian_expTiltMeasure_eq_iff_of_moment_eq` and the two-point witness
  `poissonCondMedian_expTiltMeasure_twoPoint_zero_ne`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set Topology
open scoped ENNReal NNReal Nat

namespace Papers.arxiv_2505_21102

/-! ### 1. Poisson noise channel -/

/-- The Poisson noise channel mapping a real parameter `x` to `poissonMeasure x.toNNReal`. -/
noncomputable def poissonChannel : ProbabilityTheory.Kernel ℝ ℕ where
  toFun x := ProbabilityTheory.poissonMeasure x.toNNReal
  measurable' := TauCeti.Probability.measurable_poissonMeasure.comp measurable_real_toNNReal

/-- Definitional unfolding of `poissonChannel`. -/
theorem poissonChannel_def :
    poissonChannel =
      ⟨fun x : ℝ ↦ ProbabilityTheory.poissonMeasure x.toNNReal,
        TauCeti.Probability.measurable_poissonMeasure.comp measurable_real_toNNReal⟩ :=
  (rfl)

/-- Evaluation of `poissonChannel` at a parameter `x : ℝ`. -/
@[simp, grind =]
theorem poissonChannel_apply (x : ℝ) :
    poissonChannel x = ProbabilityTheory.poissonMeasure x.toNNReal :=
  (rfl)

/-- `poissonChannel` is a Markov kernel. -/
instance instIsMarkovKernelPoissonChannel : ProbabilityTheory.IsMarkovKernel poissonChannel :=
  ⟨fun x ↦ by rw [poissonChannel_apply]; infer_instance⟩

/-- Point mass of `poissonChannel x` at `y : ℕ` for a nonnegative rate `0 ≤ x`. -/
theorem poissonChannel_singleton_of_nonneg {x : ℝ} (hx : 0 ≤ x) (y : ℕ) :
    poissonChannel x {y} = ENNReal.ofReal (Real.exp (-x) * x ^ y / y !) := by
  rw [poissonChannel_apply, ProbabilityTheory.poissonMeasure_singleton, Real.coe_toNNReal x hx]

/-- Real-valued point mass of `poissonChannel x` at `y : ℕ` for a nonnegative rate `0 ≤ x`. -/
theorem poissonChannel_real_singleton_of_nonneg {x : ℝ} (hx : 0 ≤ x) (y : ℕ) :
    (poissonChannel x).real {y} = Real.exp (-x) * x ^ y / y ! := by
  rw [poissonChannel_apply, ProbabilityTheory.poissonMeasure_real_singleton,
    Real.coe_toNNReal x hx]

/-- Under the convention `0 ^ 0 = 1`, `poissonChannel 0` assigns real probability `1` to `{0}`. -/
theorem poissonChannel_real_zero_zero : (poissonChannel 0).real {0} = 1 := by
  rw [poissonChannel_real_singleton_of_nonneg le_rfl]
  simp

/-! ### 2. Posterior law and conditional median -/

/-- Posterior conditional law of the rate parameter `X` given a Poisson observation `Y = y`
(coinciding with `ProbabilityTheory.posterior poissonChannel P_X` for finite `P_X`, and returning
`Kernel.const ℕ 0` if `P_X` has infinite total mass). -/
noncomputable def poissonCondLaw (P_X : Measure ℝ) : ProbabilityTheory.Kernel ℕ ℝ :=
  by
    classical
    exact if h : IsFiniteMeasure P_X then
      have _ : IsFiniteMeasure P_X := h
      ((P_X ⊗ₘ poissonChannel).map Prod.swap).condKernel
    else ProbabilityTheory.Kernel.const ℕ 0

/-- Definitional unfolding of `poissonCondLaw` on any finite prior `P_X`. -/
theorem poissonCondLaw_def (P_X : Measure ℝ) [IsFiniteMeasure P_X] :
    poissonCondLaw P_X = ((P_X ⊗ₘ poissonChannel).map Prod.swap).condKernel := by
  classical
  change (if h : IsFiniteMeasure P_X then
      have _ : IsFiniteMeasure P_X := h
      ((P_X ⊗ₘ poissonChannel).map Prod.swap).condKernel
    else ProbabilityTheory.Kernel.const ℕ 0) = _
  rw [dite_eq_left ‹IsFiniteMeasure P_X›]

/-- For any finite prior measure `P_X`, `poissonCondLaw P_X` is a Markov kernel. -/
instance instIsMarkovKernelPoissonCondLaw (P_X : Measure ℝ) [IsFiniteMeasure P_X] :
    ProbabilityTheory.IsMarkovKernel (poissonCondLaw P_X) := by
  rw [poissonCondLaw_def]
  infer_instance

/-- `poissonCondLaw P_X` coincides with `ProbabilityTheory.posterior` for finite `P_X`. -/
@[simp, grind =]
theorem poissonCondLaw_eq_posterior (P_X : Measure ℝ) [IsFiniteMeasure P_X] :
    poissonCondLaw P_X = ProbabilityTheory.posterior poissonChannel P_X :=
  poissonCondLaw_def P_X

/-- Marginal observation probability `(poissonChannel ∘ₘ P_X) {y}` as a Lebesgue integral. -/
theorem poissonChannel_comp_singleton_eq_lintegral (P_X : Measure ℝ) (y : ℕ) :
    (poissonChannel ∘ₘ P_X) {y} = ∫⁻ x, poissonChannel x {y} ∂P_X :=
  Measure.bind_apply (measurableSet_singleton y) poissonChannel.aemeasurable

private lemma ae_nonneg_of_measure_Iio_zero {μ : Measure ℝ} (hneg : μ (Set.Iio 0) = 0) :
    ∀ᵐ x ∂μ, 0 ≤ x := by
  rw [ae_iff]
  convert hneg using 2
  ext x
  exact not_le

private lemma poissonChannel_comp_singleton_eq_of_nonneg {P_X : Measure ℝ}
    (hneg : P_X (Set.Iio 0) = 0) (y : ℕ) :
    (poissonChannel ∘ₘ P_X) {y} =
      ∫⁻ x, ENNReal.ofReal (Real.exp (-x) * x ^ y / y !) ∂P_X := by
  rw [poissonChannel_comp_singleton_eq_lintegral]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_nonneg_of_measure_Iio_zero hneg] with x hx
  exact poissonChannel_singleton_of_nonneg hx y

/-- Any prior supported on `[0, ∞)` with positive mass on `(0, ∞)` induces strictly positive
marginal probability at every count `y : ℕ`. -/
theorem poissonChannel_comp_singleton_ne_zero {P_X : Measure ℝ}
    (hneg : P_X (Set.Iio 0) = 0) (hpos : P_X (Set.Ioi 0) ≠ 0) (y : ℕ) :
    (poissonChannel ∘ₘ P_X) {y} ≠ 0 := by
  rw [poissonChannel_comp_singleton_eq_of_nonneg hneg y]
  refine ((lintegral_pos_iff_support (by fun_prop)).mpr ?_).ne'
  have hsub : Set.Ioi (0 : ℝ) ⊆
      Function.support (fun x : ℝ ↦ ENNReal.ofReal (Real.exp (-x) * x ^ y / y !)) := by
    intro x (hx : 0 < x)
    rw [Function.mem_support, ne_eq, ENNReal.ofReal_eq_zero, not_le]
    positivity
  exact pos_iff_ne_zero.mpr fun h0 ↦ hpos (measure_mono_null hsub h0)

/-- Explicit Bayes rule for `poissonCondLaw P_X y` at any observation `y` of nonzero marginal
probability. -/
theorem poissonCondLaw_apply_of_ne_zero {P_X : Measure ℝ} [IsFiniteMeasure P_X] {y : ℕ}
    (hy : (poissonChannel ∘ₘ P_X) {y} ≠ 0) {s : Set ℝ} (hs : MeasurableSet s) :
    poissonCondLaw P_X y s =
      ((poissonChannel ∘ₘ P_X) {y})⁻¹ * ∫⁻ x in s, poissonChannel x {y} ∂P_X := by
  let σ : Measure (ℕ × ℝ) := (P_X ⊗ₘ poissonChannel).map Prod.swap
  have hfst : σ.fst = poissonChannel ∘ₘ P_X := by
    dsimp [σ]
    rw [Measure.fst_map_swap, Measure.snd_compProd]
  have hy' : σ.fst {y} ≠ 0 := by rwa [hfst]
  have heq : poissonCondLaw P_X y = σ.countableCondKernel y := by
    rw [poissonCondLaw_def]
    exact Measure.eq_countableCondKernel_of_ne_zero σ σ.condKernel hy'
  rw [heq, Measure.countableCondKernel_apply_of_ne_zero hy', hfst]
  congr 1
  dsimp [σ]
  rw [Measure.map_apply measurable_swap ((measurableSet_singleton y).prod hs),
    Set.preimage_swap_prod, Measure.compProd_apply_prod hs (measurableSet_singleton y)]

/-- Conditional median `(poissonCondLaw P_X y).quantile (1 / 2)` of `X` given `Y = y`. -/
noncomputable def poissonCondMedian (P_X : Measure ℝ) (y : ℕ) : ℝ :=
  (poissonCondLaw P_X y).quantile (1 / 2)

/-- Definitional unfolding of `poissonCondMedian`. -/
theorem poissonCondMedian_def (P_X : Measure ℝ) (y : ℕ) :
    poissonCondMedian P_X y = (poissonCondLaw P_X y).quantile (1 / 2) :=
  (rfl)

/-- Under a point-mass prior at `c > 0`, the conditional median equals `c` for every `y : ℕ`. -/
@[simp]
theorem poissonCondMedian_dirac {c : ℝ} (hc : 0 < c) (y : ℕ) :
    poissonCondMedian (Measure.dirac c) y = c := by
  have hyc : poissonChannel c {y} ≠ 0 := by
    rw [poissonChannel_singleton_of_nonneg hc.le, ne_eq, ENNReal.ofReal_eq_zero, not_le]
    positivity
  have hy : (poissonChannel ∘ₘ Measure.dirac c) {y} ≠ 0 := by
    rwa [poissonChannel_comp_singleton_eq_lintegral,
      lintegral_dirac' _ (Kernel.measurable_coe _ (measurableSet_singleton y))]
  have hcond : poissonCondLaw (Measure.dirac c) y = Measure.dirac c := by
    ext s hs
    classical
    rw [poissonCondLaw_apply_of_ne_zero hy hs, poissonChannel_comp_singleton_eq_lintegral,
      lintegral_dirac' _ (Kernel.measurable_coe _ (measurableSet_singleton y)),
      setLIntegral_dirac' (Kernel.measurable_coe _ (measurableSet_singleton y)) hs,
      Measure.dirac_apply' _ hs]
    by_cases hcs : c ∈ s
    · rw [ite_eq_left hcs, Set.indicator_of_mem hcs, Pi.one_apply,
        ENNReal.inv_mul_cancel hyc (measure_lt_top _ _).ne]
    · rw [ite_eq_right hcs, mul_zero, Set.indicator_of_notMem hcs]
  rw [poissonCondMedian_def, hcond]
  have hae : ∀ᵐ x ∂Measure.dirac c, x ∈ Set.Icc c c := by
    rw [ae_iff]
    change Measure.dirac c (Set.Icc c c)ᶜ = 0
    rw [Measure.dirac_apply' _ measurableSet_Icc.compl,
      Set.indicator_of_notMem (not_not.mpr ⟨le_rfl, le_rfl⟩)]
  have hmem : (Measure.dirac c).quantile (1 / 2) ∈ Set.Icc c c :=
    Set.ordConnected_Icc.quantile_mem hae (by norm_num) (by norm_num)
  exact le_antisymm hmem.2 hmem.1

/-! ### 3. Bayesian $L^1$ optimality of the conditional median -/

/-- Absolute-deviation $L^1$ loss `ENNReal.ofReal |t - θ|` on `ℝ`. -/
noncomputable def l1Loss (θ t : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal |t - θ|

/-- Definitional equality for `l1Loss`. -/
theorem l1Loss_def : l1Loss = fun θ t : ℝ ↦ ENNReal.ofReal |t - θ| :=
  (rfl)

/-- Pointwise evaluation of `l1Loss`. -/
@[simp, grind =]
theorem l1Loss_apply (θ t : ℝ) : l1Loss θ t = ENNReal.ofReal |t - θ| :=
  (rfl)

/-- Characterization of an interior quantile `μ.quantile u = m` for `0 < u < 1` via strict
sub-level bounds to the left of `m` and attainment at `m`. -/
theorem quantile_eq_iff_of_Ioo {μ : Measure ℝ} {u m : ℝ} (hu0 : 0 < u) (hu1 : u < 1) :
    μ.quantile u = m ↔
      (∀ x < m, ProbabilityTheory.cdf μ x < u) ∧ u ≤ ProbabilityTheory.cdf μ m := by
  constructor
  · rintro rfl
    exact ⟨fun x hx ↦ (Measure.lt_quantile_iff μ hu0 hu1).mp hx, Measure.le_cdf_quantile μ hu1⟩
  · rintro ⟨hlow, hhigh⟩
    refine le_antisymm ((Measure.quantile_le_iff μ hu0 hu1).mpr hhigh) ?_
    by_contra hlt
    exact (not_le_of_gt (hlow _ (lt_of_not_ge hlt))) (Measure.le_cdf_quantile μ hu1)

private lemma integrable_abs_const_sub {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hμ : Integrable id μ) (s : ℝ) :
    Integrable (fun θ : ℝ ↦ |s - θ|) μ := by
  have hsub : Integrable (fun θ : ℝ ↦ s - θ) μ := (integrable_const s).sub hμ
  simpa only [Real.norm_eq_abs] using hsub.norm

/-- For any probability measure `μ` on `ℝ` with finite first moment, the `(1 / 2)` quantile
minimizes expected $L^1$ deviation `t ↦ ∫ θ, |t - θ| ∂μ`. -/
theorem integral_abs_sub_quantile_one_half_le (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : Integrable id μ) (t : ℝ) :
    ∫ θ, |μ.quantile (1 / 2) - θ| ∂μ ≤ ∫ θ, |t - θ| ∂μ := by
  set m := μ.quantile (1 / 2)
  have hint_abs := integrable_abs_const_sub hμ
  suffices hdiff : ∫ θ, (|m - θ| - |t - θ|) ∂μ ≤ 0 by
    linarith [integral_sub (hint_abs m) (hint_abs t)]
  rcases le_or_gt m t with hmt | htm
  · let g : ℝ → ℝ := fun θ ↦
      (Set.Iic m).indicator (fun _ ↦ -(t - m)) θ + (Set.Ioi m).indicator (fun _ ↦ t - m) θ
    have hg_int : Integrable g μ :=
      ((integrable_const _).indicator measurableSet_Iic).add
        ((integrable_const _).indicator measurableSet_Ioi)
    have hle : ∀ θ : ℝ, |m - θ| - |t - θ| ≤ g θ := fun θ ↦ by
      rcases le_or_gt θ m with hθ | hθ
      · have hmem : θ ∈ Set.Iic m := hθ
        have hnot : θ ∉ Set.Ioi m := not_lt.mpr hθ
        simp only [g, Set.indicator_of_mem hmem, Set.indicator_of_notMem hnot, add_zero]
        rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
        linarith
      · have hnot : θ ∉ Set.Iic m := not_le.mpr hθ
        have hmem : θ ∈ Set.Ioi m := hθ
        simp only [g, Set.indicator_of_notMem hnot, Set.indicator_of_mem hmem, zero_add]
        rw [abs_of_nonpos (by linarith), abs_sub_comm t θ]
        linarith [le_abs_self (θ - t)]
    have hint_g : ∫ θ, g θ ∂μ = (t - m) * (1 - 2 * ProbabilityTheory.cdf μ m) := by
      dsimp only [g]
      rw [integral_add ((integrable_const _).indicator measurableSet_Iic)
          ((integrable_const _).indicator measurableSet_Ioi),
        integral_indicator_const _ measurableSet_Iic,
        integral_indicator_const _ measurableSet_Ioi, smul_eq_mul, smul_eq_mul,
        Measure.measureReal_Ioi_eq_one_sub_cdf, ProbabilityTheory.cdf_eq_real]
      ring
    have hcdf : (1 / 2 : ℝ) ≤ ProbabilityTheory.cdf μ m :=
      Measure.le_cdf_quantile μ (by norm_num)
    exact (integral_mono ((hint_abs m).sub (hint_abs t)) hg_int hle).trans
      (hint_g.trans_le (mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)))
  · let g : ℝ → ℝ := fun θ ↦
      (Set.Iio m).indicator (fun _ ↦ m - t) θ + (Set.Ici m).indicator (fun _ ↦ -(m - t)) θ
    have hg_int : Integrable g μ :=
      ((integrable_const _).indicator measurableSet_Iio).add
        ((integrable_const _).indicator measurableSet_Ici)
    have hle : ∀ θ : ℝ, |m - θ| - |t - θ| ≤ g θ := fun θ ↦ by
      rcases lt_or_ge θ m with hθ | hθ
      · have hmem : θ ∈ Set.Iio m := hθ
        have hnot : θ ∉ Set.Ici m := not_le.mpr hθ
        simp only [g, Set.indicator_of_mem hmem, Set.indicator_of_notMem hnot, add_zero]
        rw [abs_of_pos (by linarith)]
        linarith [le_abs_self (t - θ)]
      · have hnot : θ ∉ Set.Iio m := not_lt.mpr hθ
        have hmem : θ ∈ Set.Ici m := hθ
        simp only [g, Set.indicator_of_notMem hnot, Set.indicator_of_mem hmem, zero_add]
        rw [abs_of_nonpos (by linarith), abs_of_neg (by linarith)]
        linarith
    have hcompl : μ.real (Set.Ici m) = 1 - μ.real (Set.Iio m) := by
      rw [← Set.compl_Iio, probReal_compl_eq_one_sub measurableSet_Iio]
    have hint_g : ∫ θ, g θ ∂μ = (m - t) * (2 * μ.real (Set.Iio m) - 1) := by
      dsimp only [g]
      rw [integral_add ((integrable_const _).indicator measurableSet_Iio)
          ((integrable_const _).indicator measurableSet_Ici),
        integral_indicator_const _ measurableSet_Iio,
        integral_indicator_const _ measurableSet_Ici, smul_eq_mul, smul_eq_mul, hcompl]
      ring
    have hIio : μ.real (Set.Iio m) ≤ 1 / 2 :=
      Measure.measureReal_Iio_quantile_le μ (by norm_num)
    exact (integral_mono ((hint_abs m).sub (hint_abs t)) hg_int hle).trans
      (hint_g.trans_le (mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)))

/-- For every probability measure `μ` on `ℝ` (without moment assumptions), the `(1 / 2)` quantile
attains the infimum of the `ℝ≥0∞`-valued expected $L^1$ loss. -/
theorem lintegral_l1Loss_quantile_one_half (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    ∫⁻ θ, l1Loss θ (μ.quantile (1 / 2)) ∂μ = ⨅ t : ℝ, ∫⁻ θ, l1Loss θ t ∂μ := by
  refine le_antisymm (le_iInf fun t ↦ ?_) (iInf_le _ _)
  by_cases hμ : Integrable id μ
  · have hint_abs := integrable_abs_const_sub hμ
    simp only [l1Loss_apply]
    rw [← ofReal_integral_eq_lintegral_ofReal (hint_abs _) (ae_of_all _ fun _ ↦ abs_nonneg _),
      ← ofReal_integral_eq_lintegral_ofReal (hint_abs t) (ae_of_all _ fun _ ↦ abs_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (integral_abs_sub_quantile_one_half_le μ hμ t)
  · have htop : ∫⁻ θ, ENNReal.ofReal |θ| ∂μ = ⊤ := by
      rw [← not_lt_top_iff]
      intro hfin
      refine hμ ⟨measurable_id.aestronglyMeasurable, ?_⟩
      simpa only [hasFiniteIntegral_iff_norm, id_eq, Real.norm_eq_abs] using hfin
    have ht_top : ∫⁻ θ, l1Loss θ t ∂μ = ⊤ := by
      have htri : ∀ θ : ℝ, ENNReal.ofReal |θ| ≤ l1Loss θ t + ENNReal.ofReal |t| := fun θ ↦ by
        rw [l1Loss_apply, ← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
        refine ENNReal.ofReal_le_ofReal ?_
        have h := abs_sub_le θ t 0
        rw [sub_zero, sub_zero] at h
        linarith [abs_sub_comm θ t]
      have hle :
          ∫⁻ θ, ENNReal.ofReal |θ| ∂μ ≤ (∫⁻ θ, l1Loss θ t ∂μ) + ∫⁻ _, ENNReal.ofReal |t| ∂μ :=
        (lintegral_mono htri).trans_eq (lintegral_add_right _ measurable_const)
      rw [htop, lintegral_const, measure_univ, mul_one, top_le_iff,
        ENNReal.add_eq_top] at hle
      exact hle.resolve_right ENNReal.ofReal_ne_top
    rw [ht_top]
    exact le_top

/-- `poissonCondMedian P_X` is a measurable pointwise posterior-argmin estimator under `l1Loss`. -/
theorem isArgminEstimator_poissonCondMedian (P_X : Measure ℝ) [IsProbabilityMeasure P_X] :
    ProbabilityTheory.IsArgminEstimator l1Loss poissonChannel P_X (poissonCondMedian P_X) where
  measurable := measurable_of_countable _
  property := Eventually.of_forall fun y ↦ by
    rw [← poissonCondLaw_eq_posterior, poissonCondMedian_def]
    exact lintegral_l1Loss_quantile_one_half (poissonCondLaw P_X y)

@[fun_prop]
private lemma measurable_uncurry_l1Loss : Measurable (Function.uncurry l1Loss) := by
  have heq : Function.uncurry l1Loss = fun p : ℝ × ℝ ↦ ENNReal.ofReal |p.2 - p.1| := by
    ext ⟨θ, t⟩
    simp [l1Loss_apply]
  rw [heq]
  fun_prop

@[fun_prop]
private lemma measurable_l1Loss_right (θ : ℝ) : Measurable (l1Loss θ) := by
  have heq : l1Loss θ = fun t : ℝ ↦ ENNReal.ofReal |t - θ| := funext (l1Loss_apply θ)
  rw [heq]
  fun_prop

/-- The deterministic kernel induced by `poissonCondMedian P_X` is a Bayes estimator under
`l1Loss`. -/
theorem isBayesEstimator_poissonCondMedian (P_X : Measure ℝ) [IsProbabilityMeasure P_X] :
    ProbabilityTheory.IsBayesEstimator l1Loss poissonChannel
      (ProbabilityTheory.Kernel.deterministic (poissonCondMedian P_X) (measurable_of_countable _))
      P_X :=
  (isArgminEstimator_poissonCondMedian P_X).isBayesEstimator measurable_uncurry_l1Loss

private lemma avgRisk_l1Loss_deterministic (P_X : Measure ℝ) [IsProbabilityMeasure P_X]
    (f : ℕ → ℝ) :
    ProbabilityTheory.avgRisk l1Loss poissonChannel
        (ProbabilityTheory.Kernel.deterministic f (measurable_of_countable f)) P_X =
      ∫⁻ xy, ENNReal.ofReal |f xy.2 - xy.1| ∂(P_X ⊗ₘ poissonChannel) := by
  rw [ProbabilityTheory.avgRisk]
  have hcomp : ∀ θ : ℝ,
      ∫⁻ t, l1Loss θ t
          ∂((ProbabilityTheory.Kernel.deterministic f (measurable_of_countable f) ∘ₖ
            poissonChannel) θ) =
        ∫⁻ y, ENNReal.ofReal |f y - θ| ∂poissonChannel θ := fun θ ↦ by
    rw [ProbabilityTheory.Kernel.lintegral_comp _ _ _ (measurable_l1Loss_right θ)]
    refine lintegral_congr fun y ↦ ?_
    rw [ProbabilityTheory.Kernel.lintegral_deterministic' _ (measurable_l1Loss_right θ),
      l1Loss_apply]
  simp_rw [hcomp]
  exact (Measure.lintegral_compProd (f := fun xy : ℝ × ℕ ↦ ENNReal.ofReal |f xy.2 - xy.1|)
    (by fun_prop)).symm

/-- Joint Bochner $L^1$-risk optimality of `poissonCondMedian P_X` among all estimators
`est : ℕ → ℝ` with integrable absolute error. -/
theorem integral_abs_poissonCondMedian_sub_le (P_X : Measure ℝ) [IsProbabilityMeasure P_X]
    (hX : Integrable id P_X) {est : ℕ → ℝ}
    (hest : Integrable (fun xy : ℝ × ℕ ↦ |est xy.2 - xy.1|) (P_X ⊗ₘ poissonChannel)) :
    ∫ xy, |poissonCondMedian P_X xy.2 - xy.1| ∂(P_X ⊗ₘ poissonChannel) ≤
      ∫ xy, |est xy.2 - xy.1| ∂(P_X ⊗ₘ poissonChannel) := by
  have hbayes := isBayesEstimator_poissonCondMedian P_X
  rw [ProbabilityTheory.IsBayesEstimator] at hbayes
  have hle_est :
      ∫⁻ xy, ENNReal.ofReal |poissonCondMedian P_X xy.2 - xy.1| ∂(P_X ⊗ₘ poissonChannel) ≤
        ∫⁻ xy, ENNReal.ofReal |est xy.2 - xy.1| ∂(P_X ⊗ₘ poissonChannel) := by
    rw [← avgRisk_l1Loss_deterministic P_X (poissonCondMedian P_X),
      ← avgRisk_l1Loss_deterministic P_X est, hbayes]
    exact ProbabilityTheory.bayesRisk_le_avgRisk _ _ _ _
  have hle_zero :
      ∫⁻ xy, ENNReal.ofReal |poissonCondMedian P_X xy.2 - xy.1| ∂(P_X ⊗ₘ poissonChannel) ≤
        ∫⁻ xy, ENNReal.ofReal |(0 : ℝ) - xy.1| ∂(P_X ⊗ₘ poissonChannel) := by
    rw [← avgRisk_l1Loss_deterministic P_X (poissonCondMedian P_X),
      ← avgRisk_l1Loss_deterministic P_X (fun _ ↦ 0), hbayes]
    exact ProbabilityTheory.bayesRisk_le_avgRisk _ _ _ _
  have hzero_lt_top :
      ∫⁻ xy, ENNReal.ofReal |(0 : ℝ) - xy.1| ∂(P_X ⊗ₘ poissonChannel) < ⊤ := by
    rw [Measure.lintegral_compProd (by fun_prop)]
    simp only [zero_sub, abs_neg, lintegral_const, measure_univ, mul_one]
    have hfin := hX.2
    rw [hasFiniteIntegral_iff_norm] at hfin
    simpa only [id_eq, Real.norm_eq_abs] using hfin
  have hmed_meas :
      Measurable (fun xy : ℝ × ℕ ↦ |poissonCondMedian P_X xy.2 - xy.1|) := by
    have hdiff : Measurable (fun xy : ℝ × ℕ ↦ poissonCondMedian P_X xy.2 - xy.1) :=
      ((measurable_of_countable (poissonCondMedian P_X)).comp measurable_snd).sub measurable_fst
    exact continuous_abs.measurable.comp hdiff
  have hmed_int :
      Integrable (fun xy : ℝ × ℕ ↦ |poissonCondMedian P_X xy.2 - xy.1|)
        (P_X ⊗ₘ poissonChannel) := by
    refine ⟨hmed_meas.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_norm]
    simpa only [Real.norm_of_nonneg (abs_nonneg _)] using hle_zero.trans_lt hzero_lt_top
  rw [← ofReal_integral_eq_lintegral_ofReal hmed_int (ae_of_all _ fun _ ↦ abs_nonneg _),
    ← ofReal_integral_eq_lintegral_ofReal hest (ae_of_all _ fun _ ↦ abs_nonneg _)] at hle_est
  exact (ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun _ ↦ abs_nonneg _)).mp hle_est

/-! ### 4. Bounded support and monotonicity of the conditional median -/

/-- If `P_X` is concentrated on `[0, A]` almost everywhere and observation `y` has nonzero
marginal probability, then `poissonCondMedian P_X y ∈ [0, A]`. -/
theorem poissonCondMedian_mem_Icc_of_ae_mem {P_X : Measure ℝ} [IsProbabilityMeasure P_X] {A : ℝ}
    (hP : ∀ᵐ x ∂P_X, x ∈ Set.Icc 0 A) {y : ℕ} (hy : (poissonChannel ∘ₘ P_X) {y} ≠ 0) :
    poissonCondMedian P_X y ∈ Set.Icc 0 A := by
  rw [poissonCondMedian_def]
  refine Set.ordConnected_Icc.quantile_mem ?_ (by norm_num) (by norm_num)
  rw [ae_iff]
  change poissonCondLaw P_X y (Set.Icc 0 A)ᶜ = 0
  have hP0 : P_X (Set.Icc 0 A)ᶜ = 0 := ae_iff.mp hP
  rw [poissonCondLaw_apply_of_ne_zero hy measurableSet_Icc.compl,
    Measure.restrict_eq_zero.mpr hP0, lintegral_zero_measure, mul_zero]

private lemma integrable_poissonChannel_real_singleton (P_X : Measure ℝ) [IsFiniteMeasure P_X]
    (y : ℕ) :
    Integrable (fun x : ℝ ↦ (poissonChannel x).real {y}) P_X := by
  have hm : Measurable (fun x : ℝ ↦ (poissonChannel x).real {y}) := by
    simp only [Measure.real]
    exact ENNReal.measurable_toReal.comp (Kernel.measurable_coe _ (measurableSet_singleton y))
  refine Integrable.of_bound hm.aestronglyMeasurable 1 (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_of_nonneg measureReal_nonneg]
  exact measureReal_le_one

private lemma poissonCondLaw_real_apply_of_ne_zero {P_X : Measure ℝ} [IsFiniteMeasure P_X] {y : ℕ}
    (hy : (poissonChannel ∘ₘ P_X) {y} ≠ 0) {s : Set ℝ} (hs : MeasurableSet s) :
    (poissonCondLaw P_X y).real s =
      (∫ x in s, (poissonChannel x).real {y} ∂P_X) /
        ∫ x, (poissonChannel x).real {y} ∂P_X := by
  have hm : Measurable (fun x : ℝ ↦ poissonChannel x {y}) :=
    Kernel.measurable_coe _ (measurableSet_singleton y)
  have hlt_top : ∀ x : ℝ, poissonChannel x {y} < ⊤ := fun x ↦ measure_lt_top _ _
  have hcomp_real :
      ((poissonChannel ∘ₘ P_X) {y}).toReal = ∫ x, (poissonChannel x).real {y} ∂P_X := by
    rw [poissonChannel_comp_singleton_eq_lintegral,
      ← integral_toReal hm.aemeasurable (ae_of_all _ hlt_top)]
    rfl
  have hset_real :
      (∫⁻ x in s, poissonChannel x {y} ∂P_X).toReal =
        ∫ x in s, (poissonChannel x).real {y} ∂P_X := by
    rw [← integral_toReal hm.aemeasurable (ae_of_all _ hlt_top)]
    rfl
  rw [Measure.real, poissonCondLaw_apply_of_ne_zero hy hs, ENNReal.toReal_mul, ENNReal.toReal_inv,
    hcomp_real, hset_real, inv_mul_eq_div]

/-- For any probability prior `P_X` supported on `[0, ∞)` with positive mass on `(0, ∞)`, the
conditional median `y ↦ poissonCondMedian P_X y` is nondecreasing on `ℕ`. -/
theorem monotone_poissonCondMedian {P_X : Measure ℝ} [IsProbabilityMeasure P_X]
    (hneg : P_X (Set.Iio 0) = 0) (hpos : P_X (Set.Ioi 0) ≠ 0) :
    Monotone (poissonCondMedian P_X) := by
  refine monotone_nat_of_le_succ fun y ↦ ?_
  rw [poissonCondMedian_def, poissonCondMedian_def]
  refine (Measure.cdf_le_iff_quantile_le (poissonCondLaw P_X y)
    (poissonCondLaw P_X (y + 1))).mp (fun t ↦ ?_) (1 / 2) (by norm_num) (by norm_num)
  have hy := poissonChannel_comp_singleton_ne_zero hneg hpos y
  have hy1 := poissonChannel_comp_singleton_ne_zero hneg hpos (y + 1)
  rcases lt_or_ge t 0 with ht | ht
  · have hcond_neg (k : ℕ) (hk : (poissonChannel ∘ₘ P_X) {k} ≠ 0) :
        poissonCondLaw P_X k (Set.Iio 0) = 0 := by
      rw [poissonCondLaw_apply_of_ne_zero hk measurableSet_Iio,
        Measure.restrict_eq_zero.mpr hneg, lintegral_zero_measure, mul_zero]
    rw [Measure.cdf_eq_zero_of_lt_of_measure_Iio_eq_zero _ (hcond_neg (y + 1) hy1) ht,
      Measure.cdf_eq_zero_of_lt_of_measure_Iio_eq_zero _ (hcond_neg y hy) ht]
  · have hrec : ∀ x : ℝ, 0 ≤ x →
        (poissonChannel x).real {y + 1} = x / (y + 1) * (poissonChannel x).real {y} := by
      intro x hx
      rw [poissonChannel_real_singleton_of_nonneg hx (y + 1),
        poissonChannel_real_singleton_of_nonneg hx y, pow_succ, Nat.factorial_succ, Nat.cast_mul,
        Nat.cast_add, Nat.cast_one]
      have hy_ne : (y : ℝ) + 1 ≠ 0 := by positivity
      have hfac_ne : (y ! : ℝ) ≠ 0 := by positivity
      field_simp [hy_ne, hfac_ne]
    set Ay := ∫ x in Set.Iic t, (poissonChannel x).real {y} ∂P_X
    set By := ∫ x in Set.Ioi t, (poissonChannel x).real {y} ∂P_X
    set Ay1 := ∫ x in Set.Iic t, (poissonChannel x).real {y + 1} ∂P_X
    set By1 := ∫ x in Set.Ioi t, (poissonChannel x).real {y + 1} ∂P_X
    have hint_y := integrable_poissonChannel_real_singleton P_X y
    have hint_y1 := integrable_poissonChannel_real_singleton P_X (y + 1)
    have hsplit (k : ℕ) :
        ∫ x, (poissonChannel x).real {k} ∂P_X =
          (∫ x in Set.Iic t, (poissonChannel x).real {k} ∂P_X) +
            ∫ x in Set.Ioi t, (poissonChannel x).real {k} ∂P_X := by
      have hk := integrable_poissonChannel_real_singleton P_X k
      rw [← setIntegral_univ, ← Set.Iic_union_Ioi (a := t),
        setIntegral_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
          (hk.integrableOn) (hk.integrableOn)]
    have hpos_tot (k : ℕ) (hk : (poissonChannel ∘ₘ P_X) {k} ≠ 0) :
        0 < ∫ x, (poissonChannel x).real {k} ∂P_X := by
      have hm : Measurable (fun x : ℝ ↦ poissonChannel x {k}) :=
        Kernel.measurable_coe _ (measurableSet_singleton k)
      have heq_int :
          ∫ x, (poissonChannel x).real {k} ∂P_X =
            (∫⁻ x, poissonChannel x {k} ∂P_X).toReal :=
        integral_toReal hm.aemeasurable (ae_of_all _ fun _ ↦ measure_lt_top _ _)
      rw [heq_int, ← poissonChannel_comp_singleton_eq_lintegral]
      exact ENNReal.toReal_pos hk (measure_lt_top _ _).ne
    have hAy_le : Ay1 ≤ t / (y + 1) * Ay := by
      dsimp only [Ay1, Ay]
      rw [← integral_const_mul]
      refine setIntegral_mono_ae_restrict hint_y1.integrableOn (hint_y.const_mul _).integrableOn ?_
      filter_upwards [ae_restrict_of_ae (ae_nonneg_of_measure_Iio_zero hneg),
        ae_restrict_mem measurableSet_Iic] with x hx0 hxt
      rw [hrec x hx0]
      have hxt' : x ≤ t := hxt
      have hy_pos : (0 : ℝ) < y + 1 := by positivity
      exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hxt' hy_pos.le)
        measureReal_nonneg
    have hBy_ge : t / (y + 1) * By ≤ By1 := by
      dsimp only [By1, By]
      rw [← integral_const_mul]
      refine setIntegral_mono_ae_restrict (hint_y.const_mul _).integrableOn hint_y1.integrableOn ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hxt
      have hxt' : t < x := hxt
      rw [hrec x (ht.trans hxt'.le)]
      have hy_pos : (0 : ℝ) < y + 1 := by positivity
      exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hxt'.le hy_pos.le)
        measureReal_nonneg
    have hAy_nonneg : 0 ≤ Ay := setIntegral_nonneg measurableSet_Iic fun _ _ ↦ measureReal_nonneg
    have hBy_nonneg : 0 ≤ By := setIntegral_nonneg measurableSet_Ioi fun _ _ ↦ measureReal_nonneg
    have ht_div_nonneg : 0 ≤ t / (y + 1) := div_nonneg ht (by positivity)
    have hcross : Ay1 * By ≤ Ay * By1 :=
      calc Ay1 * By
          ≤ t / (y + 1) * Ay * By := mul_le_mul_of_nonneg_right hAy_le hBy_nonneg
        _ = Ay * (t / (y + 1) * By) := by ring
        _ ≤ Ay * By1 := mul_le_mul_of_nonneg_left hBy_ge hAy_nonneg
    have htot_y1 : 0 < Ay1 + By1 := by
      have h := hpos_tot (y + 1) hy1
      rwa [hsplit (y + 1)] at h
    have htot_y : 0 < Ay + By := by
      have h := hpos_tot y hy
      rwa [hsplit y] at h
    rw [ProbabilityTheory.cdf_eq_real, ProbabilityTheory.cdf_eq_real,
      poissonCondLaw_real_apply_of_ne_zero hy1 measurableSet_Iic,
      poissonCondLaw_real_apply_of_ne_zero hy measurableSet_Iic,
      hsplit (y + 1), hsplit y, div_le_div_iff₀ htot_y1 htot_y]
    change Ay1 * (Ay + By) ≤ Ay * (Ay1 + By1)
    linarith

/-! ### 5. Gamma conjugate prior comparison -/

/-- Gamma-Poisson posterior conjugacy: under a `gammaMeasure θ α` prior (`θ, α > 0`), the
posterior law given `Y = y` is `gammaMeasure (θ + y) (α + 1)`. -/
theorem poissonCondLaw_gammaMeasure {θ α : ℝ} (hθ : 0 < θ) (hα : 0 < α) (y : ℕ) :
    poissonCondLaw (ProbabilityTheory.gammaMeasure θ α) y =
      ProbabilityTheory.gammaMeasure (θ + y) (α + 1) := by
  let _ : IsProbabilityMeasure (ProbabilityTheory.gammaMeasure θ α) :=
    ProbabilityTheory.isProbabilityMeasure_gammaMeasure hθ hα
  have hθy : 0 < θ + y := by positivity
  have hα1 : 0 < α + 1 := by positivity
  let _ : IsProbabilityMeasure (ProbabilityTheory.gammaMeasure (θ + y) (α + 1)) :=
    ProbabilityTheory.isProbabilityMeasure_gammaMeasure hθy hα1
  have hneg : ProbabilityTheory.gammaMeasure θ α (Set.Iio 0) = 0 := by
    rw [← Set.compl_Ici]
    exact ae_iff.mp ((TauCeti.Probability.ae_pos_gammaMeasure θ α).mono fun _ hx ↦ hx.le)
  have hpos : ProbabilityTheory.gammaMeasure θ α (Set.Ioi 0) ≠ 0 := by
    have h1 : ProbabilityTheory.gammaMeasure θ α (Set.Ioi 0) = 1 := by
      rw [← prob_compl_eq_zero_iff measurableSet_Ioi]
      exact ae_iff.mp (TauCeti.Probability.ae_pos_gammaMeasure θ α)
    simp [h1]
  have hy := poissonChannel_comp_singleton_ne_zero hneg hpos y
  set c1 := α ^ θ / (Real.Gamma θ * y !)
  set c2 := (α + 1) ^ (θ + y) / Real.Gamma (θ + y)
  have hc1 : 0 < c1 := div_pos (Real.rpow_pos_of_pos hα θ)
    (mul_pos (Real.Gamma_pos_of_pos hθ) (by positivity))
  have hc2 : 0 < c2 := div_pos (Real.rpow_pos_of_pos hα1 (θ + y)) (Real.Gamma_pos_of_pos hθy)
  set K : ℝ≥0∞ := ENNReal.ofReal (c1 / c2)
  have hK0 : K ≠ 0 := (ENNReal.ofReal_pos.mpr (div_pos hc1 hc2)).ne'
  have hKtop : K ≠ ⊤ := ENNReal.ofReal_ne_top
  have hae : ∀ᵐ x : ℝ,
      ProbabilityTheory.gammaPDF θ α x * poissonChannel x {y} =
        K * ProbabilityTheory.gammaPDF (θ + y) (α + 1) x := by
    filter_upwards [(volume : Measure ℝ).ae_ne 0] with x hx0
    rcases lt_or_gt_of_ne hx0 with hx | hx
    · rw [ProbabilityTheory.gammaPDF_of_neg hx, ProbabilityTheory.gammaPDF_of_neg hx,
        zero_mul, mul_zero]
    · rw [ProbabilityTheory.gammaPDF_of_nonneg hx.le, poissonChannel_singleton_of_nonneg hx.le,
        ProbabilityTheory.gammaPDF_of_nonneg hx.le,
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (div_nonneg hc1.le hc2.le),
        Real.gammaKernel_mul_exp_mul_pow_div_factorial α θ y x]
      congr 1
      dsimp only [c1, c2]
      field_simp [hc2.ne']
  have hset_eq : ∀ {s : Set ℝ}, MeasurableSet s →
      ∫⁻ x in s, poissonChannel x {y} ∂ProbabilityTheory.gammaMeasure θ α =
        K * ProbabilityTheory.gammaMeasure (θ + y) (α + 1) s := by
    intro s hs
    have hm1 : Measurable (ProbabilityTheory.gammaPDF θ α) :=
      (ProbabilityTheory.measurable_gammaPDFReal θ α).ennreal_ofReal
    have hm2 : Measurable (ProbabilityTheory.gammaPDF (θ + y) (α + 1)) :=
      (ProbabilityTheory.measurable_gammaPDFReal (θ + y) (α + 1)).ennreal_ofReal
    rw [ProbabilityTheory.gammaMeasure, ProbabilityTheory.gammaMeasure,
      setLIntegral_withDensity_eq_setLIntegral_mul _ hm1
        (Kernel.measurable_coe _ (measurableSet_singleton y)) hs,
      withDensity_apply _ hs, ← lintegral_const_mul _ hm2]
    exact lintegral_congr_ae (ae_restrict_of_ae hae)
  have hcomp_eq : (poissonChannel ∘ₘ ProbabilityTheory.gammaMeasure θ α) {y} = K := by
    rw [poissonChannel_comp_singleton_eq_lintegral, ← setLIntegral_univ,
      hset_eq MeasurableSet.univ, measure_univ, mul_one]
  ext s hs
  rw [poissonCondLaw_apply_of_ne_zero hy hs, hcomp_eq, hset_eq hs, ← mul_assoc,
    ENNReal.inv_mul_cancel hK0 hKtop, one_mul]

/-- Under the Gamma prior parameterization `(θ, α) = (b / a, (1 - a) / a)` with `0 < a < 1` and
`0 < b`, the posterior mean given `Y = y` is the affine function `a * y + b`. -/
theorem integral_poissonCondLaw_gammaMeasure_affine {a b : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hb : 0 < b) (y : ℕ) :
    ∫ x, x ∂poissonCondLaw (ProbabilityTheory.gammaMeasure (b / a) ((1 - a) / a)) y =
      a * y + b := by
  let _ : IsProbabilityMeasure (ProbabilityTheory.gammaMeasure (b / a) ((1 - a) / a)) :=
    ProbabilityTheory.isProbabilityMeasure_gammaMeasure (div_pos hb ha0)
      (div_pos (sub_pos.mpr ha1) ha0)
  have hθ : 0 < b / a := div_pos hb ha0
  have hα : 0 < (1 - a) / a := div_pos (sub_pos.mpr ha1) ha0
  rw [poissonCondLaw_gammaMeasure hθ hα y,
    TauCeti.Probability.integral_id_gammaMeasure (by positivity) (by positivity)]
  field_simp [ha0.ne']
  ring

/-- Closed-form conditional median of a `gammaMeasure θ α` prior (`θ, α > 0`) under Poisson
observations, with denominator `α + 1`. -/
theorem poissonCondMedian_gammaMeasure {θ α : ℝ} (hθ : 0 < θ) (hα : 0 < α) (y : ℕ) :
    poissonCondMedian (ProbabilityTheory.gammaMeasure θ α) y =
      TauCeti.inverseRegularizedGamma (θ + y) (1 / 2) / (α + 1) := by
  let _ : IsProbabilityMeasure (ProbabilityTheory.gammaMeasure θ α) :=
    ProbabilityTheory.isProbabilityMeasure_gammaMeasure hθ hα
  rw [poissonCondMedian_def, poissonCondLaw_gammaMeasure hθ hα y,
    TauCeti.Probability.quantile_gammaMeasure (by positivity) (by positivity)]

/-- For `(θ, α) = (b / a, (1 - a) / a)` with `0 < a < 1` and `0 < b`, the difference between the
Gamma posterior median and the affine posterior mean `a * y + b` lies strictly in `(-a / 3, 0)`
for every `y : ℕ`. -/
theorem sub_lt_poissonCondMedian_gammaMeasure_and_lt {a b : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hb : 0 < b) (y : ℕ) :
    -(a / 3) <
        poissonCondMedian (ProbabilityTheory.gammaMeasure (b / a) ((1 - a) / a)) y -
          (a * y + b) ∧
      poissonCondMedian (ProbabilityTheory.gammaMeasure (b / a) ((1 - a) / a)) y -
          (a * y + b) <
        0 := by
  have hθ : 0 < b / a := div_pos hb ha0
  have hα : 0 < (1 - a) / a := div_pos (sub_pos.mpr ha1) ha0
  let _ : IsProbabilityMeasure (ProbabilityTheory.gammaMeasure (b / a) ((1 - a) / a)) :=
    ProbabilityTheory.isProbabilityMeasure_gammaMeasure hθ hα
  have hshape : 0 < b / a + y := by positivity
  have hrate_eq : (1 - a) / a + 1 = a⁻¹ := by
    field_simp [ha0.ne']
    ring
  have hrate : 0 < (1 - a) / a + 1 := by positivity
  rw [poissonCondMedian_def, poissonCondLaw_gammaMeasure hθ hα y, hrate_eq]
  have hrate' : 0 < a⁻¹ := inv_pos.mpr ha0
  have hlow := ProbabilityTheory.sub_one_third_div_lt_quantile_gammaMeasure_one_half hshape hrate'
  have hhigh := ProbabilityTheory.quantile_gammaMeasure_one_half_lt_div hshape hrate'
  rw [div_inv_eq_mul] at hlow hhigh
  have hmul1 : (b / a + y - 1 / 3) * a = a * y + b - a / 3 := by
    field_simp [ha0.ne']
    ring
  have hmul2 : (b / a + y) * a = a * y + b := by
    field_simp [ha0.ne']
    ring
  rw [hmul1] at hlow
  rw [hmul2] at hhigh
  exact ⟨by linarith, by linarith⟩

/-- No Gamma prior `gammaMeasure θ α` with `θ > 0` and `α > 0` induces an affine conditional
median `y ↦ a * y + b` on `ℕ`. -/
theorem not_exists_affine_poissonCondMedian_gammaMeasure {θ α : ℝ} (hθ : 0 < θ) (hα : 0 < α) :
    ¬ ∃ a b : ℝ, ∀ y : ℕ, poissonCondMedian (ProbabilityTheory.gammaMeasure θ α) y = a * y + b := by
  rintro ⟨a, b, hab⟩
  have hα1 : 0 < α + 1 := by positivity
  have hq : ∀ y : ℕ,
      (ProbabilityTheory.gammaMeasure (θ + y) 1).quantile (1 / 2) = (α + 1) * (a * y + b) := by
    intro y
    have h := hab y
    rw [poissonCondMedian_gammaMeasure hθ hα y,
      TauCeti.inverseRegularizedGamma_eq_quantile (by positivity),
      div_eq_iff hα1.ne'] at h
    linarith
  have hcr : ∀ y : ℕ,
      θ + y - 1 / 3 < (α + 1) * (a * y + b) ∧ (α + 1) * (a * y + b) < θ + y := by
    intro y
    rw [← hq y]
    exact ⟨ProbabilityTheory.sub_one_third_lt_quantile_gammaMeasure_one_one_half (by positivity),
      ProbabilityTheory.quantile_gammaMeasure_one_one_half_lt_self (by positivity)⟩
  have hslope : (α + 1) * a = 1 := by
    by_contra hne
    have hd_pos : 0 < |(α + 1) * a - 1| := abs_pos.mpr (sub_ne_zero.mpr hne)
    obtain ⟨y, hy⟩ := exists_nat_gt (1 / |(α + 1) * a - 1|)
    have h0 := hcr 0
    have hy_cr := hcr y
    push_cast at h0 hy_cr
    have hdiff1 : -(1 / 3) < ((α + 1) * a - 1) * y := by linarith
    have hdiff2 : ((α + 1) * a - 1) * y < 1 / 3 := by linarith
    have habs_lt : |((α + 1) * a - 1) * (y : ℝ)| < 1 / 3 := abs_lt.mpr ⟨hdiff1, hdiff2⟩
    rw [abs_mul, abs_of_nonneg (y.cast_nonneg : (0 : ℝ) ≤ y)] at habs_lt
    have hgt1 : 1 < |(α + 1) * a - 1| * y := (div_lt_iff₀' hd_pos).mp hy
    linarith
  have heq0 : (ProbabilityTheory.gammaMeasure θ 1).quantile (1 / 2) - θ = (α + 1) * b - θ := by
    have h0 := hq 0
    rw [Nat.cast_zero, add_zero, mul_zero, zero_add] at h0
    linarith
  have heq1 :
      (ProbabilityTheory.gammaMeasure (θ + 1) 1).quantile (1 / 2) - (θ + 1) = (α + 1) * b - θ := by
    have h1 := hq 1
    rw [Nat.cast_one] at h1
    calc (ProbabilityTheory.gammaMeasure (θ + 1) 1).quantile (1 / 2) - (θ + 1)
        = (α + 1) * (a * 1 + b) - (θ + 1) := by rw [h1]
      _ = ((α + 1) * a) + (α + 1) * b - θ - 1 := by ring
      _ = (α + 1) * b - θ := by rw [hslope]; ring
  have hstrict := ProbabilityTheory.strictAntiOn_quantile_gammaMeasure_one_one_half_sub_self
    (mem_Ioi.mpr hθ) (mem_Ioi.mpr (by linarith : 0 < θ + 1)) (lt_add_one θ)
  dsimp only at hstrict
  linarith

/-- Concrete evaluation at `θ = 1`, `α = 1`, `y = 0`: the posterior median is `(log 2) / 2`, which
differs from the unshifted-rate expression `1⁻¹ * inverseRegularizedGamma (1 + 0) (1 / 2)`. -/
theorem poissonCondMedian_gammaMeasure_one_one_zero_ne :
    poissonCondMedian (ProbabilityTheory.gammaMeasure 1 1) 0 = Real.log 2 / 2 ∧
      poissonCondMedian (ProbabilityTheory.gammaMeasure 1 1) 0 ≠
        (1 : ℝ)⁻¹ * TauCeti.inverseRegularizedGamma (1 + (0 : ℕ)) (1 / 2) := by
  have hval : TauCeti.inverseRegularizedGamma (1 + (0 : ℕ)) (1 / 2) = Real.log 2 := by
    rw [Nat.cast_zero, add_zero, TauCeti.inverseRegularizedGamma_eq_quantile one_pos,
      ProbabilityTheory.quantile_gammaMeasure_one_one_one_half]
  have hmed : poissonCondMedian (ProbabilityTheory.gammaMeasure 1 1) 0 = Real.log 2 / 2 := by
    rw [poissonCondMedian_gammaMeasure one_pos one_pos 0, hval]
    norm_num
  refine ⟨hmed, ?_⟩
  rw [hmed, hval, inv_one, one_mul]
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  linarith

/-! ### 6. Exponential tilting and moment characterization of the conditional median -/

/-- Normalized exponentially tilted measure proportional to `exp w ∂P_W`. -/
noncomputable def expTiltMeasure (P_W : Measure ℝ) : Measure ℝ :=
  (∫⁻ w, ENNReal.ofReal (Real.exp w) ∂P_W)⁻¹ •
    P_W.withDensity (fun w ↦ ENNReal.ofReal (Real.exp w))

/-- Definitional unfolding of `expTiltMeasure`. -/
theorem expTiltMeasure_def (P_W : Measure ℝ) :
    expTiltMeasure P_W =
      (∫⁻ w, ENNReal.ofReal (Real.exp w) ∂P_W)⁻¹ •
        P_W.withDensity (fun w ↦ ENNReal.ofReal (Real.exp w)) :=
  (rfl)

/-- When `∫⁻ w, ENNReal.ofReal (Real.exp w) ∂P_W = 1`, `expTiltMeasure P_W` reduces directly to
`P_W.withDensity (fun w ↦ ENNReal.ofReal (Real.exp w))`. -/
theorem expTiltMeasure_of_lintegral_eq_one {P_W : Measure ℝ}
    (h1 : ∫⁻ w, ENNReal.ofReal (Real.exp w) ∂P_W = 1) :
    expTiltMeasure P_W = P_W.withDensity (fun w ↦ ENNReal.ofReal (Real.exp w)) := by
  rw [expTiltMeasure_def, h1, inv_one, one_smul]

private lemma lintegral_exp_ne_zero {P_W : Measure ℝ} [NeZero P_W] :
    ∫⁻ w, ENNReal.ofReal (Real.exp w) ∂P_W ≠ 0 := by
  intro h0
  have hae := (lintegral_eq_zero_iff (by fun_prop)).mp h0
  let _ : (ae P_W).NeBot := ae_neBot.mpr (NeZero.ne P_W)
  obtain ⟨w, hw⟩ := hae.exists
  exact (ENNReal.ofReal_pos.mpr (Real.exp_pos w)).ne' hw

private lemma lintegral_exp_ne_top {P_W : Measure ℝ} (hint : Integrable Real.exp P_W) :
    ∫⁻ w, ENNReal.ofReal (Real.exp w) ∂P_W ≠ ⊤ := by
  rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun w ↦ (Real.exp_pos w).le)]
  exact ENNReal.ofReal_ne_top

/-- For any nonzero measure `P_W` with `Integrable Real.exp P_W`, `expTiltMeasure P_W` is a
probability measure. -/
theorem isProbabilityMeasure_expTiltMeasure {P_W : Measure ℝ} [NeZero P_W]
    (hint : Integrable Real.exp P_W) :
    IsProbabilityMeasure (expTiltMeasure P_W) := by
  refine ⟨?_⟩
  rw [expTiltMeasure_def, smul_apply, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ, smul_eq_mul,
    ENNReal.inv_mul_cancel lintegral_exp_ne_zero (lintegral_exp_ne_top hint)]

/-- Mutual absolute continuity: `expTiltMeasure P_W` and `P_W` have identical null sets. -/
theorem expTiltMeasure_null_iff {P_W : Measure ℝ}
    (hint : Integrable Real.exp P_W) {s : Set ℝ} :
    expTiltMeasure P_W s = 0 ↔ P_W s = 0 := by
  rw [expTiltMeasure_def, smul_apply, smul_eq_mul, mul_eq_zero,
    or_iff_right (ENNReal.inv_ne_zero.mpr (lintegral_exp_ne_top hint)),
    withDensity_apply_eq_zero (by fun_prop)]
  have hsupp : {w : ℝ | ENNReal.ofReal (Real.exp w) ≠ 0} = Set.univ :=
    Set.eq_univ_of_forall fun w ↦ (ENNReal.ofReal_pos.mpr (Real.exp_pos w)).ne'
  rw [hsupp, Set.univ_inter]

/-- `expTiltMeasure P_W` and `P_W` have the exact same set of atoms. -/
theorem setOf_expTiltMeasure_singleton_ne_zero {P_W : Measure ℝ}
    (hint : Integrable Real.exp P_W) :
    {w : ℝ | expTiltMeasure P_W {w} ≠ 0} = {w : ℝ | P_W {w} ≠ 0} := by
  ext w
  exact (expTiltMeasure_null_iff hint).not

/-- On `[0, ∞)`, exponential integrability under `P_W` implies integrability of every natural
moment `w ↦ w ^ y`. -/
theorem integrable_pow_of_integrable_exp {P_W : Measure ℝ}
    (hneg : P_W (Set.Iio 0) = 0) (hint : Integrable Real.exp P_W) (y : ℕ) :
    Integrable (fun w : ℝ ↦ w ^ y) P_W := by
  refine (hint.const_mul (y ! : ℝ)).mono' (by fun_prop) ?_
  filter_upwards [ae_nonneg_of_measure_Iio_zero hneg] with w hw
  rw [Real.norm_of_nonneg (pow_nonneg hw y)]
  have hterm : w ^ y / y ! ≤ Real.exp w :=
    (Finset.single_le_sum (fun k _ ↦ by positivity) (Finset.self_mem_range_succ y)).trans
      (Real.sum_le_exp_of_nonneg hw (y + 1))
  rwa [div_le_iff₀' (by positivity : (0 : ℝ) < y !)] at hterm

private lemma setLIntegral_poissonChannel_expTiltMeasure {P_W : Measure ℝ}
    (hneg : P_W (Set.Iio 0) = 0) (hint : Integrable Real.exp P_W)
    (y : ℕ) {s : Set ℝ} (hs : MeasurableSet s) :
    ∫⁻ w in s, poissonChannel w {y} ∂expTiltMeasure P_W =
      ((∫⁻ w, ENNReal.ofReal (Real.exp w) ∂P_W)⁻¹ * ENNReal.ofReal ((y ! : ℝ)⁻¹)) *
        ENNReal.ofReal (∫ w in s, w ^ y ∂P_W) := by
  have hpow_int := (integrable_pow_of_integrable_exp hneg hint y).integrableOn (s := s)
  have hpow_nonneg : 0 ≤ᵐ[P_W.restrict s] fun w : ℝ ↦ w ^ y :=
    ae_restrict_of_ae ((ae_nonneg_of_measure_Iio_zero hneg).mono fun w hw ↦ pow_nonneg hw y)
  have hm_pow : Measurable (fun w : ℝ ↦ ENNReal.ofReal (w ^ y)) := by fun_prop
  rw [expTiltMeasure_def, Measure.restrict_smul, lintegral_smul_measure,
    setLIntegral_withDensity_eq_setLIntegral_mul _ (by fun_prop)
      (Kernel.measurable_coe _ (measurableSet_singleton y)) hs,
    ofReal_integral_eq_lintegral_ofReal hpow_int hpow_nonneg, smul_eq_mul, mul_assoc,
    ← lintegral_const_mul _ hm_pow]
  congr 1
  refine lintegral_congr_ae (ae_restrict_of_ae ?_)
  filter_upwards [ae_nonneg_of_measure_Iio_zero hneg] with w hw
  change ENNReal.ofReal (Real.exp w) * poissonChannel w {y} =
    ENNReal.ofReal ((y ! : ℝ)⁻¹) * ENNReal.ofReal (w ^ y)
  rw [poissonChannel_singleton_of_nonneg hw, ← ENNReal.ofReal_mul (Real.exp_pos w).le,
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  have hexp_cancel : Real.exp w * Real.exp (-w) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  calc Real.exp w * (Real.exp (-w) * w ^ y / y !)
      = (Real.exp w * Real.exp (-w)) * (w ^ y / y !) := by ring
    _ = (y ! : ℝ)⁻¹ * w ^ y := by rw [hexp_cancel, one_mul, div_eq_inv_mul]

private lemma integral_pow_pos_of_ne_zero {P_W : Measure ℝ}
    (hneg : P_W (Set.Iio 0) = 0) (hpos : P_W (Set.Ioi 0) ≠ 0) (hint : Integrable Real.exp P_W)
    (y : ℕ) :
    0 < ∫ w, w ^ y ∂P_W := by
  have hpow := integrable_pow_of_integrable_exp hneg hint y
  have hIoi_pos : 0 < ∫ w in Set.Ioi 0, w ^ y ∂P_W := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae
      (ae_restrict_of_ae ((ae_nonneg_of_measure_Iio_zero hneg).mono fun _ hw ↦ pow_nonneg hw y))
      hpow.integrableOn]
    have hsub : Set.Ioi (0 : ℝ) ⊆ Function.support (fun w : ℝ ↦ w ^ y) ∩ Set.Ioi 0 :=
      fun w (hw : 0 < w) ↦ ⟨(pow_pos hw y).ne', hw⟩
    exact pos_iff_ne_zero.mpr fun h0 ↦ hpos (measure_mono_null hsub h0)
  have hle : ∫ w in Set.Ioi 0, w ^ y ∂P_W ≤ ∫ w in Set.univ, w ^ y ∂P_W :=
    setIntegral_mono_set hpow.integrableOn
      (ae_restrict_of_ae ((ae_nonneg_of_measure_Iio_zero hneg).mono fun _ hw ↦ pow_nonneg hw y))
      (ae_of_all _ (Set.subset_univ (Set.Ioi 0)))
  rw [setIntegral_univ] at hle
  exact hIoi_pos.trans_le hle

private lemma poissonCondLaw_expTiltMeasure_apply {P_W : Measure ℝ}
    (hneg : P_W (Set.Iio 0) = 0) (hpos : P_W (Set.Ioi 0) ≠ 0) (hint : Integrable Real.exp P_W)
    (y : ℕ) {s : Set ℝ} (hs : MeasurableSet s) :
    poissonCondLaw (expTiltMeasure P_W) y s =
      ENNReal.ofReal ((∫ w in s, w ^ y ∂P_W) / ∫ w, w ^ y ∂P_W) := by
  let _ : NeZero P_W := ⟨fun h0 ↦ hpos (by simp [h0])⟩
  let _ : IsProbabilityMeasure (expTiltMeasure P_W) := isProbabilityMeasure_expTiltMeasure hint
  have hneg_X : expTiltMeasure P_W (Set.Iio 0) = 0 :=
    expTiltMeasure_null_iff hint |>.mpr hneg
  have hpos_X : expTiltMeasure P_W (Set.Ioi 0) ≠ 0 :=
    mt (expTiltMeasure_null_iff hint).mp hpos
  have hy := poissonChannel_comp_singleton_ne_zero hneg_X hpos_X y
  set C := (∫⁻ w, ENNReal.ofReal (Real.exp w) ∂P_W)⁻¹ * ENNReal.ofReal ((y ! : ℝ)⁻¹)
  have hC0 : C ≠ 0 := mul_ne_zero (ENNReal.inv_ne_zero.mpr (lintegral_exp_ne_top hint))
    (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  have hCtop : C ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr lintegral_exp_ne_zero)
    ENNReal.ofReal_ne_top
  have hMy_pos := integral_pow_pos_of_ne_zero hneg hpos hint y
  have hcomp :
      (poissonChannel ∘ₘ expTiltMeasure P_W) {y} = C * ENNReal.ofReal (∫ w, w ^ y ∂P_W) := by
    rw [poissonChannel_comp_singleton_eq_lintegral, ← setLIntegral_univ,
      setLIntegral_poissonChannel_expTiltMeasure hneg hint y MeasurableSet.univ,
      setIntegral_univ]
  rw [poissonCondLaw_apply_of_ne_zero hy hs, hcomp,
    setLIntegral_poissonChannel_expTiltMeasure hneg hint y hs,
    ENNReal.mul_inv (Or.inl hC0) (Or.inl hCtop), mul_comm C⁻¹, mul_assoc,
    ← mul_assoc C⁻¹, ENNReal.inv_mul_cancel hC0 hCtop, one_mul,
    ← ENNReal.ofReal_inv_of_pos hMy_pos,
    ← ENNReal.ofReal_mul (inv_nonneg.mpr hMy_pos.le), inv_mul_eq_div]

private lemma cdf_poissonCondLaw_expTiltMeasure_eq {P_W : Measure ℝ}
    (hneg : P_W (Set.Iio 0) = 0) (hpos : P_W (Set.Ioi 0) ≠ 0) (hint : Integrable Real.exp P_W)
    (y : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    ProbabilityTheory.cdf (poissonCondLaw (expTiltMeasure P_W) y) x =
      (∫ w in Set.Iic x, w ^ y ∂P_W) /
        ((∫ w in Set.Iic x, w ^ y ∂P_W) + ∫ w in Set.Ioi x, w ^ y ∂P_W) := by
  let _ : NeZero P_W := ⟨fun h0 ↦ hpos (by simp [h0])⟩
  let _ : IsProbabilityMeasure (expTiltMeasure P_W) := isProbabilityMeasure_expTiltMeasure hint
  have hpow := integrable_pow_of_integrable_exp hneg hint y
  have hMy_pos := integral_pow_pos_of_ne_zero hneg hpos hint y
  have hdisj : Disjoint (Set.Iio (0 : ℝ)) (Set.Icc 0 x) :=
    Set.disjoint_left.mpr fun _ (h1 : _ < 0) (h2 : _ ∈ Set.Icc 0 x) ↦ not_le_of_gt h1 h2.1
  have hL_nonneg : 0 ≤ ∫ w in Set.Iic x, w ^ y ∂P_W := by
    rw [← Set.Iio_union_Icc_eq_Iic hx,
      setIntegral_union hdisj measurableSet_Icc hpow.integrableOn hpow.integrableOn,
      Measure.restrict_eq_zero.mpr hneg, integral_zero_measure, zero_add]
    exact setIntegral_nonneg measurableSet_Icc fun _ hw ↦ pow_nonneg hw.1 y
  have hsplit :
      ∫ w, w ^ y ∂P_W = (∫ w in Set.Iic x, w ^ y ∂P_W) + ∫ w in Set.Ioi x, w ^ y ∂P_W := by
    rw [← setIntegral_univ, ← Set.Iic_union_Ioi (a := x),
      setIntegral_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
        hpow.integrableOn hpow.integrableOn]
  rw [ProbabilityTheory.cdf_eq_real, Measure.real,
    poissonCondLaw_expTiltMeasure_apply hneg hpos hint y measurableSet_Iic,
    ENNReal.toReal_ofReal (div_nonneg hL_nonneg hMy_pos.le), hsplit]

/-- Under `P_X = expTiltMeasure P_W` (`0 ≤ m`), the posterior cumulative distribution function at
`m` equals `1 / 2` if and only if the `y`-th moments of `P_W` below and strictly above `m`
coincide. -/
theorem cdf_poissonCondLaw_expTiltMeasure_eq_one_half_iff {P_W : Measure ℝ}
    (hneg : P_W (Set.Iio 0) = 0) (hpos : P_W (Set.Ioi 0) ≠ 0) (hint : Integrable Real.exp P_W)
    {y : ℕ} {m : ℝ} (hm : 0 ≤ m) :
    ProbabilityTheory.cdf (poissonCondLaw (expTiltMeasure P_W) y) m = 1 / 2 ↔
      ∫ w in Set.Iic m, w ^ y ∂P_W = ∫ w in Set.Ioi m, w ^ y ∂P_W := by
  have hpow := integrable_pow_of_integrable_exp hneg hint y
  have htot :
      0 < (∫ w in Set.Iic m, w ^ y ∂P_W) + ∫ w in Set.Ioi m, w ^ y ∂P_W := by
    rw [← setIntegral_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
        hpow.integrableOn hpow.integrableOn, Set.Iic_union_Ioi, setIntegral_univ]
    exact integral_pow_pos_of_ne_zero hneg hpos hint y
  rw [cdf_poissonCondLaw_expTiltMeasure_eq hneg hpos hint y hm, div_eq_iff htot.ne']
  constructor <;> intro h <;> linarith

/-- Moment equality `∫_{Iic m} w ^ y ∂P_W = ∫_{Ioi m} w ^ y ∂P_W` at `0 ≤ m` implies the upper
bound `poissonCondMedian (expTiltMeasure P_W) y ≤ m`. -/
theorem poissonCondMedian_expTiltMeasure_le_of_moment_eq {P_W : Measure ℝ}
    (hneg : P_W (Set.Iio 0) = 0) (hpos : P_W (Set.Ioi 0) ≠ 0) (hint : Integrable Real.exp P_W)
    {y : ℕ} {m : ℝ} (hm : 0 ≤ m)
    (heq : ∫ w in Set.Iic m, w ^ y ∂P_W = ∫ w in Set.Ioi m, w ^ y ∂P_W) :
    poissonCondMedian (expTiltMeasure P_W) y ≤ m := by
  let _ : NeZero P_W := ⟨fun h0 ↦ hpos (by simp [h0])⟩
  let _ : IsProbabilityMeasure (expTiltMeasure P_W) := isProbabilityMeasure_expTiltMeasure hint
  rw [poissonCondMedian_def, Measure.quantile_le_iff _ (by norm_num) (by norm_num),
    (cdf_poissonCondLaw_expTiltMeasure_eq_one_half_iff hneg hpos hint hm).mpr heq]

/-- Under the moment-splitting identity `∫_{Iic m} w ^ y ∂P_W = ∫_{Ioi m} w ^ y ∂P_W` at `0 ≤ m`,
the conditional median `poissonCondMedian (expTiltMeasure P_W) y` equals `m` if and only if every
left-neighborhood `(x, m]` (`x < m`) carries nonzero `P_W`-mass. -/
theorem poissonCondMedian_expTiltMeasure_eq_iff_of_moment_eq {P_W : Measure ℝ}
    [IsFiniteMeasure P_W] (hneg : P_W (Set.Iio 0) = 0) (hpos : P_W (Set.Ioi 0) ≠ 0)
    (hint : Integrable Real.exp P_W) {y : ℕ} {m : ℝ} (hm : 0 ≤ m)
    (heq : ∫ w in Set.Iic m, w ^ y ∂P_W = ∫ w in Set.Ioi m, w ^ y ∂P_W) :
    poissonCondMedian (expTiltMeasure P_W) y = m ↔ ∀ x < m, P_W (Set.Ioc x m) ≠ 0 := by
  let _ : NeZero P_W := ⟨fun h0 ↦ hpos (by simp [h0])⟩
  let _ : IsProbabilityMeasure (expTiltMeasure P_W) := isProbabilityMeasure_expTiltMeasure hint
  set ν := poissonCondLaw (expTiltMeasure P_W) y
  have hcdf_m : ProbabilityTheory.cdf ν m = 1 / 2 :=
    (cdf_poissonCondLaw_expTiltMeasure_eq_one_half_iff hneg hpos hint hm).mpr heq
  rw [poissonCondMedian_def, quantile_eq_iff_of_Ioo (by norm_num) (by norm_num), hcdf_m,
    and_iff_left le_rfl]
  have hpow := integrable_pow_of_integrable_exp hneg hint y
  have hMy_pos := integral_pow_pos_of_ne_zero hneg hpos hint y
  have hν_Ioc_iff : ∀ a b : ℝ, ν (Set.Ioc a b) ≠ 0 ↔ 0 < ∫ w in Set.Ioc a b, w ^ y ∂P_W := by
    intro a b
    rw [poissonCondLaw_expTiltMeasure_apply hneg hpos hint y measurableSet_Ioc,
      ne_eq, ENNReal.ofReal_eq_zero, not_le, div_pos_iff_of_pos_right hMy_pos]
  have hchar : ∀ x < m, (ProbabilityTheory.cdf ν x < 1 / 2 ↔ P_W (Set.Ioc x m) ≠ 0) := by
    intro x hxm
    rw [← hcdf_m, ← Measure.measure_Ioc_pos_iff_cdf_lt ν, pos_iff_ne_zero, hν_Ioc_iff]
    rcases eq_or_ne y 0 with rfl | hy0
    · simp only [pow_zero, setIntegral_const, smul_eq_mul, mul_one, Measure.real,
        ENNReal.toReal_pos_iff, measure_lt_top, and_true, pos_iff_ne_zero]
    · have h0m_ne : P_W (Set.Ioc 0 m) ≠ 0 := by
        intro h0m
        have hIic_zero : ∫ w in Set.Iic m, w ^ y ∂P_W = 0 := by
          refine setIntegral_eq_zero_of_ae_eq_zero ?_
          have hnull : P_W (Set.Iic m \ {0}) = 0 := by
            refine measure_mono_null (t := Set.Iio 0 ∪ Set.Ioc 0 m) (fun w hw ↦ ?_)
              (measure_union_null hneg h0m)
            rcases lt_or_gt_of_ne hw.2 with hw_lt | hw_gt
            · exact Or.inl hw_lt
            · exact Or.inr ⟨hw_gt, hw.1⟩
          refine ae_iff.mpr (measure_mono_null (fun w hw ↦ ?_) hnull)
          have hw' : w ∈ Set.Iic m ∧ w ^ y ≠ 0 := not_imp.mp hw
          exact ⟨hw'.1, fun hw0 : w = 0 ↦ hw'.2 (by rw [hw0, zero_pow hy0])⟩
        have hIoi_zero : ∫ w in Set.Ioi m, w ^ y ∂P_W = 0 := heq.symm.trans hIic_zero
        have hIoi_null : P_W (Set.Ioi m) = 0 := by
          by_contra hIoi_ne
          have hIoi_pos : 0 < ∫ w in Set.Ioi m, w ^ y ∂P_W := by
            rw [setIntegral_pos_iff_support_of_nonneg_ae
              (ae_restrict_of_ae
                ((ae_nonneg_of_measure_Iio_zero hneg).mono fun _ hw ↦ pow_nonneg hw y))
              hpow.integrableOn]
            have hsub : Set.Ioi m ⊆ Function.support (fun w : ℝ ↦ w ^ y) ∩ Set.Ioi m :=
              fun w (hw : m < w) ↦ ⟨(pow_pos (hm.trans_lt hw) y).ne', hw⟩
            exact pos_iff_ne_zero.mpr fun h0 ↦ hIoi_ne (measure_mono_null hsub h0)
          exact hIoi_pos.ne' hIoi_zero
        have hunion : Set.Ioi (0 : ℝ) ⊆ Set.Ioc 0 m ∪ Set.Ioi m := fun w (hw : 0 < w) ↦
          (le_or_gt w m).imp (fun hwm ↦ ⟨hw, hwm⟩) id
        exact hpos (measure_mono_null hunion (measure_union_null h0m hIoi_null))
      have h0m_int_pos : 0 < ∫ w in Set.Ioc 0 m, w ^ y ∂P_W := by
        rw [setIntegral_pos_iff_support_of_nonneg_ae
          (ae_restrict_of_ae
            ((ae_nonneg_of_measure_Iio_zero hneg).mono fun _ hw ↦ pow_nonneg hw y))
          hpow.integrableOn]
        have hsub : Set.Ioc 0 m ⊆ Function.support (fun w : ℝ ↦ w ^ y) ∩ Set.Ioc 0 m :=
          fun w hw ↦ ⟨(pow_pos hw.1 y).ne', hw⟩
        exact pos_iff_ne_zero.mpr fun h0 ↦ h0m_ne (measure_mono_null hsub h0)
      rcases le_or_gt x 0 with hx0 | hx0
      · have hsub : Set.Ioc 0 m ⊆ Set.Ioc x m := Set.Ioc_subset_Ioc_left hx0
        have hint_pos : 0 < ∫ w in Set.Ioc x m, w ^ y ∂P_W :=
          h0m_int_pos.trans_le (setIntegral_mono_set hpow.integrableOn
            (ae_restrict_of_ae
              ((ae_nonneg_of_measure_Iio_zero hneg).mono fun _ hw ↦ pow_nonneg hw y))
            (ae_of_all _ hsub))
        have hmeas_ne : P_W (Set.Ioc x m) ≠ 0 := fun h0 ↦ h0m_ne (measure_mono_null hsub h0)
        exact iff_of_true hint_pos hmeas_ne
      · rw [setIntegral_pos_iff_support_of_nonneg_ae
          (ae_restrict_of_ae
            ((ae_nonneg_of_measure_Iio_zero hneg).mono fun _ hw ↦ pow_nonneg hw y))
          hpow.integrableOn, pos_iff_ne_zero]
        have hsupp_eq : Function.support (fun w : ℝ ↦ w ^ y) ∩ Set.Ioc x m = Set.Ioc x m :=
          Set.inter_eq_right.mpr fun w hw ↦ (pow_pos (hx0.trans hw.1) y).ne'
        rw [hsupp_eq]
  exact forall₂_congr hchar

/-- Sufficient condition with atoms: if `f : ℕ → ℝ` is nonnegative, `P_W` satisfies the
moment-splitting equality at `f y` for every `y`, and each `f y` is an atom of `P_W`, then
`poissonCondMedian (expTiltMeasure P_W) y = f y` for all `y : ℕ`. -/
theorem poissonCondMedian_expTiltMeasure_eq_of_singleton_ne_zero {P_W : Measure ℝ}
    [IsFiniteMeasure P_W] (hneg : P_W (Set.Iio 0) = 0) (hpos : P_W (Set.Ioi 0) ≠ 0)
    (hint : Integrable Real.exp P_W) {f : ℕ → ℝ} (hf : ∀ y, 0 ≤ f y)
    (hmom : ∀ y : ℕ, ∫ w in Set.Iic (f y), w ^ y ∂P_W = ∫ w in Set.Ioi (f y), w ^ y ∂P_W)
    (hatom : ∀ y : ℕ, P_W {f y} ≠ 0) (y : ℕ) :
    poissonCondMedian (expTiltMeasure P_W) y = f y := by
  rw [poissonCondMedian_expTiltMeasure_eq_iff_of_moment_eq hneg hpos hint (hf y) (hmom y)]
  intro x hx
  have hmem : f y ∈ Set.Ioc x (f y) := ⟨hx, le_rfl⟩
  exact fun h0 ↦ hatom y (measure_mono_null (Set.singleton_subset_iff.mpr hmem) h0)

/-- General moment-inequality criterion: if `0 ≤ m`, every `x ∈ [0, m)` has strict moment
deficit `∫_{Iic x} w ^ y ∂P_W < ∫_{Ioi x} w ^ y ∂P_W`, and `m` has moment surplus
`∫_{Ioi m} w ^ y ∂P_W ≤ ∫_{Iic m} w ^ y ∂P_W`, then
`poissonCondMedian (expTiltMeasure P_W) y = m`. -/
theorem poissonCondMedian_expTiltMeasure_eq_of_lt_of_le {P_W : Measure ℝ}
    (hneg : P_W (Set.Iio 0) = 0) (hpos : P_W (Set.Ioi 0) ≠ 0) (hint : Integrable Real.exp P_W)
    {y : ℕ} {m : ℝ} (hm : 0 ≤ m)
    (hlow : ∀ x, 0 ≤ x → x < m → ∫ w in Set.Iic x, w ^ y ∂P_W < ∫ w in Set.Ioi x, w ^ y ∂P_W)
    (hhigh : ∫ w in Set.Ioi m, w ^ y ∂P_W ≤ ∫ w in Set.Iic m, w ^ y ∂P_W) :
    poissonCondMedian (expTiltMeasure P_W) y = m := by
  let _ : NeZero P_W := ⟨fun h0 ↦ hpos (by simp [h0])⟩
  let _ : IsProbabilityMeasure (expTiltMeasure P_W) := isProbabilityMeasure_expTiltMeasure hint
  have hpow := integrable_pow_of_integrable_exp hneg hint y
  have htot_pos (z : ℝ) :
      0 < (∫ w in Set.Iic z, w ^ y ∂P_W) + ∫ w in Set.Ioi z, w ^ y ∂P_W := by
    rw [← setIntegral_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
        hpow.integrableOn hpow.integrableOn, Set.Iic_union_Ioi, setIntegral_univ]
    exact integral_pow_pos_of_ne_zero hneg hpos hint y
  rw [poissonCondMedian_def, quantile_eq_iff_of_Ioo (by norm_num) (by norm_num)]
  refine ⟨fun x hxm ↦ ?_, ?_⟩
  · rcases lt_or_ge x 0 with hx | hx
    · have hcond_neg : poissonCondLaw (expTiltMeasure P_W) y (Set.Iio 0) = 0 := by
        rw [poissonCondLaw_expTiltMeasure_apply hneg hpos hint y measurableSet_Iio,
          Measure.restrict_eq_zero.mpr hneg, integral_zero_measure, zero_div, ENNReal.ofReal_zero]
      rw [Measure.cdf_eq_zero_of_lt_of_measure_Iio_eq_zero _ hcond_neg hx]
      norm_num
    · rw [cdf_poissonCondLaw_expTiltMeasure_eq hneg hpos hint y hx,
        div_lt_iff₀ (htot_pos x)]
      linarith [hlow x hx hxm]
  · rw [cdf_poissonCondLaw_expTiltMeasure_eq hneg hpos hint y hm,
      le_div_iff₀ (htot_pos m)]
    linarith

/-- Concrete two-point witness showing that moment equality at `m` alone does not force
`poissonCondMedian (expTiltMeasure P_W) y = m` when `P_W` has a zero-mass gap to the left of `m`:
for `P_W = 2⁻¹ • dirac 1 + 2⁻¹ • dirac 3`, the `y = 0` moment condition holds at `m = 2`, while
`poissonCondMedian (expTiltMeasure P_W) 0 = 1 ≠ 2`. -/
theorem poissonCondMedian_expTiltMeasure_twoPoint_zero_ne :
    let P_W : Measure ℝ := (2 : ℝ≥0∞)⁻¹ • Measure.dirac 1 + (2 : ℝ≥0∞)⁻¹ • Measure.dirac 3
    IsProbabilityMeasure P_W ∧
      P_W (Set.Iio 0) = 0 ∧
      P_W (Set.Ioi 0) ≠ 0 ∧
      Integrable Real.exp P_W ∧
      ∫ w in Set.Iic 2, w ^ 0 ∂P_W = ∫ w in Set.Ioi 2, w ^ 0 ∂P_W ∧
      poissonCondMedian (expTiltMeasure P_W) 0 = 1 ∧
      poissonCondMedian (expTiltMeasure P_W) 0 ≠ 2 := by
  intro P_W
  have heval (s : Set ℝ) (hs : MeasurableSet s) :
      P_W s = (2 : ℝ≥0∞)⁻¹ * s.indicator (fun _ ↦ 1) 1 +
        (2 : ℝ≥0∞)⁻¹ * s.indicator (fun _ ↦ 1) 3 := by
    simp only [P_W, add_apply, smul_apply, Measure.dirac_apply' _ hs, smul_eq_mul,
      Set.indicator, Pi.one_apply]
  have hprob : IsProbabilityMeasure P_W := by
    refine ⟨?_⟩
    rw [heval Set.univ MeasurableSet.univ, Set.indicator_of_mem (mem_univ _),
      Set.indicator_of_mem (mem_univ _), mul_one]
    exact ENNReal.inv_two_add_inv_two
  have hneg : P_W (Set.Iio 0) = 0 := by
    rw [heval (Set.Iio 0) measurableSet_Iio,
      Set.indicator_of_notMem (by norm_num : (1 : ℝ) ∉ Set.Iio 0),
      Set.indicator_of_notMem (by norm_num : (3 : ℝ) ∉ Set.Iio 0)]
    simp
  have hpos : P_W (Set.Ioi 0) ≠ 0 := by
    have h1 : P_W (Set.Ioi 0) = 1 := by
      rw [heval (Set.Ioi 0) measurableSet_Ioi,
        Set.indicator_of_mem (by norm_num : (1 : ℝ) ∈ Set.Ioi 0),
        Set.indicator_of_mem (by norm_num : (3 : ℝ) ∈ Set.Ioi 0), mul_one]
      exact ENNReal.inv_two_add_inv_two
    simp [h1]
  have hint : Integrable Real.exp P_W := by
    dsimp [P_W]
    have hd (a : ℝ) : Integrable Real.exp (Measure.dirac a) := by
      refine integrable_dirac (a := a) ?_
      simp
    have hinv_ne : (2 : ℝ≥0∞)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr two_ne_zero
    exact ((hd 1).smul_measure hinv_ne).add_measure ((hd 3).smul_measure hinv_ne)
  have hmom2 : ∫ w in Set.Iic 2, w ^ 0 ∂P_W = ∫ w in Set.Ioi 2, w ^ 0 ∂P_W := by
    simp only [pow_zero, setIntegral_const, smul_eq_mul, mul_one, Measure.real]
    congr 1
    rw [heval (Set.Iic 2) measurableSet_Iic, heval (Set.Ioi 2) measurableSet_Ioi,
      Set.indicator_of_mem (by norm_num : (1 : ℝ) ∈ Set.Iic 2),
      Set.indicator_of_notMem (by norm_num : (3 : ℝ) ∉ Set.Iic 2),
      Set.indicator_of_notMem (by norm_num : (1 : ℝ) ∉ Set.Ioi 2),
      Set.indicator_of_mem (by norm_num : (3 : ℝ) ∈ Set.Ioi 2)]
    simp
  have hmom1 : ∫ w in Set.Iic 1, w ^ 0 ∂P_W = ∫ w in Set.Ioi 1, w ^ 0 ∂P_W := by
    simp only [pow_zero, setIntegral_const, smul_eq_mul, mul_one, Measure.real]
    congr 1
    rw [heval (Set.Iic 1) measurableSet_Iic, heval (Set.Ioi 1) measurableSet_Ioi,
      Set.indicator_of_mem (by norm_num : (1 : ℝ) ∈ Set.Iic 1),
      Set.indicator_of_notMem (by norm_num : (3 : ℝ) ∉ Set.Iic 1),
      Set.indicator_of_notMem (by norm_num : (1 : ℝ) ∉ Set.Ioi 1),
      Set.indicator_of_mem (by norm_num : (3 : ℝ) ∈ Set.Ioi 1)]
    simp
  have hmed1 : poissonCondMedian (expTiltMeasure P_W) 0 = 1 := by
    rw [poissonCondMedian_expTiltMeasure_eq_iff_of_moment_eq hneg hpos hint zero_le_one hmom1]
    intro x hx
    have h1mem : (1 : ℝ) ∈ Set.Ioc x 1 := ⟨hx, le_rfl⟩
    have hge : (2 : ℝ≥0∞)⁻¹ ≤ P_W (Set.Ioc x 1) := by
      rw [heval (Set.Ioc x 1) measurableSet_Ioc, Set.indicator_of_mem h1mem, mul_one]
      exact le_self_add
    exact ((ENNReal.inv_pos.mpr ENNReal.ofNat_ne_top).trans_le hge).ne'
  exact ⟨hprob, hneg, hpos, hint, hmom2, hmed1, by linarith⟩

end Papers.arxiv_2505_21102

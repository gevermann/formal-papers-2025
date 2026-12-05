module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ljuben Mutafchiev, "A note on the
   distribution of the sum of lengths of the initial longest increasing sequences in cycles of
   random permutations", arXiv:2509.26129, https://arxiv.org/abs/2509.26129. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_26129.MansourIdentity
public import Papers.arxiv_2509_26129.MgfAsymptotics
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Topology.UniformSpace.UniformConvergence

import Papers.arxiv_2509_26129.SingularityAsymptotic
import PaperLib.Probability.CentralLimitTheorem.MgfConvergence
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Cdf
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Uniform Expectation Asymptotics and Normal Limit Theorem for Cycle ILIS Sums

This module combines Mansour's exponential generating function identity with the uniform
$O(1/n)$ Darboux transfer bound, the asymptotic expansions under the exponential substitution
$y = e^{t / \sqrt{3 e \log n}}$, and Curtiss's moment generating function continuity theorem to
prove the asymptotic normality of the standardized sum of initial longest increasing sequence
lengths across cycles of a uniform random permutation under standard Lean axioms.

## Main declarations

- `expectationAsympMainTerm`, `expectationAsympMainTerm_def`, `expectationAsympMainTerm_pos`,
  `exists_uniform_expectation_pow_sumCycleIlis_ratio`,
  `tendstoUniformlyOn_expectation_pow_sumCycleIlis_ratio`
- `isBigO_expSubst_sub_one_mul_exp_mul_seriesHReal`,
  `isBigO_exp_neg_expSubst_sub_one_mul_exp_mul_seriesHReal`,
  `tendsto_exp_neg_expSubst_sub_one_mul_exp_mul_seriesHReal`,
  `isEquivalent_expectation_exp_div_sumCycleIlis`, `tendsto_mgfStandardizedSumCycleIlis`,
  `exists_pos_tendsto_mgfStandardizedSumCycleIlis`
- `standardizedSumCycleIlisLaw`, `standardizedSumCycleIlisLaw_def`,
  `tendsto_standardizedSumCycleIlisLaw`, `tendsto_expectation_standardizedSumCycleIlis`,
  `tendsto_variance_standardizedSumCycleIlis`, `integrableOn_exp_neg_sq_div_two_Iic`,
  `tendsto_prob_standardizedSumCycleIlis_le`, `tendsto_prob_standardizedSumCycleIlis_le_zero`,
  `sumCycleIlis_one`, `exists_sumCycleIlis_ne_fin_three`

## Source correspondence

Sections 1–2 of `IIS_rand_perm.tex` (`arXiv:2509.26129v1`):
- Uniform expectation asymptotic `\label{asyy}` (lines 318–325).
- Exponential series estimate `\label{he}` (lines 394–403), unnormalized expectation asymptotic
  (lines 410–416), and MGF Gaussian limit `\label{key}` (lines 340–345 and 417).
- Theorem 1 (`\label{spr}`, lines 169–181).

## Formalization Notes

None.
-/

public section

open scoped Nat MeasureTheory Asymptotics Topology ENNReal NNReal

namespace Papers.arxiv_2509_26129

/-! ### Uniform asymptotic formula for $\mathbb{E}[y^{s_n}]$ -/

section UniformExpectationAsymptotic

/-- Leading asymptotic main term
$\frac{n^{(y - 1) e^y}}{\Gamma(1 + (y - 1) e^y)} e^{-(y - 1) e^y h(y)}$
for the probability generating expectation $\mathbb{E}[y^{s_n}]$. -/
noncomputable def expectationAsympMainTerm (n : ℕ) (y : ℝ) : ℝ :=
  (n : ℝ) ^ ((y - 1) * Real.exp y) / Real.Gamma (1 + (y - 1) * Real.exp y) *
    Real.exp (-(y - 1) * Real.exp y * seriesHReal y)

/-- Definitional unfolding of `expectationAsympMainTerm`. -/
theorem expectationAsympMainTerm_def (n : ℕ) (y : ℝ) :
    expectationAsympMainTerm n y =
      (n : ℝ) ^ ((y - 1) * Real.exp y) / Real.Gamma (1 + (y - 1) * Real.exp y) *
        Real.exp (-(y - 1) * Real.exp y * seriesHReal y) := by rfl

/-- Strict positivity of `expectationAsympMainTerm n y` for $n \ge 1$ and $y \in (1 - \delta,
1 + \delta)$ with $0 < \delta < e^{-2}$, guarding division by `expectationAsympMainTerm n y`. -/
theorem expectationAsympMainTerm_pos {δ y : ℝ} (hδ0 : 0 < δ) (hδ : δ < Real.exp (-2))
    (hy : y ∈ Set.Ioo (1 - δ) (1 + δ)) {n : ℕ} (hn : 1 ≤ n) :
    0 < expectationAsympMainTerm n y := by
  have hκ := one_add_sub_one_mul_exp_mem_Icc hδ0 hδ hy
  have hgam_pos : 0 < Real.Gamma (1 + (y - 1) * Real.exp y) :=
    Real.Gamma_pos_of_pos (by linarith [hκ.1])
  rw [expectationAsympMainTerm_def]
  exact mul_pos (div_pos (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) _) hgam_pos) (Real.exp_pos _)

/-- Quantitative uniform $O(1/n)$ relative-error bound for $\mathbb{E}[y^{s_n}]$ relative to
`expectationAsympMainTerm n y` across all $y \in (1 - \delta, 1 + \delta)$ and
$0 < \delta < e^{-2}$. -/
theorem exists_uniform_expectation_pow_sumCycleIlis_ratio :
    ∃ C_unif > 0, ∃ N₀ : ℕ, ∀ {δ y : ℝ}, 0 < δ → δ < Real.exp (-2) →
      y ∈ Set.Ioo (1 - δ) (1 + δ) → ∀ n ≥ N₀, 1 ≤ n →
        |(∫ σ, y ^ sumCycleIlis σ ∂(@Equiv.Perm.uniformMeasure (Fin n) ⊤)) /
            expectationAsympMainTerm n y - 1| ≤ C_unif / (n : ℝ) := by
  obtain ⟨M_G, hM_G, m_G, hm_G, hbounds_G⟩ := exists_bounds_singAnalyticFactor
  obtain ⟨C_unif, hC_unif, N₀, hdarboux⟩ :=
    exists_uniform_darboux_ratio_Icc_half_three_halves hM_G hm_G
  refine ⟨C_unif, hC_unif, N₀, fun {δ y} hδ0 hδ hy n hn hn1 ↦ ?_⟩
  let κ : ℝ := 1 + (y - 1) * Real.exp y
  let g : ℂ → ℂ := fun z ↦ singAnalyticFactor z (y : ℂ)
  have hκ : κ ∈ Set.Icc (1 / 2) (3 / 2) := one_add_sub_one_mul_exp_mem_Icc hδ0 hδ hy
  obtain ⟨hm_le, hg_bdd⟩ := hbounds_G hδ0 hδ hy
  have hg_diff : DifferentiableOn ℂ g (Metric.ball (0 : ℂ) 2) :=
    (differentiable_singAnalyticFactor_left (y : ℂ)).differentiableOn
  have hstep := hdarboux hκ hg_diff hg_bdd hm_le n hn hn1
  have hnum : iteratedDeriv n (fun z ↦ (1 - z) ^ (-(κ : ℂ)) * g z) 0 / (n ! : ℂ) =
      ((∫ σ, y ^ sumCycleIlis σ ∂(@Equiv.Perm.uniformMeasure (Fin n) ⊤) : ℝ) : ℂ) := by
    have hev : (fun z : ℂ ↦ (1 - z) ^ (-(κ : ℂ)) * g z) =ᶠ[𝓝 (0 : ℂ)]
        fun z ↦ mansourRHS z (y : ℂ) := by
      filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self zero_lt_one)] with z hz
      exact (mansourRHS_eq_cpow_neg_one_add hz y).symm
    rw [hev.iteratedDeriv_eq n, iteratedDeriv_mansourRHS_zero_div_factorial_eq_expectation]
  have hden : g 1 * (n : ℂ) ^ ((κ : ℂ) - 1) / Complex.Gamma (κ : ℂ) =
      ((expectationAsympMainTerm n y : ℝ) : ℂ) := by
    have hg1 : g 1 = ((Real.exp (-(y - 1) * Real.exp y * seriesHReal y) : ℝ) : ℂ) := by
      dsimp [g]; rw [singAnalyticFactor_one_left, seriesH_ofReal, Complex.ofReal_exp]
      congr 1; push_cast; ring
    have hpow : (n : ℂ) ^ ((κ : ℂ) - 1) = (((n : ℝ) ^ ((y - 1) * Real.exp y) : ℝ) : ℂ) := by
      rw [Complex.ofReal_cpow (Nat.cast_nonneg n), Complex.ofReal_natCast]
      congr 1; dsimp [κ]; push_cast; ring
    rw [hg1, hpow, Complex.Gamma_ofReal κ, expectationAsympMainTerm_def]
    dsimp [κ]; push_cast; ring
  rw [hnum, hden, ← Complex.ofReal_div, ← Complex.ofReal_one, ← Complex.ofReal_sub,
    Complex.norm_real, Real.norm_eq_abs] at hstep
  exact hstep

/-- Uniform convergence on $(1 - \delta, 1 + \delta)$ ($0 < \delta < e^{-2}$) of the relative
error $\mathbb{E}[y^{s_n}] / \mathrm{expectationAsympMainTerm}(n, y) - 1$ to $0$ as
$n \to \infty$. -/
theorem tendstoUniformlyOn_expectation_pow_sumCycleIlis_ratio {δ : ℝ}
    (hδ0 : 0 < δ) (hδ : δ < Real.exp (-2)) :
    TendstoUniformlyOn
      (fun (n : ℕ) (y : ℝ) ↦
        (∫ σ, y ^ sumCycleIlis σ ∂(@Equiv.Perm.uniformMeasure (Fin n) ⊤)) /
          expectationAsympMainTerm n y - 1)
      0 Filter.atTop (Set.Ioo (1 - δ) (1 + δ)) := by
  obtain ⟨C_unif, _, N₀, hbound⟩ := exists_uniform_expectation_pow_sumCycleIlis_ratio
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have htend : Filter.Tendsto (fun n : ℕ ↦ C_unif / (n : ℝ)) Filter.atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  filter_upwards [Filter.eventually_ge_atTop N₀, Filter.eventually_ge_atTop 1,
    htend.eventually (gt_mem_nhds hε)] with n hnN hn1 hlt y hy
  rw [Pi.zero_apply, dist_zero_left, Real.norm_eq_abs]
  exact (hbound hδ0 hδ hy n hnN hn1).trans_lt hlt

end UniformExpectationAsymptotic

/-! ### Exponential series estimate and moment generating function convergence -/

section MgfConvergence

private theorem tendsto_log_rpow_neg_half_limit :
    Filter.Tendsto (fun n : ℕ ↦ (Real.log (n : ℝ)) ^ (-(1 / 2 : ℝ))) Filter.atTop (𝓝 0) :=
  (tendsto_rpow_neg_atTop (by positivity : (0 : ℝ) < 1 / 2)).comp
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)

/-- Asymptotic estimate $(y - 1) e^y h(y) = O((\log n)^{-1/2})$ under the exponential
substitution $y = \mathrm{expSubst}(n, t)$. -/
theorem isBigO_expSubst_sub_one_mul_exp_mul_seriesHReal (t : ℝ) :
    (fun n : ℕ ↦
      (expSubst n t - 1) * Real.exp (expSubst n t) * seriesHReal (expSubst n t))
      =O[Filter.atTop] (fun n : ℕ ↦ (Real.log (n : ℝ)) ^ (-(1 / 2 : ℝ))) := by
  have hH_bdd : (fun n : ℕ ↦ seriesHReal (expSubst n t)) =O[Filter.atTop] (fun _ : ℕ ↦ (1 : ℝ)) :=
    Asymptotics.IsBigO.of_bound (Real.exp 2) <| by
      filter_upwards [eventually_expSubst_mem_Ioo (t₀ := |t| + 1) (δ := 1 / 2)
        (by positivity) (by norm_num)] with n hn
      have hy := hn t (by linarith)
      have habs : |expSubst n t| ≤ 2 := abs_le.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩
      rw [Real.norm_eq_abs, norm_one, mul_one]
      exact (abs_seriesHReal_le (expSubst n t)).trans (Real.exp_le_exp.mpr habs)
  simpa only [mul_one] using (isBigO_expSubst_sub_one_mul_exp_rough t).mul hH_bdd

/-- Asymptotic estimate $\exp(-(y - 1) e^y h(y)) - 1 = O((\log n)^{-1/2})$ under the exponential
substitution $y = \mathrm{expSubst}(n, t)$. -/
theorem isBigO_exp_neg_expSubst_sub_one_mul_exp_mul_seriesHReal (t : ℝ) :
    (fun n : ℕ ↦
      Real.exp (-(expSubst n t - 1) * Real.exp (expSubst n t) * seriesHReal (expSubst n t)) - 1)
      =O[Filter.atTop] (fun n : ℕ ↦ (Real.log (n : ℝ)) ^ (-(1 / 2 : ℝ))) := by
  let u : ℕ → ℝ :=
    fun n ↦ -(expSubst n t - 1) * Real.exp (expSubst n t) * seriesHReal (expSubst n t)
  have hu_O : u =O[Filter.atTop] (fun n : ℕ ↦ (Real.log (n : ℝ)) ^ (-(1 / 2 : ℝ))) :=
    (isBigO_expSubst_sub_one_mul_exp_mul_seriesHReal t).neg_left.congr'
      (Filter.Eventually.of_forall fun n ↦ by dsimp [u]; ring) Filter.EventuallyEq.rfl
  have hexp : (fun x : ℝ ↦ Real.exp x - 1) =O[𝓝 (0 : ℝ)] (fun x : ℝ ↦ x) := by
    simpa [Real.exp_zero] using (Real.differentiableAt_exp (x := 0)).isBigO_sub
  exact (hexp.comp_tendsto (hu_O.trans_tendsto tendsto_log_rpow_neg_half_limit)).trans hu_O

/-- Convergence of $\exp(-(y - 1) e^y h(y))$ to $1$ as $n \to \infty$ under
$y = \mathrm{expSubst}(n, t)$. -/
theorem tendsto_exp_neg_expSubst_sub_one_mul_exp_mul_seriesHReal (t : ℝ) :
    Filter.Tendsto
      (fun n : ℕ ↦
        Real.exp (-(expSubst n t - 1) * Real.exp (expSubst n t) * seriesHReal (expSubst n t)))
      Filter.atTop (nhds 1) := by
  have h0 := (isBigO_exp_neg_expSubst_sub_one_mul_exp_mul_seriesHReal t).trans_tendsto
    tendsto_log_rpow_neg_half_limit
  simpa using h0.add (tendsto_const_nhds (x := (1 : ℝ)))

private theorem tendsto_expectation_exp_div_ratio (t : ℝ) :
    Filter.Tendsto
      (fun n : ℕ ↦
        (∫ σ, Real.exp (t * (sumCycleIlis σ : ℝ) /
            Real.sqrt (3 * Real.exp 1 * Real.log (n : ℝ)))
          ∂(@Equiv.Perm.uniformMeasure (Fin n) ⊤)) /
          Real.exp (t * Real.sqrt (Real.exp 1 * Real.log (n : ℝ) / 3) + t ^ 2 / 2))
      Filter.atTop (nhds 1) := by
  obtain ⟨C_unif, _, N₀, hbound⟩ := exists_uniform_expectation_pow_sumCycleIlis_ratio
  let M : ℕ → ℝ := fun n ↦ expectationAsympMainTerm n (expSubst n t)
  let R : ℕ → ℝ :=
    fun n ↦ Real.exp (t * Real.sqrt (Real.exp 1 * Real.log (n : ℝ) / 3) + t ^ 2 / 2)
  have hδ0 : 0 < Real.exp (-3) := Real.exp_pos (-3)
  have hδ2 : Real.exp (-3) < Real.exp (-2) := Real.exp_lt_exp.mpr (by norm_num)
  have hev_mem := eventually_expSubst_mem_Ioo (t₀ := |t| + 1) (by positivity) hδ0
  have hEM_sub : Filter.Tendsto
      (fun n : ℕ ↦ (∫ σ, (expSubst n t) ^ sumCycleIlis σ
        ∂(@Equiv.Perm.uniformMeasure (Fin n) ⊤)) / M n - 1) Filter.atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_
      ((tendsto_const_nhds (x := C_unif)).div_atTop tendsto_natCast_atTop_atTop)
    filter_upwards [Filter.eventually_ge_atTop N₀, Filter.eventually_ge_atTop 1, hev_mem]
      with n hnN hn1 hmem
    rw [Real.norm_eq_abs]
    exact hbound hδ0 hδ2 (hmem t (by linarith)) n hnN hn1
  have hEM : Filter.Tendsto
      (fun n : ℕ ↦ (∫ σ, (expSubst n t) ^ sumCycleIlis σ
        ∂(@Equiv.Perm.uniformMeasure (Fin n) ⊤)) / M n) Filter.atTop (𝓝 1) := by
    simpa using hEM_sub.add (tendsto_const_nhds (x := (1 : ℝ)))
  have hMR : Filter.Tendsto (fun n : ℕ ↦ M n / R n) Filter.atTop (𝓝 1) := by
    have hpow : Filter.Tendsto
        (fun n : ℕ ↦ (n : ℝ) ^ ((expSubst n t - 1) * Real.exp (expSubst n t)) / R n)
        Filter.atTop (𝓝 1) := by
      have hdiv := (tendsto_exp_neg_mul_rpow_natCast_expSubst t).div_const (Real.exp (t ^ 2 / 2))
      rw [div_self (Real.exp_ne_zero _)] at hdiv
      refine hdiv.congr fun n ↦ ?_
      have h1 : Real.exp (-t * Real.sqrt (Real.exp 1 * Real.log (n : ℝ) / 3)) =
          (Real.exp (t * Real.sqrt (Real.exp 1 * Real.log (n : ℝ) / 3)))⁻¹ := by
        rw [← Real.exp_neg]; congr 1; ring
      dsimp [R]; rw [Real.exp_add, h1]; ring
    have hprod := (hpow.div (tendsto_gamma_one_add_expSubst_sub_one_mul_exp t) one_ne_zero).mul
      (tendsto_exp_neg_expSubst_sub_one_mul_exp_mul_seriesHReal t)
    rw [div_one, mul_one] at hprod
    exact hprod.congr fun n ↦ by dsimp [M]; rw [expectationAsympMainTerm_def]; ring
  have h11 := hEM.mul hMR; rw [mul_one] at h11
  refine h11.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1, hev_mem] with n hn1 hmem
  have hM_ne : M n ≠ 0 := (expectationAsympMainTerm_pos hδ0 hδ2 (hmem t (by linarith)) hn1).ne'
  rw [← integral_exp_div_eq_expectation_expSubst_pow n t, div_mul_div_cancel₀ hM_ne]

/-- Unnormalized exponential expectation asymptotic
$\mathbb{E}[e^{t s_n / \sqrt{3 e \log n}}] \sim \exp(t \sqrt{(e \log n) / 3} + t^2 / 2)$
as $n \to \infty$. -/
theorem isEquivalent_expectation_exp_div_sumCycleIlis (t : ℝ) :
    (fun n : ℕ ↦
      ∫ σ, Real.exp (t * (sumCycleIlis σ : ℝ) / Real.sqrt (3 * Real.exp 1 * Real.log (n : ℝ)))
        ∂(@Equiv.Perm.uniformMeasure (Fin n) ⊤)) ~[Filter.atTop]
      (fun n : ℕ ↦ Real.exp (t * Real.sqrt (Real.exp 1 * Real.log (n : ℝ) / 3) + t ^ 2 / 2)) :=
  Asymptotics.isEquivalent_of_tendsto_one (tendsto_expectation_exp_div_ratio t)

/-- Pointwise convergence of the moment generating function $M_n(t)$ of $s_n'$ to the standard
normal moment generating function $e^{t^2 / 2}$ for every $t \in \mathbb{R}$. -/
theorem tendsto_mgfStandardizedSumCycleIlis (t : ℝ) :
    Filter.Tendsto (fun n : ℕ ↦ mgfStandardizedSumCycleIlis n t)
      Filter.atTop (nhds (Real.exp (t ^ 2 / 2))) := by
  have hmul := (tendsto_expectation_exp_div_ratio t).mul_const (Real.exp (t ^ 2 / 2))
  rw [one_mul] at hmul
  refine hmul.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 2] with n hn
  rw [mgfStandardizedSumCycleIlis_eq hn t]
  have h1 : Real.exp (-t * Real.sqrt (Real.exp 1 * Real.log (n : ℝ) / 3)) =
      (Real.exp (t * Real.sqrt (Real.exp 1 * Real.log (n : ℝ) / 3)))⁻¹ := by
    rw [← Real.exp_neg]; congr 1; ring
  rw [Real.exp_add, h1]
  have hexp_ne : Real.exp (t ^ 2 / 2) ≠ 0 := Real.exp_ne_zero _
  field_simp [hexp_ne]

/-- Neighborhood formulation of moment generating function convergence around the origin for
Curtiss's continuity theorem. -/
theorem exists_pos_tendsto_mgfStandardizedSumCycleIlis :
    ∃ t₀ > 0, ∀ t : ℝ, |t| < t₀ →
      Filter.Tendsto (fun n : ℕ ↦ mgfStandardizedSumCycleIlis n t)
        Filter.atTop (nhds (Real.exp (t ^ 2 / 2))) :=
  ⟨1, zero_lt_one, fun t _ ↦ tendsto_mgfStandardizedSumCycleIlis t⟩

end MgfConvergence

/-! ### Normal limit theorem for the standardized cycle ILIS sum -/

section NormalLimitTheorem

private theorem measurable_of_top {α β : Type*} [MeasurableSpace β] (f : α → β) :
    @Measurable α β ⊤ _ f := fun _ _ ↦ trivial

/-- Pushforward probability distribution of the standardized cycle ILIS sum
`standardizedSumCycleIlis n` under the uniform permutation measure on `Equiv.Perm (Fin n)`. -/
noncomputable def standardizedSumCycleIlisLaw (n : ℕ) : MeasureTheory.ProbabilityMeasure ℝ :=
  ⟨@MeasureTheory.Measure.map (Equiv.Perm (Fin n)) ℝ ⊤ _ (standardizedSumCycleIlis n)
      (@Equiv.Perm.uniformMeasure (Fin n) ⊤), by
    let : MeasurableSpace (Equiv.Perm (Fin n)) := ⊤
    exact (MeasureTheory.Measure.isProbabilityMeasure_map_iff
      (measurable_of_top (standardizedSumCycleIlis n)).aemeasurable).mpr
      (isProbabilityMeasure_uniformMeasure_top n)⟩

/-- Coercion of `standardizedSumCycleIlisLaw n` to `MeasureTheory.Measure ℝ`. -/
theorem standardizedSumCycleIlisLaw_def (n : ℕ) :
    (standardizedSumCycleIlisLaw n : MeasureTheory.Measure ℝ) =
      @MeasureTheory.Measure.map (Equiv.Perm (Fin n)) ℝ ⊤ _ (standardizedSumCycleIlis n)
        (@Equiv.Perm.uniformMeasure (Fin n) ⊤) := by rfl

private theorem integrable_exp_mul_standardizedSumCycleIlisLaw (n : ℕ) (t : ℝ) :
    MeasureTheory.Integrable (fun x : ℝ ↦ Real.exp (t * x))
      (standardizedSumCycleIlisLaw n : MeasureTheory.Measure ℝ) := by
  let : MeasurableSpace (Equiv.Perm (Fin n)) := ⊤
  have : MeasurableSingletonClass (Equiv.Perm (Fin n)) := ⟨fun _ ↦ trivial⟩
  have : MeasureTheory.IsProbabilityMeasure (@Equiv.Perm.uniformMeasure (Fin n) ⊤) :=
    isProbabilityMeasure_uniformMeasure_top n
  rw [standardizedSumCycleIlisLaw_def]
  exact (MeasureTheory.integrable_map_measure
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).aestronglyMeasurable
    (measurable_of_top (standardizedSumCycleIlis n)).aemeasurable).mpr
    MeasureTheory.Integrable.of_finite

private theorem mgf_id_standardizedSumCycleIlisLaw (n : ℕ) (t : ℝ) :
    ProbabilityTheory.mgf id (standardizedSumCycleIlisLaw n : MeasureTheory.Measure ℝ) t =
      mgfStandardizedSumCycleIlis n t := by
  let : MeasurableSpace (Equiv.Perm (Fin n)) := ⊤
  rw [ProbabilityTheory.mgf, standardizedSumCycleIlisLaw_def, mgfStandardizedSumCycleIlis_def]
  exact MeasureTheory.integral_map (measurable_of_top (standardizedSumCycleIlis n)).aemeasurable
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).aestronglyMeasurable

private theorem curtiss_standardizedSumCycleIlisLaw :
    Filter.Tendsto standardizedSumCycleIlisLaw Filter.atTop
        (nhds ⟨ProbabilityTheory.gaussianReal 0 1, inferInstance⟩) ∧
      Filter.Tendsto (fun n : ℕ ↦ ∫ x, x ∂(standardizedSumCycleIlisLaw n : MeasureTheory.Measure ℝ))
        Filter.atTop (nhds 0) ∧
      Filter.Tendsto
        (fun n : ℕ ↦ ProbabilityTheory.variance id
          (standardizedSumCycleIlisLaw n : MeasureTheory.Measure ℝ))
        Filter.atTop (nhds 1) :=
  ProbabilityTheory.tendsto_gaussianReal_and_moments_of_tendsto_mgf zero_lt_one
    (fun t _ ↦ Filter.Eventually.of_forall fun n ↦
      integrable_exp_mul_standardizedSumCycleIlisLaw n t)
    (fun t _ ↦ (tendsto_mgfStandardizedSumCycleIlis t).congr fun n ↦
      (mgf_id_standardizedSumCycleIlisLaw n t).symm)

/-- Weak convergence in distribution of `standardizedSumCycleIlisLaw n` to the standard normal
law $\mathcal{N}(0, 1)$ as $n \to \infty$. -/
theorem tendsto_standardizedSumCycleIlisLaw :
    Filter.Tendsto standardizedSumCycleIlisLaw Filter.atTop
      (nhds ⟨ProbabilityTheory.gaussianReal 0 1, inferInstance⟩) :=
  curtiss_standardizedSumCycleIlisLaw.1

/-- Convergence of the standardized expectation $\mathbb{E}[s_n']$ to $0$ as $n \to \infty$. -/
theorem tendsto_expectation_standardizedSumCycleIlis :
    Filter.Tendsto
      (fun n : ℕ ↦ ∫ σ, standardizedSumCycleIlis n σ ∂(@Equiv.Perm.uniformMeasure (Fin n) ⊤))
      Filter.atTop (nhds 0) := by
  refine curtiss_standardizedSumCycleIlisLaw.2.1.congr fun n ↦ ?_
  let : MeasurableSpace (Equiv.Perm (Fin n)) := ⊤
  rw [standardizedSumCycleIlisLaw_def]
  exact MeasureTheory.integral_map (measurable_of_top (standardizedSumCycleIlis n)).aemeasurable
    continuous_id.aestronglyMeasurable

/-- Convergence of the standardized variance $\mathrm{Var}(s_n')$ to $1$ as $n \to \infty$. -/
theorem tendsto_variance_standardizedSumCycleIlis :
    Filter.Tendsto
      (fun n : ℕ ↦ @ProbabilityTheory.variance (Equiv.Perm (Fin n)) ⊤
        (standardizedSumCycleIlis n) (@Equiv.Perm.uniformMeasure (Fin n) ⊤))
      Filter.atTop (nhds 1) := by
  refine curtiss_standardizedSumCycleIlisLaw.2.2.congr fun n ↦ ?_
  let : MeasurableSpace (Equiv.Perm (Fin n)) := ⊤
  rw [standardizedSumCycleIlisLaw_def]
  exact ProbabilityTheory.variance_map aemeasurable_id
    (measurable_of_top (standardizedSumCycleIlis n)).aemeasurable

/-- Integrability of the unnormalized Gaussian kernel $e^{-v^2 / 2}$ on $(-\infty, u]$ for every
$u \in \mathbb{R}$. -/
theorem integrableOn_exp_neg_sq_div_two_Iic (u : ℝ) :
    MeasureTheory.IntegrableOn (fun v : ℝ ↦ Real.exp (-v ^ 2 / 2)) (Set.Iic u)
      MeasureTheory.volume := by
  have hint := ProbabilityTheory.integrable_gaussianPDFReal 0 1
  have heq : (fun v : ℝ ↦ Real.exp (-v ^ 2 / 2)) =
      fun v : ℝ ↦ Real.sqrt (2 * Real.pi) * ProbabilityTheory.gaussianPDFReal 0 1 v := by
    ext v; rw [ProbabilityTheory.gaussianPDFReal_def]
    simp only [NNReal.coe_one, mul_one, sub_zero, ← mul_assoc]
    rw [mul_inv_cancel₀ (Real.sqrt_pos.mpr (by positivity)).ne', one_mul, neg_div]
  rw [heq]; exact (hint.const_mul (Real.sqrt (2 * Real.pi))).integrableOn

private theorem cdf_gaussianReal_zero_one_eq_integral (u : ℝ) :
    ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) u =
      (1 / Real.sqrt (2 * Real.pi)) * ∫ v in Set.Iic u, Real.exp (-v ^ 2 / 2) := by
  rw [TauCeti.Probability.cdf_gaussianReal_zero_one u]
  have hint := TauCeti.Probability.integral_Iic_gaussianPDFReal 0 one_ne_zero u
  simp only [sub_zero, NNReal.coe_one, mul_one] at hint
  rw [← hint, ← MeasureTheory.integral_const_mul]
  congr 1; ext v; rw [ProbabilityTheory.gaussianPDFReal_def]
  simp only [NNReal.coe_one, mul_one, sub_zero, one_div, neg_div]

private theorem cdf_standardizedSumCycleIlisLaw_eq (n : ℕ) (u : ℝ) :
    ProbabilityTheory.cdf (standardizedSumCycleIlisLaw n : MeasureTheory.Measure ℝ) u =
      (@Equiv.Perm.uniformMeasure (Fin n) ⊤).real
        {σ : Equiv.Perm (Fin n) | standardizedSumCycleIlis n σ ≤ u} := by
  let : MeasurableSpace (Equiv.Perm (Fin n)) := ⊤
  rw [ProbabilityTheory.cdf_eq_real, standardizedSumCycleIlisLaw_def,
    MeasureTheory.map_measureReal_apply (measurable_of_top (standardizedSumCycleIlis n))
      measurableSet_Iic]
  rfl

/-- **Central limit theorem for the sum of cycle ILIS lengths**: for every real threshold
$u \in \mathbb{R}$, the uniform permutation probability $\mathbb{P}(s_n' \le u)$ converges as
$n \to \infty$ to the standard normal cumulative distribution integral
$\frac{1}{\sqrt{2\pi}} \int_{-\infty}^u e^{-v^2 / 2}\,dv$. -/
theorem tendsto_prob_standardizedSumCycleIlis_le (u : ℝ) :
    Filter.Tendsto
      (fun n : ℕ ↦ (@Equiv.Perm.uniformMeasure (Fin n) ⊤).real
        {σ : Equiv.Perm (Fin n) | standardizedSumCycleIlis n σ ≤ u})
      Filter.atTop
      (nhds ((1 / Real.sqrt (2 * Real.pi)) *
        ∫ v in Set.Iic u, Real.exp (-v ^ 2 / 2))) := by
  have hcont : ContinuousAt (ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1)) u :=
    (TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero u).continuousAt
  have hcdf : Filter.Tendsto
      (fun n : ℕ ↦
        ProbabilityTheory.cdf (standardizedSumCycleIlisLaw n : MeasureTheory.Measure ℝ) u)
      Filter.atTop (nhds (ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) u)) :=
    MeasureTheory.ProbabilityMeasure.tendsto_cdf_of_tendsto_of_continuousAt
      tendsto_standardizedSumCycleIlisLaw hcont
  rw [cdf_gaussianReal_zero_one_eq_integral u] at hcdf
  exact hcdf.congr fun n ↦ cdf_standardizedSumCycleIlisLaw_eq n u

/-- Specialization at the median $u = 0$: $\mathbb{P}(s_n' \le 0) \to 1 / 2$ as $n \to \infty$. -/
theorem tendsto_prob_standardizedSumCycleIlis_le_zero :
    Filter.Tendsto
      (fun n : ℕ ↦ (@Equiv.Perm.uniformMeasure (Fin n) ⊤).real
        {σ : Equiv.Perm (Fin n) | standardizedSumCycleIlis n σ ≤ 0})
      Filter.atTop (nhds (1 / 2)) := by
  have h0 := TauCeti.Probability.cdf_gaussianReal_self 0 (v := 1) one_ne_zero
  rw [cdf_gaussianReal_zero_one_eq_integral 0] at h0
  exact h0 ▸ tendsto_prob_standardizedSumCycleIlis_le 0

/-- The identity permutation in `Equiv.Perm (Fin n)` decomposes into `n` fixed-point cycles and
therefore has `sumCycleIlis 1 = n`. -/
theorem sumCycleIlis_one (n : ℕ) : sumCycleIlis (1 : Equiv.Perm (Fin n)) = n := by
  calc sumCycleIlis (1 : Equiv.Perm (Fin n))
      = ∑ B ∈ cycleFinsets (1 : Equiv.Perm (Fin n)), cycleIlis (1 : Equiv.Perm (Fin n)) B :=
          sumCycleIlis_def (1 : Equiv.Perm (Fin n))
    _ = ∑ B ∈ cycleFinsets (1 : Equiv.Perm (Fin n)), B.card := Finset.sum_congr rfl fun B hB ↦ by
          obtain ⟨x, hx⟩ := (mem_cycleFinsets_iff (1 : Equiv.Perm (Fin n)) B).mp hB
          have hB_eq : B = {x} := by
            ext y; rw [hx y, Finset.mem_singleton, Equiv.Perm.sameCycle_one, eq_comm]
          have hcard : B.card = 1 := by rw [hB_eq, Finset.card_singleton]
          exact le_antisymm (cycleIlis_le_card _ B) (hcard ▸ one_le_cycleIlis _ hB)
    _ = n := sum_card_cycleFinsets (1 : Equiv.Perm (Fin n))

private def threeCycle : Equiv.Perm (Fin 3) where
  toFun := ![2, 0, 1]
  invFun := ![1, 2, 0]
  left_inv x := by fin_cases x <;> rfl
  right_inv x := by fin_cases x <;> rfl

/-- Intended-domain non-degeneracy witness on $S_3$: `sumCycleIlis` assumes distinct values on
`Equiv.Perm (Fin 3)`. -/
theorem exists_sumCycleIlis_ne_fin_three :
    ∃ σ₁ σ₂ : Equiv.Perm (Fin 3), sumCycleIlis σ₁ ≠ sumCycleIlis σ₂ := by
  refine ⟨1, threeCycle, ?_⟩
  rw [sumCycleIlis_one 3]
  have h0 : ∀ z : Fin 3, threeCycle.SameCycle 0 z := fun z ↦ by
    fin_cases z <;> [exact Equiv.Perm.SameCycle.refl _ _; exact ⟨2, rfl⟩; exact ⟨1, rfl⟩]
  have hsingle : IsSingleOrbit threeCycle :=
    (isSingleOrbit_iff threeCycle).mpr ⟨by decide, fun x y ↦ (h0 x).symm.trans (h0 y)⟩
  rw [sumCycleIlis_def, cycleFinsets_eq_singleton_of_isSingleOrbit hsingle, Finset.sum_singleton]
  have hne : (Finset.univ : Finset (Fin 3)).Nonempty := ⟨0, Finset.mem_univ 0⟩
  have hmin : cycleMin (Finset.univ : Finset (Fin 3)) hne = 0 :=
    le_antisymm (cycleMin_le_of_mem hne (Finset.mem_univ 0))
      ((le_cycleMin_iff Finset.univ hne 0).mpr fun x _ ↦ Fin.zero_le x)
  have hword : cycleWord threeCycle Finset.univ = [0, 2, 1] := by
    rw [cycleWord_of_nonempty threeCycle hne, hmin, Finset.card_univ, Fintype.card_fin]
    refine List.ext_getElem (by simp) fun i hi1 _ ↦ ?_
    have hi3 : i < 3 := by simpa using hi1
    interval_cases i <;> rfl
  rw [cycleIlis_def, hword]; simp [ilisList_cons_cons]

end NormalLimitTheorem

end Papers.arxiv_2509_26129

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lucas Kania, Larry Wasserman, Sivaraman
   Balakrishnan, "Testing Random Effects for Binomial Data", arXiv:2504.13977,
   https://arxiv.org/abs/2504.13977. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Moments.SubGaussian
public import TauCeti.Probability.Distributions.Binomial.Basic
public import Papers.arxiv_2504_13977.Model
public import Papers.arxiv_2504_13977.TestingFramework
public import Papers.arxiv_2504_13977.Kravchuk
public import Papers.arxiv_2504_13977.WassersteinTransport
public import Papers.arxiv_2504_13977.HomogeneitySimpleUpper
public import Papers.arxiv_2504_13977.HomogeneitySimple
public import Papers.arxiv_2504_13977.HomogeneityCompositeOracle

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Probability.Independence.Basic
import TauCeti.Probability.Distributions.Bernoulli.Basic

/-!
# Composite Homogeneity Testing, Debiased Cochran's $\chi^2$ Test, and Minimax Rates

Formalization of the sample-split debiased Cochran's $\chi^2$ test (`truncatedTest`), its minimax
separation upper bound, the composite homogeneity critical separation lower bound, the sample-range
counterexample to the `n^{-1/2}` global lower bound for large `t`, and restricted minimax
optimality in the `t ≲ √n` regime for Lucas Kania, Larry Wasserman, and Sivaraman Balakrishnan,
*Testing Random Effects for Binomial Data* (`arXiv:2504.13977`, Sections 5.1–5.2, Appendix H
[`H.1.2`–`H.2`]).

## Main declarations

* Sample splitting and debiased Cochran's $\chi^2$ test (`\label{sec:not_conservative_test}`,
  `\label{sec:proof_truncated_test}`, `\label{lemma:rates_truncated_test_ub}`): `splitFst`,
  `splitSnd`, `iidMarginalMeasure_map_splitPair`, `cochranRatioStat`, `truncatedTestThreshold`,
  `truncatedTest`, `truncatedTest_valid`, `rates_truncated_test_ub`.
* Composite minimax lower bound (`\label{sec:global_minimax_homogeneity_lowerbounds}`):
  `composite_minimax_lower_bound`.
* Sample-range counterexample and restricted optimality (`\label{lemma:rates_oracle_test}`,
  `\label{lemma:rates_truncated_test}`): `sampleRange`, `rangeTestThreshold`, `rangeTest`,
  `rangeTest_valid`, `rangeTest_risk`, `rangeTest_disproves_n_inv_sqrt_rate`, `rates_oracle_test`,
  `rates_truncated_test`.

## Mathematical notes

* In `\label{lemma:rates_truncated_test_ub}` (line 1698), `Var[R]` alone includes an extra
  `E[hatV]^2 * Var[hatEta⁻¹]` term under alternative laws; conditioning directly via Markov's
  inequality on `hatEta` (`eta_bounds`) and Chebyshev's inequality on `hatV` yields the exact
  `max (1 / √n) (1 / (√t * n^{1/4}))` separation bound.
* In `\label{lemma:global_minimax_rates_homogeneity}` (lines 1815–1846), the `n^{-1/2}` lower
  bound fails when `t` grows much faster than `n * log(2n / α)` (`rangeTest` separates point
  masses at rate `1 / n + √(log(2n / α) / t)`). The sound composite lower bound is
  `max (1 / n) (1 / (√t * n^{1/4}))` (`composite_minimax_lower_bound`), and when `t ≲ √n`, both
  `oracleTest` and `truncatedTest` attain the minimax rate `t^{-1/2} n^{-1/4}`.
-/

@[expose] public section

namespace Papers.arxiv_2504_13977

open MeasureTheory ProbabilityTheory Set Finset Filter
open scoped ENNReal NNReal unitInterval Topology BigOperators

noncomputable section

/-! ### Sample Splitting and Debiased Cochran's $\chi^2$ Test -/

section SampleSplitAndTruncatedTest

/-- First half of a split sample of size `2 * n`. -/
def splitFst {n : ℕ} (z : Fin (2 * n) → ℕ) (i : Fin n) : ℕ :=
  z ⟨i.1, by omega⟩

/-- Unfolding lemma for `splitFst`. -/
theorem splitFst_def {n : ℕ} (z : Fin (2 * n) → ℕ) (i : Fin n) :
    splitFst z i = z ⟨i.1, by omega⟩ := rfl

/-- Second half of a split sample of size `2 * n`. -/
def splitSnd {n : ℕ} (z : Fin (2 * n) → ℕ) (i : Fin n) : ℕ :=
  z ⟨n + i.1, by omega⟩

/-- Unfolding lemma for `splitSnd`. -/
theorem splitSnd_def {n : ℕ} (z : Fin (2 * n) → ℕ) (i : Fin n) :
    splitSnd z i = z ⟨n + i.1, by omega⟩ := rfl

private def joinSplit {n : ℕ} (x y : Fin n → ℕ) : Fin (2 * n) → ℕ :=
  fun k ↦ if hk : k.1 < n then x ⟨k.1, hk⟩ else y ⟨k.1 - n, by omega⟩

private lemma splitPair_eq_iff {n : ℕ} (z : Fin (2 * n) → ℕ) (x y : Fin n → ℕ) :
    (splitFst z, splitSnd z) = (x, y) ↔ z = joinSplit x y := by
  constructor
  · intro h
    have hx : splitFst z = x := congrArg Prod.fst h
    have hy : splitSnd z = y := congrArg Prod.snd h
    ext k
    dsimp only [joinSplit]
    split_ifs with hk
    · rw [← hx, splitFst_def]
    · have hk_eq : (⟨n + (k.1 - n), by omega⟩ : Fin (2 * n)) = k := Fin.ext (by simp; omega)
      rw [← hy, splitSnd_def, hk_eq]
  · intro h
    subst h
    refine Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_)
    · simp only [splitFst_def, joinSplit, i.2, ↓reduceDIte]
    · simp only [splitSnd_def, joinSplit, show ¬ (n + i.1 < n) by omega, ↓reduceDIte,
        Nat.add_sub_cancel_left, Fin.eta]

/-- Pushing forward `iidMarginalMeasure (2 * n) t π` along `z ↦ (splitFst z, splitSnd z)` equals
the product measure `(iidMarginalMeasure n t π).prod (iidMarginalMeasure n t π)`. -/
theorem iidMarginalMeasure_map_splitPair (n t : ℕ) (π : MixingDist) :
    (iidMarginalMeasure (2 * n) t π).map (fun z : Fin (2 * n) → ℕ ↦ (splitFst z, splitSnd z)) =
      (iidMarginalMeasure n t π).prod (iidMarginalMeasure n t π) := by
  refine Measure.ext_of_singleton fun ⟨x, y⟩ ↦ ?_
  have hpre : (fun z : Fin (2 * n) → ℕ ↦ (splitFst z, splitSnd z)) ⁻¹' {(x, y)} =
      {joinSplit x y} := by
    ext z
    simp only [Set.mem_preimage, Set.mem_singleton_iff, splitPair_eq_iff]
  let e : Fin n ⊕ Fin n ≃ Fin (2 * n) :=
    { toFun := Sum.elim (fun i ↦ ⟨i.1, by omega⟩) (fun i ↦ ⟨n + i.1, by omega⟩)
      invFun := fun k ↦ if hk : k.1 < n then Sum.inl ⟨k.1, hk⟩ else Sum.inr ⟨k.1 - n, by omega⟩
      left_inv := by rintro (i | i) <;> simp [i.2, show ¬ (n + i.1 < n) by omega]
      right_inv := fun k ↦ by
        by_cases hk : k.1 < n
        · simp [hk]
        · simp only [hk, ↓reduceDIte, Sum.elim_inr]
          exact Fin.ext (by dsimp only; omega) }
  have hprod_eq : ∏ k : Fin (2 * n), marginalMeasure t π {joinSplit x y k} =
      (∏ i : Fin n, marginalMeasure t π {x i}) *
        (∏ i : Fin n, marginalMeasure t π {y i}) := by
    rw [← e.prod_comp, Fintype.prod_sum_type]
    congr 1
    · refine Finset.prod_congr rfl fun i _ ↦ ?_
      simp [e, joinSplit, i.2]
    · refine Finset.prod_congr rfl fun i _ ↦ ?_
      simp [e, joinSplit, show ¬ (n + i.1 < n) by omega]
  rw [Measure.map_apply Measurable.of_discrete (measurableSet_singleton (x, y)), hpre,
    iidMarginalMeasure_def, Measure.pi_singleton, hprod_eq,
    show ({(x, y)} : Set ((Fin n → ℕ) × (Fin n → ℕ))) = {x} ×ˢ {y} by
      ext q; simp [Prod.ext_iff],
    Measure.prod_prod, iidMarginalMeasure_def, Measure.pi_singleton, Measure.pi_singleton]

/-- Pushing forward `iidMarginalMeasure (2 * n) t π` along `splitFst` yields
`iidMarginalMeasure n t π`. -/
theorem iidMarginalMeasure_map_splitFst (n t : ℕ) (π : MixingDist) :
    (iidMarginalMeasure (2 * n) t π).map splitFst = iidMarginalMeasure n t π := by
  have hcomp : (splitFst : (Fin (2 * n) → ℕ) → (Fin n → ℕ)) =
      Prod.fst ∘ fun z ↦ (splitFst z, splitSnd z) := rfl
  rw [hcomp, ← Measure.map_map measurable_fst Measurable.of_discrete,
    iidMarginalMeasure_map_splitPair]
  exact Measure.fst_prod

/-- Pushing forward `iidMarginalMeasure (2 * n) t π` along `splitSnd` yields
`iidMarginalMeasure n t π`. -/
theorem iidMarginalMeasure_map_splitSnd (n t : ℕ) (π : MixingDist) :
    (iidMarginalMeasure (2 * n) t π).map splitSnd = iidMarginalMeasure n t π := by
  have hcomp : (splitSnd : (Fin (2 * n) → ℕ) → (Fin n → ℕ)) =
      Prod.snd ∘ fun z ↦ (splitFst z, splitSnd z) := rfl
  rw [hcomp, ← Measure.map_map measurable_snd Measurable.of_discrete,
    iidMarginalMeasure_map_splitPair]
  exact Measure.snd_prod

/-- Expectation of a split product `f (splitFst z) * g (splitSnd z)` factors under
`iidMarginalMeasure (2 * n) t π`. -/
theorem integral_split_mul (n t : ℕ) (π : MixingDist) (f g : (Fin n → ℕ) → ℝ) :
    ∫ z, f (splitFst z) * g (splitSnd z) ∂(iidMarginalMeasure (2 * n) t π) =
      (∫ x, f x ∂(iidMarginalMeasure n t π)) * (∫ y, g y ∂(iidMarginalMeasure n t π)) := by
  have hmap : ∫ z, f (splitFst z) * g (splitSnd z) ∂(iidMarginalMeasure (2 * n) t π) =
      ∫ p : (Fin n → ℕ) × (Fin n → ℕ), f p.1 * g p.2
        ∂((iidMarginalMeasure (2 * n) t π).map fun z ↦ (splitFst z, splitSnd z)) := by
    rw [integral_map Measurable.of_discrete.aemeasurable
      Measurable.of_discrete.aestronglyMeasurable]
  rw [hmap, iidMarginalMeasure_map_splitPair, integral_prod_mul]

/-- Sample-split debiased Cochran's $\chi^2$ ratio statistic `R(X, Y) = hatV(X) / hatEta(Y)`
(eq. `(558)`). -/
def cochranRatioStat (n t : ℕ) (γ : ℝ) (z : Fin (2 * n) → ℕ) : ℝ :=
  hatV n t (splitFst z) / hatEta n t γ (splitSnd z)

/-- Unfolding lemma for `cochranRatioStat`. -/
theorem cochranRatioStat_def (n t : ℕ) (γ : ℝ) (z : Fin (2 * n) → ℕ) :
    cochranRatioStat n t γ z = hatV n t (splitFst z) / hatEta n t γ (splitSnd z) := rfl

/-- Null-quantile threshold `sup_{π₀ ∈ S} q_α(P_{π₀}^{2n}, R)` for `truncatedTest`
(eq. `(558)`). -/
def truncatedTestThreshold (n t : ℕ) (γ α : ℝ) : ℝ :=
  sSup {q : ℝ | ∃ π₀ ∈ pointMassSet,
    q = quantile (iidMarginalMeasure (2 * n) t π₀) (cochranRatioStat n t γ) α}

/-- Unfolding lemma for `truncatedTestThreshold`. -/
theorem truncatedTestThreshold_def (n t : ℕ) (γ α : ℝ) :
    truncatedTestThreshold n t γ α = sSup {q : ℝ | ∃ π₀ ∈ pointMassSet,
      q = quantile (iidMarginalMeasure (2 * n) t π₀) (cochranRatioStat n t γ) α} := rfl

/-- Debiased Cochran's $\chi^2$ test `ψ_R(X, Y) = I(R(X, Y) > truncatedTestThreshold)`
(eq. `(558)`). -/
def truncatedTest (n t : ℕ) (γ α : ℝ) : (Fin (2 * n) → ℕ) → Bool := fun z ↦
  decide (cochranRatioStat n t γ z > truncatedTestThreshold n t γ α)

/-- Unfolding lemma for `truncatedTest`. -/
theorem truncatedTest_def (n t : ℕ) (γ α : ℝ) (z : Fin (2 * n) → ℕ) :
    truncatedTest n t γ α z = decide (cochranRatioStat n t γ z > truncatedTestThreshold n t γ α) :=
  rfl

/-- `truncatedTest` controls Type I error over `pointMassSet` at any level `0 < α`. -/
theorem truncatedTest_valid {n t : ℕ} {γ α : ℝ} (hα : 0 < α) :
    ValidTest (2 * n) t pointMassSet α (truncatedTest n t γ α) := by
  by_cases hα₁ : 1 ≤ α
  · intro π₀ _; exact measureReal_le_one.trans hα₁
  · push Not at hα₁
    let S : Finset (Fin (2 * n) → ℕ) := Fintype.piFinset fun _ : Fin (2 * n) ↦ Finset.Iic t
    let M : ℝ := ∑ w ∈ S, |cochranRatioStat n t γ w|
    have hbdd : BddAbove {q : ℝ | ∃ π₀ ∈ pointMassSet,
        q = quantile (iidMarginalMeasure (2 * n) t π₀) (cochranRatioStat n t γ) α} := by
      refine ⟨M, ?_⟩
      rintro q ⟨π₀, _, rfl⟩
      refine csInf_le (quantile_set_nonempty_bddBelow
        (P := iidMarginalMeasure (2 * n) t π₀) (T := cochranRatioStat n t γ)
        Measurable.of_discrete hα hα₁).2 ?_
      have hae : ∀ᵐ z ∂(iidMarginalMeasure (2 * n) t π₀), cochranRatioStat n t γ z ≤ M := by
        filter_upwards [ae_all_iff.mpr (ae_le_iidMarginalMeasure (2 * n) t π₀)] with z hz
        refine (le_abs_self _).trans (Finset.single_le_sum (f := fun w ↦ |cochranRatioStat n t γ w|)
          (fun _ _ ↦ abs_nonneg _) (Fintype.mem_piFinset.mpr fun i ↦ Finset.mem_Iic.mpr (hz i)))
      have hnull : iidMarginalMeasure (2 * n) t π₀ {z | cochranRatioStat n t γ z > M} = 0 :=
        measure_mono_null (fun _ (hz : cochranRatioStat n t γ _ > M) ↦ not_le.mpr hz)
          (ae_iff.mp hae)
      change (iidMarginalMeasure (2 * n) t π₀).real {z | cochranRatioStat n t γ z > M} ≤ α
      rw [measureReal_def, hnull, ENNReal.toReal_zero]
      exact hα.le
    rw [show truncatedTest n t γ α = fun z ↦
      decide (cochranRatioStat n t γ z > truncatedTestThreshold n t γ α) from rfl,
      truncatedTestThreshold_def]
    exact quantile_test_valid hα hbdd

private lemma min_one_div_four_mul_max_quarter (γ : ℝ) (hγ : 0 < γ) :
    min 1 (1 / (4 * γ)) * max (1 / 4) γ = 1 / 4 := by
  by_cases hle : γ ≤ 1 / 4
  · rw [max_eq_left hle, min_eq_left (one_le_one_div (by positivity) (by linarith)), one_mul]
  · push Not at hle
    rw [max_eq_right hle.le, min_eq_right ((one_div_le (by positivity) zero_lt_one).mpr
      (by linarith))]
    field_simp [hγ.ne']

private lemma variance_hatV_dirac_le_eight {n t : ℕ} (hn : 2 ≤ n) (ht : 2 ≤ t)
    (p₀ : unitInterval) :
    variance (hatV n t) (iidMarginalMeasure n t (diracMixing p₀)) ≤
      8 * muVal (p₀ : ℝ) ^ 2 / ((t : ℝ) ^ 2 * (n : ℝ)) := by
  rw [variance_hatV_dirac hn ht p₀]
  have ⟨hn2, ht2⟩ : (2 : ℝ) ≤ n ∧ (2 : ℝ) ≤ t := ⟨by exact_mod_cast hn, by exact_mod_cast ht⟩
  have ⟨ht0, hn0⟩ : (0 : ℝ) < t ∧ (0 : ℝ) < n := ⟨by linarith, by linarith⟩
  have hch : (n.choose 2 : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
    have hnat : 2 * n.choose 2 = n * (n - 1) := by
      have := Nat.choose_two_right n
      have := Nat.div_mul_cancel (Even.two_dvd (Nat.even_mul_pred_self n))
      omega
    have hr : (2 : ℝ) * (n.choose 2 : ℝ) = (n : ℝ) * ((n - 1 : ℕ) : ℝ) := by exact_mod_cast hnat
    rw [Nat.cast_sub (by omega), Nat.cast_one] at hr
    linarith
  have hleft : muVal (p₀ : ℝ) ^ 2 / ((t : ℝ) * ((t : ℝ) - 1)) ≤
      2 * muVal (p₀ : ℝ) ^ 2 / (t : ℝ) ^ 2 := by
    rw [div_le_div_iff₀ (mul_pos ht0 (by linarith)) (sq_pos_of_pos ht0)]
    have : (t : ℝ) ^ 2 ≤ 2 * ((t : ℝ) * ((t : ℝ) - 1)) := by nlinarith
    exact (mul_le_mul_of_nonneg_left this (sq_nonneg (muVal (p₀ : ℝ)))).trans_eq (by ring)
  have hright_nn : 0 ≤ ((n : ℝ) - 1 / (t : ℝ)) / (n.choose 2 : ℝ) := by
    have : 1 / (t : ℝ) ≤ 1 := (div_le_one ht0).mpr (by linarith)
    rw [hch]
    exact div_nonneg (by linarith) (by nlinarith)
  have hright : ((n : ℝ) - 1 / (t : ℝ)) / (n.choose 2 : ℝ) ≤ 4 / (n : ℝ) := by
    rw [hch, div_le_div_iff₀ (by nlinarith) hn0]
    nlinarith [show (0 : ℝ) ≤ 1 / (t : ℝ) by positivity]
  exact (mul_le_mul hleft hright hright_nn (by positivity)).trans_eq (by ring)

private lemma truncatedTestThreshold_le {n t : ℕ} (hn : 2 ≤ n) (ht : 2 ≤ t) {γ α C₂ : ℝ}
    (hγ_pos : 0 < γ) (hα₀ : 0 < α) (hα₁ : α < 1)
    (hη₂ : ∀ p₀ : unitInterval,
      ∫ y, (hatEta n t γ y ^ 2)⁻¹ ∂(iidMarginalMeasure n t (diracMixing p₀)) ≤
        C₂ * (etaVal γ (diracMixing p₀) ^ 2)⁻¹)
    (hC₂ : 0 ≤ C₂) :
    truncatedTestThreshold n t γ α ≤
      Real.sqrt (8 * C₂ / α) / ((t : ℝ) * Real.sqrt n) * min 1 (1 / (4 * γ)) := by
  have ⟨hn_pos, ht_pos⟩ : (0 : ℝ) < n ∧ (0 : ℝ) < t := ⟨by norm_cast; omega, by norm_cast; omega⟩
  let B : ℝ := Real.sqrt (8 * C₂ / α) / ((t : ℝ) * Real.sqrt n) * min 1 (1 / (4 * γ))
  have hB_nn : 0 ≤ B := by positivity
  rw [truncatedTestThreshold_def]
  refine csSup_le ⟨quantile (iidMarginalMeasure (2 * n) t (diracMixing 0))
    (cochranRatioStat n t γ) α, diracMixing 0, mem_pointMassSet_dirac 0, rfl⟩ ?_
  rintro _ ⟨π₀, ⟨p₀, rfl⟩, rfl⟩
  let P₂ := iidMarginalMeasure (2 * n) t (diracMixing p₀)
  let P₁ := iidMarginalMeasure n t (diracMixing p₀)
  let R := cochranRatioStat n t γ
  have hR_eq : R = fun z ↦ hatV n t (splitFst z) * (hatEta n t γ (splitSnd z))⁻¹ := by
    ext z; simp [R, cochranRatioStat_def, div_eq_mul_inv]
  have hE_V : ∫ x, hatV n t x ∂P₁ = 0 := by
    rw [hatV_expectation hn ht (diracMixing p₀), mixingVar_dirac]
  have hE_R : ∫ z, R z ∂P₂ = 0 := by
    dsimp only [R, P₂]
    rw [show (fun z ↦ cochranRatioStat n t γ z) =
      fun z ↦ hatV n t (splitFst z) * (hatEta n t γ (splitSnd z))⁻¹ from hR_eq]
    rw [integral_split_mul n t (diracMixing p₀) (hatV n t) (fun y ↦ (hatEta n t γ y)⁻¹),
      hE_V, zero_mul]
  have hE_V2 : ∫ x, hatV n t x ^ 2 ∂P₁ = variance (hatV n t) P₁ := by
    have hv := variance_eq_sub (memLp_iidMarginalMeasure n t (diracMixing p₀) (hatV n t) 2)
    change variance (hatV n t) P₁ = ∫ x, hatV n t x ^ 2 ∂P₁ - (∫ x, hatV n t x ∂P₁) ^ 2 at hv
    rw [hE_V, zero_pow two_ne_zero, sub_zero] at hv
    exact hv.symm
  have hVar_R : variance R P₂ =
      variance (hatV n t) P₁ * ∫ y, (hatEta n t γ y ^ 2)⁻¹ ∂P₁ := by
    rw [variance_eq_integral Measurable.of_discrete.aemeasurable, hE_R]
    simp_rw [sub_zero, hR_eq, mul_pow, inv_pow]
    dsimp only [P₂]
    rw [integral_split_mul n t (diracMixing p₀) (fun x ↦ hatV n t x ^ 2)
      (fun y ↦ (hatEta n t γ y ^ 2)⁻¹), hE_V2]
  have hη_eq : etaVal γ (diracMixing p₀) = max (muVal (p₀ : ℝ)) γ := by simp [etaVal_def]
  have hη_pos' : 0 < etaVal γ (diracMixing p₀) := hγ_pos.trans_le (le_max_right _ _)
  have hratio : muVal (p₀ : ℝ) / etaVal γ (diracMixing p₀) ≤ min 1 (1 / (4 * γ)) := by
    rw [hη_eq]
    have hη_pos : 0 < max (muVal (p₀ : ℝ)) γ := hγ_pos.trans_le (le_max_right _ _)
    refine le_min ((div_le_one hη_pos).mpr (le_max_left _ _)) ?_
    rw [div_le_div_iff₀ hη_pos (by positivity)]
    have h1 : muVal (p₀ : ℝ) ≤ 1 / 4 := muVal_le_quarter (p₀ : ℝ)
    have h2 : γ ≤ max (muVal (p₀ : ℝ)) γ := le_max_right _ _
    nlinarith
  have hVar_le : variance R P₂ / α ≤ B ^ 2 := by
    have hV_hat : variance (hatV n t) P₁ ≤ 8 * muVal (p₀ : ℝ) ^ 2 / ((t : ℝ) ^ 2 * (n : ℝ)) :=
      variance_hatV_dirac_le_eight hn ht p₀
    have hη_int : 0 ≤ ∫ y, (hatEta n t γ y ^ 2)⁻¹ ∂P₁ := integral_nonneg fun _ ↦ by positivity
    have hvar_bd : variance R P₂ ≤
        (8 * muVal (p₀ : ℝ) ^ 2 / ((t : ℝ) ^ 2 * (n : ℝ))) *
          (C₂ * (etaVal γ (diracMixing p₀) ^ 2)⁻¹) :=
      hVar_R ▸ mul_le_mul hV_hat (hη₂ p₀) hη_int (by positivity)
    have hratio_sq : muVal (p₀ : ℝ) ^ 2 * (etaVal γ (diracMixing p₀) ^ 2)⁻¹ ≤
        min 1 (1 / (4 * γ)) ^ 2 := by
      rw [← inv_pow (etaVal γ (diracMixing p₀)) 2, ← mul_pow]
      exact pow_le_pow_left₀ (mul_nonneg (muVal_unit_nonneg p₀) (inv_nonneg.mpr hη_pos'.le))
        (div_eq_mul_inv (muVal (p₀ : ℝ)) (etaVal γ (diracMixing p₀)) ▸ hratio) 2
    have hvar_bd2 : variance R P₂ ≤
        (8 * C₂ / ((t : ℝ) ^ 2 * (n : ℝ))) * min 1 (1 / (4 * γ)) ^ 2 := by
      calc variance R P₂
          ≤ (8 * muVal (p₀ : ℝ) ^ 2 / ((t : ℝ) ^ 2 * (n : ℝ))) *
              (C₂ * (etaVal γ (diracMixing p₀) ^ 2)⁻¹) := hvar_bd
        _ = (8 * C₂ / ((t : ℝ) ^ 2 * (n : ℝ))) *
              (muVal (p₀ : ℝ) ^ 2 * (etaVal γ (diracMixing p₀) ^ 2)⁻¹) := by ring
        _ ≤ (8 * C₂ / ((t : ℝ) ^ 2 * (n : ℝ))) * min 1 (1 / (4 * γ)) ^ 2 := by gcongr
    have hB_sq : B ^ 2 = (8 * C₂ / α / ((t : ℝ) ^ 2 * (n : ℝ))) * min 1 (1 / (4 * γ)) ^ 2 := by
      dsimp only [B]
      rw [mul_pow, div_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hn_pos.le]
    rw [hB_sq]
    exact (div_le_div_of_nonneg_right hvar_bd2 hα₀.le).trans_eq (by ring)
  have hq := quantile_le_expectation_add (P := P₂) (T := R) Measurable.of_discrete
    (memLp_iidMarginalMeasure (2 * n) t (diracMixing p₀) R 2) hα₀ hα₁
  rw [hE_R, zero_add] at hq
  exact hq.trans ((Real.sqrt_le_sqrt hVar_le).trans_eq (Real.sqrt_sq hB_nn))

/-- Separation upper bound for the sample-split debiased Cochran's $\chi^2$ test
(`\label{lemma:rates_truncated_test_ub}`, lines 1671–1704). -/
theorem rates_truncated_test_ub {α β : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) (hβ : 0 < β) :
    ∃ c₀ C : ℝ, 0 < c₀ ∧ 0 < C ∧ ∀ n : ℕ, 2 ≤ n → ∀ t : ℕ, 2 ≤ t → ∀ γ : ℝ,
      c₀ / (n : ℝ) ≤ γ →
      ∀ ε ≥ C * max (1 / Real.sqrt n) (1 / (Real.sqrt t * (n : ℝ) ^ ((1 : ℝ) / 4))),
        ValidTest (2 * n) t pointMassSet α (truncatedTest n t γ α) ∧
          compositeRisk (2 * n) t (truncatedTest n t γ α) pointMassSet ε ≤ β := by
  obtain ⟨c₀, C₀, C₁, C₂, hc₀_pos, hC₀_pos, -, hC₂_pos, hη⟩ := eta_bounds
  let K₁ : ℝ := C₀ * Real.sqrt (8 * C₂ / α) / (2 * β)
  let C : ℝ := max 1 (max (Real.sqrt (4 * K₁ + 1)) (Real.sqrt (864 / β)))
  have hC1 : 1 ≤ C := le_max_left _ _
  have hC_pos : 0 < C := by linarith
  have hCK : 4 * K₁ < C ^ 2 := by
    have h1 : 4 * K₁ + 1 ≤ C ^ 2 := (Real.sq_sqrt (by positivity)).symm.trans_le
      (pow_le_pow_left₀ (Real.sqrt_nonneg _) ((le_max_left _ _).trans (le_max_right _ _)) 2)
    linarith
  have hCb : 864 / β ≤ C ^ 2 := (Real.sq_sqrt (by positivity)).symm.trans_le
    (pow_le_pow_left₀ (Real.sqrt_nonneg _) ((le_max_right _ _).trans (le_max_right _ _)) 2)
  refine ⟨c₀, C, hc₀_pos, hC_pos, fun n hn t ht γ hγ ε hε ↦
    ⟨truncatedTest_valid hα₀, compositeRisk_le_of_forall hβ.le fun π hπ ↦ ?_⟩⟩
  have ⟨hn_pos, ht_pos⟩ : (0 : ℝ) < n ∧ (0 : ℝ) < t := ⟨by norm_cast; omega, by norm_cast; omega⟩
  have hγ_pos : 0 < γ := lt_of_lt_of_le (by positivity) hγ
  have hε_pos : 0 < ε := lt_of_lt_of_le (by positivity)
    (hε.trans' (mul_le_mul_of_nonneg_left (le_max_left _ _) hC_pos.le))
  let B : ℝ := Real.sqrt (8 * C₂ / α) / ((t : ℝ) * Real.sqrt n) * min 1 (1 / (4 * γ))
  have hB_nn : 0 ≤ B := by positivity
  have ht_crit_le : truncatedTestThreshold n t γ α ≤ B :=
    truncatedTestThreshold_le hn ht hγ_pos hα₀ hα₁
      (fun p₀ ↦ (hη n hn t (by omega) γ hγ (diracMixing p₀)).2.2.2) hC₂_pos.le
  let M : ℝ := 2 * C₀ / β
  have hM_pos : 0 < M := by positivity
  let η : ℝ := etaVal γ π
  have hη_pos : 0 < η := hγ_pos.trans_le (le_max_right _ _)
  let P₂ := iidMarginalMeasure (2 * n) t π
  let P₁ := iidMarginalMeasure n t π
  have hsub : {z : Fin (2 * n) → ℕ | truncatedTest n t γ α z = false} ⊆
      {z | M * η < hatEta n t γ (splitSnd z)} ∪
        {z | ¬ (hatV n t (splitFst z) > B * (M * η))} := by
    intro z hz
    change truncatedTest n t γ α z = false at hz
    rw [truncatedTest_def, decide_eq_false_iff_not, not_lt, cochranRatioStat_def] at hz
    have hη_y : 0 < hatEta n t γ (splitSnd z) := hγ_pos.trans_le (le_max_right _ _)
    have hV_le : hatV n t (splitFst z) ≤ B * hatEta n t γ (splitSnd z) :=
      (div_le_iff₀ hη_y).mp (hz.trans ht_crit_le)
    by_cases hgt : M * η < hatEta n t γ (splitSnd z)
    · exact Or.inl hgt
    · push Not at hgt
      exact Or.inr (not_lt.mpr (hV_le.trans (mul_le_mul_of_nonneg_left hgt hB_nn)))
  have hprob1 : P₂.real {z | M * η < hatEta n t γ (splitSnd z)} ≤ β / 2 := by
    have hmap : P₂.real {z | M * η < hatEta n t γ (splitSnd z)} =
        P₁.real {y | M * η < hatEta n t γ y} := by
      dsimp only [P₂, P₁]
      rw [← iidMarginalMeasure_map_splitSnd n t π, measureReal_def, measureReal_def,
        Measure.map_apply Measurable.of_discrete (Set.to_countable _).measurableSet]
      rfl
    have hmarkov := mul_meas_ge_le_integral_of_nonneg (f := hatEta n t γ)
      (ae_of_all P₁ fun y ↦ (hγ_pos.trans_le (le_max_right _ γ)).le)
      ((memLp_iidMarginalMeasure n t π _ 1).integrable le_rfl) (M * η)
    have hE_ub := (hη n hn t (by omega) γ hγ π).1
    have hdiv : P₁.real {y | M * η ≤ hatEta n t γ y} ≤ β / 2 := by
      refine ((le_div_iff₀' (mul_pos hM_pos hη_pos)).mpr (hmarkov.trans hE_ub)).trans_eq ?_
      dsimp only [M, η]
      field_simp [hC₀_pos.ne', hβ.ne', hη_pos.ne']
      exact div_self hη_pos.ne'
    rw [hmap]
    exact (measureReal_mono fun _ hy ↦
      Set.mem_ofPred_eq.mpr (le_of_lt (Set.mem_ofPred_eq.mp hy))).trans hdiv
  have hprob2 : P₂.real {z | ¬ (hatV n t (splitFst z) > B * (M * η))} ≤ β / 2 := by
    have hmap : P₂.real {z | ¬ (hatV n t (splitFst z) > B * (M * η))} =
        P₁.real {x | ¬ (hatV n t x > B * (M * η))} := by
      dsimp only [P₂, P₁]
      rw [← iidMarginalMeasure_map_splitFst n t π, measureReal_def, measureReal_def,
        Measure.map_apply Measurable.of_discrete (Set.to_countable _).measurableSet]
      rfl
    have hnt_sq : C ^ 2 / ((t : ℝ) * Real.sqrt n) ≤ ε ^ 2 := by
      have hsq := pow_le_pow_left₀ (by positivity)
        ((mul_le_mul_of_nonneg_left (le_max_right _ _) hC_pos.le).trans hε) 2
      have hn4 : ((n : ℝ) ^ ((1 : ℝ) / 4)) ^ 2 = Real.sqrt n := by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hn_pos.le, Real.sqrt_eq_rpow]; norm_num
      rwa [mul_pow, div_pow, one_pow, mul_pow, Real.sq_sqrt ht_pos.le, hn4, mul_one_div] at hsq
    have hn_sq : C ^ 2 / (n : ℝ) ≤ ε ^ 2 := by
      have hsq := pow_le_pow_left₀ (by positivity)
        ((mul_le_mul_of_nonneg_left (le_max_left _ _) hC_pos.le).trans hε) 2
      rwa [mul_pow, div_pow, one_pow, Real.sq_sqrt hn_pos.le, mul_one_div] at hsq
    have hV_ge := sq_le_mixingVar_of_le_w1DistToSet_pointMassSet hε_pos.le hπ
    have hV_pos : 0 < mixingVar π := (sq_pos_of_pos hε_pos).trans_le hV_ge
    have hV_le1 : mixingVar π ≤ 1 := mixingVar_eq_centeredMoment π ▸ (le_abs_self _).trans
      (abs_centeredMoment_le_one π (unitMoment_nonneg π 1) (unitMoment_le_one π 1) 2)
    have hV_sq : mixingVar π ^ 2 ≤ mixingVar π := by nlinarith [mixingVar_nonneg π]
    have hC2 : 1 ≤ C ^ 2 := one_le_pow₀ hC1
    have hnt_V : C ^ 2 / ((t : ℝ) ^ 2 * (n : ℝ)) ≤ mixingVar π ^ 2 := by
      have hsq := pow_le_pow_left₀ (by positivity) (hnt_sq.trans hV_ge) 2
      rw [div_pow, mul_pow, Real.sq_sqrt hn_pos.le, sq (C ^ 2)] at hsq
      exact (div_le_div_of_nonneg_right (by nlinarith) (by positivity)).trans hsq
    have hBM_lt : B * (M * η) < mixingVar π / 2 := by
      have hη_le : η ≤ max (1 / 4) γ := max_le_max_right γ (muVal_le_quarter _)
      have hBη : B * η ≤ Real.sqrt (8 * C₂ / α) / (4 * (t : ℝ) * Real.sqrt n) := by
        calc B * η
            ≤ B * max (1 / 4) γ := mul_le_mul_of_nonneg_left hη_le hB_nn
          _ = Real.sqrt (8 * C₂ / α) / ((t : ℝ) * Real.sqrt n) *
                (min 1 (1 / (4 * γ)) * max (1 / 4) γ) := by dsimp only [B]; ring
          _ = Real.sqrt (8 * C₂ / α) / (4 * (t : ℝ) * Real.sqrt n) := by
                rw [min_one_div_four_mul_max_quarter γ hγ_pos]; ring
      have hBMη : B * (M * η) ≤ K₁ / ((t : ℝ) * Real.sqrt n) := by
        calc B * (M * η) = M * (B * η) := by ring
          _ ≤ M * (Real.sqrt (8 * C₂ / α) / (4 * (t : ℝ) * Real.sqrt n)) :=
              mul_le_mul_of_nonneg_left hBη hM_pos.le
          _ = K₁ / ((t : ℝ) * Real.sqrt n) := by dsimp only [M, K₁]; ring
      have hK_lt : K₁ / ((t : ℝ) * Real.sqrt n) < C ^ 2 / (4 * ((t : ℝ) * Real.sqrt n)) := by
        rw [div_lt_div_iff₀ (mul_pos ht_pos (Real.sqrt_pos.mpr hn_pos)) (by positivity)]
        nlinarith [mul_pos ht_pos (Real.sqrt_pos.mpr hn_pos)]
      have h4_le : C ^ 2 / (4 * ((t : ℝ) * Real.sqrt n)) ≤ mixingVar π / 4 := by
        rw [div_mul_eq_div_div_swap]
        exact div_le_div_of_nonneg_right (hnt_sq.trans hV_ge) (by norm_num)
      linarith [hBMη.trans_lt hK_lt]
    have hvar_V : variance (hatV n t) P₁ ≤ (108 / C ^ 2) * mixingVar π ^ 2 := by
      have ht1 : 36 / (n : ℝ) * (1 / (t : ℝ) ^ 2) ≤ (36 / C ^ 2) * mixingVar π ^ 2 :=
        (mul_le_mul_of_nonneg_left hnt_V (by positivity : 0 ≤ 36 / C ^ 2)).trans_eq'
          (by field_simp [hC_pos.ne'])
      have ht2 : 36 / (n : ℝ) * (2 * mixingVar π) ≤ (72 / C ^ 2) * mixingVar π ^ 2 := by
        have h := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hn_sq.trans hV_ge)
          (mixingVar_nonneg π)) (by positivity : 0 ≤ 72 / C ^ 2)
        rw [show (72 / C ^ 2) * (C ^ 2 / (n : ℝ) * mixingVar π) =
            36 / (n : ℝ) * (2 * mixingVar π) by
            rw [← mul_assoc, div_mul_div_cancel₀ (pow_ne_zero 2 hC_pos.ne')]; ring, ← sq] at h
        exact h
      exact ((variance_hatV_le_one hn ht π).trans (mul_le_mul_of_nonneg_left
        (by linarith : 1 / (t : ℝ) ^ 2 + mixingVar π ^ 2 + mixingVar π ≤
          1 / (t : ℝ) ^ 2 + 2 * mixingVar π) (by positivity))).trans
        (((add_le_add ht1 ht2).trans_eq' (by ring)).trans_eq (by ring))
    have hcoef : (108 / C ^ 2) / (β / 2) ≤ 1 / 4 := by
      rw [div_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith [(div_le_iff₀ hβ).mp hCb]
    have hvar_beta : variance (hatV n t) P₁ / (β / 2) ≤ (mixingVar π / 2) ^ 2 := by
      calc variance (hatV n t) P₁ / (β / 2)
          ≤ ((108 / C ^ 2) * mixingVar π ^ 2) / (β / 2) :=
              div_le_div_of_nonneg_right hvar_V (by positivity)
        _ = ((108 / C ^ 2) / (β / 2)) * mixingVar π ^ 2 := by ring
        _ ≤ (1 / 4) * mixingVar π ^ 2 := mul_le_mul_of_nonneg_right hcoef (sq_nonneg _)
        _ = (mixingVar π / 2) ^ 2 := by ring
    have hsqrt_var : Real.sqrt (variance (hatV n t) P₁ / (β / 2)) ≤ mixingVar π / 2 :=
      (Real.sqrt_le_sqrt hvar_beta).trans_eq (Real.sqrt_sq (by linarith [hV_pos]))
    have hlt_exp : B * (M * η) < ∫ x, hatV n t x ∂P₁ -
        Real.sqrt (variance (hatV n t) P₁ / (β / 2)) := by
      rw [hatV_expectation hn ht π]
      linarith
    exact hmap ▸ prob_not_gt_le_of_lt_expectation_sub
      (memLp_iidMarginalMeasure n t π _ 2) (half_pos hβ) hlt_exp
  exact ((measureReal_mono hsub).trans (measureReal_union_le _ _)).trans
    ((add_le_add hprob1 hprob2).trans_eq (add_halves β))

end SampleSplitAndTruncatedTest

/-! ### Composite Homogeneity Lower Bound (`composite_minimax_lower_bound`) -/

section CompositeLowerBound

private lemma composite_randomEffects_lowerBound {n t : ℕ} (hn : 1 ≤ n) {α β : ℝ} (hα : 0 ≤ α)
    (hβ : 0 ≤ β) (hαβ : α + β < 1) :
    ((1 - (α + β)) / 2) / (n : ℝ) ≤ compositeCriticalSeparation n t α β pointMassSet := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  let c : ℝ := (1 - (α + β)) / 2
  have hc_pos : 0 < c := half_pos (sub_pos.mpr hαβ)
  have hc_le : c ≤ 1 / 2 := by dsimp only [c]; linarith
  let η : ℝ := c / (n : ℝ)
  have hη_pos : 0 < η := by positivity
  have hη_le : η ≤ 1 / 2 := (div_le_self hc_pos.le (by exact_mod_cast hn)).trans hc_le
  let π₁ : MixingDist := ⟨ENNReal.ofReal (1 - η) • Measure.dirac (0 : unitInterval) +
    ENNReal.ofReal η • Measure.dirac (1 : unitInterval), ⟨by
    simp only [add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one]
    rw [← ENNReal.ofReal_add (by linarith) hη_pos.le, sub_add_cancel, ENNReal.ofReal_one]⟩⟩
  have hw1 : η ≤ w1DistToSet π₁ pointMassSet := by
    rw [w1DistToSet_def]
    refine le_csInf ⟨w1Dist π₁ (diracMixing 0), diracMixing 0, mem_pointMassSet_dirac 0, rfl⟩ ?_
    rintro _ ⟨_, ⟨q, rfl⟩, rfl⟩
    have hint1 : Integrable (fun p : unitInterval ↦ |(p : ℝ) - (q : ℝ)|)
        (ENNReal.ofReal (1 - η) • Measure.dirac (0 : unitInterval)) :=
      (integrable_dirac eNorm_lt_top).smul_measure ENNReal.ofReal_ne_top
    have hint2 : Integrable (fun p : unitInterval ↦ |(p : ℝ) - (q : ℝ)|)
        (ENNReal.ofReal η • Measure.dirac (1 : unitInterval)) :=
      (integrable_dirac eNorm_lt_top).smul_measure ENNReal.ofReal_ne_top
    rw [w1Dist_dirac_eq]
    change η ≤ ∫ p : unitInterval, |(p : ℝ) - (q : ℝ)|
      ∂(ENNReal.ofReal (1 - η) • Measure.dirac 0 + ENNReal.ofReal η • Measure.dirac 1)
    rw [integral_add_measure hint1 hint2, integral_smul_measure, integral_smul_measure,
      integral_dirac, integral_dirac, ENNReal.toReal_ofReal (by linarith),
      ENNReal.toReal_ofReal hη_pos.le, smul_eq_mul, smul_eq_mul, Set.Icc.coe_zero,
      Set.Icc.coe_one, zero_sub, abs_neg, abs_of_nonneg q.2.1,
      abs_of_nonneg (sub_nonneg.mpr q.2.2)]
    nlinarith [q.2.1]
  let A : Set (Fin n → unitInterval) := {p | ∀ i : Fin n, p i = 0}
  have hA_eq : A = Set.univ.pi fun _ : Fin n ↦ {(0 : unitInterval)} := by ext p; simp [A]
  have hA : MeasurableSet A := hA_eq ▸ MeasurableSet.univ_pi fun _ ↦ measurableSet_singleton 0
  let μ₁n := Measure.pi fun _ : Fin n ↦ (π₁ : Measure unitInterval)
  have hne10 : (1 : unitInterval) ≠ (0 : unitInterval) := by
    intro h; have := congrArg Subtype.val h; norm_num at this
  have hπ₁_0 : (π₁ : Measure unitInterval) {(0 : unitInterval)} = ENNReal.ofReal (1 - η) := by
    change (ENNReal.ofReal (1 - η) • Measure.dirac (0 : unitInterval) +
      ENNReal.ofReal η • Measure.dirac (1 : unitInterval)) {0} = _
    simp [Measure.dirac_apply' _ (measurableSet_singleton (0 : unitInterval)), hne10]
  have hμ₁_A : μ₁n A = ENNReal.ofReal ((1 - η) ^ n) := by
    rw [hA_eq, Measure.pi_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin, hπ₁_0,
      ENNReal.ofReal_pow (by linarith)]
  have hA₁_ne : μ₁n A ≠ 0 := by
    rw [hμ₁_A, ne_eq, ENNReal.ofReal_eq_zero, not_le]
    exact pow_pos (by linarith) n
  have hcond := condObsLaw_singleton_pi_eq n t π₁ 0 hA₁_ne
  have hbern : 1 - c ≤ μ₁n.real A := by
    rw [Measure.real, hμ₁_A, ENNReal.toReal_ofReal (pow_nonneg (by linarith) n)]
    have h1 := one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ -η) n
    have hmul : (n : ℝ) * (-η) = -c := by dsimp only [η]; field_simp [hn_pos.ne']
    linarith [show (1 + -η) ^ n = (1 - η) ^ n by ring]
  have hrisk_gt : β < minimaxRisk n t α pointMassSet η := by
    have hpt : ∀ ψ : (Fin n → ℕ) → Bool, ValidTest n t pointMassSet α ψ →
        β + c ≤ compositeRisk n t ψ pointMassSet η := fun ψ hψ ↦ by
      have hrej : (iidMarginalMeasure n t (diracMixing 0)).real {x | ψ x = true} ≤ α :=
        hψ (diracMixing 0) (mem_pointMassSet_dirac 0)
      have hB_meas : MeasurableSet {x : Fin n → ℕ | ψ x = true} :=
        Set.to_countable _ |>.measurableSet
      have hcompl : ({x : Fin n → ℕ | ψ x = false} : Set (Fin n → ℕ)) =
          {x | ψ x = true}ᶜ := by ext x; cases ψ x <;> simp
      have hacc : 1 - α ≤ (iidMarginalMeasure n t (diracMixing 0)).real {x | ψ x = false} := by
        rw [hcompl, probReal_compl_eq_one_sub hB_meas]
        linarith
      have hmul := mul_condObsLaw_real_le_iidMarginalMeasure_real n t π₁ hA hA₁_ne
        {x | ψ x = false}
      rw [show condObsLaw n t π₁ A = iidMarginalMeasure n t (diracMixing 0) from hcond] at hmul
      have hlow : β + c ≤ (1 - c) * (1 - α) := by
        have : 0 ≤ c * α := mul_nonneg hc_pos.le hα
        dsimp only [c] at *; nlinarith
      have hprod_le : (1 - c) * (1 - α) ≤ (iidMarginalMeasure n t π₁).real {x | ψ x = false} :=
        (mul_le_mul hbern hacc (by linarith) (by linarith)).trans hmul
      exact (hlow.trans hprod_le).trans
        (le_csSup (bddAbove_compositeRisk_set n t ψ pointMassSet η) ⟨π₁, hw1, rfl⟩)
    have hmin : β + c ≤ minimaxRisk n t α pointMassSet η := le_csInf
      ⟨compositeRisk n t (fun _ ↦ false) pointMassSet η, _, validTest_false pointMassSet hα, rfl⟩
      fun _ ⟨ψ, hψ, hr⟩ ↦ hr ▸ hpt ψ hψ
    linarith
  refine le_csInf ⟨2, two_mem_compositeCriticalSeparation_set hα hβ
    ⟨diracMixing 0, mem_pointMassSet_dirac 0⟩⟩ fun ε hε ↦ ?_
  change minimaxRisk n t α pointMassSet ε ≤ β at hε
  by_contra hlt
  push Not at hlt
  have hmono : minimaxRisk n t α pointMassSet η ≤ minimaxRisk n t α pointMassSet ε := by
    refine le_csInf ⟨_, (fun _ ↦ false), validTest_false pointMassSet hα, rfl⟩ ?_
    rintro _ ⟨ψ, hψ, rfl⟩
    exact (minimaxRisk_le_compositeRisk hψ).trans (compositeRisk_le_of_forall
      (Real.sSup_nonneg fun _ ⟨_, _, hr⟩ ↦ hr ▸ measureReal_nonneg)
      fun π hπ ↦ le_csSup (bddAbove_compositeRisk_set n t ψ pointMassSet ε)
        ⟨π, hlt.le.trans hπ, rfl⟩)
  linarith

/-- Sound global minimax separation lower bound for composite homogeneity testing
(`0 ≤ α`, `0 ≤ β`, `α + β < 1`): `c * max (1 / n) (1 / (√t * n^{1/4})) ≤ ε_*(n, t, S)`
for all `n ≥ 1` and `t ≥ 2` (repairing eq. `(1816)` of
`\label{lemma:global_minimax_rates_homogeneity}`). -/
theorem composite_minimax_lower_bound {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hαβ : α + β < 1) :
    ∃ c > 0, ∀ n : ℕ, 1 ≤ n → ∀ t : ℕ, 2 ≤ t →
      c * max (1 / (n : ℝ)) (1 / (Real.sqrt t * (n : ℝ) ^ ((1 : ℝ) / 4))) ≤
        compositeCriticalSeparation n t α β pointMassSet := by
  obtain ⟨c₃, hc₃_pos, hwit⟩ := large_p0_half_witness hαβ
  let c : ℝ := min ((1 - (α + β)) / 2) c₃
  have hc_pos : 0 < c := lt_min (half_pos (sub_pos.mpr hαβ)) hc₃_pos
  refine ⟨c, hc_pos, fun n hn t ht ↦ ?_⟩
  rw [mul_max_of_nonneg _ _ hc_pos.le]
  refine max_le ?_ ?_
  · have h1 : c * (1 / (n : ℝ)) ≤ ((1 - (α + β)) / 2) / (n : ℝ) := by
      rw [mul_one_div]
      exact div_le_div_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg n)
    exact h1.trans (composite_randomEffects_lowerBound hn hα hβ hαβ)
  · obtain ⟨π₁, -, hw1S, htv⟩ := hwit n hn t (by omega)
    let Γ₀ : ProbabilityMeasure MixingDist := ⟨Measure.dirac (diracMixing halfPoint), inferInstance⟩
    have hΓ₀ : ∀ᵐ π₀ ∂(Γ₀ : Measure MixingDist), π₀ ∈ pointMassSet := by
      rw [ae_iff]
      have hnull : (Γ₀ : Measure MixingDist) ({diracMixing halfPoint} : Set MixingDist)ᶜ = 0 := by
        simp [Γ₀, Measure.dirac_apply' _ (measurableSet_singleton_mixingDist _).compl]
      exact measure_mono_null (t := ({diracMixing halfPoint} : Set MixingDist)ᶜ)
        (fun π₀ (h : π₀ ∉ pointMassSet) (heq : π₀ = diracMixing halfPoint) ↦
          h (heq ▸ mem_pointMassSet_dirac halfPoint)) hnull
    have hmix : mixMarginalMeasure n t Γ₀ = iidMarginalMeasure n t (diracMixing halfPoint) := by
      rw [mixMarginalMeasure_def]
      exact Measure.dirac_bind (measurable_iidMarginalMeasure n t) (diracMixing halfPoint)
    have hlb := general_lb_of_probTvDist ⟨diracMixing 0, mem_pointMassSet_dirac 0⟩ hα hβ hΓ₀
      (hmix ▸ htv)
    have h2 : c * (1 / (Real.sqrt t * (n : ℝ) ^ ((1 : ℝ) / 4))) ≤
        c₃ / (Real.sqrt t * (n : ℝ) ^ ((1 : ℝ) / 4)) := by
      rw [mul_one_div]
      exact div_le_div_of_nonneg_right (min_le_right _ _) (by positivity)
    exact h2.trans (hw1S ▸ hlb)

end CompositeLowerBound

/-! ### Sample-Range Test, Disproof of `n^{-1/2}`, and Restricted Optimality -/

section RangeTestAndRestrictedOptimality

/-- Sample range `max_i (X_i / t) - min_i (X_i / t)` of normalized counts (`0` when `n = 0`). -/
def sampleRange {n : ℕ} (t : ℕ) (x : Fin n → ℕ) : ℝ :=
  if hn : n = 0 then 0 else
    let hne : (Finset.univ : Finset (Fin n)).Nonempty :=
      ⟨⟨0, Nat.pos_of_ne_zero hn⟩, Finset.mem_univ _⟩
    ((Finset.univ.sup' hne x : ℕ) : ℝ) / (t : ℝ) -
      ((Finset.univ.inf' hne x : ℕ) : ℝ) / (t : ℝ)

/-- Unfolding lemma for `sampleRange`. -/
theorem sampleRange_def {n : ℕ} (t : ℕ) (x : Fin n → ℕ) :
    sampleRange t x = if hn : n = 0 then 0 else
      let hne : (Finset.univ : Finset (Fin n)).Nonempty :=
        ⟨⟨0, Nat.pos_of_ne_zero hn⟩, Finset.mem_univ _⟩
      ((Finset.univ.sup' hne x : ℕ) : ℝ) / (t : ℝ) -
        ((Finset.univ.inf' hne x : ℕ) : ℝ) / (t : ℝ) := rfl

private lemma sub_le_sampleRange {n : ℕ} (hn : 1 ≤ n) {t : ℕ} (x : Fin n → ℕ) (i j : Fin n) :
    (x j : ℝ) / (t : ℝ) - (x i : ℝ) / (t : ℝ) ≤ sampleRange t x := by
  have hn0 : n ≠ 0 := by omega
  rw [sampleRange_def, dite_eq_right hn0]
  have hsup : (x j : ℝ) ≤
      (Finset.univ.sup' ⟨⟨0, Nat.pos_of_ne_zero hn0⟩, Finset.mem_univ _⟩ x : ℕ) :=
    Nat.cast_le.mpr (Finset.le_sup' x (Finset.mem_univ j))
  have hinf : (Finset.univ.inf' ⟨⟨0, Nat.pos_of_ne_zero hn0⟩, Finset.mem_univ _⟩ x : ℕ) ≤
      (x i : ℝ) :=
    Nat.cast_le.mpr (Finset.inf'_le x (Finset.mem_univ i))
  exact sub_le_sub (div_le_div_of_nonneg_right hsup (Nat.cast_nonneg t))
    (div_le_div_of_nonneg_right hinf (Nat.cast_nonneg t))

private lemma exists_abs_ge_of_sampleRange_gt {n : ℕ} (hn : 1 ≤ n) (t : ℕ) (x : Fin n → ℕ)
    {p₀ δ : ℝ} (hgt : 2 * δ < sampleRange t x) :
    ∃ k : Fin n, δ ≤ |(x k : ℝ) / (t : ℝ) - p₀| := by
  have hn0 : n ≠ 0 := by omega
  let hne : (Finset.univ : Finset (Fin n)).Nonempty :=
    ⟨⟨0, Nat.pos_of_ne_zero hn0⟩, Finset.mem_univ _⟩
  obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_sup' hne x
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' hne x
  have hsr : sampleRange t x = (x j : ℝ) / (t : ℝ) - (x i : ℝ) / (t : ℝ) := by
    rw [sampleRange_def, dite_eq_right hn0, ← hj, ← hi]
  by_contra hall
  push Not at hall
  have h1 := (le_abs_self ((x j : ℝ) / (t : ℝ) - p₀)).trans (hall j).le
  have h2 := (neg_le_abs ((x i : ℝ) / (t : ℝ) - p₀)).trans (hall i).le
  linarith

/-- Threshold `√(2 * log (2 * n / α) / t)` for the sample-range homogeneity test. -/
def rangeTestThreshold (n t : ℕ) (α : ℝ) : ℝ :=
  Real.sqrt (2 * Real.log (2 * (n : ℝ) / α) / (t : ℝ))

/-- Unfolding lemma for `rangeTestThreshold`. -/
theorem rangeTestThreshold_def (n t : ℕ) (α : ℝ) :
    rangeTestThreshold n t α = Real.sqrt (2 * Real.log (2 * (n : ℝ) / α) / (t : ℝ)) := rfl

/-- Sample-range homogeneity test `I(sampleRange t X > √(2 * log (2 * n / α) / t))`. -/
def rangeTest (n t : ℕ) (α : ℝ) : (Fin n → ℕ) → Bool := fun x ↦
  decide (rangeTestThreshold n t α < sampleRange t x)

/-- Unfolding lemma for `rangeTest`. -/
theorem rangeTest_def (n t : ℕ) (α : ℝ) (x : Fin n → ℕ) :
    rangeTest n t α x = decide (rangeTestThreshold n t α < sampleRange t x) := rfl

private lemma binomial_subgaussian_tail {t : ℕ} (ht : 1 ≤ t) (p : unitInterval) {δ sgn : ℝ}
    (hsgn : sgn = 1 ∨ sgn = -1) (hδ : 0 ≤ δ) :
    (ProbabilityTheory.binomial t p).real {k : ℕ | δ ≤ sgn * ((k : ℝ) / (t : ℝ) - (p : ℝ))} ≤
      Real.exp (-2 * (t : ℝ) * δ ^ 2) := by
  let μ : Fin t → Measure ℕ := fun _ ↦ Ber((1 : ℕ), 0, p)
  let P := Measure.pi μ
  have hcoord (j : Fin t) : HasLaw (fun w : Fin t → ℕ ↦ w j) (μ j) P :=
    (measurePreserving_eval μ j).hasLaw
  have hsum : HasLaw (fun w : Fin t → ℕ ↦ ∑ j : Fin t, w j)
      (ProbabilityTheory.binomial t p) P := by
    simpa only [Fintype.card_fin, id_eq] using
      TauCeti.Probability.iIndepFun.hasLaw_sum_bernoulli
        (iIndepFun_pi (μ := μ) (fun _ ↦ aemeasurable_id)) hcoord
  have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr (by omega)
  let X : Fin t → (Fin t → ℕ) → ℝ := fun j w ↦ sgn * ((w j : ℝ) - (p : ℝ))
  have hpre : (fun w : Fin t → ℕ ↦ ∑ j : Fin t, w j) ⁻¹'
      {k : ℕ | δ ≤ sgn * ((k : ℝ) / (t : ℝ) - (p : ℝ))} =
      {w : Fin t → ℕ | (t : ℝ) * δ ≤ ∑ j : Fin t, X j w} := by
    ext w
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, Nat.cast_sum]
    have heq : ∑ j : Fin t, X j w =
        (t : ℝ) * (sgn * ((∑ j : Fin t, (w j : ℝ)) / (t : ℝ) - (p : ℝ))) := by
      dsimp only [X]
      rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      field_simp [ht_pos.ne']
    rw [heq]
    exact (mul_le_mul_iff_right₀ ht_pos).symm
  have hlaw_eq : (ProbabilityTheory.binomial t p).real
      {k : ℕ | δ ≤ sgn * ((k : ℝ) / (t : ℝ) - (p : ℝ))} =
      P.real {w : Fin t → ℕ | (t : ℝ) * δ ≤ ∑ j : Fin t, X j w} := by
    rw [← hsum.map_eq, measureReal_def, measureReal_def,
      Measure.map_apply Measurable.of_discrete (Set.to_countable _).measurableSet, hpre]
  have h_indep : iIndepFun X P := by
    have hi := iIndepFun_pi (μ := μ) (fun _ ↦ aemeasurable_id)
    simpa [Function.comp_def, X] using
      hi.comp (fun _ (k : ℕ) ↦ sgn * ((k : ℝ) - (p : ℝ))) (fun _ ↦ Measurable.of_discrete)
  have h_subG (j : Fin t) (_ : j ∈ Finset.univ) : HasSubgaussianMGF (X j) (1 / 4 : ℝ≥0) P := by
    let Y : (Fin t → ℕ) → ℝ := fun w ↦ (w j : ℝ)
    have hlaw_j : HasLaw Y Ber((1 : ℝ), 0, p) P :=
      TauCeti.Probability.hasLaw_cast_eval_bernoulliMeasure (fun _ : Fin t ↦ p) j
    have hae_ber : ∀ᵐ z : ℝ ∂Ber((1 : ℝ), 0, p), z ∈ Set.Icc (0 : ℝ) 1 := by
      rw [ae_iff, bernoulliMeasure_def, add_apply, smul_apply, smul_apply]
      change unitInterval.toNNReal p • Measure.dirac (1 : ℝ) (Set.Icc (0 : ℝ) 1)ᶜ +
          unitInterval.toNNReal (unitInterval.symm p) •
            Measure.dirac (0 : ℝ) (Set.Icc (0 : ℝ) 1)ᶜ = 0
      rw [Measure.dirac_apply' _ measurableSet_Icc.compl,
        Measure.dirac_apply' _ measurableSet_Icc.compl]
      have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
      have h1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
      rw [Set.indicator_of_notMem (Set.notMem_compl_iff.mpr h1),
        Set.indicator_of_notMem (Set.notMem_compl_iff.mpr h0), smul_zero, smul_zero, add_zero]
    have hae_Y : ∀ᵐ w ∂P, Y w ∈ Set.Icc (0 : ℝ) 1 :=
      (hlaw_j.ae_iff (MeasurableSet.mem measurableSet_Icc)).mpr hae_ber
    have hmean_Y : P[Y] = (p : ℝ) := TauCeti.Probability.integral_of_hasLaw_bernoulliMeasure hlaw_j
    have hsg := hasSubgaussianMGF_of_mem_Icc Measurable.of_discrete.aemeasurable hae_Y
    rw [hmean_Y] at hsg
    have hsg_mul := hsg.const_mul sgn
    have hsgn2 : sgn ^ 2 = 1 := by rcases hsgn with rfl | rfl <;> norm_num
    convert hsg_mul using 1
    refine Subtype.ext ?_
    change (1 / 4 : ℝ) = sgn ^ 2 * (‖(1 : ℝ) - 0‖ / 2) ^ 2
    rw [hsgn2, sub_zero, norm_one]
    norm_num
  have htail := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun h_indep h_subG
    (mul_nonneg ht_pos.le hδ)
  have hexp_eq : -((t : ℝ) * δ) ^ 2 / (2 * ((∑ _j : Fin t, (1 / 4 : ℝ≥0) : ℝ≥0) : ℝ)) =
      -2 * (t : ℝ) * δ ^ 2 := by
    simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, NNReal.coe_mul, NNReal.coe_natCast,
      NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]
    field_simp [ht_pos.ne']
    ring
  exact hlaw_eq ▸ htail.trans_eq (by rw [hexp_eq])

/-- `rangeTest` controls Type I error over `pointMassSet` at any level `0 < α < 1` when `1 ≤ n`
and `1 ≤ t`. -/
theorem rangeTest_valid {n t : ℕ} (hn : 1 ≤ n) (ht : 1 ≤ t) {α : ℝ} (hα₀ : 0 < α)
    (hα₁ : α < 1) :
    ValidTest n t pointMassSet α (rangeTest n t α) := by
  rintro π₀ ⟨p₀, rfl⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr (by omega)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hlog_pos : 0 < Real.log (2 * (n : ℝ) / α) :=
    Real.log_pos (by rw [one_lt_div hα₀]; linarith)
  let δ : ℝ := rangeTestThreshold n t α / 2
  have hδ_nn : 0 ≤ δ := div_nonneg (Real.sqrt_nonneg _) zero_le_two
  have hδ_sq : -2 * (t : ℝ) * δ ^ 2 = -Real.log (2 * (n : ℝ) / α) := by
    dsimp only [δ, rangeTestThreshold]
    rw [div_pow, Real.sq_sqrt (by positivity)]
    field_simp [ht_pos.ne']
  have hexp_δ : Real.exp (-2 * (t : ℝ) * δ ^ 2) = α / (2 * (n : ℝ)) := by
    rw [hδ_sq, Real.exp_neg, Real.exp_log (by positivity), inv_div]
  let P := iidMarginalMeasure n t (diracMixing p₀)
  let A_pos : Fin n → Set (Fin n → ℕ) :=
    fun k ↦ {x | δ ≤ 1 * ((x k : ℝ) / (t : ℝ) - (p₀ : ℝ))}
  let A_neg : Fin n → Set (Fin n → ℕ) :=
    fun k ↦ {x | δ ≤ (-1) * ((x k : ℝ) / (t : ℝ) - (p₀ : ℝ))}
  have hsub : {x : Fin n → ℕ | rangeTest n t α x = true} ⊆
      ⋃ k : Fin n, A_pos k ∪ A_neg k := by
    intro x hx
    change rangeTest n t α x = true at hx
    rw [rangeTest_def, decide_eq_true_eq] at hx
    have hx' : 2 * δ < sampleRange t x := by dsimp only [δ]; linarith
    obtain ⟨k, hk⟩ := exists_abs_ge_of_sampleRange_gt (p₀ := (p₀ : ℝ)) hn t x hx'
    refine Set.mem_iUnion.mpr ⟨k, ?_⟩
    rcases le_abs.mp hk with h1 | h2
    · exact Or.inl (show δ ≤ 1 * ((x k : ℝ) / (t : ℝ) - (p₀ : ℝ)) by linarith)
    · exact Or.inr (show δ ≤ (-1) * ((x k : ℝ) / (t : ℝ) - (p₀ : ℝ)) by linarith)
  have hcoord (k : Fin n) : P.map (fun x : Fin n → ℕ ↦ x k) = ProbabilityTheory.binomial t p₀ := by
    dsimp only [P]
    rw [iidMarginalMeasure_def]
    simp_rw [marginalMeasure_dirac t p₀]
    exact (measurePreserving_eval (fun _ : Fin n ↦ ProbabilityTheory.binomial t p₀) k).map_eq
  have hterm (k : Fin n) : P.real (A_pos k ∪ A_neg k) ≤ α / (n : ℝ) := by
    have h1 : P.real (A_pos k) ≤ Real.exp (-2 * (t : ℝ) * δ ^ 2) := by
      have hm : P.real (A_pos k) =
          (ProbabilityTheory.binomial t p₀).real
            {m : ℕ | δ ≤ 1 * ((m : ℝ) / (t : ℝ) - (p₀ : ℝ))} := by
        rw [← hcoord k, measureReal_def, measureReal_def,
          Measure.map_apply Measurable.of_discrete (Set.to_countable _).measurableSet]
        rfl
      exact hm ▸ binomial_subgaussian_tail ht p₀ (Or.inl rfl) hδ_nn
    have h2 : P.real (A_neg k) ≤ Real.exp (-2 * (t : ℝ) * δ ^ 2) := by
      have hm : P.real (A_neg k) =
          (ProbabilityTheory.binomial t p₀).real
            {m : ℕ | δ ≤ (-1) * ((m : ℝ) / (t : ℝ) - (p₀ : ℝ))} := by
        rw [← hcoord k, measureReal_def, measureReal_def,
          Measure.map_apply Measurable.of_discrete (Set.to_countable _).measurableSet]
        rfl
      exact hm ▸ binomial_subgaussian_tail ht p₀ (Or.inr rfl) hδ_nn
    exact (measureReal_union_le _ _).trans ((add_le_add h1 h2).trans (by
      rw [hexp_δ]; exact (by ring : α / (2 * (n : ℝ)) + α / (2 * (n : ℝ)) = α / (n : ℝ)).le))
  have hunion : P.real (⋃ k : Fin n, A_pos k ∪ A_neg k) ≤
      ∑ k : Fin n, P.real (A_pos k ∪ A_neg k) := by
    have hle := ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr fun k _ ↦ measure_ne_top P _)
      ((measure_iUnion_le (fun k : Fin n ↦ A_pos k ∪ A_neg k)).trans_eq (tsum_fintype _))
    rw [ENNReal.toReal_sum fun _ _ ↦ measure_ne_top P _] at hle
    exact hle
  calc P.real {x | rangeTest n t α x = true}
      ≤ P.real (⋃ k : Fin n, A_pos k ∪ A_neg k) := measureReal_mono hsub
    _ ≤ ∑ k : Fin n, P.real (A_pos k ∪ A_neg k) := hunion
    _ ≤ ∑ _k : Fin n, α / (n : ℝ) := Finset.sum_le_sum fun k _ ↦ hterm k
    _ = α := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [hn_pos.ne']

private lemma iidMarginalMeasure_real_eq_integral_condKernelProb' (n t : ℕ) (π : MixingDist)
    (A : Set (Fin n → ℕ)) :
    (iidMarginalMeasure n t π).real A =
      ∫ p : Fin n → unitInterval, (condKernelProb n t p).real A
        ∂(Measure.pi fun _ : Fin n ↦ (π : Measure unitInterval)) := by
  classical
  let μn := Measure.pi fun _ : Fin n ↦ (π : Measure unitInterval)
  let S_A : Finset (Fin n → ℕ) :=
    (Fintype.piFinset fun _ : Fin n ↦ Finset.Iic t).filter (· ∈ A)
  have hsplit (P : Measure (Fin n → ℕ)) [IsProbabilityMeasure P]
      (hP : ∀ᵐ x ∂P, ∀ i, x i ≤ t) : P.real A = ∑ x ∈ S_A, P.real {x} := by
    have heq : A =ᵐ[P] (S_A : Set (Fin n → ℕ)) := by
      filter_upwards [hP] with x hx; simp [S_A, Finset.mem_Iic, hx]
    have hfin : P (S_A : Set (Fin n → ℕ)) = ∑ x ∈ S_A, P {x} := by
      rw [show (S_A : Set (Fin n → ℕ)) = ⋃ x ∈ S_A, {x} from by ext; simp]
      exact measure_biUnion_finset (fun _ _ _ _ hne ↦ Set.disjoint_singleton.mpr hne)
        fun _ _ ↦ measurableSet_singleton _
    rw [measureReal_def, measure_congr heq, hfin, ENNReal.toReal_sum fun _ _ ↦ measure_ne_top P _]
    rfl
  have hpi : (iidMarginalMeasure n t π).real A =
      ∑ x ∈ S_A, ∏ i : Fin n, expectedFingerprint t π (x i) := by
    rw [hsplit _ (ae_all_iff.mpr fun i ↦ ae_le_iidMarginalMeasure n t π i)]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [iidMarginalMeasure_def, measureReal_def, Measure.pi_singleton, ENNReal.toReal_prod]
    exact Finset.prod_congr rfl fun i _ ↦ by rw [← measureReal_def, marginalMeasure_real_singleton]
  have hcond (p : Fin n → unitInterval) : (condKernelProb n t p).real A =
      ∑ x ∈ S_A, ∏ i : Fin n, bernsteinBasis t (x i) (p i : ℝ) := by
    have : IsProbabilityMeasure (condKernelProb n t p) := by rw [condKernelProb_def]; infer_instance
    have hae_bin (i : Fin n) : ∀ᵐ y ∂(ProbabilityTheory.binomial t (p i)), y ≤ t :=
      marginalMeasure_dirac t (p i) ▸ ae_le_marginalMeasure t (diracMixing (p i))
    rw [hsplit _ (ae_all_iff.mpr fun i ↦ ae_of_ae_map (measurable_pi_apply i).aemeasurable
      ((condKernelProb_def n t p ▸ (measurePreserving_eval (fun j ↦ ProbabilityTheory.binomial t
        (p j)) i).map_eq).symm ▸ hae_bin i))]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [condKernelProb_def, measureReal_def, Measure.pi_singleton, ENNReal.toReal_prod]
    exact Finset.prod_congr rfl fun i _ ↦ by
      rw [← measureReal_def, ← marginalMeasure_dirac, marginalMeasure_real_singleton,
        expectedFingerprint_dirac]
  have hint (x : Fin n → ℕ) :
      Integrable (fun p : Fin n → unitInterval ↦ ∏ i : Fin n, bernsteinBasis t (x i) (p i : ℝ))
        μn :=
    Integrable.fin_nat_prod fun i ↦ integrable_continuous_mixing π
      ((bernsteinPolynomial ℝ t (x i)).continuous.comp continuous_subtype_val)
  simp_rw [hcond]
  rw [hpi, integral_finsetSum S_A fun x _ ↦ hint x]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [integral_fin_nat_prod_eq_prod (μ := fun _ : Fin n ↦ (π : Measure unitInterval))
    fun i q ↦ bernsteinBasis t (x i) (q : ℝ)]
  simp_rw [expectedFingerprint_def]

private lemma mixing_tail_prob_ge {π : MixingDist} {ε : ℝ} (hε : 0 ≤ ε)
    (hw1 : ε ≤ w1DistToSet π pointMassSet) :
    let m₀ := unitMoment π 1
    ε / 4 ≤ (π : Measure unitInterval).real {p : unitInterval | m₀ + ε / 4 ≤ (p : ℝ)} ∧
      ε / 4 ≤ (π : Measure unitInterval).real {p : unitInterval | (p : ℝ) ≤ m₀ - ε / 4} := by
  intro m₀
  let pos : unitInterval → ℝ := fun p ↦ max ((p : ℝ) - m₀) 0
  let neg : unitInterval → ℝ := fun p ↦ max (m₀ - (p : ℝ)) 0
  have hpos_int : Integrable pos (π : Measure unitInterval) :=
    integrable_continuous_mixing π ((continuous_subtype_val.sub continuous_const).max
      continuous_const)
  have hneg_int : Integrable neg (π : Measure unitInterval) :=
    integrable_continuous_mixing π ((continuous_const.sub continuous_subtype_val).max
      continuous_const)
  have hsub_pt : ∀ p : unitInterval, pos p - neg p = (p : ℝ) - m₀ := fun p ↦ by
    dsimp only [pos, neg]
    rcases le_total (p : ℝ) m₀ with h | h
    · rw [max_eq_right (sub_nonpos.mpr h), max_eq_left (sub_nonneg.mpr h)]; ring
    · rw [max_eq_left (sub_nonneg.mpr h), max_eq_right (sub_nonpos.mpr h)]; ring
  have hadd_pt : ∀ p : unitInterval, pos p + neg p = |(p : ℝ) - m₀| := fun p ↦ by
    dsimp only [pos, neg]
    rcases le_total (p : ℝ) m₀ with h | h
    · rw [max_eq_right (sub_nonpos.mpr h), max_eq_left (sub_nonneg.mpr h),
        abs_of_nonpos (sub_nonpos.mpr h)]; ring
    · rw [max_eq_left (sub_nonneg.mpr h), max_eq_right (sub_nonpos.mpr h),
        abs_of_nonneg (sub_nonneg.mpr h)]; ring
  have hdiff0 : ∫ p, pos p ∂(π : Measure unitInterval) -
      ∫ p, neg p ∂(π : Measure unitInterval) = 0 := by
    rw [← integral_sub hpos_int hneg_int]
    simp_rw [hsub_pt]
    rw [integral_sub (integrable_continuous_mixing π continuous_subtype_val) (integrable_const _),
      integral_const, probReal_univ, one_smul,
      show ∫ p : unitInterval, (p : ℝ) ∂(π : Measure unitInterval) = m₀ from by
        simp only [m₀, unitMoment_def, pow_one],
      sub_self]
  have hsum_ge : ε ≤ ∫ p, pos p ∂(π : Measure unitInterval) +
      ∫ p, neg p ∂(π : Measure unitInterval) := by
    rw [← integral_add hpos_int hneg_int]
    simp_rw [hadd_pt]
    dsimp only [m₀]
    simp_rw [← meanPoint_coe π]
    rw [← w1Dist_dirac_eq π (meanPoint π)]
    exact hw1.trans (w1DistToSet_pointMassSet_le π (meanPoint π))
  have hpos_ge : ε / 2 ≤ ∫ p, pos p ∂(π : Measure unitInterval) := by linarith
  have hneg_ge : ε / 2 ≤ ∫ p, neg p ∂(π : Measure unitInterval) := by linarith
  have hm₀_nn : 0 ≤ m₀ := unitMoment_nonneg π 1
  have hm₀_le1 : m₀ ≤ 1 := unitMoment_le_one π 1
  let A_pos : Set unitInterval := {p | m₀ + ε / 4 ≤ (p : ℝ)}
  let A_neg : Set unitInterval := {p | (p : ℝ) ≤ m₀ - ε / 4}
  have hA_pos_m : MeasurableSet A_pos :=
    (isClosed_le continuous_const continuous_subtype_val).measurableSet
  have hA_neg_m : MeasurableSet A_neg :=
    (isClosed_le continuous_subtype_val continuous_const).measurableSet
  have hI_pos : ∫ p, pos p ∂(π : Measure unitInterval) ≤
      (π : Measure unitInterval).real A_pos + ε / 4 := by
    rw [← integral_add_compl hA_pos_m hpos_int]
    have h1 : ∫ p in A_pos, pos p ∂(π : Measure unitInterval) ≤
        (π : Measure unitInterval).real A_pos :=
      (setIntegral_mono_on hpos_int.integrableOn (integrableOn_const (C := (1 : ℝ))) hA_pos_m
        fun p _ ↦ by dsimp only [pos]; exact max_le (by linarith [p.2.2, hm₀_nn]) zero_le_one
        ).trans_eq (by rw [setIntegral_const, smul_eq_mul, mul_one])
    have h2 : ∫ p in A_posᶜ, pos p ∂(π : Measure unitInterval) ≤ ε / 4 :=
      ((setIntegral_mono_on hpos_int.integrableOn (integrableOn_const (C := ε / 4)) hA_pos_m.compl
        fun p hp ↦ by
          simp only [A_pos, Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hp
          exact max_le (by linarith) (by positivity)).trans_eq
        (by rw [setIntegral_const, smul_eq_mul, mul_comm])).trans
        (mul_le_of_le_one_right (by positivity) measureReal_le_one)
    linarith
  have hI_neg : ∫ p, neg p ∂(π : Measure unitInterval) ≤
      (π : Measure unitInterval).real A_neg + ε / 4 := by
    rw [← integral_add_compl hA_neg_m hneg_int]
    have h1 : ∫ p in A_neg, neg p ∂(π : Measure unitInterval) ≤
        (π : Measure unitInterval).real A_neg :=
      (setIntegral_mono_on hneg_int.integrableOn (integrableOn_const (C := (1 : ℝ))) hA_neg_m
        fun p _ ↦ by dsimp only [neg]; exact max_le (by linarith [p.2.1, hm₀_le1]) zero_le_one
        ).trans_eq (by rw [setIntegral_const, smul_eq_mul, mul_one])
    have h2 : ∫ p in A_negᶜ, neg p ∂(π : Measure unitInterval) ≤ ε / 4 :=
      ((setIntegral_mono_on hneg_int.integrableOn (integrableOn_const (C := ε / 4)) hA_neg_m.compl
        fun p hp ↦ by
          simp only [A_neg, Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hp
          exact max_le (by linarith) (by positivity)).trans_eq
        (by rw [setIntegral_const, smul_eq_mul, mul_comm])).trans
        (mul_le_of_le_one_right (by positivity) measureReal_le_one)
    linarith
  exact ⟨by linarith, by linarith⟩

/-- Separation upper bound for `rangeTest`: for `0 < α < 1` and `0 < β`, `rangeTest` achieves
Type II error `≤ β` at separation `ε ≥ C * (1 / n + √(log(2n / α) / t))` for all `n ≥ 1`, `t ≥ 1`.
-/
theorem rangeTest_risk {α β : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) (hβ : 0 < β) :
    ∃ C > 0, ∀ n : ℕ, 1 ≤ n → ∀ t : ℕ, 1 ≤ t →
      ∀ ε ≥ C * (1 / (n : ℝ) + Real.sqrt (Real.log (2 * (n : ℝ) / α) / (t : ℝ))),
        compositeRisk n t (rangeTest n t α) pointMassSet ε ≤ β := by
  let β' : ℝ := min β (1 / 2)
  have hβ'₀ : 0 < β' := lt_min hβ (by norm_num)
  have hβ'_le : β' ≤ β := min_le_left _ _
  have h4β_gt1 : 1 < 4 / β' := (one_lt_div hβ'₀).mpr (by linarith [min_le_right β (1 / 2)])
  have hLβ_pos : 0 < Real.log (4 / β') := Real.log_pos h4β_gt1
  have hL2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let C : ℝ := max (4 * Real.log (4 / β'))
    (max (4 * Real.sqrt 2) (Real.sqrt (32 * Real.log (4 / β') / Real.log 2)))
  have hC_pos : 0 < C := (mul_pos (by norm_num) hLβ_pos).trans_le (le_max_left _ _)
  refine ⟨C, hC_pos, fun n hn t ht ε hε ↦ compositeRisk_le_of_forall hβ.le fun π hπ ↦ ?_⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr (by omega)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h2nα_ge2 : 2 ≤ 2 * (n : ℝ) / α := by
    rw [le_div_iff₀ hα₀]; nlinarith [hn1, hα₁]
  have hlog_ge2 : Real.log 2 ≤ Real.log (2 * (n : ℝ) / α) :=
    Real.log_le_log (by norm_num) h2nα_ge2
  have hlog_pos : 0 < Real.log (2 * (n : ℝ) / α) := hL2_pos.trans_le hlog_ge2
  have hε_pos : 0 < ε := lt_of_lt_of_le (by positivity) hε
  let m₀ : ℝ := unitMoment π 1
  let A_pos : Set unitInterval := {p | m₀ + ε / 4 ≤ (p : ℝ)}
  let A_neg : Set unitInterval := {p | (p : ℝ) ≤ m₀ - ε / 4}
  have hA_pos_m : MeasurableSet A_pos :=
    (isClosed_le continuous_const continuous_subtype_val).measurableSet
  have hA_neg_m : MeasurableSet A_neg :=
    (isClosed_le continuous_subtype_val continuous_const).measurableSet
  obtain ⟨hp_pos, hp_neg⟩ := mixing_tail_prob_ge hε_pos.le hπ
  let μn := Measure.pi fun _ : Fin n ↦ (π : Measure unitInterval)
  let E_pos : Set (Fin n → unitInterval) := {p | ∀ i : Fin n, p i ∉ A_pos}
  let E_neg : Set (Fin n → unitInterval) := {p | ∀ i : Fin n, p i ∉ A_neg}
  have hE_pos_eq : E_pos = Set.univ.pi fun _ : Fin n ↦ A_posᶜ := by ext p; simp [E_pos]
  have hE_neg_eq : E_neg = Set.univ.pi fun _ : Fin n ↦ A_negᶜ := by ext p; simp [E_neg]
  have hE_pos_m : MeasurableSet E_pos :=
    hE_pos_eq ▸ MeasurableSet.univ_pi fun _ ↦ hA_pos_m.compl
  have hE_neg_m : MeasurableSet E_neg :=
    hE_neg_eq ▸ MeasurableSet.univ_pi fun _ ↦ hA_neg_m.compl
  have hnε_ge : 4 * Real.log (4 / β') ≤ (n : ℝ) * ε := by
    have h1 : 4 * Real.log (4 / β') * (1 / (n : ℝ)) ≤ ε :=
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)).trans
        ((mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (Real.sqrt_nonneg _))
          hC_pos.le).trans hε)
    have h2 := mul_le_mul_of_nonneg_left h1 hn_pos.le
    rw [mul_comm (n : ℝ), mul_assoc, one_div_mul_cancel hn_pos.ne', mul_one] at h2
    linarith
  have hbad_bound (S : Set unitInterval) (hS_m : MeasurableSet S)
      (hS : ε / 4 ≤ (π : Measure unitInterval).real S) :
      ((π : Measure unitInterval).real Sᶜ) ^ n ≤ β' / 4 := by
    have hcompl : (π : Measure unitInterval).real Sᶜ = 1 - (π : Measure unitInterval).real S :=
      probReal_compl_eq_one_sub hS_m
    have h1 : (π : Measure unitInterval).real Sᶜ ≤ Real.exp (-ε / 4) := by
      have := Real.add_one_le_exp (-ε / 4)
      linarith
    have hpow : ((π : Measure unitInterval).real Sᶜ) ^ n ≤ Real.exp (-(n : ℝ) * ε / 4) :=
      (pow_le_pow_left₀ measureReal_nonneg h1 n).trans_eq
        (by rw [← Real.exp_nat_mul]; congr 1; ring)
    have hexp : Real.exp (-(n : ℝ) * ε / 4) ≤ β' / 4 := by
      calc Real.exp (-(n : ℝ) * ε / 4)
          ≤ Real.exp (-Real.log (4 / β')) := Real.exp_le_exp.mpr (by linarith)
        _ = β' / 4 := by rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]
    exact hpow.trans hexp
  have hE_pos_le : μn.real E_pos ≤ β' / 4 := by
    have heq : μn.real E_pos = ((π : Measure unitInterval).real A_posᶜ) ^ n := by
      rw [measureReal_def, hE_pos_eq, Measure.pi_pi, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin, ENNReal.toReal_pow]
      rfl
    exact heq ▸ hbad_bound A_pos hA_pos_m hp_pos
  have hE_neg_le : μn.real E_neg ≤ β' / 4 := by
    have heq : μn.real E_neg = ((π : Measure unitInterval).real A_negᶜ) ^ n := by
      rw [measureReal_def, hE_neg_eq, Measure.pi_pi, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin, ENNReal.toReal_pow]
      rfl
    exact heq ▸ hbad_bound A_neg hA_neg_m hp_neg
  let G : Set (Fin n → unitInterval) := (E_pos ∪ E_neg)ᶜ
  have hG_m : MeasurableSet G := (hE_pos_m.union hE_neg_m).compl
  have hGc_le : μn.real Gᶜ ≤ β' / 2 := by
    rw [compl_compl]
    exact (measureReal_union_le E_pos E_neg).trans (by linarith)
  have hτ_le : rangeTestThreshold n t α ≤ ε / 4 := by
    have hC42 : 4 * Real.sqrt 2 ≤ C := (le_max_left _ _).trans (le_max_right _ _)
    have hmul : 4 * Real.sqrt 2 * Real.sqrt (Real.log (2 * (n : ℝ) / α) / (t : ℝ)) ≤ ε :=
      (mul_le_mul_of_nonneg_right hC42 (Real.sqrt_nonneg _)).trans
        ((mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) hC_pos.le).trans hε)
    have hτ_eq : rangeTestThreshold n t α =
        Real.sqrt 2 * Real.sqrt (Real.log (2 * (n : ℝ) / α) / (t : ℝ)) := by
      rw [rangeTestThreshold_def, mul_div_assoc, Real.sqrt_mul (by norm_num)]
    linarith
  have htε_le : Real.exp (-(t : ℝ) * ε ^ 2 / 32) ≤ β' / 4 := by
    have hC_log : Real.sqrt (32 * Real.log (4 / β') / Real.log 2) ≤ C :=
      (le_max_right _ _).trans (le_max_right _ _)
    have hε_rt : Real.sqrt (32 * Real.log (4 / β') / Real.log 2) *
        Real.sqrt (Real.log (2 * (n : ℝ) / α) / (t : ℝ)) ≤ ε :=
      (mul_le_mul_of_nonneg_right hC_log (Real.sqrt_nonneg _)).trans
        ((mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) hC_pos.le).trans hε)
    have hsq := pow_le_pow_left₀ (by positivity) hε_rt 2
    rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)] at hsq
    have hge : 32 * Real.log (4 / β') ≤ (t : ℝ) * ε ^ 2 := by
      have h1 : 32 * Real.log (4 / β') / (t : ℝ) ≤
          (32 * Real.log (4 / β') / Real.log 2) * (Real.log (2 * (n : ℝ) / α) / (t : ℝ)) := by
        rw [show (32 * Real.log (4 / β') / Real.log 2) * (Real.log (2 * (n : ℝ) / α) / (t : ℝ)) =
            (32 * Real.log (4 / β') / (t : ℝ)) * (Real.log (2 * (n : ℝ) / α) / Real.log 2) by
              ring]
        exact le_mul_of_one_le_right (by positivity) ((one_le_div hL2_pos).mpr hlog_ge2)
      exact (div_le_iff₀' ht_pos).mp (h1.trans hsq)
    calc Real.exp (-(t : ℝ) * ε ^ 2 / 32)
        ≤ Real.exp (-Real.log (4 / β')) := Real.exp_le_exp.mpr (by linarith)
      _ = β' / 4 := by rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]
  let A : Set (Fin n → ℕ) := {x | rangeTest n t α x = false}
  let φ : (Fin n → unitInterval) → ℝ := fun p ↦ (condKernelProb n t p).real A
  have hgood : ∀ p ∈ G, φ p ≤ β' / 2 := fun p hp ↦ by
    simp only [G, Set.mem_compl_iff, Set.mem_union, not_or, E_pos, E_neg] at hp
    have hp1 : ¬ (∀ i : Fin n, p i ∉ A_pos) := hp.1
    have hp2 : ¬ (∀ i : Fin n, p i ∉ A_neg) := hp.2
    push Not at hp1 hp2
    obtain ⟨i_pos, hi_pos⟩ := hp1
    obtain ⟨i_neg, hi_neg⟩ := hp2
    have hi_pos' : m₀ + ε / 4 ≤ (p i_pos : ℝ) := hi_pos
    have hi_neg' : (p i_neg : ℝ) ≤ m₀ - ε / 4 := hi_neg
    have : IsProbabilityMeasure (condKernelProb n t p) := by rw [condKernelProb_def]; infer_instance
    let T_pos : Set (Fin n → ℕ) :=
      {x | ε / 8 ≤ (-1) * ((x i_pos : ℝ) / (t : ℝ) - (p i_pos : ℝ))}
    let T_neg : Set (Fin n → ℕ) :=
      {x | ε / 8 ≤ 1 * ((x i_neg : ℝ) / (t : ℝ) - (p i_neg : ℝ))}
    have hA_sub : A ⊆ T_pos ∪ T_neg := fun x hx ↦ by
      change rangeTest n t α x = false at hx
      rw [rangeTest_def, decide_eq_false_iff_not, not_lt] at hx
      by_contra hnot
      have h1 : ¬ (ε / 8 ≤ (-1) * ((x i_pos : ℝ) / (t : ℝ) - (p i_pos : ℝ))) :=
        fun h ↦ hnot (Or.inl h)
      have h2 : ¬ (ε / 8 ≤ 1 * ((x i_neg : ℝ) / (t : ℝ) - (p i_neg : ℝ))) :=
        fun h ↦ hnot (Or.inr h)
      push Not at h1 h2
      have hsr := sub_le_sampleRange (t := t) hn x i_neg i_pos
      linarith
    have hcoord (i : Fin n) :
        (condKernelProb n t p).map (fun x : Fin n → ℕ ↦ x i) = ProbabilityTheory.binomial t (p i) :=
      condKernelProb_def n t p ▸
        (measurePreserving_eval (fun j : Fin n ↦ ProbabilityTheory.binomial t (p j)) i).map_eq
    have hT_pos : (condKernelProb n t p).real T_pos ≤ β' / 4 := by
      have hm : (condKernelProb n t p).real T_pos =
          (ProbabilityTheory.binomial t (p i_pos)).real
            {m : ℕ | ε / 8 ≤ (-1) * ((m : ℝ) / (t : ℝ) - (p i_pos : ℝ))} := by
        rw [← hcoord i_pos, measureReal_def, measureReal_def,
          Measure.map_apply Measurable.of_discrete (Set.to_countable _).measurableSet]
        rfl
      exact hm ▸ (binomial_subgaussian_tail ht (p i_pos) (Or.inr rfl) (by positivity)).trans
        ((by ring_nf : Real.exp (-2 * (t : ℝ) * (ε / 8) ^ 2) =
          Real.exp (-(t : ℝ) * ε ^ 2 / 32)) ▸ htε_le)
    have hT_neg : (condKernelProb n t p).real T_neg ≤ β' / 4 := by
      have hm : (condKernelProb n t p).real T_neg =
          (ProbabilityTheory.binomial t (p i_neg)).real
            {m : ℕ | ε / 8 ≤ 1 * ((m : ℝ) / (t : ℝ) - (p i_neg : ℝ))} := by
        rw [← hcoord i_neg, measureReal_def, measureReal_def,
          Measure.map_apply Measurable.of_discrete (Set.to_countable _).measurableSet]
        rfl
      exact hm ▸ (binomial_subgaussian_tail ht (p i_neg) (Or.inl rfl) (by positivity)).trans
        ((by ring_nf : Real.exp (-2 * (t : ℝ) * (ε / 8) ^ 2) =
          Real.exp (-(t : ℝ) * ε ^ 2 / 32)) ▸ htε_le)
    exact ((measureReal_mono hA_sub).trans (measureReal_union_le T_pos T_neg)).trans
      (by linarith)
  have hφ_bd : ∀ p, |φ p| ≤ 1 := fun p ↦ by
    have : IsProbabilityMeasure (condKernelProb n t p) := by rw [condKernelProb_def]; infer_instance
    rw [abs_of_nonneg measureReal_nonneg]; exact measureReal_le_one
  have hφ_int : Integrable φ μn := by
    let S_A : Finset (Fin n → ℕ) :=
      (Fintype.piFinset fun _ : Fin n ↦ Finset.Iic t).filter (· ∈ A)
    have hcond (p : Fin n → unitInterval) : φ p =
        ∑ x ∈ S_A, ∏ i : Fin n, bernsteinBasis t (x i) (p i : ℝ) := by
      have : IsProbabilityMeasure (condKernelProb n t p) := by
        rw [condKernelProb_def]; infer_instance
      have hae_bin (i : Fin n) : ∀ᵐ y ∂(ProbabilityTheory.binomial t (p i)), y ≤ t :=
        marginalMeasure_dirac t (p i) ▸ ae_le_marginalMeasure t (diracMixing (p i))
      have heq : A =ᵐ[condKernelProb n t p] (S_A : Set (Fin n → ℕ)) := by
        filter_upwards [ae_all_iff.mpr fun i ↦ ae_of_ae_map (measurable_pi_apply i).aemeasurable
          ((condKernelProb_def n t p ▸ (measurePreserving_eval (fun j ↦ ProbabilityTheory.binomial t
            (p j)) i).map_eq).symm ▸ hae_bin i)] with x hx
        simp [S_A, Finset.mem_Iic, hx]
      have hfin : condKernelProb n t p (S_A : Set (Fin n → ℕ)) =
          ∑ x ∈ S_A, condKernelProb n t p {x} := by
        rw [show (S_A : Set (Fin n → ℕ)) = ⋃ x ∈ S_A, {x} from by ext; simp]
        exact measure_biUnion_finset (fun _ _ _ _ hne ↦ Set.disjoint_singleton.mpr hne)
          fun _ _ ↦ measurableSet_singleton _
      rw [show φ p = (condKernelProb n t p).real A from rfl, measureReal_def, measure_congr heq,
        hfin, ENNReal.toReal_sum fun _ _ ↦ measure_ne_top _ _]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [condKernelProb_def, Measure.pi_singleton, ENNReal.toReal_prod]
      exact Finset.prod_congr rfl fun i _ ↦ by
        rw [← measureReal_def, ← marginalMeasure_dirac, marginalMeasure_real_singleton,
          expectedFingerprint_dirac]
    rw [show φ = fun p ↦ ∑ x ∈ S_A, ∏ i : Fin n, bernsteinBasis t (x i) (p i : ℝ) from
      funext hcond]
    classical
    induction S_A using Finset.induction with
    | empty => simp only [Finset.sum_empty]; exact integrable_zero _ _ _
    | insert x s hx ih =>
      simp only [Finset.sum_insert hx]
      exact (Integrable.fin_nat_prod fun i ↦ integrable_continuous_mixing π
        ((bernsteinPolynomial ℝ t (x i)).continuous.comp continuous_subtype_val)).add ih
  have hG_int : ∫ p in G, φ p ∂μn ≤ (β' / 2) * μn.real G :=
    (setIntegral_mono_on hφ_int.integrableOn (integrableOn_const (C := β' / 2)) hG_m hgood
      ).trans_eq (by rw [setIntegral_const, smul_eq_mul, mul_comm])
  have hGc_int : ∫ p in Gᶜ, φ p ∂μn ≤ μn.real Gᶜ :=
    (setIntegral_mono_on hφ_int.integrableOn (integrableOn_const (C := (1 : ℝ))) hG_m.compl
      fun p _ ↦ (le_abs_self (φ p)).trans (hφ_bd p)).trans_eq
      (by rw [setIntegral_const, smul_eq_mul, mul_one])
  exact (((iidMarginalMeasure_real_eq_integral_condKernelProb' n t π A).trans
    (integral_add_compl hG_m hφ_int).symm ▸ add_le_add hG_int hGc_int).trans
    (add_le_add (mul_le_mul_of_nonneg_left measureReal_le_one (by positivity)) hGc_le)).trans
    (by linarith only [hβ'_le])

/-- Counterexample refuting eq. `(1816)` (`n^{-1/2}` lower bound in
`\label{lemma:global_minimax_rates_homogeneity}`) for large `t`: for every `0 < α < 1`, `0 < β`
with `α + β < 1`, and every `c > 0`, there exist `n ≥ 1` and `t ≥ 2` such that the composite
critical separation is strictly smaller than `c * max (1 / √n) (1 / (√t * n^{1/4}))`. -/
theorem rangeTest_disproves_n_inv_sqrt_rate :
    ∀ α β c : ℝ, 0 < α → α < 1 → 0 < β → α + β < 1 → 0 < c →
      ∃ n t : ℕ, 1 ≤ n ∧ 2 ≤ t ∧
        compositeCriticalSeparation n t α β pointMassSet <
          c * max (1 / Real.sqrt n) (1 / (Real.sqrt t * (n : ℝ) ^ ((1 : ℝ) / 4))) := by
  intro α β c hα₀ hα₁ hβ hαβ hc
  obtain ⟨C, hC_pos, hr⟩ := rangeTest_risk hα₀ hα₁ hβ
  obtain ⟨n, hn_gt⟩ := exists_nat_gt (max (1 : ℝ) ((2 * C / c) ^ 2))
  have hn1 : 1 ≤ n := by
    have h1 : (1 : ℝ) < n := (le_max_left _ _).trans_lt hn_gt
    exact_mod_cast h1.le
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hsqrt_n_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  have h2C_lt : 2 * C / c < Real.sqrt n := by
    have hsq : (2 * C / c) ^ 2 < Real.sqrt n ^ 2 :=
      ((le_max_right _ _).trans_lt hn_gt).trans_eq (Real.sq_sqrt hn_pos.le).symm
    exact lt_of_pow_lt_pow_left₀ 2 hsqrt_n_pos.le hsq
  have hterm1 : C * (1 / (n : ℝ)) < c / (2 * Real.sqrt n) := by
    have h1 : 2 * C < c * Real.sqrt n := by linarith [(div_lt_iff₀ hc).mp h2C_lt]
    have h2 : C < (c / 2) * Real.sqrt n := by linarith
    have h3 : C * (1 / (n : ℝ)) = C / (Real.sqrt n * Real.sqrt n) := by
      rw [Real.mul_self_sqrt hn_pos.le, mul_one_div]
    rw [h3, div_lt_div_iff₀ (mul_pos hsqrt_n_pos hsqrt_n_pos) (by positivity)]
    nlinarith [hsqrt_n_pos]
  let L : ℝ := Real.log (2 * (n : ℝ) / α)
  have h2nα_ge2 : 2 ≤ 2 * (n : ℝ) / α := by
    rw [le_div_iff₀ hα₀]
    have hn1' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
    nlinarith
  have hL_pos : 0 < L := Real.log_pos (by linarith)
  let r : ℝ := c / (2 * C * Real.sqrt n)
  have hr_pos : 0 < r := by positivity
  obtain ⟨t, ht_gt⟩ := exists_nat_gt (max (2 : ℝ) (L / r ^ 2))
  have ht2 : 2 ≤ t := by
    have h2 : (2 : ℝ) < t := (le_max_left _ _).trans_lt ht_gt
    exact_mod_cast h2.le
  have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr (by omega)
  have hterm2 : C * Real.sqrt (L / (t : ℝ)) < c / (2 * Real.sqrt n) := by
    have hLt : L / (t : ℝ) < r ^ 2 := by
      rw [div_lt_iff₀ ht_pos]
      have h1 : L / r ^ 2 < (t : ℝ) := (le_max_right _ _).trans_lt ht_gt
      have h2 := (div_lt_iff₀ (sq_pos_of_pos hr_pos)).mp h1
      linarith
    have hsqrt_t : Real.sqrt (L / (t : ℝ)) < r :=
      (Real.sqrt_lt_sqrt (by positivity) hLt).trans_eq (Real.sqrt_sq hr_pos.le)
    calc C * Real.sqrt (L / (t : ℝ))
        < C * r := mul_lt_mul_of_pos_left hsqrt_t hC_pos
      _ = c / (2 * Real.sqrt n) := by dsimp only [r]; field_simp [hC_pos.ne', hsqrt_n_pos.ne']
  let ε₀ : ℝ := C * (1 / (n : ℝ) + Real.sqrt (L / (t : ℝ)))
  have hval : ValidTest n t pointMassSet α (rangeTest n t α) :=
    rangeTest_valid hn1 (by omega) hα₀ hα₁
  have hrisk : compositeRisk n t (rangeTest n t α) pointMassSet ε₀ ≤ β :=
    hr n hn1 t (by omega) ε₀ le_rfl
  have hsep_le : compositeCriticalSeparation n t α β pointMassSet ≤ ε₀ :=
    compositeCriticalSeparation_le_of_validTest hα₀.le hαβ
      ⟨diracMixing 0, mem_pointMassSet_dirac 0⟩ hval hrisk
  have hε₀_lt : ε₀ < c * (1 / Real.sqrt n) := by
    calc ε₀ = C * (1 / (n : ℝ)) + C * Real.sqrt (L / (t : ℝ)) := by dsimp only [ε₀]; ring
      _ < c / (2 * Real.sqrt n) + c / (2 * Real.sqrt n) := add_lt_add hterm1 hterm2
      _ = c * (1 / Real.sqrt n) := by ring
  exact ⟨n, t, hn1, ht2, hsep_le.trans_lt (hε₀_lt.trans_le
    (mul_le_mul_of_nonneg_left (le_max_left _ _) hc.le))⟩

private lemma max_inv_sqrt_le_of_le_mul_sqrt {n t : ℕ} (hn : 1 ≤ n) (ht : 1 ≤ t) {K : ℝ}
    (hK : 0 < K) (ht_le : (t : ℝ) ≤ K * Real.sqrt n) :
    max (1 / Real.sqrt n) (1 / (Real.sqrt t * (n : ℝ) ^ ((1 : ℝ) / 4))) ≤
      max (Real.sqrt K) 1 / (Real.sqrt t * (n : ℝ) ^ ((1 : ℝ) / 4)) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr (by omega)
  let D : ℝ := Real.sqrt t * (n : ℝ) ^ ((1 : ℝ) / 4)
  have hD_pos : 0 < D := mul_pos (Real.sqrt_pos.mpr ht_pos) (Real.rpow_pos_of_pos hn_pos _)
  have hD_sq : D ^ 2 = (t : ℝ) * Real.sqrt n := by
    have hn4 : ((n : ℝ) ^ ((1 : ℝ) / 4)) ^ 2 = Real.sqrt n := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hn_pos.le, Real.sqrt_eq_rpow]; norm_num
    rw [mul_pow, Real.sq_sqrt ht_pos.le, hn4]
  have h1_le : 1 / Real.sqrt n ≤ Real.sqrt K / D := by
    have hsq : (1 / Real.sqrt n) ^ 2 ≤ (Real.sqrt K / D) ^ 2 := by
      rw [div_pow, one_pow, Real.sq_sqrt hn_pos.le, div_pow, Real.sq_sqrt hK.le, hD_sq,
        div_le_div_iff₀ hn_pos (mul_pos ht_pos (Real.sqrt_pos.mpr hn_pos)), one_mul]
      have hmul := mul_le_mul_of_nonneg_right ht_le (Real.sqrt_nonneg n)
      rwa [mul_assoc, Real.mul_self_sqrt hn_pos.le] at hmul
    exact le_of_sq_le_sq hsq (by positivity)
  have h2_le : 1 / D ≤ max (Real.sqrt K) 1 / D :=
    div_le_div_of_nonneg_right (le_max_right _ _) hD_pos.le
  exact max_le (h1_le.trans (div_le_div_of_nonneg_right (le_max_left _ _) hD_pos.le)) h2_le

/-- Restricted minimax optimality of the conservative oracle test `oracleTest` in the regime
`(t : ℝ) ≤ K * Real.sqrt n` (`\label{lemma:rates_oracle_test}`, line 549). -/
theorem rates_oracle_test {α β K : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) (hβ : 0 < β)
    (hαβ : α + β < 1) (hK : 0 < K) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ n : ℕ, 2 ≤ n → ∀ t : ℕ, 2 ≤ t →
      (t : ℝ) ≤ K * Real.sqrt n →
      ValidTest n t pointMassSet α (oracleTest n t α) ∧
      (∀ ε ≥ c₂ / (Real.sqrt t * (n : ℝ) ^ ((1 : ℝ) / 4)),
        compositeRisk n t (oracleTest n t α) pointMassSet ε ≤ β) ∧
      c₁ / (Real.sqrt t * (n : ℝ) ^ ((1 : ℝ) / 4)) ≤
        compositeCriticalSeparation n t α β pointMassSet ∧
      compositeCriticalSeparation n t α β pointMassSet ≤
        c₂ / (Real.sqrt t * (n : ℝ) ^ ((1 : ℝ) / 4)) := by
  obtain ⟨c₁, hc₁_pos, hlb⟩ := composite_minimax_lower_bound hα₀.le hβ.le hαβ
  obtain ⟨C, hC_pos, hub⟩ := rates_oracle_test_ub hα₀ hα₁ hβ
  let c₂ : ℝ := C * max (Real.sqrt K) 1
  have hc₂_pos : 0 < c₂ := mul_pos hC_pos (lt_of_lt_of_le zero_lt_one (le_max_right _ _))
  refine ⟨c₁, c₂, hc₁_pos, hc₂_pos, fun n hn t ht ht_le ↦ ?_⟩
  have hrate_le : C * max (1 / Real.sqrt n) (1 / (Real.sqrt t * (n : ℝ) ^ ((1 : ℝ) / 4))) ≤
      c₂ / (Real.sqrt t * (n : ℝ) ^ ((1 : ℝ) / 4)) := by
    rw [show c₂ / (Real.sqrt t * (n : ℝ) ^ ((1 : ℝ) / 4)) =
      C * (max (Real.sqrt K) 1 / (Real.sqrt t * (n : ℝ) ^ ((1 : ℝ) / 4))) by
      dsimp only [c₂]; ring]
    exact mul_le_mul_of_nonneg_left
      (max_inv_sqrt_le_of_le_mul_sqrt (by omega) (by omega) hK ht_le) hC_pos.le
  have hbase := hub n hn t ht (c₂ / (Real.sqrt t * (n : ℝ) ^ ((1 : ℝ) / 4))) hrate_le
  refine ⟨hbase.1, fun ε hε ↦ (hub n hn t ht ε (hrate_le.trans hε)).2, ?_, ?_⟩
  · exact (mul_le_mul_of_nonneg_left (le_max_right _ _) hc₁_pos.le).trans'
      (by ring_nf; exact le_rfl) |>.trans (hlb n (by omega) t ht)
  · exact compositeCriticalSeparation_le_of_validTest hα₀.le hαβ
      ⟨diracMixing 0, mem_pointMassSet_dirac 0⟩ hbase.1 hbase.2

/-- Restricted minimax optimality of the debiased Cochran's $\chi^2$ test `truncatedTest` in the
regime `(t : ℝ) ≤ K * Real.sqrt n` (`\label{lemma:rates_truncated_test}`, line 567). -/
theorem rates_truncated_test {α β K : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) (hβ : 0 < β)
    (hαβ : α + β < 1) (hK : 0 < K) :
    ∃ c₀ c₁ c₂ : ℝ, 0 < c₀ ∧ 0 < c₁ ∧ 0 < c₂ ∧ ∀ n : ℕ, 2 ≤ n → ∀ t : ℕ, 2 ≤ t →
      (t : ℝ) ≤ K * Real.sqrt n → ∀ γ : ℝ, c₀ / (n : ℝ) ≤ γ →
      ValidTest (2 * n) t pointMassSet α (truncatedTest n t γ α) ∧
      (∀ ε ≥ c₂ / (Real.sqrt t * (n : ℝ) ^ ((1 : ℝ) / 4)),
        compositeRisk (2 * n) t (truncatedTest n t γ α) pointMassSet ε ≤ β) ∧
      c₁ / (Real.sqrt t * (n : ℝ) ^ ((1 : ℝ) / 4)) ≤
        compositeCriticalSeparation (2 * n) t α β pointMassSet ∧
      compositeCriticalSeparation (2 * n) t α β pointMassSet ≤
        c₂ / (Real.sqrt t * (n : ℝ) ^ ((1 : ℝ) / 4)) := by
  obtain ⟨c', hc'_pos, hlb⟩ := composite_minimax_lower_bound hα₀.le hβ.le hαβ
  obtain ⟨c₀, C, hc₀_pos, hC_pos, hub⟩ := rates_truncated_test_ub hα₀ hα₁ hβ
  let c₁ : ℝ := c' / 2
  let c₂ : ℝ := C * max (Real.sqrt K) 1
  have hc₁_pos : 0 < c₁ := half_pos hc'_pos
  have hc₂_pos : 0 < c₂ := mul_pos hC_pos (lt_of_lt_of_le zero_lt_one (le_max_right _ _))
  refine ⟨c₀, c₁, c₂, hc₀_pos, hc₁_pos, hc₂_pos, fun n hn t ht ht_le γ hγ ↦ ?_⟩
  have hrate_le : C * max (1 / Real.sqrt n) (1 / (Real.sqrt t * (n : ℝ) ^ ((1 : ℝ) / 4))) ≤
      c₂ / (Real.sqrt t * (n : ℝ) ^ ((1 : ℝ) / 4)) := by
    rw [show c₂ / (Real.sqrt t * (n : ℝ) ^ ((1 : ℝ) / 4)) =
      C * (max (Real.sqrt K) 1 / (Real.sqrt t * (n : ℝ) ^ ((1 : ℝ) / 4))) by
      dsimp only [c₂]; ring]
    exact mul_le_mul_of_nonneg_left
      (max_inv_sqrt_le_of_le_mul_sqrt (by omega) (by omega) hK ht_le) hC_pos.le
  have hbase := hub n hn t ht γ hγ (c₂ / (Real.sqrt t * (n : ℝ) ^ ((1 : ℝ) / 4))) hrate_le
  have h2n_rpow : ((2 * n : ℕ) : ℝ) ^ ((1 : ℝ) / 4) ≤ 2 * (n : ℝ) ^ ((1 : ℝ) / 4) := by
    have hn_nn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    rw [Nat.cast_mul, Nat.cast_ofNat, Real.mul_rpow zero_le_two hn_nn]
    have h2_le : (2 : ℝ) ^ ((1 : ℝ) / 4) ≤ 2 :=
      Real.rpow_le_self_of_one_le (by norm_num) (by norm_num)
    exact mul_le_mul_of_nonneg_right h2_le (Real.rpow_nonneg hn_nn _)
  have hlb_scaled : c₁ / (Real.sqrt t * (n : ℝ) ^ ((1 : ℝ) / 4)) ≤
      c' * (1 / (Real.sqrt t * ((2 * n : ℕ) : ℝ) ^ ((1 : ℝ) / 4))) := by
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr (by omega)
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have hmul := mul_le_mul_of_nonneg_left h2n_rpow (mul_nonneg hc'_pos.le (Real.sqrt_nonneg t))
    dsimp only [c₁]
    linarith [show c' / 2 * (Real.sqrt t * ((2 * n : ℕ) : ℝ) ^ ((1 : ℝ) / 4)) =
      (1 / 2) * (c' * Real.sqrt t * ((2 * n : ℕ) : ℝ) ^ ((1 : ℝ) / 4)) by ring]
  refine ⟨hbase.1, fun ε hε ↦ (hub n hn t ht γ hγ ε (hrate_le.trans hε)).2, ?_, ?_⟩
  · exact hlb_scaled.trans ((mul_le_mul_of_nonneg_left (le_max_right _ _) hc'_pos.le).trans
      (hlb (2 * n) (by omega) t ht))
  · exact compositeCriticalSeparation_le_of_validTest hα₀.le hαβ
      ⟨diracMixing 0, mem_pointMassSet_dirac 0⟩ hbase.1 hbase.2

end RangeTestAndRestrictedOptimality

end

end Papers.arxiv_2504_13977

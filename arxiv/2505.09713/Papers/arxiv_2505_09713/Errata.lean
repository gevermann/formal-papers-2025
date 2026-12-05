module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: N. M. Markovich, D. V. Osipov, "Information
   Spreading in Random Graphs Evoving by Norros-Reittu Model", arXiv:2505.09713,
   https://arxiv.org/abs/2505.09713. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2505_09713.Defs
public import Papers.arxiv_2505_09713.PoissonBinomialSpread
public import Papers.arxiv_2505_09713.RatioDistribution
public import TauCeti.Probability.Distributions.PoissonBinomial.Basic

import PaperLib.Analysis.Asymptotics.Karamata
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Layercake
import Papers.arxiv_2505_09713.SuccessProb

/-!
# Statement Discrepancies and Capacity Moment Dichotomy

Formal counterexamples and sharp repairs for the non-boundary discrepancies between the exact
Norros–Reittu Markov chain and the Poisson-binomial approximation, together with the capacity-tail
integrability dichotomy across $\tau \in (1, 2)$, $\tau = 2$, and $\tau > 2$.

## Main declarations

* `step2CounterexampleΛ`, `norrosReittu_step2_spread_probs`, `poissonBinomial_two_newton_ineq`,
  `norrosReittu_step2_not_poissonBinomial`: explicit step-2 witness
  $\Lambda = (1, 10, 10, \dots)$ showing that the exact Norros–Reittu distribution of $\#S_2 - 1$
  violates Newton's real-rootedness inequality $r_1^2 - 4 r_0 r_2 \ge 0$ and therefore cannot
  equal any two-step Poisson-binomial distribution.
* `norrosReittuClockSpreadPMF_ne_poissonClockSpreadPMF_at_three`,
  `norrosReittuRatioCDF_ne_ratioCDF`: separation at Poisson clock rate $r = 1/10$ between the
  full Norros–Reittu chain and the Poisson-binomial series evaluated at single-seed probabilities
  $p_k(\{0\}, \Lambda)$.
* `HasNorrosReittuCapacityTail.integrable_id_of_two_lt`,
  `HasNorrosReittuCapacityTail.not_integrable_id_of_lt_two`: general capacity-tail integrability
  for $\tau > 2$ and non-integrability for $1 < \tau < 2$.
* `capacityTail_tau_two_integrable_counterexample`: finite-mean counterexample at $\tau = 2$ with
  slowly varying factor $\ell(x) = e / (\log x)^2$ for $x \ge e$.

## Source correspondence

* `main__3_.tex`, Section 2 (`\label{Sec2}`, equation `(0)`),
  Section 3.2 (equations `(\ref{eq:11})`, `(12a)`), and Lemma 5 (`\label{lemma5}`).
-/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Nat NNReal Topology unitInterval

namespace Papers.arxiv_2505_09713

noncomputable section

/-! ### Step-2 non-Poisson-binomial counterexample -/

/-- Counterexample capacity sequence with $\Lambda_0 = 1$ and $\Lambda_n = 10$ for $n \ge 1$. -/
def step2CounterexampleΛ (n : ℕ) : ℝ :=
  if n = 0 then 1 else 10

lemma step2CounterexampleΛ_pos (n : ℕ) : 0 < step2CounterexampleΛ n := by
  unfold step2CounterexampleΛ
  split_ifs <;> norm_num

lemma step2CounterexampleΛ_nonneg (n : ℕ) : 0 ≤ step2CounterexampleΛ n :=
  (step2CounterexampleΛ_pos n).le

private lemma infectedSpreadPathPMF_two_card (Λ : ℕ → ℝ) :
    ((infectedSpreadPathPMF Λ {0} 2).map fun spath ↦ (spath (Fin.last 2)).card) =
      (bernoulliBoolPMF (transmissionProb Λ {0} 0)).bind fun b₁ ↦
        (bernoulliBoolPMF
          (transmissionProb Λ (if b₁ then insert 1 ({0} : Finset ℕ) else {0}) 1)).map
          fun b₂ ↦
            (if b₂ then insert 2 (if b₁ then insert 1 ({0} : Finset ℕ) else {0})
              else (if b₁ then insert 1 ({0} : Finset ℕ) else {0})).card := by
  rw [infectedSpreadPathPMF_succ, infectedSpreadPathPMF_succ, infectedSpreadPathPMF_zero,
    PMF.pure_bind, infectedSpreadStepPMF_def, PMF.map_bind, PMF.bind_map, PMF.bind_map]
  refine congr_arg _ (funext fun b₁ ↦ ?_)
  simp only [Function.comp_apply, Fin.snoc_last, zero_add, PMF.map_comp,
    infectedSpreadStepPMF_def]
  rfl

private lemma step2_prob_eval :
    (transmissionProb step2CounterexampleΛ {0} 0 : ℝ) = 1 - Real.exp (-(10 / 11)) ∧
    (transmissionProb step2CounterexampleΛ {0} 1 : ℝ) = 1 - Real.exp (-(10 / 21)) ∧
    (transmissionProb step2CounterexampleΛ (insert 1 {0}) 1 : ℝ) =
      1 - Real.exp (-(110 / 21)) := by
  have h1 : totalCapacity step2CounterexampleΛ 1 = 11 := by
    simp [totalCapacity_def, Finset.sum_range_succ, step2CounterexampleΛ]
    norm_num
  have h2 : totalCapacity step2CounterexampleΛ 2 = 21 := by
    simp [totalCapacity_def, Finset.sum_range_succ, step2CounterexampleΛ]
    norm_num
  refine ⟨?_, ?_, ?_⟩
  · rw [coe_transmissionProb_singleton_zero step2CounterexampleΛ_nonneg 0, h1]
    simp [step2CounterexampleΛ]
  · rw [coe_transmissionProb_singleton_zero step2CounterexampleΛ_nonneg 1, h2]
    simp [step2CounterexampleΛ]
  · rw [coe_transmissionProb_of_nonneg step2CounterexampleΛ_nonneg,
      Finset.prod_insert (by decide : (1 : ℕ) ∉ ({0} : Finset ℕ)), Finset.prod_singleton,
      ← Real.exp_add, h2]
    congr 2
    simp only [step2CounterexampleΛ, Nat.add_eq_zero_iff, one_ne_zero, false_and, ↓reduceIte]
    ring

/-- Exact step-2 infected-node count probabilities under the Norros–Reittu Markov chain for
`step2CounterexampleΛ`. -/
theorem norrosReittu_step2_spread_probs :
    let μ := ((norrosReittuPathPMF step2CounterexampleΛ initialNorrosReittuState 2).map
      fun path ↦ (path (Fin.last 2)).infected.card).toMeasure
    μ.real {1} = Real.exp (-(10 / 11)) * Real.exp (-(10 / 21)) ∧
    μ.real {2} = Real.exp (-(10 / 11)) * (1 - Real.exp (-(10 / 21))) +
      (1 - Real.exp (-(10 / 11))) * Real.exp (-(110 / 21)) ∧
    μ.real {3} = (1 - Real.exp (-(10 / 11))) * (1 - Real.exp (-(110 / 21))) := by
  dsimp only
  have hinit : initialNorrosReittuState.infected ⊆ Finset.range 1 := by simp
  have hmap :
      ((norrosReittuPathPMF step2CounterexampleΛ initialNorrosReittuState 2).map
          fun path ↦ (path (Fin.last 2)).infected.card) =
        (infectedSpreadPathPMF step2CounterexampleΛ {0} 2).map
          fun spath ↦ (spath (Fin.last 2)).card := by
    have hcomp :
        (fun path : Fin 3 → NorrosReittuState ↦ (path (Fin.last 2)).infected.card) =
          (fun spath : Fin 3 → Finset ℕ ↦ (spath (Fin.last 2)).card) ∘
            (fun path i ↦ (path i).infected) := rfl
    rw [hcomp, ← PMF.map_comp,
      norrosReittuPathPMF_infected_eq step2CounterexampleΛ_nonneg hinit 2,
      initialNorrosReittuState_infected]
  have hcard1 : (({0} : Finset ℕ).card) = 1 := by decide
  have hcard2a : ((insert 1 ({0} : Finset ℕ)).card) = 2 := by decide
  have hcard2b : ((insert 2 ({0} : Finset ℕ)).card) = 2 := by decide
  have hcard3 : ((insert 2 (insert 1 ({0} : Finset ℕ))).card) = 3 := by decide
  have hpmf : ∀ c : ℕ,
      (((infectedSpreadPathPMF step2CounterexampleΛ {0} 2).map
          fun spath ↦ (spath (Fin.last 2)).card) c).toReal =
        (1 - (transmissionProb step2CounterexampleΛ {0} 0 : ℝ)) *
          ((1 - (transmissionProb step2CounterexampleΛ {0} 1 : ℝ)) *
              (if c = 1 then 1 else 0) +
            (transmissionProb step2CounterexampleΛ {0} 1 : ℝ) *
              (if c = 2 then 1 else 0)) +
        (transmissionProb step2CounterexampleΛ {0} 0 : ℝ) *
          ((1 - (transmissionProb step2CounterexampleΛ (insert 1 {0}) 1 : ℝ)) *
              (if c = 2 then 1 else 0) +
            (transmissionProb step2CounterexampleΛ (insert 1 {0}) 1 : ℝ) *
              (if c = 3 then 1 else 0)) := by
    intro c
    rw [infectedSpreadPathPMF_two_card, PMF.bind_apply, tsum_fintype, Fintype.sum_bool]
    simp only [↓reduceIte, Bool.false_eq_true, PMF.map_apply, tsum_fintype, Fintype.sum_bool,
      bernoulliBoolPMF_apply_true, bernoulliBoolPMF_apply_false, hcard1, hcard2a, hcard2b, hcard3]
    rw [ENNReal.toReal_add
      (ENNReal.mul_ne_top ENNReal.coe_ne_top
        (ENNReal.add_ne_top.mpr ⟨by split_ifs <;> simp, by split_ifs <;> simp⟩))
      (ENNReal.mul_ne_top ENNReal.coe_ne_top
        (ENNReal.add_ne_top.mpr ⟨by split_ifs <;> simp, by split_ifs <;> simp⟩))]
    simp only [ENNReal.toReal_mul, ENNReal.coe_toReal, unitInterval.coe_toNNReal,
      unitInterval.coe_symm_eq]
    rw [ENNReal.toReal_add (by split_ifs <;> simp) (by split_ifs <;> simp),
      ENNReal.toReal_add (by split_ifs <;> simp) (by split_ifs <;> simp)]
    simp only [apply_ite ENNReal.toReal, ENNReal.coe_toReal, ENNReal.toReal_zero,
      unitInterval.coe_toNNReal, unitInterval.coe_symm_eq]
    split_ifs <;> ring
  rcases step2_prob_eval with ⟨hp0, hp1a, hp1b⟩
  have hmeas : ∀ c : ℕ,
      (((norrosReittuPathPMF step2CounterexampleΛ initialNorrosReittuState 2).map
          fun path ↦ (path (Fin.last 2)).infected.card).toMeasure.real {c}) =
        (((infectedSpreadPathPMF step2CounterexampleΛ {0} 2).map
            fun spath ↦ (spath (Fin.last 2)).card) c).toReal := fun c ↦ by
    rw [hmap, measureReal_def, PMF.toMeasure_apply_singleton _ _ (MeasurableSet.singleton c)]
  refine ⟨?_, ?_, ?_⟩
  · rw [hmeas 1, hpmf 1, hp0, hp1a, hp1b]
    norm_num
  · rw [hmeas 2, hpmf 2, hp0, hp1a, hp1b]
    norm_num
  · rw [hmeas 3, hpmf 3, hp0, hp1a, hp1b]
    norm_num

/-- Newton's real-rootedness identity for any two-trial Poisson-binomial measure:
$r_1^2 - 4 r_0 r_2 = (q_0 - q_1)^2 \ge 0$. -/
theorem poissonBinomial_two_newton_ineq (q : Fin 2 → unitInterval) :
    let μ := TauCeti.Probability.poissonBinomialMeasure q
    (μ.real {1}) ^ 2 - 4 * μ.real {0} * μ.real {2} = ((q 0 : ℝ) - (q 1 : ℝ)) ^ 2 ∧
      0 ≤ (μ.real {1}) ^ 2 - 4 * μ.real {0} * μ.real {2} := by
  dsimp only
  let μ := TauCeti.Probability.poissonBinomialMeasure q
  have h0 : μ.real {0} = (1 - (q 0 : ℝ)) * (1 - (q 1 : ℝ)) := by
    rw [TauCeti.Probability.poissonBinomialMeasure_real_singleton, Finset.powersetCard_zero,
      Finset.sum_singleton, TauCeti.Probability.poissonBinomialWeight_def]
    simp [Fin.prod_univ_two, unitInterval.coe_symm_eq]
  have h1 : μ.real {1} = (q 0 : ℝ) * (1 - (q 1 : ℝ)) + (1 - (q 0 : ℝ)) * (q 1 : ℝ) := by
    rw [TauCeti.Probability.poissonBinomialMeasure_real_singleton]
    have hpc : (Finset.univ : Finset (Fin 2)).powersetCard 1 = {{0}, {1}} := by decide
    rw [hpc, Finset.sum_pair (by decide : ({0} : Finset (Fin 2)) ≠ {1})]
    have hc0 : ({0} : Finset (Fin 2))ᶜ = {1} := by decide
    have hc1 : ({1} : Finset (Fin 2))ᶜ = {0} := by decide
    simp only [TauCeti.Probability.poissonBinomialWeight_def, Finset.prod_singleton,
      hc0, hc1, NNReal.coe_mul, unitInterval.coe_toNNReal, unitInterval.coe_symm_eq]
    ring
  have h2 : μ.real {2} = (q 0 : ℝ) * (q 1 : ℝ) := by
    rw [TauCeti.Probability.poissonBinomialMeasure_real_singleton]
    have hpc : (Finset.univ : Finset (Fin 2)).powersetCard 2 = {Finset.univ} := by decide
    rw [hpc, Finset.sum_singleton, TauCeti.Probability.poissonBinomialWeight_def]
    simp [Fin.prod_univ_two, Finset.compl_univ]
  have heq : (μ.real {1}) ^ 2 - 4 * μ.real {0} * μ.real {2} = ((q 0 : ℝ) - (q 1 : ℝ)) ^ 2 := by
    rw [h0, h1, h2]
    ring
  exact ⟨heq, heq ▸ sq_nonneg _⟩

private lemma step2_exp_bounds :
    (1 / 3 : ℝ) < Real.exp (-(10 / 11)) ∧ Real.exp (-(10 / 11)) < 1 / 2 ∧
    (1 / 2 : ℝ) < Real.exp (-(10 / 21)) ∧ Real.exp (-(10 / 21)) < 2 / 3 ∧
    0 < Real.exp (-(110 / 21)) ∧ Real.exp (-(110 / 21)) < 1 / 20 := by
  have he_gt : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
  have he_lt : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
  have hexp_10_11_lt : Real.exp (10 / 11) < 3 := by
    have h1 : Real.exp (10 / 11) < Real.exp 1 := Real.exp_lt_exp.mpr (by norm_num)
    linarith
  have hexp_10_11_gt : (2 : ℝ) < Real.exp (10 / 11) := by
    have hpow : (2 : ℝ) ^ 11 < (Real.exp (10 / 11)) ^ 11 := by
      have hpow_e : (2 : ℝ) ^ 11 < (Real.exp 1) ^ 10 := by
        have hnum : (2 : ℝ) ^ 11 < (2.7182818283 : ℝ) ^ 10 := by norm_num
        exact lt_trans hnum (pow_lt_pow_left₀ he_gt (by norm_num) (by norm_num))
      have hmul : (Real.exp (10 / 11)) ^ 11 = (Real.exp 1) ^ 10 := by
        rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
        congr 1
        norm_num
      rwa [hmul]
    exact lt_of_pow_lt_pow_left₀ 11 (Real.exp_pos _).le hpow
  have hexp_10_21_gt : (3 / 2 : ℝ) < Real.exp (10 / 21) := by
    have hpow : (3 / 2 : ℝ) ^ 21 < (Real.exp (10 / 21)) ^ 21 := by
      have hpow_e : (3 / 2 : ℝ) ^ 21 < (Real.exp 1) ^ 10 := by
        have hnum : (3 / 2 : ℝ) ^ 21 < (2.7182818283 : ℝ) ^ 10 := by norm_num
        exact lt_trans hnum (pow_lt_pow_left₀ he_gt (by norm_num) (by norm_num))
      have hmul : (Real.exp (10 / 21)) ^ 21 = (Real.exp 1) ^ 10 := by
        rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
        congr 1
        norm_num
      rwa [hmul]
    exact lt_of_pow_lt_pow_left₀ 21 (Real.exp_pos _).le hpow
  have hexp_10_21_lt : Real.exp (10 / 21) < 2 := by
    have hpow : (Real.exp (10 / 21)) ^ 21 < (2 : ℝ) ^ 21 := by
      have hpow_e : (Real.exp 1) ^ 10 < (2 : ℝ) ^ 21 := by
        have hnum : (2.7182818286 : ℝ) ^ 10 < (2 : ℝ) ^ 21 := by norm_num
        exact lt_trans (pow_lt_pow_left₀ he_lt (Real.exp_pos _).le (by norm_num)) hnum
      have hmul : (Real.exp (10 / 21)) ^ 21 = (Real.exp 1) ^ 10 := by
        rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
        congr 1
        norm_num
      rwa [hmul]
    exact lt_of_pow_lt_pow_left₀ 21 (by norm_num) hpow
  have hexp_110_21_gt : (20 : ℝ) < Real.exp (110 / 21) := by
    have hpow : (20 : ℝ) < (Real.exp 1) ^ 5 := by
      have hnum : (20 : ℝ) < (2.7182818283 : ℝ) ^ 5 := by norm_num
      exact lt_trans hnum (pow_lt_pow_left₀ he_gt (by norm_num) (by norm_num))
    rw [← Real.exp_nat_mul] at hpow
    have hle : Real.exp (5 * 1) < Real.exp (110 / 21) := Real.exp_lt_exp.mpr (by norm_num)
    exact lt_trans hpow hle
  refine ⟨?_, ?_, ?_, ?_, Real.exp_pos _, ?_⟩
  · rw [Real.exp_neg, show (1 / 3 : ℝ) = (3 : ℝ)⁻¹ by norm_num]
    exact (inv_lt_inv₀ (by norm_num) (Real.exp_pos _)).mpr hexp_10_11_lt
  · rw [Real.exp_neg, show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num]
    exact (inv_lt_inv₀ (Real.exp_pos _) (by norm_num)).mpr hexp_10_11_gt
  · rw [Real.exp_neg, show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num]
    exact (inv_lt_inv₀ (by norm_num) (Real.exp_pos _)).mpr hexp_10_21_lt
  · rw [Real.exp_neg, show (2 / 3 : ℝ) = (3 / 2 : ℝ)⁻¹ by norm_num]
    exact (inv_lt_inv₀ (Real.exp_pos _) (by norm_num)).mpr hexp_10_21_gt
  · rw [Real.exp_neg, show (1 / 20 : ℝ) = (20 : ℝ)⁻¹ by norm_num]
    exact (inv_lt_inv₀ (Real.exp_pos _) (by norm_num)).mpr hexp_110_21_gt

/-- The step-2 infected-node count law of the Norros–Reittu Markov chain at `step2CounterexampleΛ`
is not a Poisson-binomial distribution for any choice of parameters `q : Fin 2 → unitInterval`, nor
does it match `poissonBinomialCountPMF i p 2` for any `p : ℕ → unitInterval`. -/
theorem norrosReittu_step2_not_poissonBinomial :
    let μ := ((norrosReittuPathPMF step2CounterexampleΛ initialNorrosReittuState 2).map
      fun path ↦ (path (Fin.last 2)).infected.card).toMeasure
    (¬ ∃ q : Fin 2 → unitInterval, ∀ i ∈ Finset.Icc 1 3,
        μ.real {i} = (TauCeti.Probability.poissonBinomialMeasure q).real {i - 1}) ∧
    (∀ p : ℕ → unitInterval, ∃ i ∈ Finset.Icc 1 3,
        μ.real {i} ≠ poissonBinomialCountPMF i p 2) := by
  dsimp only
  rcases norrosReittu_step2_spread_probs with ⟨hr0, hr1, hr2⟩
  rcases step2_exp_bounds with ⟨hx_lo, hx_hi, hy_lo, hy_hi, hz_lo, hz_hi⟩
  have hneg :
      let μ := ((norrosReittuPathPMF step2CounterexampleΛ initialNorrosReittuState 2).map
        fun path ↦ (path (Fin.last 2)).infected.card).toMeasure
      (μ.real {2}) ^ 2 - 4 * μ.real {1} * μ.real {3} < 0 := by
    dsimp only
    rw [hr0, hr1, hr2]
    set x := Real.exp (-(10 / 11))
    set y := Real.exp (-(10 / 21))
    set z := Real.exp (-(110 / 21))
    have hprod_xy : (1 / 6 : ℝ) ≤ x * y := by nlinarith
    have hprod_xz : (19 / 40 : ℝ) ≤ (1 - x) * (1 - z) := by nlinarith
    have hr0_lo : (1 / 6 : ℝ) ≤ x * y := hprod_xy
    have hr2_lo : (19 / 40 : ℝ) ≤ (1 - x) * (1 - z) := hprod_xz
    have hr1_nonneg : 0 ≤ x * (1 - y) + (1 - x) * z := by nlinarith
    have hr1_hi : x * (1 - y) + (1 - x) * z ≤ 17 / 60 := by nlinarith
    have hr1_sq : (x * (1 - y) + (1 - x) * z) ^ 2 ≤ (17 / 60 : ℝ) ^ 2 := by nlinarith
    have h4prod : (19 / 60 : ℝ) ≤ 4 * (x * y) * ((1 - x) * (1 - z)) := by nlinarith
    linarith
  have hno_q : ¬ ∃ q : Fin 2 → unitInterval, ∀ i ∈ Finset.Icc 1 3,
      ((norrosReittuPathPMF step2CounterexampleΛ initialNorrosReittuState 2).map
        fun path ↦ (path (Fin.last 2)).infected.card).toMeasure.real {i} =
        (TauCeti.Probability.poissonBinomialMeasure q).real {i - 1} := by
    rintro ⟨q, hq⟩
    have h1 := hq 1 (by decide)
    have h2 := hq 2 (by decide)
    have h3 := hq 3 (by decide)
    simp only [Nat.sub_self, show (2 : ℕ) - 1 = 1 from rfl,
      show (3 : ℕ) - 1 = 2 from rfl] at h1 h2 h3
    have hnewton := (poissonBinomial_two_newton_ineq q).2
    rw [← h1, ← h2, ← h3] at hnewton
    linarith
  refine ⟨hno_q, fun p ↦ ?_⟩
  by_contra hfor
  push Not at hfor
  apply hno_q
  refine ⟨fun j : Fin 2 ↦ p (j.1 + 1), fun i hi ↦ ?_⟩
  rw [hfor i hi]
  simp only [Finset.mem_Icc] at hi
  exact poissonBinomialCountPMF_of_mem hi.1 (by omega) p

private lemma sum_three_succ_tail_le (a : ℕ → ℝ)
    (ha_le : ∀ k, a k ≤ ((1 / 10 : ℝ≥0) : ℝ) ^ k / (k ! : ℝ))
    (ha_sum : Summable a) :
    ∑' m : ℕ, a (m + 3) ≤ 1 / 5400 := by
  let geom : ℕ → ℝ := fun m ↦ (1 / 6000 : ℝ) * (1 / 10 : ℝ) ^ m
  have hgeom_sum : Summable geom :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have hgeom_val : ∑' m : ℕ, geom m = 1 / 5400 := by
    rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    norm_num
  have hterm_le : ∀ m : ℕ, a (m + 3) ≤ geom m := fun m ↦ by
    have hfac : (6 : ℝ) ≤ ((m + 3)! : ℝ) := by
      exact_mod_cast Nat.factorial_le (by omega : 3 ≤ m + 3)
    have hdiv : ((1 / 10 : ℝ≥0) : ℝ) ^ (m + 3) / ((m + 3)! : ℝ) ≤
        ((1 / 10 : ℝ≥0) : ℝ) ^ (m + 3) / 6 :=
      div_le_div_of_nonneg_left (by positivity) (by norm_num) hfac
    have hle := (ha_le (m + 3)).trans hdiv
    have hpow : ((1 / 10 : ℝ≥0) : ℝ) ^ (m + 3) / 6 = geom m := by
      dsimp [geom]
      rw [pow_add]
      ring
    exact hle.trans_eq hpow
  have hsucc : Summable (fun m : ℕ ↦ a (m + 3)) :=
    ha_sum.comp_injective (fun _ _ h ↦ by omega)
  exact (hsucc.tsum_le_tsum hterm_le hgeom_sum).trans_eq hgeom_val

/-- At Poisson clock rate $r = 1/10$ and capacity sequence `step2CounterexampleΛ`, the
full Norros–Reittu marginal spread probability $\mathbb{P}(\#S_{K^*} = 3 \mid \Lambda)$ differs
strictly from `poissonClockSpreadPMF p₀ r` evaluated at the single-seed probabilities
$p_k = p_k(\{0\}, \Lambda)$. -/
theorem norrosReittuClockSpreadPMF_ne_poissonClockSpreadPMF_at_three :
    let p₀ : ℕ → unitInterval := fun k ↦ transmissionProb step2CounterexampleΛ {0} (k - 1)
    let r : ℝ≥0 := 1 / 10
    (norrosReittuClockSpreadPMF step2CounterexampleΛ initialNorrosReittuState r).toMeasure.real
        {3} ≠
      (poissonClockSpreadPMF p₀ r).toMeasure.real {3} := by
  intro p₀ r hEq
  rw [norrosReittuClockSpreadPMF_real_singleton_eq_tsum step2CounterexampleΛ (by simp)
      (by omega) r,
    poissonClockSpreadPMF_real_singleton_eq_tsum (by omega) p₀ r] at hEq
  have hcancel :
      (∑' k : ℕ, if 2 ≤ k then
        ((r : ℝ) ^ k / (k ! : ℝ)) *
          ((norrosReittuPathPMF step2CounterexampleΛ initialNorrosReittuState k).map
            fun path ↦ (path (Fin.last k)).infected.card).toMeasure.real {3}
        else 0) =
      (∑' k : ℕ, if 2 ≤ k then
        ((r : ℝ) ^ k / (k ! : ℝ)) * poissonBinomialCountPMF 3 p₀ k else 0) :=
    mul_left_cancel₀ (Real.exp_pos _).ne' hEq
  let a : ℕ → ℝ := fun k ↦ if 2 ≤ k then
    ((r : ℝ) ^ k / (k ! : ℝ)) *
      ((norrosReittuPathPMF step2CounterexampleΛ initialNorrosReittuState k).map
        fun path ↦ (path (Fin.last k)).infected.card).toMeasure.real {3} else 0
  let b : ℕ → ℝ := fun k ↦ if 2 ≤ k then
    ((r : ℝ) ^ k / (k ! : ℝ)) * poissonBinomialCountPMF 3 p₀ k else 0
  have ha_nonneg : ∀ k, 0 ≤ a k := fun k ↦ by
    dsimp [a]
    split_ifs
    · exact mul_nonneg (by positivity) measureReal_nonneg
    · exact le_rfl
  have ha_le : ∀ k, a k ≤ ((1 / 10 : ℝ≥0) : ℝ) ^ k / (k ! : ℝ) := fun k ↦ by
    dsimp [a, r]
    split_ifs
    · have h1 : ((norrosReittuPathPMF step2CounterexampleΛ initialNorrosReittuState k).map
          fun path ↦ (path (Fin.last k)).infected.card).toMeasure.real {3} ≤ 1 := by
        rw [measureReal_def]
        exact ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one
      exact mul_le_of_le_one_right (by positivity) h1
    · positivity
  have hb_nonneg : ∀ k, 0 ≤ b k := fun k ↦ by
    dsimp [b]
    split_ifs
    · exact mul_nonneg (by positivity) (poissonBinomialCountPMF_nonneg 3 p₀ k)
    · exact le_rfl
  have hb_le : ∀ k, b k ≤ ((1 / 10 : ℝ≥0) : ℝ) ^ k / (k ! : ℝ) := fun k ↦ by
    dsimp [b, r]
    split_ifs
    · exact mul_le_of_le_one_right (by positivity) (poissonBinomialCountPMF_le_one 3 p₀ k)
    · positivity
  have hexp_sum : Summable fun k : ℕ ↦ ((1 / 10 : ℝ≥0) : ℝ) ^ k / (k ! : ℝ) :=
    (NormedSpace.expSeries_div_hasSum_exp ((1 / 10 : ℝ≥0) : ℝ)).summable
  have ha_sum : Summable a := Summable.of_nonneg_of_le ha_nonneg ha_le hexp_sum
  have hb_sum : Summable b := Summable.of_nonneg_of_le hb_nonneg hb_le hexp_sum
  have ha_split : ∑' k : ℕ, a k = a 2 + ∑' m : ℕ, a (m + 3) := by
    have hs1 : Summable (fun k : ℕ ↦ a (k + 1)) := ha_sum.comp_injective (fun _ _ h ↦ by omega)
    have hs2 : Summable (fun k : ℕ ↦ a (k + 1 + 1)) :=
      hs1.comp_injective (fun _ _ h ↦ by omega)
    rw [ha_sum.tsum_eq_zero_add, hs1.tsum_eq_zero_add, hs2.tsum_eq_zero_add]
    have ha0 : a 0 = 0 := by simp [a]
    have ha1 : a 1 = 0 := by simp [a]
    change a 0 + (a 1 + (a 2 + ∑' m : ℕ, a (m + 3))) = a 2 + ∑' m : ℕ, a (m + 3)
    rw [ha0, ha1, zero_add, zero_add]
  have hb_split : ∑' k : ℕ, b k = b 2 + ∑' m : ℕ, b (m + 3) := by
    have hs1 : Summable (fun k : ℕ ↦ b (k + 1)) := hb_sum.comp_injective (fun _ _ h ↦ by omega)
    have hs2 : Summable (fun k : ℕ ↦ b (k + 1 + 1)) :=
      hs1.comp_injective (fun _ _ h ↦ by omega)
    rw [hb_sum.tsum_eq_zero_add, hs1.tsum_eq_zero_add, hs2.tsum_eq_zero_add]
    have hb0 : b 0 = 0 := by simp [b]
    have hb1 : b 1 = 0 := by simp [b]
    change b 0 + (b 1 + (b 2 + ∑' m : ℕ, b (m + 3))) = b 2 + ∑' m : ℕ, b (m + 3)
    rw [hb0, hb1, zero_add, zero_add]
  have ha2 : a 2 = (1 / 200 : ℝ) *
      ((1 - Real.exp (-(10 / 11))) * (1 - Real.exp (-(110 / 21)))) := by
    have hr3 :
        ((norrosReittuPathPMF step2CounterexampleΛ initialNorrosReittuState 2).map
            fun path ↦ (path 2).infected.card).toMeasure.real {3} =
          (1 - Real.exp (-(10 / 11))) * (1 - Real.exp (-(110 / 21))) :=
      norrosReittu_step2_spread_probs.2.2
    dsimp [a, r]
    rw [hr3]
    norm_num
  have hb2 : b 2 = (1 / 200 : ℝ) *
      ((1 - Real.exp (-(10 / 11))) * (1 - Real.exp (-(10 / 21)))) := by
    have hpsi3 : poissonBinomialCountPMF 3 p₀ 2 =
        (1 - Real.exp (-(10 / 11))) * (1 - Real.exp (-(10 / 21))) := by
      rw [show (3 : ℕ) = 2 + 1 from rfl, poissonBinomialCountPMF_succ_self, Fin.prod_univ_two]
      rcases step2_prob_eval with ⟨hp0, hp1a, _⟩
      change (transmissionProb step2CounterexampleΛ {0} 0 : ℝ) *
          (transmissionProb step2CounterexampleΛ {0} 1 : ℝ) = _
      rw [hp0, hp1a]
    dsimp [b, r]
    rw [hpsi3]
    norm_num
  rcases step2_exp_bounds with ⟨_, hx_hi, hy_lo, _, _, hz_hi⟩
  have hdiff : 9 / 8000 ≤ a 2 - b 2 := by
    rw [ha2, hb2]
    nlinarith
  have htail_a := sum_three_succ_tail_le a ha_le ha_sum
  have htail_b := sum_three_succ_tail_le b hb_le hb_sum
  have htail_a_nn : 0 ≤ ∑' m : ℕ, a (m + 3) := tsum_nonneg fun m ↦ ha_nonneg (m + 3)
  have heq' : a 2 + ∑' m : ℕ, a (m + 3) = b 2 + ∑' m : ℕ, b (m + 3) := by
    rw [← ha_split, ← hb_split]
    exact hcancel
  linarith

/-- At Poisson clock rate $r = 1/10$, capacity sequence `step2CounterexampleΛ`, and ratio
threshold $x = 2/3$, `norrosReittuRatioCDF` differs strictly from `ratioCDF p₀ r x` evaluated at
the single-seed probabilities $p_k = p_k(\{0\}, \Lambda)$. -/
theorem norrosReittuRatioCDF_ne_ratioCDF :
    let p₀ : ℕ → unitInterval := fun k ↦ transmissionProb step2CounterexampleΛ {0} (k - 1)
    let r : ℝ≥0 := 1 / 10
    norrosReittuRatioCDF step2CounterexampleΛ initialNorrosReittuState r (2 / 3) ≠
      ratioCDF p₀ r (2 / 3) := by
  intro p₀ r hEq
  rw [norrosReittuRatioCDF_eq_tsum step2CounterexampleΛ (by simp) r (2 / 3),
    ratioCDF_eq_tsum p₀ r (2 / 3)] at hEq
  have hcancel := mul_left_cancel₀ (Real.exp_pos _).ne' hEq
  let a : ℕ → ℝ := fun k ↦ ((r : ℝ) ^ k / (k ! : ℝ)) *
    ∑ i ∈ Finset.Icc 1 (Int.toNat ⌊(2 / 3 : ℝ) * ((k : ℝ) + 1)⌋),
      ((norrosReittuPathPMF step2CounterexampleΛ initialNorrosReittuState k).map
        fun path ↦ (path (Fin.last k)).infected.card).toMeasure.real {i}
  let b : ℕ → ℝ := fun k ↦ ((r : ℝ) ^ k / (k ! : ℝ)) *
    ∑ i ∈ Finset.Icc 1 (Int.toNat ⌊(2 / 3 : ℝ) * ((k : ℝ) + 1)⌋),
      poissonBinomialCountPMF i p₀ k
  have ha_nonneg : ∀ k, 0 ≤ a k := fun k ↦
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg)
  have hb_nonneg : ∀ k, 0 ≤ b k := fun k ↦
    mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ poissonBinomialCountPMF_nonneg i p₀ k)
  have ha_le : ∀ k, a k ≤ ((1 / 10 : ℝ≥0) : ℝ) ^ k / (k ! : ℝ) := fun k ↦ by
    dsimp [a, r]
    have hsum1 :
        ∑ i ∈ Finset.Icc 1 (Int.toNat ⌊(2 / 3 : ℝ) * ((k : ℝ) + 1)⌋),
          ((norrosReittuPathPMF step2CounterexampleΛ initialNorrosReittuState k).map
            fun path ↦ (path (Fin.last k)).infected.card).toMeasure.real {i} ≤ 1 := by
      let μ := ((norrosReittuPathPMF step2CounterexampleΛ initialNorrosReittuState k).map
        fun path ↦ (path (Fin.last k)).infected.card).toMeasure
      rw [← measureReal_biUnion_finset (fun i _ j _ hne ↦ Set.disjoint_singleton.mpr hne)
        (fun i _ ↦ MeasurableSet.singleton i)]
      exact (measureReal_mono (Set.subset_univ _)).trans_eq (by simp [measureReal_def])
    exact mul_le_of_le_one_right (by positivity) hsum1
  have hb_le : ∀ k, b k ≤ ((1 / 10 : ℝ≥0) : ℝ) ^ k / (k ! : ℝ) := fun k ↦ by
    dsimp [b, r]
    have hsum1 :
        ∑ i ∈ Finset.Icc 1 (Int.toNat ⌊(2 / 3 : ℝ) * ((k : ℝ) + 1)⌋),
          poissonBinomialCountPMF i p₀ k ≤ 1 := by
      calc
        ∑ i ∈ Finset.Icc 1 (Int.toNat ⌊(2 / 3 : ℝ) * ((k : ℝ) + 1)⌋),
            poissonBinomialCountPMF i p₀ k ≤
          ∑ i ∈ Finset.Icc 1 (max (Int.toNat ⌊(2 / 3 : ℝ) * ((k : ℝ) + 1)⌋) (k + 1)),
            poissonBinomialCountPMF i p₀ k :=
          Finset.sum_le_sum_of_subset_of_nonneg
            (fun i hi ↦ Finset.mem_Icc.mpr
              ⟨(Finset.mem_Icc.mp hi).1, (Finset.mem_Icc.mp hi).2.trans (le_max_left _ _)⟩)
            (fun i _ _ ↦ poissonBinomialCountPMF_nonneg i p₀ k)
        _ = ∑ i ∈ Finset.Icc 1 (k + 1), poissonBinomialCountPMF i p₀ k := by
          symm
          refine Finset.sum_subset
            (fun i hi ↦ Finset.mem_Icc.mpr
              ⟨(Finset.mem_Icc.mp hi).1, (Finset.mem_Icc.mp hi).2.trans (le_max_right _ _)⟩)
            fun i hi hnot ↦ ?_
          simp only [Finset.mem_Icc] at hi hnot
          exact poissonBinomialCountPMF_of_gt (by omega) p₀
        _ = 1 := sum_poissonBinomialCountPMF p₀ k
    exact mul_le_of_le_one_right (by positivity) hsum1
  have hexp_sum : Summable fun k : ℕ ↦ ((1 / 10 : ℝ≥0) : ℝ) ^ k / (k ! : ℝ) :=
    (NormedSpace.expSeries_div_hasSum_exp ((1 / 10 : ℝ≥0) : ℝ)).summable
  have ha_sum : Summable a := Summable.of_nonneg_of_le ha_nonneg ha_le hexp_sum
  have hb_sum : Summable b := Summable.of_nonneg_of_le hb_nonneg hb_le hexp_sum
  have ha0 : a 0 = 0 := by
    dsimp [a]
    have hfl : ⌊(2 / 3 : ℝ) * ((0 : ℕ) + 1)⌋ ≤ 0 := Int.floor_le_iff.mpr (by norm_num)
    have htn : Int.toNat ⌊(2 / 3 : ℝ) * ((0 : ℕ) + 1)⌋ = 0 := Int.toNat_of_nonpos hfl
    have hempty : Finset.Icc 1 0 = ∅ := by decide
    rw [htn, hempty, Finset.sum_empty, mul_zero]
  have hb0 : b 0 = 0 := by
    dsimp [b]
    have hfl : ⌊(2 / 3 : ℝ) * ((0 : ℕ) + 1)⌋ ≤ 0 := Int.floor_le_iff.mpr (by norm_num)
    have htn : Int.toNat ⌊(2 / 3 : ℝ) * ((0 : ℕ) + 1)⌋ = 0 := Int.toNat_of_nonpos hfl
    have hempty : Finset.Icc 1 0 = ∅ := by decide
    rw [htn, hempty, Finset.sum_empty, mul_zero]
  have ha1_eq_b1 : a 1 = b 1 := by
    dsimp [a, b]
    have hfl : ⌊(2 / 3 : ℝ) * ((1 : ℕ) + 1)⌋ = 1 := by
      rw [Int.floor_eq_iff]
      norm_num
    rw [hfl]
    simp only [Int.toNat_one, Finset.Icc_self, Finset.sum_singleton]
    congr 1
    have h1 : ((norrosReittuPathPMF step2CounterexampleΛ initialNorrosReittuState 1).map
        fun path ↦ (path (Fin.last 1)).infected.card).toMeasure.real {1} =
        Real.exp (-(step2CounterexampleΛ 0 *
          ∑ k ∈ Finset.Icc 1 1, step2CounterexampleΛ k / totalCapacity step2CounterexampleΛ k)) :=
      nonPropagation_prob_exact step2CounterexampleΛ_nonneg 1
    have h2 : poissonBinomialCountPMF 1 p₀ 1 =
        Real.exp (-(step2CounterexampleΛ 0 *
          ∑ k ∈ Finset.Icc 1 1, step2CounterexampleΛ k / totalCapacity step2CounterexampleΛ k)) :=
      nonPropagation_prob_poissonBinomial step2CounterexampleΛ_nonneg 1
    exact h1.trans h2.symm
  have ha2 : a 2 = (1 / 200 : ℝ) *
      (1 - (1 - Real.exp (-(10 / 11))) * (1 - Real.exp (-(110 / 21)))) := by
    dsimp [a, r]
    have hfl : ⌊(2 / 3 : ℝ) * (2 + 1)⌋ = 2 := by
      rw [Int.floor_eq_iff]
      norm_num
    rw [hfl]
    have htn : Int.toNat 2 = 2 := rfl
    rw [htn]
    have hsum12 :
        ∑ i ∈ Finset.Icc 1 2,
          ((norrosReittuPathPMF step2CounterexampleΛ initialNorrosReittuState 2).map
            fun path ↦ (path 2).infected.card).toMeasure.real {i} =
        1 - (1 - Real.exp (-(10 / 11))) * (1 - Real.exp (-(110 / 21))) := by
      have hpair : Finset.Icc 1 2 = {1, 2} := by decide
      rw [hpair, Finset.sum_pair (by decide)]
      rcases norrosReittu_step2_spread_probs with ⟨hr0, hr1, _⟩
      change _ = _
      rw [show (fun path : Fin 3 → NorrosReittuState ↦ (path 2).infected.card) =
          fun path ↦ (path (Fin.last 2)).infected.card from rfl, hr0, hr1]
      ring
    rw [hsum12]
    norm_num
  have hb2 : b 2 = (1 / 200 : ℝ) *
      (1 - (1 - Real.exp (-(10 / 11))) * (1 - Real.exp (-(10 / 21)))) := by
    dsimp [b, r]
    have hfl : ⌊(2 / 3 : ℝ) * (2 + 1)⌋ = 2 := by
      rw [Int.floor_eq_iff]
      norm_num
    rw [hfl]
    have htn : Int.toNat 2 = 2 := rfl
    rw [htn]
    have hsum_all := sum_poissonBinomialCountPMF p₀ 2
    have hsplit : Finset.Icc 1 (2 + 1) = insert 3 (Finset.Icc 1 2) := by decide
    rw [hsplit, Finset.sum_insert (by decide : (3 : ℕ) ∉ Finset.Icc 1 2)] at hsum_all
    have hpsi3 : poissonBinomialCountPMF 3 p₀ 2 =
        (1 - Real.exp (-(10 / 11))) * (1 - Real.exp (-(10 / 21))) := by
      rw [show (3 : ℕ) = 2 + 1 from rfl, poissonBinomialCountPMF_succ_self, Fin.prod_univ_two]
      rcases step2_prob_eval with ⟨hp0, hp1a, _⟩
      change (transmissionProb step2CounterexampleΛ {0} 0 : ℝ) *
          (transmissionProb step2CounterexampleΛ {0} 1 : ℝ) = _
      rw [hp0, hp1a]
    have hsum12 : ∑ i ∈ Finset.Icc 1 2, poissonBinomialCountPMF i p₀ 2 =
        1 - (1 - Real.exp (-(10 / 11))) * (1 - Real.exp (-(10 / 21))) := by
      linarith
    rw [hsum12]
    norm_num
  rcases step2_exp_bounds with ⟨_, hx_hi, hy_lo, _, _, hz_hi⟩
  have hdiff : 9 / 8000 ≤ b 2 - a 2 := by
    rw [ha2, hb2]
    nlinarith
  have ha_split : ∑' k : ℕ, a k = a 1 + a 2 + ∑' m : ℕ, a (m + 3) := by
    have hs1 : Summable (fun k : ℕ ↦ a (k + 1)) := ha_sum.comp_injective (fun _ _ h ↦ by omega)
    have hs2 : Summable (fun k : ℕ ↦ a (k + 1 + 1)) :=
      hs1.comp_injective (fun _ _ h ↦ by omega)
    rw [ha_sum.tsum_eq_zero_add, hs1.tsum_eq_zero_add, hs2.tsum_eq_zero_add]
    change a 0 + (a 1 + (a 2 + ∑' m : ℕ, a (m + 3))) = a 1 + a 2 + ∑' m : ℕ, a (m + 3)
    rw [ha0, zero_add]
    ring
  have hb_split : ∑' k : ℕ, b k = b 1 + b 2 + ∑' m : ℕ, b (m + 3) := by
    have hs1 : Summable (fun k : ℕ ↦ b (k + 1)) := hb_sum.comp_injective (fun _ _ h ↦ by omega)
    have hs2 : Summable (fun k : ℕ ↦ b (k + 1 + 1)) :=
      hs1.comp_injective (fun _ _ h ↦ by omega)
    rw [hb_sum.tsum_eq_zero_add, hs1.tsum_eq_zero_add, hs2.tsum_eq_zero_add]
    change b 0 + (b 1 + (b 2 + ∑' m : ℕ, b (m + 3))) = b 1 + b 2 + ∑' m : ℕ, b (m + 3)
    rw [hb0, zero_add]
    ring
  have htail_a := sum_three_succ_tail_le a ha_le ha_sum
  have htail_b := sum_three_succ_tail_le b hb_le hb_sum
  have htail_b_nn : 0 ≤ ∑' m : ℕ, b (m + 3) := tsum_nonneg fun m ↦ hb_nonneg (m + 3)
  have heq' : a 1 + a 2 + ∑' m : ℕ, a (m + 3) = b 1 + b 2 + ∑' m : ℕ, b (m + 3) := by
    rw [← ha_split, ← hb_split]
    exact hcancel
  linarith

/-! ### General capacity-tail moment dichotomy and $\tau = 2$ counterexample -/

private lemma hasNorrosReittuCapacityTail_ae_one_le {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {τ : ℝ} {ℓ : ℝ → ℝ} (h : HasNorrosReittuCapacityTail (cdf μ) τ ℓ) :
    0 ≤ᵐ[μ] (id : ℝ → ℝ) := by
  have hlt : μ (Set.Iio 1) = 0 := h.measureReal_Ioi_of_cdf.2
  have hle0 : μ (Set.Iio 0) = 0 := measure_mono_null (Set.Iio_subset_Iio zero_le_one) hlt
  change ∀ᵐ x ∂μ, (0 : ℝ) ≤ x
  rw [ae_iff]
  simp only [not_le]
  exact hle0

private lemma hasNorrosReittuCapacityTail_aux_slowlyVarying {μ : Measure ℝ}
    [IsProbabilityMeasure μ] {τ : ℝ} {ℓ : ℝ → ℝ} (h : HasNorrosReittuCapacityTail (cdf μ) τ ℓ) :
    let ℓ' : ℝ → ℝ := fun x ↦ if 1 ≤ x then (1 - cdf μ x) / x ^ (-τ + 1) else 1
    Asymptotics.IsSlowlyVarying ℓ' ∧ Measurable ℓ' ∧
      ∀ x ≥ 1, μ (Set.Ioi x) = ENNReal.ofReal (x ^ (-τ + 1) * ℓ' x) := by
  rcases hasNorrosReittuCapacityTail_iff.mp h with ⟨_, _, hℓ, htail, _⟩
  let ℓ' : ℝ → ℝ := fun x ↦ if 1 ≤ x then (1 - cdf μ x) / x ^ (-τ + 1) else 1
  have hpt : ∀ x ≥ 1, ℓ x = ℓ' x := by
    intro x hx
    have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one hx
    have hpow : x ^ (-τ + 1) ≠ 0 := (Real.rpow_pos_of_pos hx0 _).ne'
    dsimp [ℓ']
    rw [ite_eq_left hx, htail x hx, mul_div_cancel_left₀ _ hpow]
  have hℓ' : Asymptotics.IsSlowlyVarying ℓ' := hℓ.congr (eventually_atTop.mpr ⟨1, hpt⟩)
  have hmeas : Measurable ℓ' := by
    refine Measurable.ite measurableSet_Ici ?_ measurable_const
    exact (measurable_const.sub (monotone_cdf μ).measurable).div
      (measurable_id.pow_const _)
  refine ⟨hℓ', hmeas, fun x hx ↦ ?_⟩
  have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one hx
  dsimp only [ℓ']
  rw [ite_eq_left hx, ← ofReal_measureReal (measure_ne_top μ (Set.Ioi x)),
    MeasureTheory.Measure.measureReal_Ioi_eq_one_sub_cdf,
    mul_div_cancel₀ _ (Real.rpow_pos_of_pos hx0 _).ne']

/-- For every capacity distribution with tail index $\tau > 2$, $\Lambda_0$ has finite mean. -/
theorem HasNorrosReittuCapacityTail.integrable_id_of_two_lt {μ : Measure ℝ}
    [IsProbabilityMeasure μ] {τ : ℝ} {ℓ : ℝ → ℝ}
    (h : HasNorrosReittuCapacityTail (cdf μ) τ ℓ) (hτ : 2 < τ) :
    Integrable id μ := by
  rcases hasNorrosReittuCapacityTail_aux_slowlyVarying h with ⟨hℓ', hmeas, htail⟩
  have hnn : 0 ≤ᵐ[μ] (id : ℝ → ℝ) := hasNorrosReittuCapacityTail_ae_one_le h
  have hlayer : ∫⁻ x : ℝ, ENNReal.ofReal x ∂μ = ∫⁻ t in Set.Ioi 0, μ (Set.Ioi t) := by
    simpa [Set.Ioi] using MeasureTheory.lintegral_eq_lintegral_meas_lt μ hnn
      measurable_id.aemeasurable
  have hint_ev := hℓ'.eventually_integrableOn_Ioi_rpow_mul hmeas (by linarith : -τ + 1 < -1)
  rcases (hint_ev.and (eventually_ge_atTop (1 : ℝ))).exists with ⟨T, hT_int, hT1⟩
  have hT0 : 0 < T := lt_of_lt_of_le zero_lt_one hT1
  have hsplit : ∫⁻ t in Set.Ioi (0 : ℝ), μ (Set.Ioi t) ≤
      (∫⁻ t in Set.Ioc 0 T, μ (Set.Ioi t)) + ∫⁻ t in Set.Ioi T, μ (Set.Ioi t) := by
    rw [← Set.Ioc_union_Ioi_eq_Ioi hT0.le]
    exact lintegral_union_le _ _ _
  have hlt1 : ∫⁻ t in Set.Ioc 0 T, μ (Set.Ioi t) < ⊤ :=
    setLIntegral_lt_top_of_le_nnreal (measure_Ioc_lt_top.ne) ⟨1, fun _ _ ↦ prob_le_one⟩
  have hlt2 : ∫⁻ t in Set.Ioi T, μ (Set.Ioi t) < ⊤ := by
    have hcongr : ∫⁻ t in Set.Ioi T, μ (Set.Ioi t) =
        ∫⁻ t in Set.Ioi T, ENNReal.ofReal (t ^ (-τ + 1) * (if 1 ≤ t then
          (1 - cdf μ t) / t ^ (-τ + 1) else 1)) := by
      refine setLIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
      exact htail t (hT1.trans ht.le)
    rw [hcongr]
    exact hT_int.setLIntegral_lt_top
  have hfin_ofReal : ∫⁻ x : ℝ, ENNReal.ofReal x ∂μ < ⊤ :=
    lt_of_le_of_lt (hlayer ▸ hsplit) (ENNReal.add_lt_top.mpr ⟨hlt1, hlt2⟩)
  have hfin_norm : ∫⁻ x : ℝ, ‖x‖ₑ ∂μ < ⊤ := by
    have hae : (fun x : ℝ ↦ ‖x‖ₑ) =ᵐ[μ] fun x : ℝ ↦ ENNReal.ofReal x :=
      hnn.mono fun x hx ↦ Real.eNorm_of_nonneg hx
    rwa [lintegral_congr_ae hae]
  exact ⟨measurable_id.aestronglyMeasurable, hfin_norm⟩

/-- For every capacity distribution with tail index $\tau < 2$ (where $1 < \tau$ holds from
`HasNorrosReittuCapacityTail`), $\Lambda_0$ has infinite mean. -/
theorem HasNorrosReittuCapacityTail.not_integrable_id_of_lt_two {μ : Measure ℝ}
    [IsProbabilityMeasure μ] {τ : ℝ} {ℓ : ℝ → ℝ}
    (h : HasNorrosReittuCapacityTail (cdf μ) τ ℓ) (hτ2 : τ < 2) :
    ¬ Integrable id μ := by
  intro hInt
  rcases hasNorrosReittuCapacityTail_aux_slowlyVarying h with ⟨hℓ', hmeas, htail⟩
  let ℓ' : ℝ → ℝ := fun x ↦ if 1 ≤ x then (1 - cdf μ x) / x ^ (-τ + 1) else 1
  have hnn : 0 ≤ᵐ[μ] (id : ℝ → ℝ) := hasNorrosReittuCapacityTail_ae_one_le h
  have hlayer : ∫⁻ x : ℝ, ENNReal.ofReal x ∂μ = ∫⁻ t in Set.Ioi 0, μ (Set.Ioi t) := by
    simpa [Set.Ioi] using MeasureTheory.lintegral_eq_lintegral_meas_lt μ hnn
      measurable_id.aemeasurable
  have hlt_top : ∫⁻ t in Set.Ioi 0, μ (Set.Ioi t) < ⊤ := hlayer ▸ hInt.lintegral_lt_top
  let δ : ℝ := (2 - τ) / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  rcases hℓ'.exists_potter_bound hmeas (by norm_num : (1 : ℝ) < 2) hδ with
    ⟨T₀, hT₀_pos, hℓ_pos, hpotter⟩
  let T : ℝ := max 1 T₀
  have hT1 : 1 ≤ T := le_max_left 1 T₀
  have hT₀ : T₀ ≤ T := le_max_right 1 T₀
  have hT_pos : 0 < T := lt_of_lt_of_le zero_lt_one hT1
  have hℓT_pos : 0 < ℓ' T := hℓ_pos T hT₀
  let c : ℝ := ℓ' T * T ^ δ / 2
  have hc_pos : 0 < c := div_pos (mul_pos hℓT_pos (Real.rpow_pos_of_pos hT_pos _)) (by norm_num)
  have hbound : ∀ t ∈ Set.Ioi T, c * t ^ (-τ + 1 - δ) ≤ t ^ (-τ + 1) * ℓ' t := by
    intro t ht
    have htT : T ≤ t := ht.le
    have ht₀ : T₀ ≤ t := hT₀.trans htT
    have ht_pos : 0 < t := lt_of_lt_of_le hT_pos htT
    have hpot := hpotter t ht₀ T hT₀
    have hdiv_le : T / t ≤ 1 := (div_le_one ht_pos).mpr htT
    have hpow1 : (T / t) ^ δ ≤ 1 := Real.rpow_le_one (div_nonneg hT_pos.le ht_pos.le) hdiv_le hδ.le
    have hpow2 : (T / t) ^ (-δ) = (t / T) ^ δ := by
      rw [Real.rpow_neg (div_nonneg hT_pos.le ht_pos.le),
        ← Real.inv_rpow (div_nonneg hT_pos.le ht_pos.le), inv_div]
    have hpow_ge1 : 1 ≤ (t / T) ^ δ :=
      Real.one_le_rpow ((one_le_div hT_pos).mpr htT) hδ.le
    have hmax : max ((T / t) ^ δ) ((T / t) ^ (-δ)) = (t / T) ^ δ := by
      rw [hpow2, max_eq_right (hpow1.trans hpow_ge1)]
    rw [hmax] at hpot
    have hℓt_pos : 0 < ℓ' t := hℓ_pos t ht₀
    have hdiv_tT : (t / T) ^ δ = t ^ δ / T ^ δ := Real.div_rpow ht_pos.le hT_pos.le δ
    have hlow : c * t ^ (-δ) ≤ ℓ' t := by
      have h1 : ℓ' T ≤ 2 * (t ^ δ / T ^ δ) * ℓ' t := by
        rwa [div_le_iff₀ hℓt_pos, hdiv_tT] at hpot
      have hc_eq : c * t ^ (-δ) = ℓ' T / (2 * (t ^ δ / T ^ δ)) := by
        dsimp [c]
        rw [Real.rpow_neg ht_pos.le]
        field_simp [hT_pos.ne', (Real.rpow_pos_of_pos hT_pos δ).ne',
          (Real.rpow_pos_of_pos ht_pos δ).ne']
      rw [hc_eq, div_le_iff₀ (mul_pos (by norm_num)
        (div_pos (Real.rpow_pos_of_pos ht_pos _) (Real.rpow_pos_of_pos hT_pos _))),
        mul_comm (ℓ' t)]
      exact h1
    have hmul_rpow : t ^ (-τ + 1) * (c * t ^ (-δ)) = c * t ^ (-τ + 1 - δ) := by
      rw [← mul_assoc, mul_comm (t ^ (-τ + 1)) c, mul_assoc, ← Real.rpow_add ht_pos]
      rfl
    calc
      c * t ^ (-τ + 1 - δ) = t ^ (-τ + 1) * (c * t ^ (-δ)) := hmul_rpow.symm
      _ ≤ t ^ (-τ + 1) * ℓ' t := mul_le_mul_of_nonneg_left hlow (Real.rpow_nonneg ht_pos.le _)
  have hIoi_lt : ∫⁻ t in Set.Ioi T, ENNReal.ofReal (c * t ^ (-τ + 1 - δ)) < ⊤ := by
    have hle1 : ∫⁻ t in Set.Ioi T, ENNReal.ofReal (c * t ^ (-τ + 1 - δ)) ≤
        ∫⁻ t in Set.Ioi T, μ (Set.Ioi t) := by
      refine setLIntegral_mono' measurableSet_Ioi fun t ht ↦ ?_
      rw [htail t (hT1.trans ht.le)]
      exact ENNReal.ofReal_le_ofReal (hbound t ht)
    have hle2 : ∫⁻ t in Set.Ioi T, μ (Set.Ioi t) ≤ ∫⁻ t in Set.Ioi 0, μ (Set.Ioi t) :=
      lintegral_mono_set (Set.Ioi_subset_Ioi hT_pos.le)
    exact lt_of_le_of_lt (hle1.trans hle2) hlt_top
  have hInt_c : IntegrableOn (fun t : ℝ ↦ c * t ^ (-τ + 1 - δ)) (Set.Ioi T) volume := by
    have hmeas_f : Measurable (fun t : ℝ ↦ c * t ^ (-τ + 1 - δ)) :=
      measurable_const.mul (measurable_id.pow_const _)
    have hfin :
        HasFiniteIntegral (fun t : ℝ ↦ c * t ^ (-τ + 1 - δ)) (volume.restrict (Set.Ioi T)) := by
      have hae : (fun t : ℝ ↦ ‖c * t ^ (-τ + 1 - δ)‖ₑ) =ᵐ[volume.restrict (Set.Ioi T)]
          fun t : ℝ ↦ ENNReal.ofReal (c * t ^ (-τ + 1 - δ)) := by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        have ht_pos : 0 < t := lt_of_lt_of_le hT_pos ht.le
        have hnn_f : 0 ≤ c * t ^ (-τ + 1 - δ) :=
          mul_nonneg hc_pos.le (Real.rpow_nonneg ht_pos.le _)
        exact Real.eNorm_of_nonneg hnn_f
      rw [HasFiniteIntegral, lintegral_congr_ae hae]
      exact hIoi_lt
    exact ⟨hmeas_f.aestronglyMeasurable, hfin⟩
  have hInt_pow : IntegrableOn (fun t : ℝ ↦ t ^ (-τ + 1 - δ)) (Set.Ioi T) volume := by
    refine IntegrableOn.congr_fun (hInt_c.const_mul c⁻¹) (fun t _ ↦ ?_) measurableSet_Ioi
    field_simp [hc_pos.ne']
  have hexp_ge : -1 ≤ -τ + 1 - δ := by dsimp [δ]; linarith
  exact (not_integrableOn_Ioi_rpow_of_neg_one_le hexp_ge) hInt_pow

/-- Finite-mean counterexample at the boundary $\tau = 2$: the continuous CDF
$F(x) = \max(0, 1 - e / (x (\log x)^2))$ on $[e, \infty)$ satisfies
`HasNorrosReittuCapacityTail F 2 ℓ` with slowly varying factor
$\ell(x) = e / (\log x)^2$ for $x \ge e$, yet the associated capacity law has finite mean $2 e$. -/
theorem capacityTail_tau_two_integrable_counterexample :
    let F : ℝ → ℝ := fun x ↦
      1 - Real.exp 1 / (max (Real.exp 1) x * (Real.log (max (Real.exp 1) x)) ^ 2)
    let ℓ : ℝ → ℝ := fun x ↦ if x < Real.exp 1 then x else Real.exp 1 / (Real.log x) ^ 2
    ∃ hF : HasNorrosReittuCapacityTail F 2 ℓ,
      Integrable id hF.isCdf.toStieltjesFunction.measure ∧
      ∫ x, x ∂hF.isCdf.toStieltjesFunction.measure = 2 * Real.exp 1 := by
  dsimp only
  let u : ℝ → ℝ := fun x ↦ max (Real.exp 1) x
  let g : ℝ → ℝ := fun x ↦ u x * (Real.log (u x)) ^ 2
  let F : ℝ → ℝ := fun x ↦ 1 - Real.exp 1 / g x
  let ℓ : ℝ → ℝ := fun x ↦ if x < Real.exp 1 then x else Real.exp 1 / (Real.log x) ^ 2
  have hu_ge : ∀ x, Real.exp 1 ≤ u x := fun x ↦ le_max_left _ _
  have hu_pos : ∀ x, 0 < u x := fun x ↦ lt_of_lt_of_le (Real.exp_pos 1) (hu_ge x)
  have hlog_ge : ∀ x, 1 ≤ Real.log (u x) := fun x ↦ by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) (hu_ge x)
  have hg_ge : ∀ x, Real.exp 1 ≤ g x := fun x ↦ by
    dsimp [g]
    have hsq : 1 ≤ (Real.log (u x)) ^ 2 := one_le_pow₀ (hlog_ge x)
    exact (hu_ge x).trans (le_mul_of_one_le_right (hu_pos x).le hsq)
  have hg_pos : ∀ x, 0 < g x := fun x ↦ lt_of_lt_of_le (Real.exp_pos 1) (hg_ge x)
  have hg_mono : Monotone g := by
    intro x y hxy
    have hu_le : u x ≤ u y := max_le_max_left _ hxy
    have hlog_le : Real.log (u x) ≤ Real.log (u y) := Real.log_le_log (hu_pos x) hu_le
    have hsq_le : (Real.log (u x)) ^ 2 ≤ (Real.log (u y)) ^ 2 := by nlinarith [hlog_ge x]
    exact mul_le_mul hu_le hsq_le (sq_nonneg _) (hu_pos y).le
  have hF_mono : Monotone F := fun x y hxy ↦
    sub_le_sub_left (div_le_div_of_nonneg_left (Real.exp_pos 1).le (hg_pos x) (hg_mono hxy)) 1
  have hF_cont : Continuous F := by
    have hu_cont : Continuous u := continuous_const.max continuous_id
    have hlog_cont : Continuous (fun x ↦ Real.log (u x)) :=
      Continuous.log hu_cont fun x ↦ (hu_pos x).ne'
    have hg_cont : Continuous g := hu_cont.mul (hlog_cont.pow 2)
    exact continuous_const.sub (continuous_const.div hg_cont fun x ↦ (hg_pos x).ne')
  have hF_le_exp : ∀ x, x ≤ Real.exp 1 → F x = 0 := by
    intro x hx
    have hu_eq : u x = Real.exp 1 := max_eq_left hx
    simp [F, g, hu_eq]
  have hF_bot : Tendsto F atBot (𝓝 0) :=
    tendsto_const_nhds.congr' (eventually_le_atBot (Real.exp 1) |>.mono fun x hx ↦
      (hF_le_exp x hx).symm)
  have hF_top : Tendsto F atTop (𝓝 1) := by
    have h0 : Tendsto (fun x : ℝ ↦ Real.exp 1 / g x) atTop (𝓝 0) := by
      refine tendsto_const_nhds.div_atTop ?_
      rw [tendsto_atTop_atTop]
      intro b
      refine ⟨max (Real.exp 1) b, fun x hx ↦ ?_⟩
      have hx_le : x ≤ g x := (le_max_right _ _).trans (le_mul_of_one_le_right (hu_pos x).le
        (one_le_pow₀ (hlog_ge x)))
      exact (le_max_right _ _).trans (hx.trans hx_le)
    simpa [F] using tendsto_const_nhds.sub h0
  have hCdf : ProbabilityTheory.IsCdf F :=
    isCdf_iff.mpr ⟨hF_mono, fun x ↦ hF_cont.continuousWithinAt, hF_bot, hF_top⟩
  have hℓ_sv : Asymptotics.IsSlowlyVarying ℓ := by
    have hbase : Asymptotics.IsSlowlyVarying (fun x : ℝ ↦ Real.exp 1 * (Real.log x)⁻¹ ^ (2 : ℝ)) :=
      (Asymptotics.isSlowlyVarying_inv_log.rpow_const 2).const_mul (Real.exp_pos 1)
    refine hbase.congr (eventually_atTop.mpr ⟨Real.exp 1, fun x hx ↦ ?_⟩)
    have hnot : ¬ x < Real.exp 1 := not_lt.mpr hx
    dsimp [ℓ]
    rw [ite_eq_right hnot]
    have hlog_pos : 0 < Real.log x := by
      have := Real.log_le_log (Real.exp_pos 1) hx
      linarith [Real.log_exp 1]
    have hinv_nn : 0 ≤ (Real.log x)⁻¹ := inv_nonneg.mpr hlog_pos.le
    rw [Real.rpow_two, inv_pow, div_eq_mul_inv]
  have htail : ∀ x : ℝ, 1 ≤ x → 1 - F x = x ^ (-(2 : ℝ) + 1) * ℓ x := by
    intro x hx
    have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one hx
    have hrpow : x ^ (-(2 : ℝ) + 1) = x⁻¹ := by
      rw [show -(2 : ℝ) + 1 = -1 by norm_num, Real.rpow_neg_one]
    by_cases hlt : x < Real.exp 1
    · rw [hF_le_exp x hlt.le, sub_zero, hrpow]
      dsimp [ℓ]
      rw [ite_eq_left hlt, inv_mul_cancel₀ hx0.ne']
    · have hge : Real.exp 1 ≤ x := le_of_not_gt hlt
      have hu_eq : u x = x := max_eq_right hge
      dsimp [F, g, ℓ]
      rw [ite_eq_right hlt, hu_eq, sub_sub_cancel, hrpow]
      ring
  have hF_lt1 : ∀ x : ℝ, x < 1 → F x = 0 := fun x hx ↦ by
    have hexp1 : (1 : ℝ) < Real.exp 1 := Real.one_lt_exp_iff.mpr zero_lt_one
    exact hF_le_exp x (hx.trans hexp1).le
  have hF : HasNorrosReittuCapacityTail F 2 ℓ :=
    hasNorrosReittuCapacityTail_iff.mpr ⟨hCdf, by norm_num, hℓ_sv, htail, hF_lt1⟩
  let μ := hF.isCdf.toStieltjesFunction.measure
  have : IsProbabilityMeasure μ := hF.isCdf.isProbabilityMeasure_measure
  have hcdf_eq : cdf μ = F := hF.isCdf.cdf_measure
  have hnn : 0 ≤ᵐ[μ] (id : ℝ → ℝ) := hasNorrosReittuCapacityTail_ae_one_le (hcdf_eq ▸ hF)
  have hμ_Ioi : ∀ t : ℝ, μ.real (Set.Ioi t) = 1 - F t := fun t ↦ by
    rw [MeasureTheory.Measure.measureReal_Ioi_eq_one_sub_cdf, hcdf_eq]
  let G : ℝ → ℝ := fun t ↦ -(Real.exp 1 / Real.log t)
  have hderiv : ∀ t ∈ Set.Ioi (Real.exp 1),
      HasDerivAt G (Real.exp 1 / (t * (Real.log t) ^ 2)) t := by
    intro t ht
    have ht_pos : 0 < t := lt_trans (Real.exp_pos 1) ht
    have hlog_pos : 0 < Real.log t := by
      have := Real.log_le_log (Real.exp_pos 1) ht.le
      linarith [Real.log_exp 1]
    have hd_log : HasDerivAt Real.log t⁻¹ t := Real.hasDerivAt_log ht_pos.ne'
    have hd_inv : HasDerivAt (fun x ↦ (Real.log x)⁻¹) (-(t⁻¹ / (Real.log t) ^ 2)) t := by
      convert hd_log.inv hlog_pos.ne' using 1
      ring
    have hd_mul := (hd_inv.const_mul (Real.exp 1)).neg
    convert hd_mul using 1
    · ext x
      dsimp [G]
      ring
    · field_simp [ht_pos.ne', hlog_pos.ne']
  have hG_cont : ContinuousWithinAt G (Set.Ici (Real.exp 1)) (Real.exp 1) := by
    refine ContinuousAt.continuousWithinAt ?_
    refine ContinuousAt.neg (continuousAt_const.div ?_ ?_)
    · exact Real.continuousAt_log (Real.exp_pos 1).ne'
    · simp
  have hG_tend : Tendsto G atTop (𝓝 0) := by
    have h0 : Tendsto (fun t : ℝ ↦ Real.exp 1 / Real.log t) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
    simpa [G] using h0.neg
  have hIoi_int_eq := MeasureTheory.integral_Ioi_of_hasDerivAt_of_nonneg hG_cont hderiv
    (fun t ht ↦ div_nonneg (Real.exp_pos 1).le
      (mul_nonneg (lt_trans (Real.exp_pos 1) ht).le (sq_nonneg _))) hG_tend
  have hIoi_val : ∫ t in Set.Ioi (Real.exp 1), Real.exp 1 / (t * (Real.log t) ^ 2) =
      Real.exp 1 := by
    rw [hIoi_int_eq]
    simp [G]
  have hIoi_integrable :
      IntegrableOn (fun t : ℝ ↦ Real.exp 1 / (t * (Real.log t) ^ 2)) (Set.Ioi (Real.exp 1)) := by
    refine integrableOn_Ioi_of_intervalIntegral_norm_bounded (Real.exp 1) (Real.exp 1)
      (fun b : ℝ ↦ ?_) tendsto_id ?_
    · dsimp only [id]
      by_cases hb : Real.exp 1 ≤ b
      · have hcontOn : ContinuousOn (fun t : ℝ ↦ Real.exp 1 / (t * (Real.log t) ^ 2))
            (Set.uIcc (Real.exp 1) b) := by
          intro t ht
          rw [Set.uIcc_of_le hb] at ht
          have ht_ge : Real.exp 1 ≤ t := ht.1
          have ht_pos : 0 < t := lt_of_lt_of_le (Real.exp_pos 1) ht_ge
          have hlog_pos : 0 < Real.log t := by
            have := Real.log_le_log (Real.exp_pos 1) ht_ge
            linarith [Real.log_exp 1]
          exact (continuousAt_const.div (continuousAt_id.mul
            ((Real.continuousAt_log ht_pos.ne').pow 2))
            (mul_ne_zero ht_pos.ne' (pow_ne_zero 2 hlog_pos.ne'))).continuousWithinAt
        rw [← Set.uIoc_of_le hb]
        exact hcontOn.integrableOn_uIcc.mono_set Set.uIoc_subset_uIcc
      · have hb' : b ≤ Real.exp 1 := le_of_not_ge hb
        rw [Set.Ioc_eq_empty (not_lt.mpr hb')]
        exact integrableOn_empty
    · refine eventually_atTop.mpr ⟨Real.exp 1, fun b hb ↦ ?_⟩
      dsimp only [id]
      have hderiv_on : ∀ t ∈ Set.uIcc (Real.exp 1) b,
          HasDerivAt G (Real.exp 1 / (t * (Real.log t) ^ 2)) t := by
        intro t ht
        rw [Set.uIcc_of_le hb] at ht
        have ht_ge : Real.exp 1 ≤ t := ht.1
        have ht_pos : 0 < t := lt_of_lt_of_le (Real.exp_pos 1) ht_ge
        have hlog_pos : 0 < Real.log t := by
          have := Real.log_le_log (Real.exp_pos 1) ht_ge
          linarith [Real.log_exp 1]
        have hd_log : HasDerivAt Real.log t⁻¹ t := Real.hasDerivAt_log ht_pos.ne'
        have hd_inv : HasDerivAt (fun x ↦ (Real.log x)⁻¹) (-(t⁻¹ / (Real.log t) ^ 2)) t := by
          convert hd_log.inv hlog_pos.ne' using 1
          ring
        convert (hd_inv.const_mul (Real.exp 1)).neg using 1
        · ext x; dsimp [G]; ring
        · field_simp [ht_pos.ne', hlog_pos.ne']
      have hint_ab : IntervalIntegrable (fun t : ℝ ↦ Real.exp 1 / (t * (Real.log t) ^ 2))
          volume (Real.exp 1) b := by
        refine ContinuousOn.intervalIntegrable ?_
        intro t ht
        rw [Set.uIcc_of_le hb] at ht
        have ht_pos : 0 < t := lt_of_lt_of_le (Real.exp_pos 1) ht.1
        have hlog_pos : 0 < Real.log t := by
          have := Real.log_le_log (Real.exp_pos 1) ht.1
          linarith [Real.log_exp 1]
        exact (continuousAt_const.div (continuousAt_id.mul
          ((Real.continuousAt_log ht_pos.ne').pow 2))
          (mul_ne_zero ht_pos.ne' (pow_ne_zero 2 hlog_pos.ne'))).continuousWithinAt
      have hnn_norm : Set.EqOn
          (fun t : ℝ ↦ ‖Real.exp 1 / (t * (Real.log t) ^ 2)‖)
          (fun t : ℝ ↦ Real.exp 1 / (t * (Real.log t) ^ 2)) (Set.uIcc (Real.exp 1) b) := by
        intro t ht
        rw [Set.uIcc_of_le hb] at ht
        have ht_pos : 0 < t := lt_of_lt_of_le (Real.exp_pos 1) ht.1
        exact Real.norm_of_nonneg (div_nonneg (Real.exp_pos 1).le
          (mul_nonneg ht_pos.le (sq_nonneg _)))
      rw [intervalIntegral.integral_congr hnn_norm,
        intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_on hint_ab]
      have hlog_b : 0 < Real.log b := by
        have := Real.log_le_log (Real.exp_pos 1) hb
        linarith [Real.log_exp 1]
      dsimp [G]
      simp only [Real.log_exp, div_one, sub_neg_eq_add]
      have hnonpos : -(Real.exp 1 / Real.log b) ≤ 0 :=
        neg_nonpos.mpr (div_nonneg (Real.exp_pos 1).le hlog_b.le)
      linarith
  have hμ_Ioi_eq : ∀ t : ℝ, Real.exp 1 ≤ t → 1 - F t = Real.exp 1 / (t * (Real.log t) ^ 2) := by
    intro t ht
    dsimp [F, g, u]
    rw [max_eq_right ht, sub_sub_cancel]
  have hlayer : ∫⁻ x : ℝ, ENNReal.ofReal x ∂μ = ∫⁻ t in Set.Ioi 0, μ (Set.Ioi t) := by
    simpa [Set.Ioi] using MeasureTheory.lintegral_eq_lintegral_meas_lt μ hnn
      measurable_id.aemeasurable
  have hlt1 : ∫⁻ t in Set.Ioc 0 (Real.exp 1), μ (Set.Ioi t) < ⊤ :=
    setLIntegral_lt_top_of_le_nnreal (measure_Ioc_lt_top.ne) ⟨1, fun _ _ ↦ prob_le_one⟩
  have hlt2 : ∫⁻ t in Set.Ioi (Real.exp 1), μ (Set.Ioi t) < ⊤ := by
    have hcongr : ∫⁻ t in Set.Ioi (Real.exp 1), μ (Set.Ioi t) =
        ∫⁻ t in Set.Ioi (Real.exp 1), ENNReal.ofReal (Real.exp 1 / (t * (Real.log t) ^ 2)) := by
      refine setLIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
      rw [← ofReal_measureReal (measure_ne_top μ _), hμ_Ioi t, hμ_Ioi_eq t ht.le]
    rw [hcongr]
    exact hIoi_integrable.setLIntegral_lt_top
  have hfin_ofReal : ∫⁻ x : ℝ, ENNReal.ofReal x ∂μ < ⊤ := by
    have hsplit : ∫⁻ t in Set.Ioi (0 : ℝ), μ (Set.Ioi t) ≤
        (∫⁻ t in Set.Ioc 0 (Real.exp 1), μ (Set.Ioi t)) +
          ∫⁻ t in Set.Ioi (Real.exp 1), μ (Set.Ioi t) := by
      rw [← Set.Ioc_union_Ioi_eq_Ioi (Real.exp_pos 1).le]
      exact lintegral_union_le _ _ _
    exact lt_of_le_of_lt (hlayer ▸ hsplit) (ENNReal.add_lt_top.mpr ⟨hlt1, hlt2⟩)
  have hInt : Integrable id μ := by
    refine ⟨measurable_id.aestronglyMeasurable, ?_⟩
    have hae : (fun x : ℝ ↦ ‖id x‖ₑ) =ᵐ[μ] fun x : ℝ ↦ ENNReal.ofReal x :=
      hnn.mono fun x hx ↦ Real.eNorm_of_nonneg hx
    rw [HasFiniteIntegral, lintegral_congr_ae hae]
    exact hfin_ofReal
  have hint_eq : ∫ x : ℝ, x ∂μ = 2 * Real.exp 1 := by
    rw [show (∫ x : ℝ, x ∂μ) = ∫ t in Set.Ioi 0, μ.real {a : ℝ | t < a} from
      hInt.integral_eq_integral_meas_lt hnn]
    have hset_eq : (fun t : ℝ ↦ μ.real {a : ℝ | t < a}) = fun t : ℝ ↦ 1 - F t := by
      ext t
      exact hμ_Ioi t
    simp_rw [hset_eq]
    have hdisj : Disjoint (Set.Ioc 0 (Real.exp 1)) (Set.Ioi (Real.exp 1)) :=
      Set.Ioc_disjoint_Ioi_same
    have hint_on1 : IntegrableOn (fun t : ℝ ↦ 1 - F t) (Set.Ioc 0 (Real.exp 1)) := by
      refine (integrableOn_const (C := 1) (hs := measure_Ioc_lt_top.ne)).congr_fun
        (fun t ht ↦ ?_) measurableSet_Ioc
      rw [hF_le_exp t ht.2, sub_zero]
    have hint_on2 : IntegrableOn (fun t : ℝ ↦ 1 - F t) (Set.Ioi (Real.exp 1)) :=
      hIoi_integrable.congr_fun (fun t ht ↦ (hμ_Ioi_eq t ht.le).symm) measurableSet_Ioi
    rw [← Set.Ioc_union_Ioi_eq_Ioi (Real.exp_pos 1).le,
      setIntegral_union hdisj measurableSet_Ioi hint_on1 hint_on2]
    have hi1 : ∫ t in Set.Ioc 0 (Real.exp 1), (1 - F t) = Real.exp 1 := by
      have hcon : ∫ t in Set.Ioc 0 (Real.exp 1), (1 - F t) =
          ∫ _ in Set.Ioc 0 (Real.exp 1), (1 : ℝ) := by
        refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
        rw [hF_le_exp t ht.2, sub_zero]
      rw [hcon, setIntegral_const, smul_eq_mul, mul_one, Real.volume_real_Ioc_of_le
        (Real.exp_pos 1).le, sub_zero]
    have hi2 : ∫ t in Set.Ioi (Real.exp 1), (1 - F t) = Real.exp 1 := by
      have hcon : ∫ t in Set.Ioi (Real.exp 1), (1 - F t) =
          ∫ t in Set.Ioi (Real.exp 1), Real.exp 1 / (t * (Real.log t) ^ 2) := by
        refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ hμ_Ioi_eq t ht.le
      rw [hcon, hIoi_val]
    rw [hi1, hi2]
    ring
  exact ⟨hF, hInt, hint_eq⟩

end

end Papers.arxiv_2505_09713

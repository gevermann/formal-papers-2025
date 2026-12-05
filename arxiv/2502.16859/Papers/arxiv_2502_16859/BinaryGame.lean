module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Steven D Miller,
"The Kelly Criterion And Utility Function Optimisation For Stochastic Binary Games:
Submartingale And Supermartingale Regimes", arXiv:2502.16859 (v1),
https://arxiv.org/abs/2502.16859. Original paper copyright (c) 2025 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Probability.Distributions.Binomial
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.Moments.Basic
import TauCeti.Probability.Distributions.Binomial.Basic
import TauCeti.Probability.Distributions.Binomial.Complement
import TauCeti.Probability.Moments.Covariance

/-!
# Stochastic Binary Games, Kelly Wealth Recursion, and Binomial Moments

This module formalizes the probabilistic foundations of repeated binary wagering games from
Section 2 (Definitions 2.1–2.2 and Lemmas 2.3–2.5), Section 3 (the wealth recursion and
multiplicative factorization in Lemma 3.1), and Appendix A (Definition A.1 and Lemma A.2) of
Steven D Miller, *The Kelly Criterion And Utility Function Optimisation For Stochastic Binary
Games: Submartingale And Supermartingale Regimes* (`arXiv:2502.16859v1`), under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

All random-variable theorems are proved over an arbitrary measurable space `(Ω, P)` carrying an
independent `{1, -1}`-valued Bernoulli sequence `Z : ℕ → Ω → ℝ` with success parameter
`p : unitInterval`, alongside a concrete canonical realization on `(ℕ → ℝ, bernoulliGameMeasure p)`
constructed via `Measure.infinitePi`.

## Main declarations

- **Canonical path space and single-trial laws**:
  `bernoulliGameMeasure`, `bernoulliOutcome`, `isProbabilityMeasure_bernoulliGameMeasure`,
  `iIndepFun_bernoulliOutcome`, `hasLaw_bernoulliOutcome`,
  `measureReal_eq_one_of_hasLaw_bernoulli_pm_one`,
  `measureReal_eq_neg_one_of_hasLaw_bernoulli_pm_one`,
  `ae_eq_one_or_neg_one_of_hasLaw_bernoulli_pm_one`,
  `integral_of_hasLaw_bernoulli_pm_one`, `variance_of_hasLaw_bernoulli_pm_one`.
- **Win count, loss count, net wins, edge, and binomial laws**:
  `winCount`, `lossCount`, `netWins`, `kellyEdge`, `winCount_add_lossCount_eq`,
  `netWins_eq_two_mul_winCount_sub`, `sum_eq_netWins`, `hasLaw_winCount`, `hasLaw_cast_winCount`,
  `hasLaw_lossCount`, `hasLaw_cast_lossCount`, `measureReal_winCount_eq`,
  `measureReal_lossCount_eq`, `sum_measureReal_winCount_eq_one`,
  `sum_measureReal_lossCount_eq_one`, `measureReal_winCount_succ_inter_succ`,
  `measureReal_winCount_succ_inter_self`, `div_measureReal_winCount_succ_inter_succ`,
  `div_measureReal_winCount_succ_inter_self`, `measureReal_lossCount_succ_inter_succ`,
  `measureReal_lossCount_succ_inter_self`, `div_measureReal_lossCount_succ_inter_succ`,
  `div_measureReal_lossCount_succ_inter_self`.
- **Proportional-betting wealth recursion and binomial factorization**:
  `kellyWealth`, `kellyBet`, `kellyWealth_succ_mul`, `kellyWealth_eq_add_sum`,
  `kellyWealth_eq_mul_prod`, `kellyWealth_eq_pow_winCount_lossCount`,
  `ae_kellyWealth_eq_pow_winCount_lossCount`, `kellyWealth_pos`, `kellyWealth_nonneg`,
  `memLp_kellyWealth`, `integrable_kellyWealth`, `integral_kellyWealth_eq_add_integral_sum`.
- **Moments, covariance, net-wins variance, and counterexamples**:
  `integral_winCount`, `integral_div_winCount`, `integral_lossCount`, `integral_div_lossCount`,
  `variance_winCount`, `variance_lossCount`, `sqrt_variance_winCount`, `sqrt_variance_lossCount`,
  `cov_winCount_lossCount`, `cov_of_indepFun_binomial`, `errata_lem_2_4_cov_lt_zero`,
  `errata_lem_2_4_cov_ne_zero`, `errata_lem_2_4_not_indepFun`,
  `errata_lem_2_4_cov_ne_zero_three_fifths`, `integral_netWins`, `variance_netWins`,
  `sqrt_variance_netWins`, `variance_sub_of_indepFun_binomial`,
  `sqrt_variance_sub_of_indepFun_binomial`, `errata_lem_2_5_variance_ne`,
  `errata_lem_2_5_variance_ne_three_fifths`.
- **Binomial moment generating functions and power expectations**:
  `mgf_winCount_eq_sum`, `mgf_lossCount_eq_sum`, `mgf_winCount`, `mgf_lossCount`,
  `integral_one_add_pow_winCount`, `integral_one_sub_pow_lossCount`.

## Source correspondence

- **Definition 2.1 & eqs. `(2.1)`–`(2.10)`** (`KELLYBINARYFINAL.tex:102-147`):
  `bernoulliGameMeasure`, `bernoulliOutcome`, `winCount`, `lossCount`,
  `measureReal_eq_one_of_hasLaw_bernoulli_pm_one`,
  `measureReal_eq_neg_one_of_hasLaw_bernoulli_pm_one`, `hasLaw_winCount`, `hasLaw_lossCount`,
  `measureReal_winCount_eq`, `measureReal_lossCount_eq`, `measureReal_winCount_one_eq_one`,
  `measureReal_lossCount_one_eq_one`, `sum_measureReal_winCount_eq_one`,
  `sum_measureReal_lossCount_eq_one`, and the one-step Markov transition identities
  `div_measureReal_winCount_succ_inter_succ`, `div_measureReal_winCount_succ_inter_self`,
  `div_measureReal_lossCount_succ_inter_succ`, `div_measureReal_lossCount_succ_inter_self`.
- **Definition 2.2 & eqs. `(2.11)`–`(2.16)`** (`KELLYBINARYFINAL.tex:148-171`):
  `kellyEdge`, `kellyEdge_pos_iff`, `kellyEdge_one_half`, `kellyWealth`, `kellyBet`,
  `kellyWealth_eq_add_sum`, `integral_kellyWealth_eq_add_integral_sum`.
- **Lemma 2.3 & eqs. `(2.17)`–`(2.23)`** (`KELLYBINARYFINAL.tex:172-207`):
  `integral_winCount`, `integral_div_winCount`, `integral_lossCount`, `integral_div_lossCount`,
  `variance_winCount`, `variance_lossCount`, `sqrt_variance_winCount`, `sqrt_variance_lossCount`.
- **Lemma 2.4 & eq. `(2.24)`** (`KELLYBINARYFINAL.tex:208-219`):
  `cov_winCount_lossCount` (single-game exact covariance), `cov_of_indepFun_binomial` (independent
  two-sample counterpart), and `errata_lem_2_4_cov_ne_zero` / `errata_lem_2_4_not_indepFun`.
- **Lemma 2.5 & eqs. `(2.26)`–`(2.27)`** (`KELLYBINARYFINAL.tex:220-240`):
  `netWins`, `variance_netWins` and `sqrt_variance_netWins` (single-game exact net-wins variance
  and volatility), `variance_sub_of_indepFun_binomial` (independent two-sample counterpart), and
  `errata_lem_2_5_variance_ne`.
- **Section 3 eqs. `(3.1)`–`(3.4)` & Lemma 3.1 (`(3.5)`–`(3.10)`)**
  (`KELLYBINARYFINAL.tex:323-376`): `kellyWealth_succ_mul`, `kellyWealth_eq_mul_prod`,
  `kellyWealth_eq_pow_winCount_lossCount`, `ae_kellyWealth_eq_pow_winCount_lossCount`,
  `integral_kellyWealth_eq_add_sum_integral`.
- **Appendix A, Definition A.1 & Lemma A.2 (`(A.1)`–`(A.5)`)**
  (`KELLYBINARYFINAL.tex:1058-1098`): `mgf_winCount_eq_sum`, `mgf_lossCount_eq_sum`,
  `mgf_winCount`, `mgf_lossCount`, `integral_one_add_pow_winCount`,
  `integral_one_sub_pow_lossCount`.
-/

@[expose] public section

namespace Papers.arxiv_2502_16859

open MeasureTheory ProbabilityTheory Set Finset
open scoped ENNReal NNReal ProbabilityTheory

/-! ### Canonical Bernoulli binary game space -/

section CanonicalSpace

/-- Canonical sample-space probability measure on `ℕ → ℝ` for an infinite sequence of independent
binary trials taking values `1` with probability `p` and `-1` with probability `1 - p`. -/
noncomputable def bernoulliGameMeasure (p : unitInterval) : Measure (ℕ → ℝ) :=
  Measure.infinitePi (fun _ : ℕ ↦ Ber((1 : ℝ), (-1 : ℝ), p))

lemma bernoulliGameMeasure_def (p : unitInterval) :
    bernoulliGameMeasure p = Measure.infinitePi (fun _ : ℕ ↦ Ber((1 : ℝ), (-1 : ℝ), p)) :=
  rfl

/-- Coordinate outcome of the `i`-th trial on the canonical path space `ℕ → ℝ`. -/
def bernoulliOutcome (i : ℕ) (ω : ℕ → ℝ) : ℝ := ω i

lemma bernoulliOutcome_def (i : ℕ) (ω : ℕ → ℝ) : bernoulliOutcome i ω = ω i := rfl

@[simp, grind =]
lemma bernoulliOutcome_apply (i : ℕ) (ω : ℕ → ℝ) : bernoulliOutcome i ω = ω i := rfl

/-- Coordinate evaluation `bernoulliOutcome i` on `ℕ → ℝ` is measurable. -/
@[fun_prop]
theorem measurable_bernoulliOutcome (i : ℕ) : Measurable (bernoulliOutcome i) :=
  measurable_pi_apply i

/-- The canonical binary game measure is a probability measure. -/
instance isProbabilityMeasure_bernoulliGameMeasure (p : unitInterval) :
    IsProbabilityMeasure (bernoulliGameMeasure p) := by
  rw [bernoulliGameMeasure_def]
  infer_instance

/-- The coordinate trial outcomes are mutually independent under `bernoulliGameMeasure p`. -/
theorem iIndepFun_bernoulliOutcome (p : unitInterval) :
    iIndepFun bernoulliOutcome (bernoulliGameMeasure p) := by
  rw [bernoulliGameMeasure_def]
  exact iIndepFun_infinitePi (P := fun _ : ℕ ↦ Ber((1 : ℝ), (-1 : ℝ), p))
    (X := fun _ (x : ℝ) ↦ x) (fun _ ↦ measurable_id)

/-- Each coordinate outcome has the `{1, -1}`-valued Bernoulli law with parameter `p` under
`bernoulliGameMeasure p`. -/
theorem hasLaw_bernoulliOutcome (p : unitInterval) (i : ℕ) :
    HasLaw (bernoulliOutcome i) Ber((1 : ℝ), (-1 : ℝ), p) (bernoulliGameMeasure p) := by
  rw [bernoulliGameMeasure_def]
  exact (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ Ber((1 : ℝ), (-1 : ℝ), p)) i).hasLaw

end CanonicalSpace

/-! ### Single-trial `{1, -1}` Bernoulli properties -/

section SingleTrial

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℝ} {p : unitInterval}

/-- A random variable with law `Ber(1, -1, p)` takes the value `1` with probability `p`. -/
theorem measureReal_eq_one_of_hasLaw_bernoulli_pm_one
    (hX : HasLaw X Ber((1 : ℝ), (-1 : ℝ), p) P) :
    P.real {ω | X ω = 1} = p := by
  rw [hX.measureReal_eq (p := (· = (1 : ℝ))) (measurableSet_singleton 1)]
  exact bernoulliMeasure_real_apply_of_mem_of_notMem p (measurableSet_singleton 1) rfl (by norm_num)

/-- A random variable with law `Ber(1, -1, p)` takes the value `-1` with probability `1 - p`. -/
theorem measureReal_eq_neg_one_of_hasLaw_bernoulli_pm_one
    (hX : HasLaw X Ber((1 : ℝ), (-1 : ℝ), p) P) :
    P.real {ω | X ω = -1} = 1 - (p : ℝ) := by
  rw [hX.measureReal_eq (p := (· = (-1 : ℝ))) (measurableSet_singleton (-1))]
  exact bernoulliMeasure_real_apply_of_notMem_of_mem p (measurableSet_singleton (-1))
    (by norm_num) rfl

/-- A random variable with law `Ber(1, -1, p)` almost surely takes values in `{1, -1}`. -/
theorem ae_eq_one_or_neg_one_of_hasLaw_bernoulli_pm_one
    (hX : HasLaw X Ber((1 : ℝ), (-1 : ℝ), p) P) :
    ∀ᵐ ω ∂P, X ω = 1 ∨ X ω = -1 := by
  have hmeas : MeasurableSet {x : ℝ | ¬(x = 1 ∨ x = -1)} :=
    ((measurableSet_singleton (1 : ℝ)).union (measurableSet_singleton (-1 : ℝ))).compl
  rw [ae_iff, hX.measure_eq hmeas]
  exact bernoulliMeasure_apply_of_notMem_of_notMem p hmeas (by simp) (by simp)

/-- A random variable with law `Ber(1, -1, p)` belongs to `L^q` for every `q : ℝ≥0∞`. -/
theorem memLp_of_hasLaw_bernoulli_pm_one
    (hX : HasLaw X Ber((1 : ℝ), (-1 : ℝ), p) P) (q : ℝ≥0∞) :
    MemLp X q P := by
  let _ : IsProbabilityMeasure P := hX.isProbabilityMeasure
  refine MemLp.of_bound hX.aemeasurable.aestronglyMeasurable 1 ?_
  filter_upwards [ae_eq_one_or_neg_one_of_hasLaw_bernoulli_pm_one hX] with ω hω
  rcases hω with h1 | hneg1
  · simp [h1]
  · simp [hneg1]

/-- A random variable with law `Ber(1, -1, p)` is integrable. -/
theorem integrable_of_hasLaw_bernoulli_pm_one
    (hX : HasLaw X Ber((1 : ℝ), (-1 : ℝ), p) P) :
    Integrable X P :=
  memLp_one_iff_integrable.mp (memLp_of_hasLaw_bernoulli_pm_one hX 1)

/-- The expectation of a `{1, -1}`-valued Bernoulli random variable with win probability `p` is
`2 * p - 1`. -/
theorem integral_of_hasLaw_bernoulli_pm_one
    (hX : HasLaw X Ber((1 : ℝ), (-1 : ℝ), p) P) :
    P[X] = 2 * (p : ℝ) - 1 := by
  rw [hX.integral_eq, integral_bernoulliMeasure]
  simp only [smul_eq_mul]
  ring

/-- The variance of a `{1, -1}`-valued Bernoulli random variable with win probability `p` is
`4 * p * (1 - p)`. -/
theorem variance_of_hasLaw_bernoulli_pm_one
    (hX : HasLaw X Ber((1 : ℝ), (-1 : ℝ), p) P) :
    Var[X; P] = 4 * (p : ℝ) * (1 - (p : ℝ)) := by
  rw [hX.variance_eq, variance_eq_integral aemeasurable_id, integral_bernoulliMeasure,
    integral_bernoulliMeasure]
  simp only [id_eq, smul_eq_mul]
  ring

end SingleTrial

/-! ### Win count, loss count, net wins, and statistical edge -/

section CountsAndEdge

variable {Ω : Type*}

/-- Number of wins (`Z i ω = 1`) in the first `N` trials of a binary outcome process `Z`. -/
noncomputable def winCount (Z : ℕ → Ω → ℝ) (N : ℕ) (ω : Ω) : ℕ :=
  ∑ i ∈ Finset.range N, ({1} : Set ℝ).indicator 1 (Z i ω)

lemma winCount_def (Z : ℕ → Ω → ℝ) (N : ℕ) (ω : Ω) :
    winCount Z N ω = ∑ i ∈ Finset.range N, ({1} : Set ℝ).indicator 1 (Z i ω) :=
  rfl

@[simp, grind =]
lemma winCount_zero (Z : ℕ → Ω → ℝ) (ω : Ω) : winCount Z 0 ω = 0 := by
  simp [winCount_def]

@[simp, grind =]
lemma winCount_succ (Z : ℕ → Ω → ℝ) (N : ℕ) (ω : Ω) :
    winCount Z (N + 1) ω = winCount Z N ω + ({1} : Set ℝ).indicator 1 (Z N ω) :=
  Finset.sum_range_succ _ N

lemma winCount_succ_of_eq_one {Z : ℕ → Ω → ℝ} {N : ℕ} {ω : Ω} (h : Z N ω = 1) :
    winCount Z (N + 1) ω = winCount Z N ω + 1 := by
  simp [winCount_succ, h]

lemma winCount_succ_of_ne_one {Z : ℕ → Ω → ℝ} {N : ℕ} {ω : Ω} (h : Z N ω ≠ 1) :
    winCount Z (N + 1) ω = winCount Z N ω := by
  simp [winCount_succ, h]

/-- The win count over `N` trials never exceeds `N`. -/
theorem winCount_le (Z : ℕ → Ω → ℝ) (N : ℕ) (ω : Ω) : winCount Z N ω ≤ N := by
  rw [winCount_def]
  calc
    ∑ i ∈ Finset.range N, ({1} : Set ℝ).indicator (1 : ℝ → ℕ) (Z i ω)
      ≤ ∑ _i ∈ Finset.range N, 1 := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        by_cases h : Z i ω = 1 <;> simp [h]
    _ = N := by simp

/-- Number of losses (`Z i ω = -1`) in the first `N` trials of a binary outcome process `Z`. -/
noncomputable def lossCount (Z : ℕ → Ω → ℝ) (N : ℕ) (ω : Ω) : ℕ :=
  ∑ i ∈ Finset.range N, ({-1} : Set ℝ).indicator 1 (Z i ω)

lemma lossCount_def (Z : ℕ → Ω → ℝ) (N : ℕ) (ω : Ω) :
    lossCount Z N ω = ∑ i ∈ Finset.range N, ({-1} : Set ℝ).indicator 1 (Z i ω) :=
  rfl

@[simp, grind =]
lemma lossCount_zero (Z : ℕ → Ω → ℝ) (ω : Ω) : lossCount Z 0 ω = 0 := by
  simp [lossCount_def]

@[simp, grind =]
lemma lossCount_succ (Z : ℕ → Ω → ℝ) (N : ℕ) (ω : Ω) :
    lossCount Z (N + 1) ω = lossCount Z N ω + ({-1} : Set ℝ).indicator 1 (Z N ω) :=
  Finset.sum_range_succ _ N

lemma lossCount_succ_of_eq_neg_one {Z : ℕ → Ω → ℝ} {N : ℕ} {ω : Ω} (h : Z N ω = -1) :
    lossCount Z (N + 1) ω = lossCount Z N ω + 1 := by
  simp [lossCount_succ, h]

lemma lossCount_succ_of_ne_neg_one {Z : ℕ → Ω → ℝ} {N : ℕ} {ω : Ω} (h : Z N ω ≠ -1) :
    lossCount Z (N + 1) ω = lossCount Z N ω := by
  simp [lossCount_succ, h]

/-- The loss count over `N` trials never exceeds `N`. -/
theorem lossCount_le (Z : ℕ → Ω → ℝ) (N : ℕ) (ω : Ω) : lossCount Z N ω ≤ N := by
  rw [lossCount_def]
  calc
    ∑ i ∈ Finset.range N, ({-1} : Set ℝ).indicator (1 : ℝ → ℕ) (Z i ω)
      ≤ ∑ _i ∈ Finset.range N, 1 := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        by_cases h : Z i ω = -1 <;> simp [h]
    _ = N := by simp

/-- Net number of wins `(winCount Z N ω : ℝ) - (lossCount Z N ω : ℝ)` in the first `N` trials. -/
noncomputable def netWins (Z : ℕ → Ω → ℝ) (N : ℕ) (ω : Ω) : ℝ :=
  (winCount Z N ω : ℝ) - (lossCount Z N ω : ℝ)

lemma netWins_def (Z : ℕ → Ω → ℝ) (N : ℕ) (ω : Ω) :
    netWins Z N ω = (winCount Z N ω : ℝ) - (lossCount Z N ω : ℝ) :=
  rfl

@[simp, grind =]
lemma netWins_zero (Z : ℕ → Ω → ℝ) (ω : Ω) : netWins Z 0 ω = 0 := by
  simp [netWins_def]

@[simp, grind =]
lemma netWins_succ (Z : ℕ → Ω → ℝ) (N : ℕ) (ω : Ω) :
    netWins Z (N + 1) ω =
      netWins Z N ω +
        (((({1} : Set ℝ).indicator 1 (Z N ω) : ℕ) : ℝ) -
          ((({-1} : Set ℝ).indicator 1 (Z N ω) : ℕ) : ℝ)) := by
  simp only [netWins_def, winCount_succ, lossCount_succ, Nat.cast_add]
  ring

/-- Statistical edge `p - (1 - p)` of a binary game with win probability `p`. -/
def kellyEdge (p : ℝ) : ℝ := p - (1 - p)

lemma kellyEdge_def (p : ℝ) : kellyEdge p = p - (1 - p) := rfl

/-- The statistical edge equals `2 * p - 1`. -/
theorem kellyEdge_eq_two_mul_sub_one (p : ℝ) : kellyEdge p = 2 * p - 1 := by
  rw [kellyEdge_def]
  ring

/-- The statistical edge is strictly positive if and only if `1 / 2 < p`. -/
@[simp, grind =]
theorem kellyEdge_pos_iff {p : ℝ} : 0 < kellyEdge p ↔ 1 / 2 < p := by
  rw [kellyEdge_def]
  constructor <;> intro h <;> linarith

/-- The statistical edge is strictly negative if and only if `p < 1 / 2`. -/
@[simp, grind =]
theorem kellyEdge_neg_iff {p : ℝ} : kellyEdge p < 0 ↔ p < 1 / 2 := by
  rw [kellyEdge_def]
  constructor <;> intro h <;> linarith

/-- The statistical edge vanishes at `2⁻¹`. -/
@[simp, grind =]
theorem kellyEdge_two_inv : kellyEdge 2⁻¹ = 0 := by
  rw [kellyEdge_def]
  norm_num

/-- The statistical edge vanishes for a fair game (`p = 1 / 2`). -/
@[grind =]
theorem kellyEdge_one_half : kellyEdge (1 / 2) = 0 := by
  rw [kellyEdge_def]
  norm_num

/-- When every trial outcome in `0, ..., N - 1` lies in `{1, -1}`, the win count and loss count
partition `N`. -/
theorem winCount_add_lossCount_eq {Z : ℕ → Ω → ℝ} {N : ℕ} {ω : Ω}
    (hZ : ∀ i < N, Z i ω = 1 ∨ Z i ω = -1) :
    winCount Z N ω + lossCount Z N ω = N := by
  rw [winCount_def, lossCount_def, ← Finset.sum_add_distrib]
  have hterm : ∀ i ∈ Finset.range N,
      ({1} : Set ℝ).indicator (1 : ℝ → ℕ) (Z i ω) +
        ({-1} : Set ℝ).indicator (1 : ℝ → ℕ) (Z i ω) = 1 := by
    intro i hi
    rcases hZ i (Finset.mem_range.mp hi) with h1 | hneg1
    · have hne : (1 : ℝ) ≠ -1 := by norm_num
      simp [h1, hne]
    · have hne : (-1 : ℝ) ≠ 1 := by norm_num
      simp [hneg1, hne]
  rw [Finset.sum_congr rfl hterm]
  simp

/-- When every trial outcome in `0, ..., N - 1` lies in `{1, -1}`, the loss count equals
`N - winCount Z N ω`. -/
theorem lossCount_eq_sub_winCount {Z : ℕ → Ω → ℝ} {N : ℕ} {ω : Ω}
    (hZ : ∀ i < N, Z i ω = 1 ∨ Z i ω = -1) :
    lossCount Z N ω = N - winCount Z N ω := by
  have h := winCount_add_lossCount_eq hZ
  omega

/-- When every trial outcome in `0, ..., N - 1` lies in `{1, -1}`, the net wins equal
`2 * winCount Z N ω - N`. -/
theorem netWins_eq_two_mul_winCount_sub {Z : ℕ → Ω → ℝ} {N : ℕ} {ω : Ω}
    (hZ : ∀ i < N, Z i ω = 1 ∨ Z i ω = -1) :
    netWins Z N ω = 2 * (winCount Z N ω : ℝ) - N := by
  have h : (winCount Z N ω : ℝ) + (lossCount Z N ω : ℝ) = N := by
    exact_mod_cast winCount_add_lossCount_eq hZ
  rw [netWins_def]
  linarith

/-- When every trial outcome in `0, ..., N - 1` lies in `{1, -1}`, the partial sum of `Z` over the
first `N` trials equals `netWins Z N ω`. -/
theorem sum_eq_netWins {Z : ℕ → Ω → ℝ} {N : ℕ} {ω : Ω}
    (hZ : ∀ i < N, Z i ω = 1 ∨ Z i ω = -1) :
    ∑ i ∈ Finset.range N, Z i ω = netWins Z N ω := by
  rw [netWins_def, winCount_def, lossCount_def, Nat.cast_sum, Nat.cast_sum,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rcases hZ i (Finset.mem_range.mp hi) with h1 | hneg1
  · have hne : (1 : ℝ) ≠ -1 := by norm_num
    simp [h1, hne]
  · have hne : (-1 : ℝ) ≠ 1 := by norm_num
    simp [hneg1, hne]

end CountsAndEdge

/-! ### Almost-everywhere partitions, binomial laws, PMFs, and Markov transitions -/

section BinomialLaws

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Z : ℕ → Ω → ℝ} {p : unitInterval}

/-- If every coordinate `Z i` has law `Ber(1, -1, p)`, then almost surely every coordinate takes
values in `{1, -1}`. -/
theorem ae_forall_eq_one_or_neg_one
    (hZ : ∀ i, HasLaw (Z i) Ber((1 : ℝ), (-1 : ℝ), p) P) :
    ∀ᵐ ω ∂P, ∀ i, Z i ω = 1 ∨ Z i ω = -1 :=
  ae_all_iff.mpr fun i ↦ ae_eq_one_or_neg_one_of_hasLaw_bernoulli_pm_one (hZ i)

/-- If every coordinate `Z i` has law `Ber(1, -1, p)`, then almost surely the first `N` outcomes
all lie in `{1, -1}`. -/
theorem ae_forall_lt_eq_one_or_neg_one
    (hZ : ∀ i, HasLaw (Z i) Ber((1 : ℝ), (-1 : ℝ), p) P) (N : ℕ) :
    ∀ᵐ ω ∂P, ∀ i < N, Z i ω = 1 ∨ Z i ω = -1 := by
  filter_upwards [ae_forall_eq_one_or_neg_one hZ] with ω hω i _ using hω i

/-- Under `{1, -1}` Bernoulli marginals, `winCount Z N + lossCount Z N = N` almost everywhere. -/
theorem ae_winCount_add_lossCount_eq
    (hZ : ∀ i, HasLaw (Z i) Ber((1 : ℝ), (-1 : ℝ), p) P) (N : ℕ) :
    (fun ω ↦ winCount Z N ω + lossCount Z N ω) =ᵐ[P] fun _ ↦ N := by
  filter_upwards [ae_forall_lt_eq_one_or_neg_one hZ N] with ω hω
  exact winCount_add_lossCount_eq hω

/-- Under `{1, -1}` Bernoulli marginals, `lossCount Z N = N - winCount Z N` almost everywhere. -/
theorem ae_lossCount_eq_sub_winCount
    (hZ : ∀ i, HasLaw (Z i) Ber((1 : ℝ), (-1 : ℝ), p) P) (N : ℕ) :
    lossCount Z N =ᵐ[P] fun ω ↦ N - winCount Z N ω := by
  filter_upwards [ae_forall_lt_eq_one_or_neg_one hZ N] with ω hω
  exact lossCount_eq_sub_winCount hω

/-- Under `{1, -1}` Bernoulli marginals, `netWins Z N = 2 * winCount Z N - N` almost everywhere. -/
theorem ae_netWins_eq_two_mul_winCount_sub
    (hZ : ∀ i, HasLaw (Z i) Ber((1 : ℝ), (-1 : ℝ), p) P) (N : ℕ) :
    netWins Z N =ᵐ[P] fun ω ↦ 2 * (winCount Z N ω : ℝ) - N := by
  filter_upwards [ae_forall_lt_eq_one_or_neg_one hZ N] with ω hω
  exact netWins_eq_two_mul_winCount_sub hω

/-- Under `{1, -1}` Bernoulli marginals, the partial sum of `Z` equals `netWins Z N` almost
everywhere. -/
theorem ae_sum_eq_netWins
    (hZ : ∀ i, HasLaw (Z i) Ber((1 : ℝ), (-1 : ℝ), p) P) (N : ℕ) :
    (fun ω ↦ ∑ i ∈ Finset.range N, Z i ω) =ᵐ[P] netWins Z N := by
  filter_upwards [ae_forall_lt_eq_one_or_neg_one hZ N] with ω hω
  exact sum_eq_netWins hω

private lemma measurable_winIndicator : Measurable (({1} : Set ℝ).indicator (1 : ℝ → ℕ)) :=
  measurable_const.indicator (measurableSet_singleton (1 : ℝ))

private lemma measurable_lossIndicator : Measurable (({-1} : Set ℝ).indicator (1 : ℝ → ℕ)) :=
  measurable_const.indicator (measurableSet_singleton (-1 : ℝ))

private lemma hasLaw_winIndicator_comp {X : Ω → ℝ}
    (hX : HasLaw X Ber((1 : ℝ), (-1 : ℝ), p) P) :
    HasLaw (fun ω ↦ ({1} : Set ℝ).indicator (1 : ℝ → ℕ) (X ω)) Ber((1 : ℕ), 0, p) P := by
  have hmap : Ber((1 : ℝ), (-1 : ℝ), p).map (({1} : Set ℝ).indicator (1 : ℝ → ℕ)) =
      Ber((1 : ℕ), 0, p) := by
    rw [map_bernoulliMeasure' (1 : ℝ) (-1 : ℝ) measurable_winIndicator p]
    have hne : (-1 : ℝ) ≠ 1 := by norm_num
    simp [hne]
  exact (⟨measurable_winIndicator.aemeasurable, hmap⟩ :
    HasLaw (({1} : Set ℝ).indicator (1 : ℝ → ℕ)) Ber((1 : ℕ), 0, p)
      Ber((1 : ℝ), (-1 : ℝ), p)).comp hX

private lemma hasLaw_lossIndicator_comp {X : Ω → ℝ}
    (hX : HasLaw X Ber((1 : ℝ), (-1 : ℝ), p) P) :
    HasLaw (fun ω ↦ ({-1} : Set ℝ).indicator (1 : ℝ → ℕ) (X ω))
      Ber((1 : ℕ), 0, unitInterval.symm p) P := by
  have hmap : Ber((1 : ℝ), (-1 : ℝ), p).map (({-1} : Set ℝ).indicator (1 : ℝ → ℕ)) =
      Ber((1 : ℕ), 0, unitInterval.symm p) := by
    rw [map_bernoulliMeasure' (1 : ℝ) (-1 : ℝ) measurable_lossIndicator p]
    have hne : (1 : ℝ) ≠ -1 := by norm_num
    simp only [Set.mem_singleton_iff, hne, not_false_eq_true, Set.indicator_of_notMem,
      Set.indicator_of_mem, Pi.one_apply]
    ext s hs
    by_cases h0 : (0 : ℕ) ∈ s <;> by_cases h1 : (1 : ℕ) ∈ s <;>
      simp [h0, h1, unitInterval.symm]
  exact (⟨measurable_lossIndicator.aemeasurable, hmap⟩ :
    HasLaw (({-1} : Set ℝ).indicator (1 : ℝ → ℕ)) Ber((1 : ℕ), 0, unitInterval.symm p)
      Ber((1 : ℝ), (-1 : ℝ), p)).comp hX

/-- In an independent `{1, -1}`-valued Bernoulli game with success probability `p`, the win count
after `N` trials has the native binomial distribution `Bin(N, p)`. -/
theorem hasLaw_winCount (hindep : iIndepFun Z P)
    (hZ : ∀ i, HasLaw (Z i) Ber((1 : ℝ), (-1 : ℝ), p) P) (N : ℕ) :
    HasLaw (winCount Z N) Bin(N, p) P := by
  let X : Fin N → Ω → ℕ := fun i ω ↦ ({1} : Set ℝ).indicator 1 (Z i ω)
  have hindepFin : iIndepFun (fun i : Fin N ↦ Z i) P :=
    hindep.precomp Fin.val_injective
  have hindepX : iIndepFun X P := by
    simpa [X, Function.comp_def] using
      hindepFin.comp (fun _ ↦ ({1} : Set ℝ).indicator (1 : ℝ → ℕ))
        (fun _ ↦ measurable_winIndicator)
  have hlawX : ∀ i : Fin N, HasLaw (X i) Ber((1 : ℕ), 0, p) P :=
    fun i ↦ hasLaw_winIndicator_comp (hZ i)
  have hsum := TauCeti.Probability.iIndepFun.hasLaw_sum_bernoulli hindepX hlawX
  have hfun : (fun ω ↦ ∑ i : Fin N, X i ω) = winCount Z N := by
    funext ω
    simpa [X, winCount_def] using Fin.sum_univ_eq_sum_range
      (fun i ↦ ({1} : Set ℝ).indicator (1 : ℝ → ℕ) (Z i ω)) N
  simpa [Fintype.card_fin, hfun] using hsum

/-- The real-cast win count after `N` trials has the cast binomial law `Bin(ℝ, N, p)`. -/
theorem hasLaw_cast_winCount (hindep : iIndepFun Z P)
    (hZ : ∀ i, HasLaw (Z i) Ber((1 : ℝ), (-1 : ℝ), p) P) (N : ℕ) :
    HasLaw (fun ω ↦ (winCount Z N ω : ℝ)) Bin(ℝ, N, p) P :=
  (⟨Measurable.of_discrete.aemeasurable, rfl⟩ :
    HasLaw (Nat.cast : ℕ → ℝ) Bin(ℝ, N, p) Bin(N, p)).comp (hasLaw_winCount hindep hZ N)

/-- In an independent `{1, -1}`-valued Bernoulli game with success probability `p`, the loss count
after `N` trials has the complementary binomial distribution `Bin(N, unitInterval.symm p)`. -/
theorem hasLaw_lossCount (hindep : iIndepFun Z P)
    (hZ : ∀ i, HasLaw (Z i) Ber((1 : ℝ), (-1 : ℝ), p) P) (N : ℕ) :
    HasLaw (lossCount Z N) Bin(N, unitInterval.symm p) P :=
  (hasLaw_congr (ae_lossCount_eq_sub_winCount hZ N)).mpr
    (hasLaw_winCount hindep hZ N).sub_binomial

/-- The real-cast loss count after `N` trials has the cast binomial law
`Bin(ℝ, N, unitInterval.symm p)`. -/
theorem hasLaw_cast_lossCount (hindep : iIndepFun Z P)
    (hZ : ∀ i, HasLaw (Z i) Ber((1 : ℝ), (-1 : ℝ), p) P) (N : ℕ) :
    HasLaw (fun ω ↦ (lossCount Z N ω : ℝ)) Bin(ℝ, N, unitInterval.symm p) P :=
  (⟨Measurable.of_discrete.aemeasurable, rfl⟩ :
    HasLaw (Nat.cast : ℕ → ℝ) Bin(ℝ, N, unitInterval.symm p)
      Bin(N, unitInterval.symm p)).comp (hasLaw_lossCount hindep hZ N)

/-- Binomial probability mass formula for observing `α` wins in `N` trials. -/
theorem measureReal_winCount_eq (hindep : iIndepFun Z P)
    (hZ : ∀ i, HasLaw (Z i) Ber((1 : ℝ), (-1 : ℝ), p) P) (N α : ℕ) :
    P.real {ω | winCount Z N ω = α} =
      N.choose α * (p : ℝ) ^ α * (1 - (p : ℝ)) ^ (N - α) := by
  rw [(hasLaw_winCount hindep hZ N).measureReal_eq (p := (· = α)) (measurableSet_singleton α)]
  exact binomial_real_singleton N α p

/-- Binomial probability mass formula for observing `β` losses in `N` trials. -/
theorem measureReal_lossCount_eq (hindep : iIndepFun Z P)
    (hZ : ∀ i, HasLaw (Z i) Ber((1 : ℝ), (-1 : ℝ), p) P) (N β : ℕ) :
    P.real {ω | lossCount Z N ω = β} =
      N.choose β * (1 - (p : ℝ)) ^ β * (p : ℝ) ^ (N - β) := by
  rw [(hasLaw_lossCount hindep hZ N).measureReal_eq (p := (· = β)) (measurableSet_singleton β)]
  simpa [unitInterval.coe_symm_eq] using binomial_real_singleton N β (unitInterval.symm p)

/-- In a single trial (`N = 1`), the probability of one win is `p`. -/
theorem measureReal_winCount_one_eq_one (hindep : iIndepFun Z P)
    (hZ : ∀ i, HasLaw (Z i) Ber((1 : ℝ), (-1 : ℝ), p) P) :
    P.real {ω | winCount Z 1 ω = 1} = (p : ℝ) := by
  rw [measureReal_winCount_eq hindep hZ 1 1]
  simp

/-- In a single trial (`N = 1`), the probability of one loss is `1 - p`. -/
theorem measureReal_lossCount_one_eq_one (hindep : iIndepFun Z P)
    (hZ : ∀ i, HasLaw (Z i) Ber((1 : ℝ), (-1 : ℝ), p) P) :
    P.real {ω | lossCount Z 1 ω = 1} = 1 - (p : ℝ) := by
  rw [measureReal_lossCount_eq hindep hZ 1 1]
  simp

/-- The win-count probabilities over `0, ..., N` sum to `1`. -/
theorem sum_measureReal_winCount_eq_one (hindep : iIndepFun Z P)
    (hZ : ∀ i, HasLaw (Z i) Ber((1 : ℝ), (-1 : ℝ), p) P) (N : ℕ) :
    ∑ α ∈ Finset.range (N + 1), P.real {ω | winCount Z N ω = α} = 1 := by
  simp_rw [measureReal_winCount_eq hindep hZ N]
  have hpow := (add_pow (p : ℝ) (1 - (p : ℝ)) N).symm
  simpa only [mul_assoc, mul_comm, mul_left_comm, add_sub_cancel, one_pow] using hpow

/-- The loss-count probabilities over `0, ..., N` sum to `1`. -/
theorem sum_measureReal_lossCount_eq_one (hindep : iIndepFun Z P)
    (hZ : ∀ i, HasLaw (Z i) Ber((1 : ℝ), (-1 : ℝ), p) P) (N : ℕ) :
    ∑ β ∈ Finset.range (N + 1), P.real {ω | lossCount Z N ω = β} = 1 := by
  simp_rw [measureReal_lossCount_eq hindep hZ N]
  have hpow := (add_pow (1 - (p : ℝ)) (p : ℝ) N).symm
  simpa only [mul_assoc, mul_comm, mul_left_comm, sub_add_cancel, one_pow] using hpow

private lemma indepFun_range_comp_step {α : Type*} [MeasurableSpace α]
    (hindep : iIndepFun Z P) (hZ : ∀ i, AEMeasurable (Z i) P) (N : ℕ)
    {φ : (Finset.range N → ℝ) → α} (hφ : Measurable φ) :
    IndepFun (fun ω ↦ φ (fun i ↦ Z i ω)) (Z N) P := by
  have hdisj : Disjoint (Finset.range N) ({N} : Finset ℕ) := by simp
  simpa [Function.comp_def] using (hindep.indepFun_finset₀ (Finset.range N) {N} hdisj hZ).comp hφ
    (measurable_pi_apply (⟨N, Finset.mem_singleton_self N⟩ : ({N} : Finset ℕ)))

/-- The cumulative win count `winCount Z N` is independent of the next outcome `Z N`. -/
theorem indepFun_winCount_step (hindep : iIndepFun Z P)
    (hZ : ∀ i, HasLaw (Z i) Ber((1 : ℝ), (-1 : ℝ), p) P) (N : ℕ) :
    IndepFun (winCount Z N) (Z N) P := by
  have hcomp := indepFun_range_comp_step hindep (fun i ↦ (hZ i).aemeasurable) N
    (φ := fun u ↦ ∑ i : Finset.range N, ({1} : Set ℝ).indicator 1 (u i))
    (Finset.measurable_sum Finset.univ fun i _ ↦
      measurable_winIndicator.comp (measurable_pi_apply i))
  have hleft : (fun ω ↦ ∑ i : Finset.range N, ({1} : Set ℝ).indicator (1 : ℝ → ℕ) (Z i ω)) =
      winCount Z N := by
    funext ω
    exact Finset.sum_attach (Finset.range N)
      (fun i ↦ ({1} : Set ℝ).indicator (1 : ℝ → ℕ) (Z i ω))
  exact hleft ▸ hcomp

/-- The cumulative loss count `lossCount Z N` is independent of the next outcome `Z N`. -/
theorem indepFun_lossCount_step (hindep : iIndepFun Z P)
    (hZ : ∀ i, HasLaw (Z i) Ber((1 : ℝ), (-1 : ℝ), p) P) (N : ℕ) :
    IndepFun (lossCount Z N) (Z N) P := by
  have hcomp := indepFun_range_comp_step hindep (fun i ↦ (hZ i).aemeasurable) N
    (φ := fun u ↦ ∑ i : Finset.range N, ({-1} : Set ℝ).indicator 1 (u i))
    (Finset.measurable_sum Finset.univ fun i _ ↦
      measurable_lossIndicator.comp (measurable_pi_apply i))
  have hleft : (fun ω ↦ ∑ i : Finset.range N, ({-1} : Set ℝ).indicator (1 : ℝ → ℕ) (Z i ω)) =
      lossCount Z N := by
    funext ω
    exact Finset.sum_attach (Finset.range N)
      (fun i ↦ ({-1} : Set ℝ).indicator (1 : ℝ → ℕ) (Z i ω))
  exact hleft ▸ hcomp

private lemma measureReal_count_succ_inter_succ {CN CN1 indN : Ω → ℕ} {q : unitInterval}
    (hind : IndepFun indN CN P) (hindLaw : HasLaw indN Ber((1 : ℕ), 0, q) P)
    (hsucc : ∀ ω, CN1 ω = CN ω + indN ω) (k : ℕ) :
    P.real ({ω | CN1 ω = k + 1} ∩ {ω | CN ω = k}) = (q : ℝ) * P.real {ω | CN ω = k} := by
  let _ : IsProbabilityMeasure P := hindLaw.isProbabilityMeasure
  have hset : ({ω | CN1 ω = k + 1} ∩ {ω | CN ω = k}) = indN ⁻¹' {1} ∩ CN ⁻¹' {k} := by
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff,
      hsucc ω]
    omega
  rw [hset, measureReal_def, hind.measure_inter_preimage_eq_mul _ _
    (measurableSet_singleton 1) (measurableSet_singleton k), ENNReal.toReal_mul,
    ← measureReal_def, ← measureReal_def]
  have hprob1 : P.real (indN ⁻¹' {1}) = (q : ℝ) := by
    change P.real {ω | indN ω = 1} = (q : ℝ)
    rw [hindLaw.measureReal_eq (p := (· = (1 : ℕ))) (measurableSet_singleton 1)]
    exact bernoulliMeasure_real_apply_of_mem_of_notMem q (measurableSet_singleton 1) rfl
      (by decide)
  rw [hprob1]
  rfl

private lemma measureReal_count_succ_inter_self {CN CN1 indN : Ω → ℕ} {q : unitInterval}
    (hind : IndepFun indN CN P) (hindLaw : HasLaw indN Ber((1 : ℕ), 0, q) P)
    (hsucc : ∀ ω, CN1 ω = CN ω + indN ω) (k : ℕ) :
    P.real ({ω | CN1 ω = k} ∩ {ω | CN ω = k}) = (1 - (q : ℝ)) * P.real {ω | CN ω = k} := by
  let _ : IsProbabilityMeasure P := hindLaw.isProbabilityMeasure
  have hset : ({ω | CN1 ω = k} ∩ {ω | CN ω = k}) = indN ⁻¹' {0} ∩ CN ⁻¹' {k} := by
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff,
      hsucc ω]
    omega
  rw [hset, measureReal_def, hind.measure_inter_preimage_eq_mul _ _
    (measurableSet_singleton 0) (measurableSet_singleton k), ENNReal.toReal_mul,
    ← measureReal_def, ← measureReal_def]
  have hprob0 : P.real (indN ⁻¹' {0}) = 1 - (q : ℝ) := by
    change P.real {ω | indN ω = 0} = 1 - (q : ℝ)
    rw [hindLaw.measureReal_eq (p := (· = (0 : ℕ))) (measurableSet_singleton 0)]
    exact bernoulliMeasure_real_apply_of_notMem_of_mem q (measurableSet_singleton 0)
      (by decide) rfl
  rw [hprob0]
  rfl

/-- Joint probability of reaching `α + 1` wins at trial `N + 1` from `α` wins at trial `N`. -/
theorem measureReal_winCount_succ_inter_succ (hindep : iIndepFun Z P)
    (hZ : ∀ i, HasLaw (Z i) Ber((1 : ℝ), (-1 : ℝ), p) P) (N α : ℕ) :
    P.real ({ω | winCount Z (N + 1) ω = α + 1} ∩ {ω | winCount Z N ω = α}) =
      (p : ℝ) * P.real {ω | winCount Z N ω = α} :=
  measureReal_count_succ_inter_succ
    (((indepFun_winCount_step hindep hZ N).comp measurable_id measurable_winIndicator).symm)
    (hasLaw_winIndicator_comp (hZ N)) (winCount_succ Z N) α

/-- Joint probability of remaining at `α` wins at trial `N + 1` from `α` wins at trial `N`. -/
theorem measureReal_winCount_succ_inter_self (hindep : iIndepFun Z P)
    (hZ : ∀ i, HasLaw (Z i) Ber((1 : ℝ), (-1 : ℝ), p) P) (N α : ℕ) :
    P.real ({ω | winCount Z (N + 1) ω = α} ∩ {ω | winCount Z N ω = α}) =
      (1 - (p : ℝ)) * P.real {ω | winCount Z N ω = α} :=
  measureReal_count_succ_inter_self
    (((indepFun_winCount_step hindep hZ N).comp measurable_id measurable_winIndicator).symm)
    (hasLaw_winIndicator_comp (hZ N)) (winCount_succ Z N) α

/-- Conditional probability of advancing from `α` wins at trial `N` to `α + 1` wins at trial
`N + 1`, when the conditioning event has nonzero probability. -/
theorem div_measureReal_winCount_succ_inter_succ {N α : ℕ} (hindep : iIndepFun Z P)
    (hZ : ∀ i, HasLaw (Z i) Ber((1 : ℝ), (-1 : ℝ), p) P)
    (hα : P.real {ω | winCount Z N ω = α} ≠ 0) :
    P.real ({ω | winCount Z (N + 1) ω = α + 1} ∩ {ω | winCount Z N ω = α}) /
        P.real {ω | winCount Z N ω = α} = (p : ℝ) := by
  rw [measureReal_winCount_succ_inter_succ hindep hZ N α, mul_div_cancel_right₀ _ hα]

/-- Conditional probability of remaining at `α` wins from trial `N` to trial `N + 1`, when the
conditioning event has nonzero probability. -/
theorem div_measureReal_winCount_succ_inter_self {N α : ℕ} (hindep : iIndepFun Z P)
    (hZ : ∀ i, HasLaw (Z i) Ber((1 : ℝ), (-1 : ℝ), p) P)
    (hα : P.real {ω | winCount Z N ω = α} ≠ 0) :
    P.real ({ω | winCount Z (N + 1) ω = α} ∩ {ω | winCount Z N ω = α}) /
        P.real {ω | winCount Z N ω = α} = 1 - (p : ℝ) := by
  rw [measureReal_winCount_succ_inter_self hindep hZ N α, mul_div_cancel_right₀ _ hα]

/-- Joint probability of reaching `β + 1` losses at trial `N + 1` from `β` losses at trial `N`. -/
theorem measureReal_lossCount_succ_inter_succ (hindep : iIndepFun Z P)
    (hZ : ∀ i, HasLaw (Z i) Ber((1 : ℝ), (-1 : ℝ), p) P) (N β : ℕ) :
    P.real ({ω | lossCount Z (N + 1) ω = β + 1} ∩ {ω | lossCount Z N ω = β}) =
      (1 - (p : ℝ)) * P.real {ω | lossCount Z N ω = β} := by
  simpa [unitInterval.coe_symm_eq] using measureReal_count_succ_inter_succ
    (((indepFun_lossCount_step hindep hZ N).comp measurable_id measurable_lossIndicator).symm)
    (hasLaw_lossIndicator_comp (hZ N)) (lossCount_succ Z N) β

/-- Joint probability of remaining at `β` losses at trial `N + 1` from `β` losses at trial `N`. -/
theorem measureReal_lossCount_succ_inter_self (hindep : iIndepFun Z P)
    (hZ : ∀ i, HasLaw (Z i) Ber((1 : ℝ), (-1 : ℝ), p) P) (N β : ℕ) :
    P.real ({ω | lossCount Z (N + 1) ω = β} ∩ {ω | lossCount Z N ω = β}) =
      (p : ℝ) * P.real {ω | lossCount Z N ω = β} := by
  simpa [unitInterval.coe_symm_eq] using measureReal_count_succ_inter_self
    (((indepFun_lossCount_step hindep hZ N).comp measurable_id measurable_lossIndicator).symm)
    (hasLaw_lossIndicator_comp (hZ N)) (lossCount_succ Z N) β

/-- Conditional probability of advancing from `β` losses at trial `N` to `β + 1` losses at trial
`N + 1`, when the conditioning event has nonzero probability. -/
theorem div_measureReal_lossCount_succ_inter_succ {N β : ℕ} (hindep : iIndepFun Z P)
    (hZ : ∀ i, HasLaw (Z i) Ber((1 : ℝ), (-1 : ℝ), p) P)
    (hβ : P.real {ω | lossCount Z N ω = β} ≠ 0) :
    P.real ({ω | lossCount Z (N + 1) ω = β + 1} ∩ {ω | lossCount Z N ω = β}) /
        P.real {ω | lossCount Z N ω = β} = 1 - (p : ℝ) := by
  rw [measureReal_lossCount_succ_inter_succ hindep hZ N β, mul_div_cancel_right₀ _ hβ]

/-- Conditional probability of remaining at `β` losses from trial `N` to trial `N + 1`, when the
conditioning event has nonzero probability. -/
theorem div_measureReal_lossCount_succ_inter_self {N β : ℕ} (hindep : iIndepFun Z P)
    (hZ : ∀ i, HasLaw (Z i) Ber((1 : ℝ), (-1 : ℝ), p) P)
    (hβ : P.real {ω | lossCount Z N ω = β} ≠ 0) :
    P.real ({ω | lossCount Z (N + 1) ω = β} ∩ {ω | lossCount Z N ω = β}) /
        P.real {ω | lossCount Z N ω = β} = (p : ℝ) := by
  rw [measureReal_lossCount_succ_inter_self hindep hZ N β, mul_div_cancel_right₀ _ hβ]

end BinomialLaws

/-! ### Proportional-betting wealth recursion and binomial factorization -/

section WealthPointwise

variable {Ω : Type*}

/-- Wealth process starting at `W₀` and wagering a fixed fraction `F` of current wealth on each
trial of `Z`. -/
def kellyWealth (W₀ F : ℝ) (Z : ℕ → Ω → ℝ) : ℕ → Ω → ℝ
  | 0 => fun _ ↦ W₀
  | n + 1 => fun ω ↦ kellyWealth W₀ F Z n ω + F * kellyWealth W₀ F Z n ω * Z n ω

/-- Amount `F * kellyWealth W₀ F Z n ω` wagered on trial `n` prior to observing `Z n ω`. -/
def kellyBet (W₀ F : ℝ) (Z : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  F * kellyWealth W₀ F Z n ω

lemma kellyWealth_def (W₀ F : ℝ) (Z : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    kellyWealth W₀ F Z n ω =
      match n with
      | 0 => W₀
      | m + 1 => kellyWealth W₀ F Z m ω + F * kellyWealth W₀ F Z m ω * Z m ω := by
  cases n <;> rfl

lemma kellyBet_def (W₀ F : ℝ) (Z : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    kellyBet W₀ F Z n ω = F * kellyWealth W₀ F Z n ω :=
  rfl

@[simp, grind =]
lemma kellyWealth_zero (W₀ F : ℝ) (Z : ℕ → Ω → ℝ) (ω : Ω) :
    kellyWealth W₀ F Z 0 ω = W₀ :=
  rfl

lemma kellyWealth_succ (W₀ F : ℝ) (Z : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    kellyWealth W₀ F Z (n + 1) ω =
      kellyWealth W₀ F Z n ω + F * kellyWealth W₀ F Z n ω * Z n ω :=
  rfl

@[simp, grind =]
lemma kellyBet_zero (W₀ F : ℝ) (Z : ℕ → Ω → ℝ) (ω : Ω) :
    kellyBet W₀ F Z 0 ω = F * W₀ :=
  rfl

/-- One-step additive update of wealth in terms of `kellyBet`. -/
theorem kellyWealth_succ_add_kellyBet (W₀ F : ℝ) (Z : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    kellyWealth W₀ F Z (n + 1) ω = kellyWealth W₀ F Z n ω + Z n ω * kellyBet W₀ F Z n ω := by
  rw [kellyWealth_succ, kellyBet_def]
  ring

/-- One-step multiplicative update `W(n + 1) = W(n) * (1 + F * Z(n))`. -/
theorem kellyWealth_succ_mul (W₀ F : ℝ) (Z : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    kellyWealth W₀ F Z (n + 1) ω = kellyWealth W₀ F Z n ω * (1 + F * Z n ω) := by
  rw [kellyWealth_succ]
  ring

/-- Additive random-walk decomposition of wealth over the first `N` trials. -/
theorem kellyWealth_eq_add_sum (W₀ F : ℝ) (Z : ℕ → Ω → ℝ) (N : ℕ) (ω : Ω) :
    kellyWealth W₀ F Z N ω = W₀ + ∑ i ∈ Finset.range N, Z i ω * kellyBet W₀ F Z i ω := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [kellyWealth_succ_add_kellyBet, ih, Finset.sum_range_succ, add_assoc]

/-- Multiplicative product representation of wealth over the first `N` trials. -/
theorem kellyWealth_eq_mul_prod (W₀ F : ℝ) (Z : ℕ → Ω → ℝ) (N : ℕ) (ω : Ω) :
    kellyWealth W₀ F Z N ω = W₀ * ∏ i ∈ Finset.range N, (1 + F * Z i ω) := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [kellyWealth_succ_mul, ih, Finset.prod_range_succ, mul_assoc]

/-- Pointwise factorization of wealth into `(1 + F) ^ winCount` and `(1 - F) ^ lossCount` when
every trial outcome in `0, ..., N - 1` lies in `{1, -1}`. -/
theorem kellyWealth_eq_pow_winCount_lossCount (W₀ F : ℝ) {Z : ℕ → Ω → ℝ} {N : ℕ} {ω : Ω}
    (hZ : ∀ i < N, Z i ω = 1 ∨ Z i ω = -1) :
    kellyWealth W₀ F Z N ω =
      W₀ * (1 + F) ^ winCount Z N ω * (1 - F) ^ lossCount Z N ω := by
  induction N with
  | zero => simp
  | succ n ih =>
    have ihn := ih fun i hi ↦ hZ i (Nat.lt_succ_of_lt hi)
    rw [kellyWealth_succ_mul, ihn]
    rcases hZ n (Nat.lt_succ_self n) with h1 | hneg1
    · have hne : (1 : ℝ) ≠ -1 := by norm_num
      simp only [winCount_succ, lossCount_succ, h1, Set.mem_singleton_iff, hne,
        not_false_eq_true, Set.indicator_of_mem, Set.indicator_of_notMem, Pi.one_apply, add_zero,
        pow_succ, mul_one]
      ring
    · have hne : (-1 : ℝ) ≠ 1 := by norm_num
      simp only [winCount_succ, lossCount_succ, hneg1, Set.mem_singleton_iff, hne,
        not_false_eq_true, Set.indicator_of_notMem, Set.indicator_of_mem, Pi.one_apply, add_zero,
        pow_succ]
      ring

/-- Strict positivity of wealth when `0 < W₀`, `|F| < 1`, and all trial outcomes lie in
`{1, -1}`. -/
theorem kellyWealth_pos {W₀ F : ℝ} {Z : ℕ → Ω → ℝ} {N : ℕ} {ω : Ω}
    (hW₀ : 0 < W₀) (hF : |F| < 1) (hZ : ∀ i < N, Z i ω = 1 ∨ Z i ω = -1) :
    0 < kellyWealth W₀ F Z N ω := by
  obtain ⟨hF1, hF2⟩ := abs_lt.mp hF
  rw [kellyWealth_eq_pow_winCount_lossCount W₀ F hZ]
  exact mul_pos (mul_pos hW₀ (pow_pos (by linarith) _)) (pow_pos (by linarith) _)

/-- Nonnegativity of wealth when `0 ≤ W₀`, `|F| ≤ 1`, and all trial outcomes lie in
`{1, -1}`. -/
theorem kellyWealth_nonneg {W₀ F : ℝ} {Z : ℕ → Ω → ℝ} {N : ℕ} {ω : Ω}
    (hW₀ : 0 ≤ W₀) (hF : |F| ≤ 1) (hZ : ∀ i < N, Z i ω = 1 ∨ Z i ω = -1) :
    0 ≤ kellyWealth W₀ F Z N ω := by
  obtain ⟨hF1, hF2⟩ := abs_le.mp hF
  rw [kellyWealth_eq_pow_winCount_lossCount W₀ F hZ]
  exact mul_nonneg (mul_nonneg hW₀ (pow_nonneg (by linarith) _)) (pow_nonneg (by linarith) _)

/-- Pointwise norm bound `‖kellyWealth W₀ F Z N ω‖ ≤ |W₀| * (1 + |F|) ^ N` when all trial outcomes
lie in `{1, -1}`. -/
theorem norm_kellyWealth_le (W₀ F : ℝ) {Z : ℕ → Ω → ℝ} {N : ℕ} {ω : Ω}
    (hZ : ∀ i < N, Z i ω = 1 ∨ Z i ω = -1) :
    ‖kellyWealth W₀ F Z N ω‖ ≤ |W₀| * (1 + |F|) ^ N := by
  induction N with
  | zero => simp
  | succ n ih =>
    have ihn : |kellyWealth W₀ F Z n ω| ≤ |W₀| * (1 + |F|) ^ n := by
      simpa only [Real.norm_eq_abs] using ih fun i hi ↦ hZ i (Nat.lt_succ_of_lt hi)
    have hZn : |Z n ω| = 1 := by
      rcases hZ n (Nat.lt_succ_self n) with h1 | hneg1
      · simp [h1]
      · simp [hneg1]
    have hstep : |1 + F * Z n ω| ≤ 1 + |F| := by
      calc
        |1 + F * Z n ω| ≤ |1| + |F * Z n ω| := abs_add_le _ _
        _ = 1 + |F| := by simp [abs_mul, hZn]
    rw [kellyWealth_succ_mul, Real.norm_eq_abs, abs_mul, pow_succ, ← mul_assoc]
    exact mul_le_mul ihn hstep (abs_nonneg _) (by positivity)

end WealthPointwise

/-! ### Measure-theoretic properties of the wealth process -/

section WealthMeasure

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Z : ℕ → Ω → ℝ} {p : unitInterval}

/-- Almost-everywhere factorization of `kellyWealth` into win and loss powers under `{1, -1}`
Bernoulli marginals. -/
theorem ae_kellyWealth_eq_pow_winCount_lossCount
    (hZ : ∀ i, HasLaw (Z i) Ber((1 : ℝ), (-1 : ℝ), p) P) (W₀ F : ℝ) (N : ℕ) :
    kellyWealth W₀ F Z N =ᵐ[P]
      fun ω ↦ W₀ * (1 + F) ^ winCount Z N ω * (1 - F) ^ lossCount Z N ω := by
  filter_upwards [ae_forall_lt_eq_one_or_neg_one hZ N] with ω hω
  exact kellyWealth_eq_pow_winCount_lossCount W₀ F hω

/-- Almost-sure strict positivity of `kellyWealth` when `0 < W₀` and `|F| < 1`. -/
theorem ae_kellyWealth_pos {W₀ F : ℝ}
    (hZ : ∀ i, HasLaw (Z i) Ber((1 : ℝ), (-1 : ℝ), p) P)
    (hW₀ : 0 < W₀) (hF : |F| < 1) (N : ℕ) :
    ∀ᵐ ω ∂P, 0 < kellyWealth W₀ F Z N ω := by
  filter_upwards [ae_forall_lt_eq_one_or_neg_one hZ N] with ω hω
  exact kellyWealth_pos hW₀ hF hω

/-- Almost-sure nonnegativity of `kellyWealth` when `0 ≤ W₀` and `|F| ≤ 1`. -/
theorem ae_kellyWealth_nonneg {W₀ F : ℝ}
    (hZ : ∀ i, HasLaw (Z i) Ber((1 : ℝ), (-1 : ℝ), p) P)
    (hW₀ : 0 ≤ W₀) (hF : |F| ≤ 1) (N : ℕ) :
    ∀ᵐ ω ∂P, 0 ≤ kellyWealth W₀ F Z N ω := by
  filter_upwards [ae_forall_lt_eq_one_or_neg_one hZ N] with ω hω
  exact kellyWealth_nonneg hW₀ hF hω

/-- If each coordinate `Z i` is almost-everywhere measurable, then `kellyWealth W₀ F Z N` is
almost-everywhere measurable. -/
@[fun_prop]
theorem aemeasurable_kellyWealth (hZ : ∀ i, AEMeasurable (Z i) P) (W₀ F : ℝ) (N : ℕ) :
    AEMeasurable (kellyWealth W₀ F Z N) P := by
  have heq : kellyWealth W₀ F Z N = fun ω ↦ W₀ * ∏ i ∈ Finset.range N, (1 + F * Z i ω) := by
    funext ω
    exact kellyWealth_eq_mul_prod W₀ F Z N ω
  rw [heq]
  exact aemeasurable_const.mul
    (Finset.aemeasurable_fun_prod (Finset.range N) fun i _ ↦
      aemeasurable_const.add (aemeasurable_const.mul (hZ i)))

/-- Under `{1, -1}` Bernoulli marginals, `kellyWealth W₀ F Z N` belongs to `L^2(P)`. -/
theorem memLp_kellyWealth
    (hZ : ∀ i, HasLaw (Z i) Ber((1 : ℝ), (-1 : ℝ), p) P) (W₀ F : ℝ) (N : ℕ) :
    MemLp (kellyWealth W₀ F Z N) 2 P := by
  let _ : IsProbabilityMeasure P := (hZ 0).isProbabilityMeasure
  refine MemLp.of_bound
    (aemeasurable_kellyWealth (fun i ↦ (hZ i).aemeasurable) W₀ F N).aestronglyMeasurable
    (|W₀| * (1 + |F|) ^ N) ?_
  filter_upwards [ae_forall_lt_eq_one_or_neg_one hZ N] with ω hω
  exact norm_kellyWealth_le W₀ F hω

/-- Under `{1, -1}` Bernoulli marginals, `kellyWealth W₀ F Z N` is integrable. -/
theorem integrable_kellyWealth
    (hZ : ∀ i, HasLaw (Z i) Ber((1 : ℝ), (-1 : ℝ), p) P) (W₀ F : ℝ) (N : ℕ) :
    Integrable (kellyWealth W₀ F Z N) P := by
  let _ : IsProbabilityMeasure P := (hZ 0).isProbabilityMeasure
  exact (memLp_kellyWealth hZ W₀ F N).integrable one_le_two

private lemma integrable_step_gain
    (hZ : ∀ i, HasLaw (Z i) Ber((1 : ℝ), (-1 : ℝ), p) P) (W₀ F : ℝ) (i : ℕ) :
    Integrable (fun ω ↦ Z i ω * kellyBet W₀ F Z i ω) P := by
  let _ : IsProbabilityMeasure P := (hZ 0).isProbabilityMeasure
  have hmemZ : MemLp (Z i) 2 P := memLp_of_hasLaw_bernoulli_pm_one (hZ i) 2
  have hmemB : MemLp (kellyBet W₀ F Z i) 2 P :=
    (memLp_kellyWealth hZ W₀ F i).const_mul F
  exact hmemZ.integrable_mul hmemB

/-- Under mutually independent trials, the pre-trial wealth `kellyWealth W₀ F Z N` is independent
of the next trial outcome `Z N`. -/
theorem indepFun_kellyWealth_step (hindep : iIndepFun Z P)
    (hZ : ∀ i, HasLaw (Z i) Ber((1 : ℝ), (-1 : ℝ), p) P) (W₀ F : ℝ) (N : ℕ) :
    IndepFun (kellyWealth W₀ F Z N) (Z N) P := by
  have hcomp := indepFun_range_comp_step hindep (fun i ↦ (hZ i).aemeasurable) N
    (φ := fun u ↦ W₀ * ∏ i : Finset.range N, (1 + F * u i))
    (measurable_const.mul
      (Finset.measurable_prod Finset.univ fun i _ ↦
        measurable_const.add (measurable_const.mul (measurable_pi_apply i))))
  have hleft : (fun ω ↦ W₀ * ∏ i : Finset.range N, (1 + F * Z i ω)) = kellyWealth W₀ F Z N := by
    funext ω
    simp only [kellyWealth_eq_mul_prod]
    congr 1
    exact Finset.prod_attach (Finset.range N) (fun i ↦ 1 + F * Z i ω)
  exact hleft ▸ hcomp

/-- Expected wealth decomposes as initial wealth plus the expectation of the cumulative wagered
gains. -/
theorem integral_kellyWealth_eq_add_integral_sum
    (hZ : ∀ i, HasLaw (Z i) Ber((1 : ℝ), (-1 : ℝ), p) P) (W₀ F : ℝ) (N : ℕ) :
    P[kellyWealth W₀ F Z N] =
      W₀ + P[fun ω ↦ ∑ i ∈ Finset.range N, Z i ω * kellyBet W₀ F Z i ω] := by
  let _ : IsProbabilityMeasure P := (hZ 0).isProbabilityMeasure
  have heq : kellyWealth W₀ F Z N =
      fun ω ↦ W₀ + ∑ i ∈ Finset.range N, Z i ω * kellyBet W₀ F Z i ω := by
    funext ω
    exact kellyWealth_eq_add_sum W₀ F Z N ω
  have hintSum : Integrable (fun ω ↦ ∑ i ∈ Finset.range N, Z i ω * kellyBet W₀ F Z i ω) P :=
    integrable_finsetSum (Finset.range N) fun i _ ↦ integrable_step_gain hZ W₀ F i
  rw [heq, integral_add (integrable_const W₀) hintSum, integral_const, probReal_univ, one_smul]

/-- Expected wealth decomposes as initial wealth plus the sum of single-trial expected gains. -/
theorem integral_kellyWealth_eq_add_sum_integral
    (hZ : ∀ i, HasLaw (Z i) Ber((1 : ℝ), (-1 : ℝ), p) P) (W₀ F : ℝ) (N : ℕ) :
    P[kellyWealth W₀ F Z N] =
      W₀ + ∑ i ∈ Finset.range N, P[fun ω ↦ Z i ω * kellyBet W₀ F Z i ω] := by
  rw [integral_kellyWealth_eq_add_integral_sum hZ W₀ F N,
    integral_finsetSum (Finset.range N) fun i _ ↦ integrable_step_gain hZ W₀ F i]

end WealthMeasure

/-! ### Moments, covariance, net-wins variance, and errata counterexamples -/

section MomentsAndCovariance

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

section SingleGame

variable {Z : ℕ → Ω → ℝ} {p : unitInterval}

private lemma memLp_id_map_cast_binomial (N : ℕ) (q : unitInterval) :
    MemLp id 2 Bin(ℝ, N, q) :=
  (memLp_two_iff_integrable_sq aestronglyMeasurable_id).2 (integrable_map_cast_binomial _)

/-- The real-cast win count belongs to `L^2(P)`. -/
theorem memLp_cast_winCount (hindep : iIndepFun Z P)
    (hZ : ∀ i, HasLaw (Z i) Ber((1 : ℝ), (-1 : ℝ), p) P) (N : ℕ) :
    MemLp (fun ω ↦ (winCount Z N ω : ℝ)) 2 P :=
  (hasLaw_cast_winCount hindep hZ N).memLp (memLp_id_map_cast_binomial N p)

/-- The real-cast loss count belongs to `L^2(P)`. -/
theorem memLp_cast_lossCount (hindep : iIndepFun Z P)
    (hZ : ∀ i, HasLaw (Z i) Ber((1 : ℝ), (-1 : ℝ), p) P) (N : ℕ) :
    MemLp (fun ω ↦ (lossCount Z N ω : ℝ)) 2 P :=
  (hasLaw_cast_lossCount hindep hZ N).memLp (memLp_id_map_cast_binomial N (unitInterval.symm p))

/-- Expected number of wins `N * p` after `N` independent binary trials. -/
theorem integral_winCount (hindep : iIndepFun Z P)
    (hZ : ∀ i, HasLaw (Z i) Ber((1 : ℝ), (-1 : ℝ), p) P) (N : ℕ) :
    P[fun ω ↦ (winCount Z N ω : ℝ)] = N * (p : ℝ) := by
  rw [integral_of_hasLaw_binomial (hasLaw_cast_winCount hindep hZ N), mul_comm]

/-- Expected empirical win frequency `P[winCount / N] = p` for `N ≠ 0`. -/
theorem integral_div_winCount {N : ℕ} (hindep : iIndepFun Z P)
    (hZ : ∀ i, HasLaw (Z i) Ber((1 : ℝ), (-1 : ℝ), p) P) (hN : N ≠ 0) :
    P[fun ω ↦ (winCount Z N ω : ℝ) / N] = (p : ℝ) := by
  rw [integral_div, integral_winCount hindep hZ N,
    mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr hN)]

/-- Expected number of losses `N * (1 - p)` after `N` independent binary trials. -/
theorem integral_lossCount (hindep : iIndepFun Z P)
    (hZ : ∀ i, HasLaw (Z i) Ber((1 : ℝ), (-1 : ℝ), p) P) (N : ℕ) :
    P[fun ω ↦ (lossCount Z N ω : ℝ)] = N * (1 - (p : ℝ)) := by
  simpa [unitInterval.coe_symm_eq, mul_comm] using
    integral_of_hasLaw_binomial (hasLaw_cast_lossCount hindep hZ N)

/-- Expected empirical loss frequency `P[lossCount / N] = 1 - p` for `N ≠ 0`. -/
theorem integral_div_lossCount {N : ℕ} (hindep : iIndepFun Z P)
    (hZ : ∀ i, HasLaw (Z i) Ber((1 : ℝ), (-1 : ℝ), p) P) (hN : N ≠ 0) :
    P[fun ω ↦ (lossCount Z N ω : ℝ) / N] = 1 - (p : ℝ) := by
  rw [integral_div, integral_lossCount hindep hZ N,
    mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr hN)]

/-- Variance `N * p * (1 - p)` of the win count after `N` independent binary trials. -/
theorem variance_winCount (hindep : iIndepFun Z P)
    (hZ : ∀ i, HasLaw (Z i) Ber((1 : ℝ), (-1 : ℝ), p) P) (N : ℕ) :
    Var[fun ω ↦ (winCount Z N ω : ℝ); P] = N * (p : ℝ) * (1 - (p : ℝ)) := by
  rw [TauCeti.Probability.variance_of_hasLaw_binomial (hasLaw_cast_winCount hindep hZ N)]
  ring

/-- Variance `N * (1 - p) * p` of the loss count after `N` independent binary trials. -/
theorem variance_lossCount (hindep : iIndepFun Z P)
    (hZ : ∀ i, HasLaw (Z i) Ber((1 : ℝ), (-1 : ℝ), p) P) (N : ℕ) :
    Var[fun ω ↦ (lossCount Z N ω : ℝ); P] = N * (1 - (p : ℝ)) * (p : ℝ) := by
  rw [TauCeti.Probability.variance_of_hasLaw_binomial (hasLaw_cast_lossCount hindep hZ N)]
  simp only [unitInterval.coe_symm_eq]
  ring

/-- Volatility (standard deviation) of the win count after `N` independent binary trials. -/
theorem sqrt_variance_winCount (hindep : iIndepFun Z P)
    (hZ : ∀ i, HasLaw (Z i) Ber((1 : ℝ), (-1 : ℝ), p) P) (N : ℕ) :
    Real.sqrt (Var[fun ω ↦ (winCount Z N ω : ℝ); P]) =
      Real.sqrt (N * (p : ℝ) * (1 - (p : ℝ))) := by
  rw [variance_winCount hindep hZ N]

/-- Volatility (standard deviation) of the loss count after `N` independent binary trials. -/
theorem sqrt_variance_lossCount (hindep : iIndepFun Z P)
    (hZ : ∀ i, HasLaw (Z i) Ber((1 : ℝ), (-1 : ℝ), p) P) (N : ℕ) :
    Real.sqrt (Var[fun ω ↦ (lossCount Z N ω : ℝ); P]) =
      Real.sqrt (N * (1 - (p : ℝ)) * (p : ℝ)) := by
  rw [variance_lossCount hindep hZ N]

/-- Exact single-game covariance `-(N * p * (1 - p))` between the win count and loss count over the
same `N` independent binary trials. -/
theorem cov_winCount_lossCount (hindep : iIndepFun Z P)
    (hZ : ∀ i, HasLaw (Z i) Ber((1 : ℝ), (-1 : ℝ), p) P) (N : ℕ) :
    cov[fun ω ↦ (winCount Z N ω : ℝ), fun ω ↦ (lossCount Z N ω : ℝ); P] =
      -(N : ℝ) * (p : ℝ) * (1 - (p : ℝ)) := by
  let _ : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  have hae : (fun ω ↦ (lossCount Z N ω : ℝ)) =ᵐ[P] fun ω ↦ (N : ℝ) - (winCount Z N ω : ℝ) := by
    filter_upwards [ae_forall_lt_eq_one_or_neg_one hZ N] with ω hω
    have hsum : (winCount Z N ω : ℝ) + (lossCount Z N ω : ℝ) = N := by
      exact_mod_cast winCount_add_lossCount_eq hω
    linarith
  have hintU : Integrable (fun ω ↦ (winCount Z N ω : ℝ)) P :=
    (memLp_cast_winCount hindep hZ N).integrable one_le_two
  rw [TauCeti.covariance_congr_ae Filter.EventuallyEq.rfl hae,
    covariance_const_sub_right hintU (N : ℝ),
    covariance_self (hasLaw_cast_winCount hindep hZ N).aemeasurable,
    variance_winCount hindep hZ N]
  ring

/-- Expected net wins `N * (2 * p - 1)` after `N` independent binary trials. -/
theorem integral_netWins (hindep : iIndepFun Z P)
    (hZ : ∀ i, HasLaw (Z i) Ber((1 : ℝ), (-1 : ℝ), p) P) (N : ℕ) :
    P[netWins Z N] = (N : ℝ) * (2 * (p : ℝ) - 1) := by
  let _ : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  have hintU : Integrable (fun ω ↦ (winCount Z N ω : ℝ)) P :=
    (memLp_cast_winCount hindep hZ N).integrable one_le_two
  have hintV : Integrable (fun ω ↦ (lossCount Z N ω : ℝ)) P :=
    (memLp_cast_lossCount hindep hZ N).integrable one_le_two
  simp_rw [netWins_def]
  rw [integral_sub hintU hintV, integral_winCount hindep hZ N,
    integral_lossCount hindep hZ N]
  ring

/-- Exact single-game variance `4 * N * p * (1 - p)` of the net win count `netWins Z N`. -/
theorem variance_netWins (hindep : iIndepFun Z P)
    (hZ : ∀ i, HasLaw (Z i) Ber((1 : ℝ), (-1 : ℝ), p) P) (N : ℕ) :
    Var[netWins Z N; P] = 4 * (N : ℝ) * (p : ℝ) * (1 - (p : ℝ)) := by
  let _ : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  have hsub : netWins Z N =
      (fun ω ↦ (winCount Z N ω : ℝ)) - (fun ω ↦ (lossCount Z N ω : ℝ)) :=
    rfl
  rw [hsub, variance_sub (memLp_cast_winCount hindep hZ N) (memLp_cast_lossCount hindep hZ N),
    variance_winCount hindep hZ N, variance_lossCount hindep hZ N,
    cov_winCount_lossCount hindep hZ N]
  ring

/-- Exact single-game volatility `√(4 * N * p * (1 - p))` of the net win count `netWins Z N`. -/
theorem sqrt_variance_netWins (hindep : iIndepFun Z P)
    (hZ : ∀ i, HasLaw (Z i) Ber((1 : ℝ), (-1 : ℝ), p) P) (N : ℕ) :
    Real.sqrt (Var[netWins Z N; P]) = Real.sqrt (4 * (N : ℝ) * (p : ℝ) * (1 - (p : ℝ))) := by
  rw [variance_netWins hindep hZ N]

end SingleGame

section TwoSample

variable {U V : Ω → ℝ} {N : ℕ} {p : unitInterval}

/-- Two independent binomial random variables `U ~ Bin(ℝ, N, p)` and
`V ~ Bin(ℝ, N, unitInterval.symm p)` have zero covariance. -/
theorem cov_of_indepFun_binomial
    (hU : HasLaw U Bin(ℝ, N, p) P) (hV : HasLaw V Bin(ℝ, N, unitInterval.symm p) P)
    (hUV : IndepFun U V P) :
    cov[U, V; P] = 0 :=
  hUV.covariance_eq_zero (hU.memLp (memLp_id_map_cast_binomial N p))
    (hV.memLp (memLp_id_map_cast_binomial N (unitInterval.symm p)))

/-- When `U ~ Bin(ℝ, N, p)` and `V ~ Bin(ℝ, N, unitInterval.symm p)` are independent, the variance
of `U - V` is `2 * N * p * (1 - p)`. -/
theorem variance_sub_of_indepFun_binomial
    (hU : HasLaw U Bin(ℝ, N, p) P) (hV : HasLaw V Bin(ℝ, N, unitInterval.symm p) P)
    (hUV : IndepFun U V P) :
    Var[U - V; P] = 2 * (N : ℝ) * (p : ℝ) * (1 - (p : ℝ)) := by
  have hCast : HasLaw (Nat.cast : ℕ → ℝ) Bin(ℝ, N, p) Bin(N, p) :=
    ⟨Measurable.of_discrete.aemeasurable, rfl⟩
  let _ : IsProbabilityMeasure Bin(ℝ, N, p) := hCast.isProbabilityMeasure_iff.mp inferInstance
  let _ : IsProbabilityMeasure P := hU.isProbabilityMeasure
  rw [variance_sub (hU.memLp (memLp_id_map_cast_binomial N p))
      (hV.memLp (memLp_id_map_cast_binomial N (unitInterval.symm p))),
    cov_of_indepFun_binomial hU hV hUV,
    TauCeti.Probability.variance_of_hasLaw_binomial hU,
    TauCeti.Probability.variance_of_hasLaw_binomial hV]
  simp only [unitInterval.coe_symm_eq]
  ring

/-- When `U ~ Bin(ℝ, N, p)` and `V ~ Bin(ℝ, N, unitInterval.symm p)` are independent, the
volatility of `U - V` is `√(2 * N * p * (1 - p))`. -/
theorem sqrt_variance_sub_of_indepFun_binomial
    (hU : HasLaw U Bin(ℝ, N, p) P) (hV : HasLaw V Bin(ℝ, N, unitInterval.symm p) P)
    (hUV : IndepFun U V P) :
    Real.sqrt (Var[U - V; P]) = Real.sqrt (2 * (N : ℝ) * (p : ℝ) * (1 - (p : ℝ))) := by
  rw [variance_sub_of_indepFun_binomial hU hV hUV]

end TwoSample

section Counterexamples

/-- On the canonical binary game with `1 / 2 < p < 1` and `N ≥ 1`, the covariance between the
single-game win count and loss count is strictly negative. -/
theorem errata_lem_2_4_cov_lt_zero {p : unitInterval} {N : ℕ}
    (hp_half : 1 / 2 < (p : ℝ)) (hp_one : (p : ℝ) < 1) (hN : 1 ≤ N) :
    cov[fun ω ↦ (winCount bernoulliOutcome N ω : ℝ),
        fun ω ↦ (lossCount bernoulliOutcome N ω : ℝ); bernoulliGameMeasure p] < 0 := by
  rw [cov_winCount_lossCount (iIndepFun_bernoulliOutcome p) (hasLaw_bernoulliOutcome p) N]
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hN
  have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
  have hq_pos : (0 : ℝ) < 1 - (p : ℝ) := by linarith
  have hprod : 0 < (N : ℝ) * (p : ℝ) * (1 - (p : ℝ)) := mul_pos (mul_pos hN_pos hp_pos) hq_pos
  linarith

/-- On the canonical binary game with `1 / 2 < p < 1` and `N ≥ 1`, the covariance between the
single-game win count and loss count is nonzero. -/
theorem errata_lem_2_4_cov_ne_zero {p : unitInterval} {N : ℕ}
    (hp_half : 1 / 2 < (p : ℝ)) (hp_one : (p : ℝ) < 1) (hN : 1 ≤ N) :
    cov[fun ω ↦ (winCount bernoulliOutcome N ω : ℝ),
        fun ω ↦ (lossCount bernoulliOutcome N ω : ℝ); bernoulliGameMeasure p] ≠ 0 :=
  (errata_lem_2_4_cov_lt_zero hp_half hp_one hN).ne

/-- On the canonical binary game with `1 / 2 < p < 1` and `N ≥ 1`, the single-game win count and
loss count are not independent. -/
theorem errata_lem_2_4_not_indepFun {p : unitInterval} {N : ℕ}
    (hp_half : 1 / 2 < (p : ℝ)) (hp_one : (p : ℝ) < 1) (hN : 1 ≤ N) :
    ¬ IndepFun (winCount bernoulliOutcome N) (lossCount bernoulliOutcome N)
        (bernoulliGameMeasure p) := by
  intro hind
  have hindCast : IndepFun (fun ω ↦ (winCount bernoulliOutcome N ω : ℝ))
      (fun ω ↦ (lossCount bernoulliOutcome N ω : ℝ)) (bernoulliGameMeasure p) :=
    hind.comp (Measurable.of_discrete (α := ℕ) (β := ℝ))
      (Measurable.of_discrete (α := ℕ) (β := ℝ))
  have hzero := cov_of_indepFun_binomial
    (hasLaw_cast_winCount (iIndepFun_bernoulliOutcome p) (hasLaw_bernoulliOutcome p) N)
    (hasLaw_cast_lossCount (iIndepFun_bernoulliOutcome p) (hasLaw_bernoulliOutcome p) N)
    hindCast
  exact errata_lem_2_4_cov_ne_zero hp_half hp_one hN hzero

/-- Concrete numerical witness at `p = 3 / 5` and `N = 1` showing that the single-game covariance
of wins and losses is nonzero. -/
theorem errata_lem_2_4_cov_ne_zero_three_fifths :
    cov[fun ω ↦ (winCount bernoulliOutcome 1 ω : ℝ),
        fun ω ↦ (lossCount bernoulliOutcome 1 ω : ℝ);
        bernoulliGameMeasure ⟨3 / 5, by norm_num⟩] ≠ 0 :=
  errata_lem_2_4_cov_ne_zero (by norm_num) (by norm_num) le_rfl

/-- On the canonical binary game with `1 / 2 < p < 1` and `N ≥ 1`, the variance of single-game net
wins is not equal to `2 * N * p * (1 - p)`. -/
theorem errata_lem_2_5_variance_ne {p : unitInterval} {N : ℕ}
    (hp_half : 1 / 2 < (p : ℝ)) (hp_one : (p : ℝ) < 1) (hN : 1 ≤ N) :
    Var[netWins bernoulliOutcome N; bernoulliGameMeasure p] ≠
      2 * (N : ℝ) * (p : ℝ) * (1 - (p : ℝ)) := by
  rw [variance_netWins (iIndepFun_bernoulliOutcome p) (hasLaw_bernoulliOutcome p) N]
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hN
  have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
  have hq_pos : (0 : ℝ) < 1 - (p : ℝ) := by linarith
  have hprod : 0 < (N : ℝ) * (p : ℝ) * (1 - (p : ℝ)) := mul_pos (mul_pos hN_pos hp_pos) hq_pos
  linarith

/-- Concrete numerical witness at `p = 3 / 5` and `N = 1` showing that single-game net-wins
variance differs from `2 * N * p * (1 - p)`. -/
theorem errata_lem_2_5_variance_ne_three_fifths :
    Var[netWins bernoulliOutcome 1; bernoulliGameMeasure ⟨3 / 5, by norm_num⟩] ≠
      2 * (1 : ℝ) * (3 / 5 : ℝ) * (1 - (3 / 5 : ℝ)) := by
  simpa using errata_lem_2_5_variance_ne (p := ⟨3 / 5, by norm_num⟩) (N := 1)
    (by norm_num) (by norm_num) le_rfl

end Counterexamples

end MomentsAndCovariance

/-! ### Binomial moment generating functions and power expectations -/

section MomentGeneratingFunctions

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Z : ℕ → Ω → ℝ} {p : unitInterval}

/-- Finite-sum expansion of the moment generating function of the win count over `0, ..., N`. -/
theorem mgf_winCount_eq_sum (hindep : iIndepFun Z P)
    (hZ : ∀ i, HasLaw (Z i) Ber((1 : ℝ), (-1 : ℝ), p) P) (N : ℕ) (ξ : ℝ) :
    mgf (fun ω ↦ (winCount Z N ω : ℝ)) P ξ =
      ∑ α ∈ Finset.range (N + 1),
        Real.exp (ξ * α) * (N.choose α * (p : ℝ) ^ α * (1 - (p : ℝ)) ^ (N - α)) := by
  have hU := hasLaw_cast_winCount hindep hZ N
  rw [← mgf_id_map hU.aemeasurable, hU.map_eq, mgf, integral_map_cast_binomial,
    ← Nat.range_succ_eq_Iic]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  simp only [id_eq, smul_eq_mul]
  ring

/-- Finite-sum expansion of the moment generating function of the loss count over `0, ..., N`. -/
theorem mgf_lossCount_eq_sum (hindep : iIndepFun Z P)
    (hZ : ∀ i, HasLaw (Z i) Ber((1 : ℝ), (-1 : ℝ), p) P) (N : ℕ) (ξ : ℝ) :
    mgf (fun ω ↦ (lossCount Z N ω : ℝ)) P ξ =
      ∑ β ∈ Finset.range (N + 1),
        Real.exp (ξ * β) * (N.choose β * (1 - (p : ℝ)) ^ β * (p : ℝ) ^ (N - β)) := by
  have hV := hasLaw_cast_lossCount hindep hZ N
  rw [← mgf_id_map hV.aemeasurable, hV.map_eq, mgf, integral_map_cast_binomial,
    ← Nat.range_succ_eq_Iic]
  refine Finset.sum_congr rfl fun β _ ↦ ?_
  simp only [id_eq, smul_eq_mul, unitInterval.coe_symm_eq, sub_sub_cancel]
  ring

/-- Closed-form moment generating function `(1 - p + p * exp ξ) ^ N` of the win count for every
real parameter `ξ`. -/
theorem mgf_winCount (hindep : iIndepFun Z P)
    (hZ : ∀ i, HasLaw (Z i) Ber((1 : ℝ), (-1 : ℝ), p) P) (N : ℕ) (ξ : ℝ) :
    mgf (fun ω ↦ (winCount Z N ω : ℝ)) P ξ =
      (1 - (p : ℝ) + (p : ℝ) * Real.exp ξ) ^ N := by
  have hU := hasLaw_cast_winCount hindep hZ N
  rw [← mgf_id_map hU.aemeasurable, hU.map_eq, TauCeti.Probability.mgf_id_map_cast_binomial]

/-- Closed-form moment generating function `(p + (1 - p) * exp ξ) ^ N` of the loss count for every
real parameter `ξ`. -/
theorem mgf_lossCount (hindep : iIndepFun Z P)
    (hZ : ∀ i, HasLaw (Z i) Ber((1 : ℝ), (-1 : ℝ), p) P) (N : ℕ) (ξ : ℝ) :
    mgf (fun ω ↦ (lossCount Z N ω : ℝ)) P ξ =
      ((p : ℝ) + (1 - (p : ℝ)) * Real.exp ξ) ^ N := by
  have hV := hasLaw_cast_lossCount hindep hZ N
  rw [← mgf_id_map hV.aemeasurable, hV.map_eq, TauCeti.Probability.mgf_id_map_cast_binomial]
  simp only [unitInterval.coe_symm_eq, sub_sub_cancel]

/-- Expectation `P[(1 + F) ^ winCount Z N] = (1 + p * F) ^ N` for any real fraction `F`. -/
theorem integral_one_add_pow_winCount (hindep : iIndepFun Z P)
    (hZ : ∀ i, HasLaw (Z i) Ber((1 : ℝ), (-1 : ℝ), p) P) (N : ℕ) (F : ℝ) :
    P[fun ω ↦ (1 + F) ^ winCount Z N ω] = (1 + (p : ℝ) * F) ^ N := by
  have hU := hasLaw_winCount hindep hZ N
  calc
    P[fun ω ↦ (1 + F) ^ winCount Z N ω]
      = ∫ k : ℕ, (1 + F) ^ k ∂Bin(N, p) :=
        hU.integral_comp (f := fun k : ℕ ↦ (1 + F) ^ k) (by fun_prop)
    _ = TauCeti.Probability.pgf id Bin(N, p) (1 + F) :=
        (TauCeti.Probability.pgf_def id Bin(N, p) (1 + F)).symm
    _ = (1 - (p : ℝ) + (p : ℝ) * (1 + F)) ^ N :=
        TauCeti.Probability.pgf_binomial N p (1 + F)
    _ = (1 + (p : ℝ) * F) ^ N := by ring

/-- Expectation `P[(1 - F) ^ lossCount Z N] = (1 - (1 - p) * F) ^ N` for any real fraction `F`. -/
theorem integral_one_sub_pow_lossCount (hindep : iIndepFun Z P)
    (hZ : ∀ i, HasLaw (Z i) Ber((1 : ℝ), (-1 : ℝ), p) P) (N : ℕ) (F : ℝ) :
    P[fun ω ↦ (1 - F) ^ lossCount Z N ω] = (1 - (1 - (p : ℝ)) * F) ^ N := by
  have hV := hasLaw_lossCount hindep hZ N
  calc
    P[fun ω ↦ (1 - F) ^ lossCount Z N ω]
      = ∫ k : ℕ, (1 - F) ^ k ∂Bin(N, unitInterval.symm p) :=
        hV.integral_comp (f := fun k : ℕ ↦ (1 - F) ^ k) (by fun_prop)
    _ = TauCeti.Probability.pgf id Bin(N, unitInterval.symm p) (1 - F) :=
        (TauCeti.Probability.pgf_def id Bin(N, unitInterval.symm p) (1 - F)).symm
    _ = (1 - (unitInterval.symm p : ℝ) + (unitInterval.symm p : ℝ) * (1 - F)) ^ N :=
        TauCeti.Probability.pgf_binomial N (unitInterval.symm p) (1 - F)
    _ = (1 - (1 - (p : ℝ)) * F) ^ N := by
        simp only [unitInterval.coe_symm_eq]
        ring

end MomentGeneratingFunctions

end Papers.arxiv_2502_16859

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ahmet Faruk Saz, Siheng Xiong, Faramarz
   Fekri, "DISCD: Distributed Lossy Semantic Communication for Logical Deduction of Hypothesis",
   arXiv:2502.05744 (v1), https://arxiv.org/abs/2502.05744. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.ModelTheory.Syntax
public import Mathlib.Probability.ProbabilityMassFunction.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Inductive Logical Probabilities, Cont-Information, and the DISCD Communication Protocol

This module formalizes the inductive logical probability framework, the cont-information semantic
uncertainty measure, and the distributed lossy semantic communication protocol for hypothesis
deduction from Sections II.B, II.C, and III.A–C of Ahmet Faruk Saz, Siheng Xiong, and Faramarz
Fekri, *"DISCD: Distributed Lossy Semantic Communication for Logical Deduction of Hypothesis"*
(`arXiv:2502.05744v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2502_05744.carnapConfirmation`: Carnap–Hintikka inductive logical probability
  (degree of confirmation)
  $c(S_i, e) = \frac{l_{S_i} + \lambda(w_{S_i})/w_{S_i}}{l + \lambda(w_{S_i})}$.
* `Papers.arxiv_2502_05744.sum_carnapConfirmation_eq_one` and
  `Papers.arxiv_2502_05744.sum_carnapConfirmation_weighted_eq_one`: simplex normalization of the
  inductive logical probability distribution over a finite state space under uniform and normalized
  weights.
* `Papers.arxiv_2502_05744.carnapPMF`: canonical probability mass function (`PMF S`) induced by
  Carnap confirmation over a nonempty finite state space.
* `Papers.arxiv_2502_05744.errata_def5_variable_width_sum_ne_one`: counterexample showing that for
  variable-width constituents with state-dependent prior parameters $\lambda(w_i)$, the unnormalized
  confirmation expression does not sum to $1$ without explicit partition-function normalization.
* `Papers.arxiv_2502_05744.contInfo` and `Papers.arxiv_2502_05744.stateContInfo`: Carnap
  cont-information $\mathrm{cont}(S_i; e) = 1 - c(S_i, e)$ quantifying remaining uncertainty.
* `Papers.arxiv_2502_05744.FOLMessage`, `Papers.arxiv_2502_05744.FOLMessage.length`, and
  `Papers.arxiv_2502_05744.accumulateEvidence`: first-order logic sentence messages,
  sentence-count budget norm $|m|$, and cumulative evidence aggregation across rounds.
* `Papers.arxiv_2502_05744.admissibleUplinkPool`,
  `Papers.arxiv_2502_05744.IsOptimalUplinkMessage`,
  `Papers.arxiv_2502_05744.isOptimalUplinkMessage_iff_max_confirmation`, and
  `Papers.arxiv_2502_05744.exists_isOptimalUplinkMessage`: uplink message selection under sentence
  budget $B$ and transmission history exclusion.
* `Papers.arxiv_2502_05744.bayesianUpdate`, `Papers.arxiv_2502_05744.sum_bayesianUpdate_eq_one`,
  `Papers.arxiv_2502_05744.bayesianUpdate_bayesianUpdate_eq_mul`, and
  `Papers.arxiv_2502_05744.bayesianUpdate_list_foldl_eq_prod`: Bayesian state-distribution
  updating operator and sequential-to-batch multi-round consistency.
* `Papers.arxiv_2502_05744.admissibleDownlinkPool`,
  `Papers.arxiv_2502_05744.IsOptimalDownlinkMessage`, and
  `Papers.arxiv_2502_05744.card_broadcast_history_eq`: central server broadcast selection and
  distinctness of broadcasted messages across $T$ rounds.
* `Papers.arxiv_2502_05744.hypothesisConfirmation`,
  `Papers.arxiv_2502_05744.IsDeducedHypothesis`,
  `Papers.arxiv_2502_05744.exists_isDeducedHypothesis`, and
  `Papers.arxiv_2502_05744.isDeducedHypothesis_iff_min_contInfo`: hypothesis degree of
  confirmation via state-space entailment expansion and terminal hypothesis deduction.

## Source correspondence

* Section II.B, Definition 5, eq. (10), lines 178–186: `carnapConfirmation`,
  `carnapConfirmation_nonneg`, `carnapConfirmation_pos`, `carnapConfirmation_le_one`,
  `carnapConfirmation_convex_combination`, `sum_carnapConfirmation_weighted_eq_one`,
  `sum_carnapConfirmation_eq_one`, `carnapPMF`.
* Section II.C, Definition 6, eq. (11), lines 192–199: `contInfo`, `stateContInfo`,
  `contInfo_le_contInfo_iff`, `contInfo_lt_contInfo_iff`, `stateContInfo_anti_lState`,
  `sum_contInfo_eq_card_sub_one`, `stateContInfo_add_carnapConfirmation`.
* Section III.A–B, lines 211–218: `FOLMessage`, `FOLMessage.length`, `accumulateEvidence`,
  `aggregateRoundMessages`.
* Section III.C, Uplink Phase, eq. (12), lines 223–230: `admissibleUplinkPool`,
  `IsOptimalUplinkMessage`, `isOptimalUplinkMessage_iff_max_confirmation`,
  `exists_isOptimalUplinkMessage`, `optimalUplinkMessage_length_le`,
  `optimalUplinkMessage_not_mem_history`.
* Section III.C, Downlink Phase, eq. (13), lines 231–249: `bayesianUpdate`,
  `bayesianUpdate_nonneg`, `sum_bayesianUpdate_eq_one`, `bayesianUpdate_id_of_const_likelihood`,
  `bayesianUpdate_bayesianUpdate_eq_mul`, `bayesianUpdate_list_foldl_eq_prod`,
  `admissibleDownlinkPool`, `IsOptimalDownlinkMessage`, `exists_isOptimalDownlinkMessage`,
  `card_broadcast_history_eq`.
* Section III.C, Hypothesis Deduction, eq. (14), lines 251–258 and line 360:
  `hypothesisConfirmation`, `hypothesisConfirmation_nonneg`, `hypothesisConfirmation_le_one`,
  `hypothesisConfirmation_mono_entailment`, `hypothesisConfirmation_disjoint_add`,
  `IsDeducedHypothesis`, `exists_isDeducedHypothesis`, `isDeducedHypothesis_iff_min_contInfo`.
-/

public section

namespace Papers.arxiv_2502_05744

open Finset
open scoped BigOperators ENNReal

/-! ### Section II.B: Inductive Logical Distribution on States -/

/-- Carnap–Hintikka inductive logical probability (degree of confirmation)
$c(S_i, e) = \frac{l_{S_i} + \lambda(w_{S_i}) / w_{S_i}}{l + \lambda(w_{S_i})}$, where `lState`
is the number of observations confirming state $S_i$, `l` is the total number of observations,
`wState` is the weight assigned to state $S_i$, and `lam` is the prior coefficient
$\lambda(w_{S_i})$. -/
@[nolint defsWithUnderscore]
noncomputable def carnapConfirmation (lState l wState lam : ℝ) : ℝ :=
  (lState + lam / wState) / (l + lam)

/-- Definitional unfolding of `carnapConfirmation`. -/
theorem carnapConfirmation_def (lState l wState lam : ℝ) :
    carnapConfirmation lState l wState lam = (lState + lam / wState) / (l + lam) := by
  rfl

/-- The inductive logical probability `carnapConfirmation` is non-negative whenever the confirming
observation count, total observation count, and prior coefficient are non-negative and the state
weight is positive. -/
theorem carnapConfirmation_nonneg {lState l wState lam : ℝ}
    (hlState : 0 ≤ lState) (hw : 0 < wState) (hl : 0 ≤ l) (hlam : 0 ≤ lam) :
    0 ≤ carnapConfirmation lState l wState lam := by
  unfold carnapConfirmation
  positivity

/-- The inductive logical probability `carnapConfirmation` is strictly positive whenever the
confirming and total observation counts are non-negative and both the state weight and prior
coefficient are strictly positive. -/
theorem carnapConfirmation_pos {lState l wState lam : ℝ}
    (hlState : 0 ≤ lState) (hw : 0 < wState) (hl : 0 ≤ l) (hlam : 0 < lam) :
    0 < carnapConfirmation lState l wState lam := by
  unfold carnapConfirmation
  have hnum : 0 < lState + lam / wState := add_pos_of_nonneg_of_pos hlState (div_pos hlam hw)
  have hden : 0 < l + lam := add_pos_of_nonneg_of_pos hl hlam
  exact div_pos hnum hden

/-- The inductive logical probability `carnapConfirmation` is at most $1$ whenever $l_{S_i} \le l$,
the state weight satisfies $1 \le w_{S_i}$, the prior coefficient satisfies $0 \le \lambda$, and the
denominator $l + \lambda$ is strictly positive. -/
theorem carnapConfirmation_le_one {lState l wState lam : ℝ}
    (hle : lState ≤ l) (hw : 1 ≤ wState) (hlam : 0 ≤ lam) (hdenom : 0 < l + lam) :
    carnapConfirmation lState l wState lam ≤ 1 := by
  unfold carnapConfirmation
  rw [div_le_one hdenom]
  have hdiv : lam / wState ≤ lam := div_le_self hlam hw
  linarith

/-- In the absence of empirical observations ($l_{S_i} = 0$ and $l = 0$) with a positive prior
coefficient $\lambda > 0$, `carnapConfirmation` reduces to the prior state weight $1 / w_{S_i}$. -/
@[simp, grind =]
theorem carnapConfirmation_zero_obs {wState lam : ℝ} (hlam : 0 < lam) :
    carnapConfirmation 0 0 wState lam = 1 / wState := by
  unfold carnapConfirmation
  have hne : lam ≠ 0 := ne_of_gt hlam
  rw [zero_add, zero_add, div_right_comm, div_self hne]

/-- When the prior coefficient vanishes ($\lambda = 0$), `carnapConfirmation` reduces to the
empirical relative frequency $l_{S_i} / l$. -/
@[simp, grind =]
theorem carnapConfirmation_zero_lam (lState l wState : ℝ) :
    carnapConfirmation lState l wState 0 = lState / l := by
  simp [carnapConfirmation]

/-- `carnapConfirmation` decomposes as a convex combination of the empirical frequency
$l_{S_i} / l$ and the prior probability $1 / w_{S_i}$ with weights $\frac{l}{l + \lambda}$ and
$\frac{\lambda}{l + \lambda}$. -/
theorem carnapConfirmation_convex_combination {lState l wState lam : ℝ} (hl : l ≠ 0) :
    carnapConfirmation lState l wState lam =
      (l / (l + lam)) * (lState / l) + (lam / (l + lam)) * (1 / wState) := by
  unfold carnapConfirmation
  have h1 : (l / (l + lam)) * (lState / l) = lState / (l + lam) := by
    rw [mul_comm, div_mul_div_cancel₀ hl]
  have h2 : (lam / (l + lam)) * (1 / wState) = (lam / wState) / (l + lam) := by
    ring
  rw [h1, h2, add_div]

/-- For fixed total observation count $l$, state weight $w_{S_i}$, and prior parameter $\lambda$
with $0 < l + \lambda$, `carnapConfirmation` is monotone increasing in the confirming observation
count $l_{S_i}$. -/
theorem carnapConfirmation_mono_lState {lState₁ lState₂ l wState lam : ℝ}
    (hdenom : 0 < l + lam) (hle : lState₁ ≤ lState₂) :
    carnapConfirmation lState₁ l wState lam ≤ carnapConfirmation lState₂ l wState lam := by
  unfold carnapConfirmation
  exact div_le_div_of_nonneg_right (by linarith) hdenom.le

/-- For fixed total observation count $l$, state weight $w_{S_i}$, and prior parameter $\lambda$
with $0 < l + \lambda$, `carnapConfirmation` is strictly increasing in the confirming observation
count $l_{S_i}$. -/
theorem carnapConfirmation_strictMono_lState {lState₁ lState₂ l wState lam : ℝ}
    (hdenom : 0 < l + lam) (hlt : lState₁ < lState₂) :
    carnapConfirmation lState₁ l wState lam < carnapConfirmation lState₂ l wState lam := by
  unfold carnapConfirmation
  exact div_lt_div_of_pos_right (by linarith) hdenom

/-- Weighted simplex normalization for Carnap confirmation: for a finite state space `S`, constant
prior parameter $\lambda$ with $l + \lambda \neq 0$, state weights `w : S → ℝ` whose reciprocals sum
to $1$, and observation counts summing to $l$, the inductive logical probabilities sum to $1$. -/
theorem sum_carnapConfirmation_weighted_eq_one {S : Type*} [Fintype S]
    (lState w : S → ℝ) (l lam : ℝ)
    (hsum : ∑ s : S, lState s = l)
    (hw : ∑ s : S, (1 / w s) = 1)
    (hdenom : l + lam ≠ 0) :
    ∑ s : S, carnapConfirmation (lState s) l (w s) lam = 1 := by
  unfold carnapConfirmation
  rw [← sum_div]
  have hnum : ∑ s : S, (lState s + lam / w s) = l + lam := by
    calc
      ∑ s : S, (lState s + lam / w s)
        = (∑ s : S, lState s) + ∑ s : S, lam * (1 / w s) := by
          rw [sum_add_distrib]
          congr 1
          refine sum_congr rfl fun s _ ↦ ?_
          ring
      _ = l + lam * (∑ s : S, (1 / w s)) := by rw [hsum, ← mul_sum]
      _ = l + lam := by rw [hw, mul_one]
  rw [hnum, div_self hdenom]

/-- Simplex normalization of the inductive logical probability distribution over a nonempty finite
state space `S` with uniform state weights $w_{S_i} = |\mathcal{S}|$: whenever the state observation
counts sum to $l \ge 0$ and $\lambda > 0$, $\sum_{s \in S} c(s, e) = 1$. -/
theorem sum_carnapConfirmation_eq_one {S : Type*} [Fintype S] [Nonempty S]
    (lState : S → ℝ) (l lam : ℝ)
    (hsum : ∑ s : S, lState s = l) (hl : 0 ≤ l) (hlam : 0 < lam) :
    ∑ s : S, carnapConfirmation (lState s) l (Fintype.card S : ℝ) lam = 1 := by
  have hcard : (Fintype.card S : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hw : ∑ _s : S, (1 / (Fintype.card S : ℝ)) = 1 := by
    rw [sum_const, card_univ, nsmul_eq_mul, mul_one_div_cancel hcard]
  have hdenom : l + lam ≠ 0 := ne_of_gt (add_pos_of_nonneg_of_pos hl hlam)
  exact sum_carnapConfirmation_weighted_eq_one lState (fun _ ↦ (Fintype.card S : ℝ))
    l lam hsum hw hdenom

/-- The canonical probability mass function (`PMF S`) on a nonempty finite state space `S` defined
by Carnap's inductive logical probability distribution with uniform weight $|\mathcal{S}|$. -/
@[nolint defsWithUnderscore]
noncomputable def carnapPMF {S : Type*} [Fintype S] [Nonempty S]
    (lState : S → ℝ) (l lam : ℝ)
    (hlState : ∀ s : S, 0 ≤ lState s)
    (hsum : ∑ s : S, lState s = l)
    (hlam : 0 < lam) : PMF S :=
  ⟨fun s ↦ ENNReal.ofReal (carnapConfirmation (lState s) l (Fintype.card S : ℝ) lam), by
    have hl : 0 ≤ l := by
      rw [← hsum]
      exact sum_nonneg fun s _ ↦ hlState s
    have hcard_pos : 0 < (Fintype.card S : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    have hnonneg : ∀ s : S, 0 ≤ carnapConfirmation (lState s) l (Fintype.card S : ℝ) lam :=
      fun s ↦ carnapConfirmation_nonneg (hlState s) hcard_pos hl hlam.le
    have hsum_ennreal :
        ∑ s : S, ENNReal.ofReal (carnapConfirmation (lState s) l (Fintype.card S : ℝ) lam) = 1 := by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun s _ ↦ hnonneg s),
        sum_carnapConfirmation_eq_one lState l lam hsum hl hlam, ENNReal.ofReal_one]
    rw [← hsum_ennreal]
    exact hasSum_fintype _⟩

/-- Evaluation of `carnapPMF` at a state `s : S`. -/
@[simp, grind =]
theorem carnapPMF_apply {S : Type*} [Fintype S] [Nonempty S]
    (lState : S → ℝ) (l lam : ℝ)
    (hlState : ∀ s : S, 0 ≤ lState s)
    (hsum : ∑ s : S, lState s = l)
    (hlam : 0 < lam) (s : S) :
    carnapPMF lState l lam hlState hsum hlam s =
      ENNReal.ofReal (carnapConfirmation (lState s) l (Fintype.card S : ℝ) lam) := by
  rfl

/-- Counterexample showing that for variable-width constituents with width-dependent prior parameter
$\lambda(w_i)$, the unnormalized confirmation expression does not sum to $1$: on `Fin 2` with widths
$w_0 = 1, w_1 = 2$, prior function $\lambda(w) = w$, total observations $l = 2$, and confirming
counts $l_0 = 1, l_1 = 1$, all non-negativity, partition, and positivity conditions hold, yet the
sum of confirmations equals $7/6 \neq 1$. -/
theorem errata_def5_variable_width_sum_ne_one :
    let lState : Fin 2 → ℝ := fun _ ↦ 1
    let w : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else 2
    let lam : ℝ → ℝ := fun x ↦ x
    let l : ℝ := 2
    (∀ i : Fin 2, 0 ≤ lState i) ∧
    (∑ i : Fin 2, lState i = l) ∧
    (∀ i : Fin 2, 1 ≤ w i) ∧
    (∀ i : Fin 2, 0 < lam (w i)) ∧
    (∑ i : Fin 2, carnapConfirmation (lState i) l (w i) (lam (w i)) = 7 / 6) ∧
    (∑ i : Fin 2, carnapConfirmation (lState i) l (w i) (lam (w i)) ≠ 1) := by
  dsimp only
  have huniv : (univ : Finset (Fin 2)) = {0, 1} := rfl
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  refine ⟨fun _ ↦ by norm_num, ?_, ?_, ?_, ?_, ?_⟩
  · rw [huniv, sum_pair h01]
    norm_num
  · intro i
    fin_cases i <;> norm_num
  · intro i
    fin_cases i <;> norm_num
  · rw [huniv, sum_pair h01]
    norm_num [carnapConfirmation]
  · rw [huniv, sum_pair h01]
    norm_num [carnapConfirmation]

/-! ### Section II.C: Measuring Semantic Uncertainty about the State of the World -/

/-- Carnap cont-information $\mathrm{cont}(S_i; e) = 1 - c(S_i, e)$ measuring the remaining semantic
uncertainty about a state or sentence with degree of confirmation $c$. -/
@[nolint defsWithUnderscore]
def contInfo (c : ℝ) : ℝ :=
  1 - c

/-- Definitional unfolding of `contInfo`. -/
theorem contInfo_def (c : ℝ) : contInfo c = 1 - c := by
  rfl

/-- Cont-information is non-negative whenever the degree of confirmation is at most $1$. -/
theorem contInfo_nonneg {c : ℝ} (hc : c ≤ 1) : 0 ≤ contInfo c :=
  sub_nonneg.mpr hc

/-- Cont-information is at most $1$ whenever the degree of confirmation is non-negative. -/
theorem contInfo_le_one {c : ℝ} (hc : 0 ≤ c) : contInfo c ≤ 1 :=
  sub_le_self 1 hc

/-- Cont-information vanishes if and only if the degree of confirmation equals $1$. -/
@[simp, grind =]
theorem contInfo_eq_zero_iff {c : ℝ} : contInfo c = 0 ↔ c = 1 :=
  sub_eq_zero.trans eq_comm

/-- Cont-information equals $1$ if and only if the degree of confirmation vanishes. -/
@[simp, grind =]
theorem contInfo_eq_one_iff {c : ℝ} : contInfo c = 1 ↔ c = 0 :=
  sub_eq_self

/-- Cont-information and confirmation sum to $1$. -/
@[simp, grind =]
theorem contInfo_add_self (c : ℝ) : contInfo c + c = 1 :=
  sub_add_cancel 1 c

/-- Order-reversal equivalence for `contInfo`: minimizing cont-information is equivalent to
maximizing degree of confirmation. -/
@[simp, grind =]
theorem contInfo_le_contInfo_iff {c₁ c₂ : ℝ} :
    contInfo c₁ ≤ contInfo c₂ ↔ c₂ ≤ c₁ := by
  unfold contInfo
  exact sub_le_sub_iff_left 1

/-- Strict order-reversal equivalence for `contInfo`. -/
@[simp, grind =]
theorem contInfo_lt_contInfo_iff {c₁ c₂ : ℝ} :
    contInfo c₁ < contInfo c₂ ↔ c₂ < c₁ := by
  unfold contInfo
  exact sub_lt_sub_iff_left 1

/-- For any normalized confirmation distribution $\sum_{s \in S} c(s) = 1$ on a finite state space
`S`, the total cont-information across all states equals $|\mathcal{S}| - 1$. -/
theorem sum_contInfo_eq_card_sub_one {S : Type*} [Fintype S]
    (c : S → ℝ) (hsum : ∑ s : S, c s = 1) :
    ∑ s : S, contInfo (c s) = (Fintype.card S : ℝ) - 1 := by
  unfold contInfo
  rw [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, mul_one, hsum]

/-- State cont-information $\mathrm{cont}(S_i; e) = 1 - c(S_i, e)$ parameterized directly by the
confirming observation count `lState`, total observation count `l`, state weight `wState`, and prior
coefficient `lam`. -/
@[nolint defsWithUnderscore]
noncomputable def stateContInfo (lState l wState lam : ℝ) : ℝ :=
  contInfo (carnapConfirmation lState l wState lam)

/-- Definitional unfolding of `stateContInfo`. -/
theorem stateContInfo_def (lState l wState lam : ℝ) :
    stateContInfo lState l wState lam = contInfo (carnapConfirmation lState l wState lam) := by
  rfl

/-- State cont-information and state Carnap confirmation sum to $1$. -/
@[simp, grind =]
theorem stateContInfo_add_carnapConfirmation (lState l wState lam : ℝ) :
    stateContInfo lState l wState lam + carnapConfirmation lState l wState lam = 1 :=
  contInfo_add_self _

/-- Closed-form expression for `stateContInfo` in terms of the unconfirmed observation count
$l - l_{S_i}$ and complementary prior weight $1 - 1 / w_{S_i}$. -/
theorem stateContInfo_closed_form {lState l wState lam : ℝ} (hdenom : l + lam ≠ 0) :
    stateContInfo lState l wState lam =
      (l - lState + lam * (1 - 1 / wState)) / (l + lam) := by
  unfold stateContInfo contInfo carnapConfirmation
  rw [one_sub_div hdenom]
  ring

/-- `stateContInfo` is non-negative whenever $l_{S_i} \le l$, $1 \le w_{S_i}$, $0 \le \lambda$,
and $0 < l + \lambda$. -/
theorem stateContInfo_nonneg {lState l wState lam : ℝ}
    (hle : lState ≤ l) (hw : 1 ≤ wState) (hlam : 0 ≤ lam) (hdenom : 0 < l + lam) :
    0 ≤ stateContInfo lState l wState lam :=
  contInfo_nonneg (carnapConfirmation_le_one hle hw hlam hdenom)

/-- `stateContInfo` is at most $1$ whenever $0 \le l_{S_i}$, $0 < w_{S_i}$, $0 \le l$, and
$0 \le \lambda$. -/
theorem stateContInfo_le_one {lState l wState lam : ℝ}
    (hlState : 0 ≤ lState) (hw : 0 < wState) (hl : 0 ≤ l) (hlam : 0 ≤ lam) :
    stateContInfo lState l wState lam ≤ 1 :=
  contInfo_le_one (carnapConfirmation_nonneg hlState hw hl hlam)

/-- As confirming observations $l_{S_i}$ increase (for fixed $l, w_{S_i}, \lambda$ with
$0 < l + \lambda$), `stateContInfo` decreases monotonically. -/
theorem stateContInfo_antitone_lState {lState₁ lState₂ l wState lam : ℝ}
    (hdenom : 0 < l + lam) (hle : lState₁ ≤ lState₂) :
    stateContInfo lState₂ l wState lam ≤ stateContInfo lState₁ l wState lam := by
  unfold stateContInfo
  rw [contInfo_le_contInfo_iff]
  exact carnapConfirmation_mono_lState hdenom hle

/-- As confirming observations $l_{S_i}$ strictly increase (for fixed $l, w_{S_i}, \lambda$ with
$0 < l + \lambda$), the remaining semantic uncertainty `stateContInfo` strictly decreases. -/
theorem stateContInfo_anti_lState {lState₁ lState₂ l wState lam : ℝ}
    (hdenom : 0 < l + lam) (hlt : lState₁ < lState₂) :
    stateContInfo lState₂ l wState lam < stateContInfo lState₁ l wState lam := by
  unfold stateContInfo
  rw [contInfo_lt_contInfo_iff]
  exact carnapConfirmation_strictMono_lState hdenom hlt

/-- For a nonempty finite state space `S` with uniform state weights $|\mathcal{S}|$, the sum of
`stateContInfo` across all states equals $|\mathcal{S}| - 1$. -/
theorem sum_stateContInfo_eq_card_sub_one {S : Type*} [Fintype S] [Nonempty S]
    (lState : S → ℝ) (l lam : ℝ)
    (hsum : ∑ s : S, lState s = l) (hl : 0 ≤ l) (hlam : 0 < lam) :
    ∑ s : S, stateContInfo (lState s) l (Fintype.card S : ℝ) lam = (Fintype.card S : ℝ) - 1 :=
  sum_contInfo_eq_card_sub_one _ (sum_carnapConfirmation_eq_one lState l lam hsum hl hlam)

/-! ### Section III.A–C: Distributed Semantic Communication Framework -/

/-- A first-order logic semantic communication message over language `L`, modeled as a finite set
of FOL sentences `L.Sentence` (representing their logical conjunction). -/
@[nolint defsWithUnderscore]
abbrev FOLMessage (L : FirstOrder.Language) : Type _ :=
  Finset L.Sentence

/-- The sentence-count length $|m|$ of a message $m$, defined as the number of FOL sentences
contained in $m$. -/
@[nolint defsWithUnderscore]
def FOLMessage.length {L : FirstOrder.Language} (m : FOLMessage L) : ℕ :=
  m.card

/-- Definitional unfolding of `FOLMessage.length`. -/
@[grind =]
theorem FOLMessage.length_def {L : FirstOrder.Language} (m : FOLMessage L) :
    m.length = m.card := by
  rfl

/-- The empty message has sentence length $0$. -/
@[simp, grind =]
theorem FOLMessage.length_empty {L : FirstOrder.Language} :
    (∅ : FOLMessage L).length = 0 := by
  rfl

/-- Conjunction (finite set union) of two FOL messages without requiring a syntactic
`DecidableEq L.Sentence` instance. -/
@[nolint defsWithUnderscore]
noncomputable def FOLMessage.union {L : FirstOrder.Language} (m₁ m₂ : FOLMessage L) :
    FOLMessage L := by
  classical
  exact m₁ ∪ m₂

/-- Membership characterization for `FOLMessage.union`. -/
@[simp]
theorem FOLMessage.mem_union {L : FirstOrder.Language} {m₁ m₂ : FOLMessage L} {φ : L.Sentence} :
    φ ∈ m₁.union m₂ ↔ φ ∈ m₁ ∨ φ ∈ m₂ := by
  classical
  simp [FOLMessage.union]

/-- Cumulative evidence $e_j \land \bigcup_{z=1}^{t} m_{\mathrm{cs}, z}$ combining a node's local
evidence set `e` with a history of `t` received messages. -/
@[nolint defsWithUnderscore]
noncomputable def accumulateEvidence {L : FirstOrder.Language} {t : ℕ}
    (e : FOLMessage L) (history : Fin t → FOLMessage L) : FOLMessage L := by
  classical
  exact e ∪ Finset.biUnion Finset.univ history

/-- Membership characterization of `accumulateEvidence`. -/
@[simp]
theorem mem_accumulateEvidence {L : FirstOrder.Language} {t : ℕ}
    (e : FOLMessage L) (history : Fin t → FOLMessage L) (φ : L.Sentence) :
    φ ∈ accumulateEvidence e history ↔ φ ∈ e ∨ ∃ z : Fin t, φ ∈ history z := by
  classical
  simp [accumulateEvidence]

/-- Definitional unfolding of `accumulateEvidence`. -/
theorem accumulateEvidence_def {L : FirstOrder.Language} {t : ℕ}
    (e : FOLMessage L) (history : Fin t → FOLMessage L) :
    accumulateEvidence e history =
      e.union (@Finset.biUnion _ _ (Classical.decEq L.Sentence) Finset.univ history) := by
  ext φ
  classical
  simp [mem_accumulateEvidence]

/-- A node's initial local evidence is preserved as a subset of `accumulateEvidence`. -/
theorem subset_accumulateEvidence_left {L : FirstOrder.Language} {t : ℕ}
    (e : FOLMessage L) (history : Fin t → FOLMessage L) :
    e ⊆ accumulateEvidence e history := by
  intro φ hφ
  exact (mem_accumulateEvidence e history φ).mpr (Or.inl hφ)

/-- Every message in the communication history is contained in `accumulateEvidence`. -/
theorem subset_accumulateEvidence_history {L : FirstOrder.Language}
    {t : ℕ} (e : FOLMessage L) (history : Fin t → FOLMessage L) (z : Fin t) :
    history z ⊆ accumulateEvidence e history := by
  intro φ hφ
  exact (mem_accumulateEvidence e history φ).mpr (Or.inr ⟨z, hφ⟩)

/-- Prior to any communication rounds ($t = 0$), `accumulateEvidence` equals the node's local
evidence `e`. -/
@[simp, grind =]
theorem accumulateEvidence_zero {L : FirstOrder.Language}
    (e : FOLMessage L) (history : Fin 0 → FOLMessage L) :
    accumulateEvidence e history = e := by
  ext φ
  simp [mem_accumulateEvidence]

/-- Server-side aggregation $\bigcup_{z=1}^t \bigcup_{j=1}^V m^*_{j, z}$ of all uplink messages
received from $V$ edge nodes across $t$ rounds of communication. -/
@[nolint defsWithUnderscore]
noncomputable def aggregateRoundMessages {L : FirstOrder.Language} {t V : ℕ}
    (sent : Fin t → Fin V → FOLMessage L) : FOLMessage L := by
  classical
  exact Finset.biUnion Finset.univ fun z ↦ Finset.biUnion Finset.univ fun j ↦ sent z j

/-- Every uplink message sent by node `j` in round `z` is included in `aggregateRoundMessages`. -/
theorem subset_aggregateRoundMessages {L : FirstOrder.Language} {t V : ℕ}
    (sent : Fin t → Fin V → FOLMessage L) (z : Fin t) (j : Fin V) :
    sent z j ⊆ aggregateRoundMessages sent := by
  classical
  intro φ hφ
  simp only [aggregateRoundMessages, mem_biUnion, mem_univ, true_and]
  exact ⟨z, j, hφ⟩

/-! #### Uplink Phase Message Selection -/

/-- The pool of admissible uplink messages for an edge node at round $t$: candidate messages not
previously broadcast by the central server (`prevCS`) or previously transmitted by the node
(`prevNode`) that satisfy the sentence budget constraint $|m| \le B$. -/
@[nolint defsWithUnderscore]
noncomputable def admissibleUplinkPool {L : FirstOrder.Language}
    (candidates prevCS prevNode : Finset (FOLMessage L)) (B : ℕ) : Finset (FOLMessage L) := by
  classical
  exact {m ∈ candidates | m ∉ prevCS ∧ m ∉ prevNode ∧ m.length ≤ B}

/-- Membership characterization for `admissibleUplinkPool`. -/
@[simp, grind =]
theorem mem_admissibleUplinkPool {L : FirstOrder.Language}
    {candidates prevCS prevNode : Finset (FOLMessage L)} {B : ℕ} {m : FOLMessage L} :
    m ∈ admissibleUplinkPool candidates prevCS prevNode B ↔
      m ∈ candidates ∧ m ∉ prevCS ∧ m ∉ prevNode ∧ m.length ≤ B := by
  classical
  rw [admissibleUplinkPool, mem_filter]

/-- Optimality predicate for the uplink phase objective: `mStar` belongs to the admissible pool and
minimizes the cont-information objective `contScore` across all admissible messages. -/
@[nolint defsWithUnderscore]
def IsOptimalUplinkMessage {L : FirstOrder.Language}
    (contScore : FOLMessage L → ℝ) (admissible : Finset (FOLMessage L))
    (mStar : FOLMessage L) : Prop :=
  mStar ∈ admissible ∧ ∀ m ∈ admissible, contScore mStar ≤ contScore m

/-- Definitional unfolding of `IsOptimalUplinkMessage`. -/
theorem IsOptimalUplinkMessage_def {L : FirstOrder.Language}
    (contScore : FOLMessage L → ℝ) (admissible : Finset (FOLMessage L))
    (mStar : FOLMessage L) :
    IsOptimalUplinkMessage contScore admissible mStar ↔
      mStar ∈ admissible ∧ ∀ m ∈ admissible, contScore mStar ≤ contScore m :=
  Iff.rfl

/-- Minimizing cont-information $\mathrm{cont}(E, m) = 1 - c(E, m)$ over the admissible uplink pool
is equivalent to maximizing the degree of confirmation $c(E, m)$. -/
theorem isOptimalUplinkMessage_iff_max_confirmation {L : FirstOrder.Language}
    (confScore : FOLMessage L → ℝ) (admissible : Finset (FOLMessage L))
    (mStar : FOLMessage L) :
    IsOptimalUplinkMessage (fun m ↦ contInfo (confScore m)) admissible mStar ↔
      mStar ∈ admissible ∧ ∀ m ∈ admissible, confScore m ≤ confScore mStar := by
  simp only [IsOptimalUplinkMessage, contInfo_le_contInfo_iff]

/-- Existence of an optimal uplink message whenever the admissible message pool is nonempty. -/
theorem exists_isOptimalUplinkMessage {L : FirstOrder.Language}
    (contScore : FOLMessage L → ℝ) {admissible : Finset (FOLMessage L)}
    (hne : admissible.Nonempty) :
    ∃ mStar : FOLMessage L, IsOptimalUplinkMessage contScore admissible mStar :=
  Finset.exists_min_image admissible contScore hne

/-- Any optimal uplink message selected from `admissibleUplinkPool` satisfies the communication
budget constraint $|m^*_{j, t}| \le B$. -/
theorem optimalUplinkMessage_length_le {L : FirstOrder.Language}
    {contScore : FOLMessage L → ℝ} {candidates prevCS prevNode : Finset (FOLMessage L)}
    {B : ℕ} {mStar : FOLMessage L}
    (hOpt : IsOptimalUplinkMessage contScore
      (admissibleUplinkPool candidates prevCS prevNode B) mStar) :
    mStar.length ≤ B :=
  (mem_admissibleUplinkPool.mp hOpt.1).2.2.2

/-- Any optimal uplink message selected from `admissibleUplinkPool` excludes previously broadcast
server messages and previously transmitted node messages. -/
theorem optimalUplinkMessage_not_mem_history {L : FirstOrder.Language}
    {contScore : FOLMessage L → ℝ} {candidates prevCS prevNode : Finset (FOLMessage L)}
    {B : ℕ} {mStar : FOLMessage L}
    (hOpt : IsOptimalUplinkMessage contScore
      (admissibleUplinkPool candidates prevCS prevNode B) mStar) :
    mStar ∉ prevCS ∧ mStar ∉ prevNode :=
  ⟨(mem_admissibleUplinkPool.mp hOpt.1).2.1, (mem_admissibleUplinkPool.mp hOpt.1).2.2.1⟩

/-- Any two optimal uplink messages achieve the same minimum cont-information value. -/
theorem optimalUplinkMessage_contScore_eq {L : FirstOrder.Language}
    {contScore : FOLMessage L → ℝ} {admissible : Finset (FOLMessage L)}
    {m₁ m₂ : FOLMessage L}
    (h₁ : IsOptimalUplinkMessage contScore admissible m₁)
    (h₂ : IsOptimalUplinkMessage contScore admissible m₂) :
    contScore m₁ = contScore m₂ :=
  le_antisymm (h₁.2 m₂ h₂.1) (h₂.2 m₁ h₁.1)

/-! #### Downlink Phase: Bayesian Updating and Server Broadcast Selection -/

/-- The Bayesian distribution update operator $\mathrm{Update}(\mathbb{P}, L)$ on a finite state
space `State`, mapping a prior distribution `dist` and likelihood function `likelihood` to the
normalized posterior distribution
$\mathbb{P}'(s) = \frac{\mathbb{P}(s) L(s)}{\sum_{s'} \mathbb{P}(s') L(s')}$. -/
@[nolint defsWithUnderscore]
noncomputable def bayesianUpdate {State : Type*} [Fintype State]
    (dist likelihood : State → ℝ) (s : State) : ℝ :=
  (dist s * likelihood s) / ∑ s' : State, dist s' * likelihood s'

/-- Definitional unfolding of `bayesianUpdate`. -/
theorem bayesianUpdate_def {State : Type*} [Fintype State]
    (dist likelihood : State → ℝ) :
    bayesianUpdate dist likelihood =
      fun s ↦ (dist s * likelihood s) / ∑ s' : State, dist s' * likelihood s' := by
  rfl

/-- Pointwise evaluation of `bayesianUpdate`. -/
@[grind =]
theorem bayesianUpdate_apply {State : Type*} [Fintype State]
    (dist likelihood : State → ℝ) (s : State) :
    bayesianUpdate dist likelihood s =
      (dist s * likelihood s) / ∑ s' : State, dist s' * likelihood s' := by
  rfl

/-- `bayesianUpdate` preserves non-negativity of state distributions under non-negative
likelihoods. -/
theorem bayesianUpdate_nonneg {State : Type*} [Fintype State]
    {dist likelihood : State → ℝ}
    (hdist : ∀ s, 0 ≤ dist s) (hlik : ∀ s, 0 ≤ likelihood s) (s : State) :
    0 ≤ bayesianUpdate dist likelihood s := by
  unfold bayesianUpdate
  refine div_nonneg (mul_nonneg (hdist s) (hlik s)) ?_
  exact sum_nonneg fun s' _ ↦ mul_nonneg (hdist s') (hlik s')

/-- Whenever the normalizing partition sum $\sum_s \mathrm{dist}(s) \cdot \mathrm{likelihood}(s)$ is
non-zero, the updated distribution `bayesianUpdate dist likelihood` sums to $1$. -/
theorem sum_bayesianUpdate_eq_one {State : Type*} [Fintype State]
    {dist likelihood : State → ℝ}
    (hZ : ∑ s : State, dist s * likelihood s ≠ 0) :
    ∑ s : State, bayesianUpdate dist likelihood s = 1 := by
  unfold bayesianUpdate
  rw [← sum_div, div_self hZ]

/-- Each state probability under `bayesianUpdate` is at most $1$ whenever `dist` and `likelihood`
are non-negative and the normalizing sum is non-zero. -/
theorem bayesianUpdate_le_one {State : Type*} [Fintype State]
    {dist likelihood : State → ℝ}
    (hdist : ∀ s, 0 ≤ dist s) (hlik : ∀ s, 0 ≤ likelihood s)
    (hZ : ∑ s : State, dist s * likelihood s ≠ 0) (s : State) :
    bayesianUpdate dist likelihood s ≤ 1 := by
  have hsum_pos : 0 < ∑ s' : State, dist s' * likelihood s' :=
    lt_of_le_of_ne (sum_nonneg fun s' _ ↦ mul_nonneg (hdist s') (hlik s')) hZ.symm
  rw [bayesianUpdate_apply, div_le_one hsum_pos]
  exact single_le_sum (fun s' _ ↦ mul_nonneg (hdist s') (hlik s')) (mem_univ s)

/-- Updating a normalized distribution `dist` with a non-zero constant (uninformative) likelihood
leaves the distribution unchanged. -/
theorem bayesianUpdate_id_of_const_likelihood {State : Type*} [Fintype State]
    {dist likelihood : State → ℝ} {c : ℝ}
    (hsum : ∑ s : State, dist s = 1) (hc : c ≠ 0) (hlik : ∀ s, likelihood s = c) :
    bayesianUpdate dist likelihood = dist := by
  ext s
  simp only [bayesianUpdate_apply, hlik]
  rw [← sum_mul, hsum, one_mul, mul_div_cancel_right₀ (dist s) hc]

/-- Scaling a likelihood function by a non-zero constant leaves the Bayesian posterior invariant. -/
theorem bayesianUpdate_scale_likelihood {State : Type*} [Fintype State]
    (dist likelihood : State → ℝ) {c : ℝ} (hc : c ≠ 0) :
    bayesianUpdate dist (fun s ↦ c * likelihood s) = bayesianUpdate dist likelihood := by
  ext s
  unfold bayesianUpdate
  have hnum : dist s * (c * likelihood s) = c * (dist s * likelihood s) := by ring
  have hden : (∑ s' : State, dist s' * (c * likelihood s')) =
      c * ∑ s' : State, dist s' * likelihood s' := by
    rw [mul_sum]
    refine sum_congr rfl fun s' _ ↦ ?_
    ring
  rw [hnum, hden, mul_div_mul_left _ _ hc]

/-- Two-step sequential-to-batch Bayesian consistency: performing two successive Bayesian updates
with likelihoods $L_1$ and $L_2$ coincides with a single batch Bayesian update using the pointwise
product likelihood $s \mapsto L_1(s) L_2(s)$ whenever the first normalizing sum is non-zero. -/
theorem bayesianUpdate_bayesianUpdate_eq_mul {State : Type*} [Fintype State]
    (dist L₁ L₂ : State → ℝ)
    (hZ₁ : ∑ s : State, dist s * L₁ s ≠ 0) :
    bayesianUpdate (bayesianUpdate dist L₁) L₂ =
      bayesianUpdate dist (fun s ↦ L₁ s * L₂ s) := by
  ext s
  unfold bayesianUpdate
  set Z₁ : ℝ := ∑ s' : State, dist s' * L₁ s'
  have hnum : (dist s * L₁ s / Z₁) * L₂ s = Z₁⁻¹ * (dist s * (L₁ s * L₂ s)) := by
    ring
  have hden : (∑ s' : State, (dist s' * L₁ s' / Z₁) * L₂ s') =
      Z₁⁻¹ * ∑ s' : State, dist s' * (L₁ s' * L₂ s') := by
    rw [mul_sum]
    refine sum_congr rfl fun s' _ ↦ ?_
    ring
  rw [hnum, hden, mul_div_mul_left _ _ (inv_ne_zero hZ₁)]

/-- Multi-round sequential-to-batch Bayesian consistency: iteratively applying `bayesianUpdate`
across a list of round likelihoods `likelihoods` from a normalized prior `prior` coincides with a
single batch `bayesianUpdate` using the pointwise product of all round likelihoods, provided the
intermediate prefix partition sums are non-zero. -/
theorem bayesianUpdate_list_foldl_eq_prod {State : Type*} [Fintype State]
    (prior : State → ℝ) (likelihoods : List (State → ℝ))
    (hprior : ∑ s : State, prior s = 1)
    (hZ : ∀ pre : List (State → ℝ), pre <+: likelihoods →
      ∑ s : State, prior s * (pre.map fun L ↦ L s).prod ≠ 0) :
    likelihoods.foldl bayesianUpdate prior =
      bayesianUpdate prior (fun s ↦ (likelihoods.map fun L ↦ L s).prod) := by
  induction likelihoods using List.reverseRecOn with
  | nil =>
    simp only [List.foldl_nil, List.map_nil, List.prod_nil]
    exact (bayesianUpdate_id_of_const_likelihood hprior one_ne_zero fun _ ↦ rfl).symm
  | append_singleton Ls L ih =>
    have hZ_Ls : ∀ pre : List (State → ℝ), pre <+: Ls →
        ∑ s : State, prior s * (pre.map fun f ↦ f s).prod ≠ 0 :=
      fun pre hpre ↦ hZ pre (hpre.trans (List.prefix_append Ls [L]))
    have hZ_step : ∑ s : State, prior s * (Ls.map fun f ↦ f s).prod ≠ 0 :=
      hZ Ls (List.prefix_append Ls [L])
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil, ih hZ_Ls,
      bayesianUpdate_bayesianUpdate_eq_mul prior _ L hZ_step]
    congr 1
    ext s
    simp [List.map_append, List.prod_append]

/-- The pool of admissible downlink broadcast messages for the central server at round $t$:
candidate messages not previously broadcast by the server (`prevCS`) that satisfy the sentence
budget constraint $|m| \le B$. -/
@[nolint defsWithUnderscore]
noncomputable def admissibleDownlinkPool {L : FirstOrder.Language}
    (candidates prevCS : Finset (FOLMessage L)) (B : ℕ) : Finset (FOLMessage L) := by
  classical
  exact {m ∈ candidates | m ∉ prevCS ∧ m.length ≤ B}

/-- Membership characterization for `admissibleDownlinkPool`. -/
@[simp, grind =]
theorem mem_admissibleDownlinkPool {L : FirstOrder.Language}
    {candidates prevCS : Finset (FOLMessage L)} {B : ℕ} {m : FOLMessage L} :
    m ∈ admissibleDownlinkPool candidates prevCS B ↔
      m ∈ candidates ∧ m ∉ prevCS ∧ m.length ≤ B := by
  classical
  rw [admissibleDownlinkPool, mem_filter]

/-- Optimality predicate for the central server's downlink broadcast message selection: `mStar`
belongs to the admissible downlink pool and minimizes the server's cont-information objective
`contScore`. -/
@[nolint defsWithUnderscore]
def IsOptimalDownlinkMessage {L : FirstOrder.Language}
    (contScore : FOLMessage L → ℝ) (admissible : Finset (FOLMessage L))
    (mStar : FOLMessage L) : Prop :=
  mStar ∈ admissible ∧ ∀ m ∈ admissible, contScore mStar ≤ contScore m

/-- Definitional unfolding of `IsOptimalDownlinkMessage`. -/
theorem IsOptimalDownlinkMessage_def {L : FirstOrder.Language}
    (contScore : FOLMessage L → ℝ) (admissible : Finset (FOLMessage L))
    (mStar : FOLMessage L) :
    IsOptimalDownlinkMessage contScore admissible mStar ↔
      mStar ∈ admissible ∧ ∀ m ∈ admissible, contScore mStar ≤ contScore m :=
  Iff.rfl

/-- Minimizing server cont-information in the downlink broadcast objective is equivalent to
maximizing server degree of confirmation. -/
theorem isOptimalDownlinkMessage_iff_max_confirmation {L : FirstOrder.Language}
    (confScore : FOLMessage L → ℝ) (admissible : Finset (FOLMessage L))
    (mStar : FOLMessage L) :
    IsOptimalDownlinkMessage (fun m ↦ contInfo (confScore m)) admissible mStar ↔
      mStar ∈ admissible ∧ ∀ m ∈ admissible, confScore m ≤ confScore mStar := by
  simp only [IsOptimalDownlinkMessage, contInfo_le_contInfo_iff]

/-- Existence of an optimal downlink broadcast message whenever the admissible downlink pool is
nonempty. -/
theorem exists_isOptimalDownlinkMessage {L : FirstOrder.Language}
    (contScore : FOLMessage L → ℝ) {admissible : Finset (FOLMessage L)}
    (hne : admissible.Nonempty) :
    ∃ mStar : FOLMessage L, IsOptimalDownlinkMessage contScore admissible mStar :=
  Finset.exists_min_image admissible contScore hne

/-- Any optimal downlink message selected from `admissibleDownlinkPool` satisfies the budget
constraint $|m^*_{\mathrm{CS}, t}| \le B$. -/
theorem optimalDownlinkMessage_length_le {L : FirstOrder.Language}
    {contScore : FOLMessage L → ℝ} {candidates prevCS : Finset (FOLMessage L)}
    {B : ℕ} {mStar : FOLMessage L}
    (hOpt : IsOptimalDownlinkMessage contScore
      (admissibleDownlinkPool candidates prevCS B) mStar) :
    mStar.length ≤ B :=
  (mem_admissibleDownlinkPool.mp hOpt.1).2.2

/-- Any optimal downlink message selected from `admissibleDownlinkPool` has not been previously
broadcast by the server. -/
theorem optimalDownlinkMessage_not_mem_prevCS {L : FirstOrder.Language}
    {contScore : FOLMessage L → ℝ} {candidates prevCS : Finset (FOLMessage L)}
    {B : ℕ} {mStar : FOLMessage L}
    (hOpt : IsOptimalDownlinkMessage contScore
      (admissibleDownlinkPool candidates prevCS B) mStar) :
    mStar ∉ prevCS :=
  (mem_admissibleDownlinkPool.mp hOpt.1).2.1

/-- The finite set of messages broadcast by the central server across `T` communication rounds. -/
@[nolint defsWithUnderscore]
noncomputable def broadcastHistory {L : FirstOrder.Language} {T : ℕ}
    (broadcast : Fin T → FOLMessage L) : Finset (FOLMessage L) := by
  classical
  exact Finset.image broadcast Finset.univ

/-- When the central server selects a fresh broadcast message $m^*_{\mathrm{CS}, t}$ at each round
$t \in \{1, \dots, T\}$ that differs from all earlier broadcasts, the accumulated broadcast history
after $T$ rounds consists of $T$ distinct messages. -/
theorem card_broadcast_history_eq {L : FirstOrder.Language} {T : ℕ}
    (broadcast : Fin T → FOLMessage L)
    (hfresh : ∀ t₁ t₂ : Fin T, t₁ < t₂ → broadcast t₂ ≠ broadcast t₁) :
    (broadcastHistory broadcast).card = T := by
  classical
  unfold broadcastHistory
  have hinj : Function.Injective broadcast := by
    intro t₁ t₂ hEq
    rcases lt_trichotomy t₁ t₂ with hlt | rfl | hgt
    · exact False.elim (hfresh t₁ t₂ hlt hEq.symm)
    · rfl
    · exact False.elim (hfresh t₂ t₁ hgt hEq)
  rw [card_image_of_injective _ hinj, card_fin]

/-! #### Hypothesis Deduction Problem after $T$ Rounds -/

/-- The inductive logical probability (degree of confirmation) $c(h, E) = \sum_{s : s \models h}
\mathbb{P}(s \mid E)$ of a candidate hypothesis $h \in \mathcal{H}_j$ under a state-space posterior
distribution `post`, defined by summing the posterior probabilities of all world states `s`
satisfying (and hence entailing) $h$. -/
@[nolint defsWithUnderscore]
noncomputable def hypothesisConfirmation {L : FirstOrder.Language} {State : Type*} [Fintype State]
    (entails : State → L.Sentence → Prop) (post : State → ℝ) (h : L.Sentence) : ℝ := by
  classical
  exact ∑ s : State with entails s h, post s

/-- Definitional unfolding of `hypothesisConfirmation`. -/
theorem hypothesisConfirmation_def {L : FirstOrder.Language} {State : Type*} [Fintype State]
    (entails : State → L.Sentence → Prop) (post : State → ℝ) (h : L.Sentence) :
    hypothesisConfirmation entails post h =
      ∑ s ∈ @Finset.filter State (fun s ↦ entails s h) (Classical.decPred _) Finset.univ,
        post s := by
  classical
  unfold hypothesisConfirmation
  refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
  ext s
  simp

/-- Hypothesis confirmation is non-negative whenever the state posterior distribution is
non-negative. -/
theorem hypothesisConfirmation_nonneg {L : FirstOrder.Language} {State : Type*} [Fintype State]
    (entails : State → L.Sentence → Prop)
    {post : State → ℝ} (hpost : ∀ s, 0 ≤ post s) (h : L.Sentence) :
    0 ≤ hypothesisConfirmation entails post h := by
  classical
  exact sum_nonneg fun s _ ↦ hpost s

/-- Hypothesis confirmation is at most $1$ for any normalized non-negative posterior distribution
over the state space. -/
theorem hypothesisConfirmation_le_one {L : FirstOrder.Language} {State : Type*} [Fintype State]
    (entails : State → L.Sentence → Prop)
    {post : State → ℝ} (hpost : ∀ s, 0 ≤ post s) (hsum : ∑ s : State, post s = 1)
    (h : L.Sentence) :
    hypothesisConfirmation entails post h ≤ 1 := by
  classical
  unfold hypothesisConfirmation
  rw [← hsum]
  exact sum_le_univ_sum_of_nonneg hpost

/-- Semantic monotonicity of `hypothesisConfirmation`: if every world state confirming $h_1$ also
confirms $h_2$ and the posterior distribution is non-negative, then $c(h_1, E) \le c(h_2, E)$. -/
theorem hypothesisConfirmation_mono_entailment {L : FirstOrder.Language} {State : Type*}
    [Fintype State] (entails : State → L.Sentence → Prop)
    {post : State → ℝ} (hpost : ∀ s, 0 ≤ post s) {h₁ h₂ : L.Sentence}
    (himp : ∀ s, entails s h₁ → entails s h₂) :
    hypothesisConfirmation entails post h₁ ≤ hypothesisConfirmation entails post h₂ := by
  classical
  unfold hypothesisConfirmation
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun s _ _ ↦ hpost s)
  intro s hs
  rw [mem_filter] at hs ⊢
  exact ⟨hs.1, himp s hs.2⟩

/-- For two mutually exclusive hypotheses $h_1, h_2$ under a normalized non-negative state posterior
distribution, the sum of their degrees of confirmation is at most $1$. -/
theorem hypothesisConfirmation_disjoint_add {L : FirstOrder.Language} {State : Type*}
    [Fintype State] (entails : State → L.Sentence → Prop)
    {post : State → ℝ} (hpost : ∀ s, 0 ≤ post s) (hsum : ∑ s : State, post s = 1)
    {h₁ h₂ : L.Sentence} (hdisj : ∀ s, ¬(entails s h₁ ∧ entails s h₂)) :
    hypothesisConfirmation entails post h₁ + hypothesisConfirmation entails post h₂ ≤ 1 := by
  classical
  unfold hypothesisConfirmation
  have hdisj_finset :
      Disjoint ({s : State | entails s h₁} : Finset State)
        ({s : State | entails s h₂} : Finset State) := by
    rw [disjoint_filter]
    intro s _ hs₁ hs₂
    exact hdisj s ⟨hs₁, hs₂⟩
  rw [← sum_union hdisj_finset, ← hsum]
  exact sum_le_univ_sum_of_nonneg hpost

/-- A world state `s` satisfies a conjunctive FOL message `m` when it satisfies every sentence
`φ ∈ m`. -/
@[nolint defsWithUnderscore]
def messageEntails {L : FirstOrder.Language} {State : Type*}
    (entails : State → L.Sentence → Prop) (s : State) (m : FOLMessage L) : Prop :=
  ∀ φ ∈ m, entails s φ

/-- A state satisfies the union of two messages if and only if it satisfies both messages. -/
@[simp]
theorem messageEntails_union {L : FirstOrder.Language} {State : Type*}
    (entails : State → L.Sentence → Prop) (s : State) (m₁ m₂ : FOLMessage L) :
    messageEntails entails s (m₁.union m₂) ↔
      messageEntails entails s m₁ ∧ messageEntails entails s m₂ := by
  simp only [messageEntails, FOLMessage.mem_union, or_imp, forall_and]

/-- The semantic confirmation $c(m, E) = \sum_{s : s \models m} \mathbb{P}(s \mid E)$ of a
conjunctive FOL message `m` under state posterior `post`. -/
@[nolint defsWithUnderscore]
noncomputable def messageConfirmation {L : FirstOrder.Language} {State : Type*} [Fintype State]
    (entails : State → L.Sentence → Prop) (post : State → ℝ) (m : FOLMessage L) : ℝ := by
  classical
  exact ∑ s : State with messageEntails entails s m, post s

/-- The semantic cont-information $\mathrm{cont}(m; E) = 1 - c(m, E)$ of a conjunctive FOL message
`m` under state posterior `post`. -/
@[nolint defsWithUnderscore]
noncomputable def messageContInfo {L : FirstOrder.Language} {State : Type*} [Fintype State]
    (entails : State → L.Sentence → Prop) (post : State → ℝ) (m : FOLMessage L) : ℝ :=
  contInfo (messageConfirmation entails post m)

/-- For a singleton message `{h}`, `messageConfirmation` coincides with `hypothesisConfirmation`. -/
theorem messageConfirmation_singleton {L : FirstOrder.Language} {State : Type*} [Fintype State]
    (entails : State → L.Sentence → Prop) (post : State → ℝ) (h : L.Sentence) :
    messageConfirmation entails post {h} = hypothesisConfirmation entails post h := by
  classical
  unfold messageConfirmation hypothesisConfirmation
  refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
  ext s
  simp [messageEntails]

/-- Adding sentences to a FOL message decreases (or preserves) its confirmation and increases (or
preserves) its cont-information. -/
theorem messageConfirmation_anti_subset {L : FirstOrder.Language} {State : Type*} [Fintype State]
    (entails : State → L.Sentence → Prop) {post : State → ℝ} (hpost : ∀ s, 0 ≤ post s)
    {m₁ m₂ : FOLMessage L} (hsub : m₁ ⊆ m₂) :
    messageConfirmation entails post m₂ ≤ messageConfirmation entails post m₁ := by
  classical
  unfold messageConfirmation
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun s _ _ ↦ hpost s)
  intro s hs
  rw [mem_filter] at hs ⊢
  exact ⟨hs.1, fun φ hφ ↦ hs.2 φ (hsub hφ)⟩

/-- Deterministic indicator likelihood $\mathbb{I}[s \models m]$ of observing a conjunctive FOL
message `m` in world state `s`. -/
@[nolint defsWithUnderscore]
noncomputable def messageIndicatorLikelihood {L : FirstOrder.Language} {State : Type*}
    (entails : State → L.Sentence → Prop) (m : FOLMessage L) (s : State) : ℝ := by
  classical
  exact if messageEntails entails s m then 1 else 0

/-- The normalizing sum of `dist` against `messageIndicatorLikelihood entails m` equals
`messageConfirmation entails dist m`. -/
theorem sum_mul_messageIndicatorLikelihood_eq {L : FirstOrder.Language} {State : Type*}
    [Fintype State] (entails : State → L.Sentence → Prop) (dist : State → ℝ) (m : FOLMessage L) :
    ∑ s : State, dist s * messageIndicatorLikelihood entails m s =
      messageConfirmation entails dist m := by
  classical
  unfold messageIndicatorLikelihood messageConfirmation
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  split_ifs <;> ring

/-- Bayesian conditioning on a FOL message `m` divides every compatible state's probability by
`messageConfirmation entails dist m`. -/
theorem bayesianUpdate_messageIndicator_of_entails {L : FirstOrder.Language} {State : Type*}
    [Fintype State] (entails : State → L.Sentence → Prop) (dist : State → ℝ)
    (m : FOLMessage L) {s : State} (hs : messageEntails entails s m) :
    bayesianUpdate dist (messageIndicatorLikelihood entails m) s =
      dist s / messageConfirmation entails dist m := by
  classical
  rw [bayesianUpdate_apply, sum_mul_messageIndicatorLikelihood_eq]
  simp [messageIndicatorLikelihood, hs]

/-- Bayesian conditioning on a FOL message `m` assigns probability `0` to every state incompatible
with `m`. -/
theorem bayesianUpdate_messageIndicator_of_not_entails {L : FirstOrder.Language} {State : Type*}
    [Fintype State] (entails : State → L.Sentence → Prop) (dist : State → ℝ)
    (m : FOLMessage L) {s : State} (hs : ¬ messageEntails entails s m) :
    bayesianUpdate dist (messageIndicatorLikelihood entails m) s = 0 := by
  classical
  rw [bayesianUpdate_apply, sum_mul_messageIndicatorLikelihood_eq]
  simp [messageIndicatorLikelihood, hs]

/-- Sequential Bayesian conditioning on two FOL messages `m₁` and `m₂` coincides with a single
Bayesian update on their union `m₁.union m₂`, provided `m₁` has non-zero confirmation under
`dist`. -/
theorem bayesianUpdate_messageIndicator_comp_eq_union {L : FirstOrder.Language}
    {State : Type*} [Fintype State]
    (entails : State → L.Sentence → Prop) (dist : State → ℝ) (m₁ m₂ : FOLMessage L)
    (hZ₁ : messageConfirmation entails dist m₁ ≠ 0) :
    bayesianUpdate (bayesianUpdate dist (messageIndicatorLikelihood entails m₁))
        (messageIndicatorLikelihood entails m₂) =
      bayesianUpdate dist (messageIndicatorLikelihood entails (m₁.union m₂)) := by
  classical
  rw [bayesianUpdate_bayesianUpdate_eq_mul dist _ _
    (by rwa [sum_mul_messageIndicatorLikelihood_eq])]
  congr 1
  ext s
  unfold messageIndicatorLikelihood
  rw [messageEntails_union]
  by_cases h1 : messageEntails entails s m₁ <;> by_cases h2 : messageEntails entails s m₂ <;>
    simp [h1, h2]

/-- Terminal hypothesis deduction predicate at node $N_j$ after $T$ communication rounds:
$h^*_j \in \mathcal{H}_j$ maximizes the degree of confirmation $c(h, e_j \land \bigcup_{z=1}^T
m_{\mathrm{cs}, z})$ among all candidate hypotheses in $\mathcal{H}_j$. -/
@[nolint defsWithUnderscore]
def IsDeducedHypothesis {L : FirstOrder.Language} {State : Type*} [Fintype State]
    (entails : State → L.Sentence → Prop)
    (post : State → ℝ) (H : Finset L.Sentence) (hStar : L.Sentence) : Prop :=
  hStar ∈ H ∧ ∀ h ∈ H,
    hypothesisConfirmation entails post h ≤ hypothesisConfirmation entails post hStar

/-- Definitional unfolding of `IsDeducedHypothesis`. -/
theorem IsDeducedHypothesis_def {L : FirstOrder.Language} {State : Type*} [Fintype State]
    (entails : State → L.Sentence → Prop)
    (post : State → ℝ) (H : Finset L.Sentence) (hStar : L.Sentence) :
    IsDeducedHypothesis entails post H hStar ↔
      hStar ∈ H ∧ ∀ h ∈ H,
        hypothesisConfirmation entails post h ≤ hypothesisConfirmation entails post hStar :=
  Iff.rfl

/-- Every nonempty finite candidate hypothesis set $\mathcal{H}_j$ admits an optimal deduced
hypothesis $h^*_j$. -/
theorem exists_isDeducedHypothesis {L : FirstOrder.Language} {State : Type*} [Fintype State]
    (entails : State → L.Sentence → Prop)
    (post : State → ℝ) {H : Finset L.Sentence} (hne : H.Nonempty) :
    ∃ hStar : L.Sentence, IsDeducedHypothesis entails post H hStar :=
  Finset.exists_max_image H (hypothesisConfirmation entails post) hne

/-- Selecting a hypothesis $h^*_j \in \mathcal{H}_j$ that maximizes degree of confirmation is
equivalent to selecting a hypothesis that minimizes remaining hypothesis cont-information
$1 - c(h, E)$. -/
theorem isDeducedHypothesis_iff_min_contInfo {L : FirstOrder.Language} {State : Type*}
    [Fintype State] (entails : State → L.Sentence → Prop)
    (post : State → ℝ) (H : Finset L.Sentence) (hStar : L.Sentence) :
    IsDeducedHypothesis entails post H hStar ↔
      hStar ∈ H ∧ ∀ h ∈ H,
        contInfo (hypothesisConfirmation entails post hStar) ≤
          contInfo (hypothesisConfirmation entails post h) := by
  simp only [IsDeducedHypothesis, contInfo_le_contInfo_iff]

end Papers.arxiv_2502_05744

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Siddharth Prasad, Maria-Florina Balcan,
   Tuomas Sandholm, "Weakest Bidder Types and New Core-Selecting Combinatorial Auctions",
   arXiv:2505.13680 (v1), https://arxiv.org/abs/2505.13680v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.Multiobjective.Basic
public import Papers.arxiv_2505_13680.DeviationProfiles

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Minimum-Revenue Optimality Above WT, Pareto Efficiency, and Alternate Core Rules

This module formalizes Theorems 4.3–4.4
and Section 6.2 of Siddharth Prasad, Maria-Florina Balcan, and
Tuomas Sandholm, *"Weakest Bidder Types and New Core-Selecting Combinatorial Auctions"*
(`arXiv:2505.13680v1`):

1. **Upward closure and the WT-floor reduction (`wtFloorPaymentRule`)**:
   defines `IsUpwardsClosedOnWinners`, `wtBackedPaymentRule`, and the literal WT-floor price
   map $p'_i(\vec{w}) = \max(p_i(\vec{w}), p_i^{\mathrm{WT}}(\vec{w}))$ (`wtFloorPaymentRule`,
   `arxiv.tex:194–198`), proving $\delta_{i,D}^{\vec{p}'}(\vec{v}) \le
   \delta_{i,D}^{\vec{p}}(\vec{v})$ (`deviationGainOn_wtFloorPaymentRule_le`,
   `deviationGain_wtFloorPaymentRule_le`).
2. **Minimum-revenue optimality and Pareto efficiency (Theorem 4.3,
   and Corollary 4.4)**:
   defines `IsGlobalCoreSelectingRule` and `coreSelectingPaymentRules`, proves that every
   `IsGlobalCoreSelectingRule` lies in `coreSelectingPaymentRules`
   (`mem_coreSelectingPaymentRules_of_isGlobalCoreSelectingRule`), proves that any
   $\vec{p}^* \in \mathsf{MR}_{\mathcal{A}}(\vec{p}^{\mathrm{WT}}(\vec{v}))$ minimizes
   $\sum_{i \in W} \delta_{i,D}^{\vec{p}}(\vec{v})$
   (`minRevenueAbove_subset_argmin_sum_deviationGainOn` and
   `minRevenueAbove_subset_argmin_sum_deviationGain`), specializes to
   $\mathsf{MRC}(\vec{p}^{\mathrm{WT}}(\vec{v}))$
   (`minRevenueCoreAbove_subset_argmin_sum_deviationGain`,
   `minRevenueCoreAbove_paretoOptimal`, `minRevenueCoreAbove_paretoOptimal_globalRules`), and
   recovers the unrestricted Day–Raghavan / Day–Cramton theorem
   (`minRevenueCoreAbove_wtPayment_eq_minRevenueCore_of_unrestricted`).
3. **Alternate core-selecting rules (Section 6.2)**:
   proves impossibility of uniform positive proportional core-burden sharing under asymmetric
   type spaces (`not_exists_uniform_proportional_coreBurden`), weak Pareto efficiency of
   minimizing worst-case deviation $\max_{i \in W} \delta_i^{\vec{p}}(\vec{v})$
   (`minimaxDeviation_weaklyParetoOptimal`), and strict Pareto efficiency when unique on winners
   (`minimaxDeviation_isEfficient_of_unique`).

(Example 4.5 and Figure 1 are formalized in `Papers.arxiv_2505_13680.ExampleCore`.)

## Main declarations

- `Papers.arxiv_2505_13680.IsUpwardsClosedOnWinners`,
  `Papers.arxiv_2505_13680.wtBackedPaymentRule`,
  `Papers.arxiv_2505_13680.wtFloorPaymentRule`,
  `Papers.arxiv_2505_13680.deviationGainOn_wtFloorPaymentRule_le`,
  `Papers.arxiv_2505_13680.deviationGain_wtFloorPaymentRule_le`.
- `Papers.arxiv_2505_13680.IsGlobalCoreSelectingRule`,
  `Papers.arxiv_2505_13680.coreSelectingPaymentRules`,
  `Papers.arxiv_2505_13680.mem_coreSelectingPaymentRules_of_isGlobalCoreSelectingRule`,
  `Papers.arxiv_2505_13680.minRevenueAbove_subset_argmin_sum_deviationGainOn`,
  `Papers.arxiv_2505_13680.minRevenueAbove_subset_argmin_sum_deviationGain`,
  `Papers.arxiv_2505_13680.minRevenueCoreAbove_subset_argmin_sum_deviationGain`,
  `Papers.arxiv_2505_13680.minRevenueCoreAbove_subset_argmin_sum_deviationGain_univ`,
  `Papers.arxiv_2505_13680.minRevenueCoreAbove_paretoOptimal`,
  `Papers.arxiv_2505_13680.minRevenueCoreAbove_paretoOptimal_globalRules`,
  `Papers.arxiv_2505_13680.minRevenueCoreAbove_wtPayment_eq_minRevenueCore_of_unrestricted`.
- `Papers.arxiv_2505_13680.not_exists_uniform_proportional_coreBurden`,
  `Papers.arxiv_2505_13680.minimaxDeviation_weaklyParetoOptimal`,
  `Papers.arxiv_2505_13680.minimaxDeviation_isEfficient_of_unique`.

## Source correspondence

Anchored to `arxiv.tex` (`arXiv:2505.13680v1`, Section 4,
lines 186–212, and Section 6.2, lines 486–495):
- Upwards-closed regions and WT-floor map (lines 186–201): `IsUpwardsClosedOnWinners`,
  `wtBackedPaymentRule`, `wtFloorPaymentRule`, `deviationGainOn_wtFloorPaymentRule_le`,
  `deviationGain_wtFloorPaymentRule_le`.
- Theorem 4.3 (`\label{theorem:general_uc}`, line 188):
  `minRevenueAbove_subset_argmin_sum_deviationGainOn`,
  `minRevenueAbove_subset_argmin_sum_deviationGain`.
- Corollary 4.4 (`\label{corollary:core}`, line 205) and Pareto efficiency (line 209):
  `IsGlobalCoreSelectingRule`, `coreSelectingPaymentRules`,
  `mem_coreSelectingPaymentRules_of_isGlobalCoreSelectingRule`,
  `minRevenueCoreAbove_subset_argmin_sum_deviationGain`,
  `minRevenueCoreAbove_subset_argmin_sum_deviationGain_univ`,
  `minRevenueCoreAbove_paretoOptimal`, `minRevenueCoreAbove_paretoOptimal_globalRules`,
  `minRevenueCoreAbove_wtPayment_eq_minRevenueCore_of_unrestricted`.
- Section 6.2 (`\label{sec:alternate_rules}`, lines 490–492):
  `not_exists_uniform_proportional_coreBurden`, `minimaxDeviation_weaklyParetoOptimal`,
  `minimaxDeviation_isEfficient_of_unique`.

## Formalization Notes

The proof of Theorem 4.3 uses the unconditional $\varepsilon$-perturbed Theorem 4.2 identities from
`Papers/arxiv_2505_13680/DeviationProfiles.lean` applied to `wtFloorPaymentRule`, avoiding the
tie-breaking gap in the unperturbed $v_i'$ of Theorem 4.2. See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2505_13680

open Function

/-! ### 1. Upwards-closed regions, WT-floor reduction, and Theorem 4.3 / Corollary 4.4 -/

section Theorem43AndCorollary44

variable {N M : Type*} [Fintype N] [DecidableEq N] [DecidableEq M]

omit [DecidableEq N] in
/-- A price region $\mathcal{A} \subseteq \mathbb{R}^N$ is upwards closed on the winners
$W = \mathrm{winningBidders}(\vec{S}^*)$ within the individually rational box if raising any
winner's price inside $[p_i, v_i(S_i^*)]$ keeps the price vector in $\mathcal{A}$. -/
def IsUpwardsClosedOnWinners (v : N → Finset M → ℝ) (S_star : N → Finset M)
    (calA : Set (N → ℝ)) : Prop :=
  ∀ p p' : N → ℝ, p ∈ calA →
    (∀ i ∈ winningBidders S_star, p i ≤ p' i ∧ p' i ≤ v i (S_star i)) → p' ∈ calA

omit [DecidableEq N] in
/-- Definitional equality for `IsUpwardsClosedOnWinners`. -/
theorem isUpwardsClosedOnWinners_def (v : N → Finset M → ℝ) (S_star : N → Finset M)
    (calA : Set (N → ℝ)) :
    IsUpwardsClosedOnWinners v S_star calA =
      ∀ p p' : N → ℝ, p ∈ calA →
        (∀ i ∈ winningBidders S_star, p i ≤ p' i ∧ p' i ≤ v i (S_star i)) → p' ∈ calA := by
  rfl

omit [DecidableEq N] in
/-- Logical characterization of `IsUpwardsClosedOnWinners`. -/
@[simp, grind =]
theorem isUpwardsClosedOnWinners_iff {v : N → Finset M → ℝ} {S_star : N → Finset M}
    {calA : Set (N → ℝ)} :
    IsUpwardsClosedOnWinners v S_star calA ↔
      ∀ p p' : N → ℝ, p ∈ calA →
        (∀ i ∈ winningBidders S_star, p i ≤ p' i ∧ p' i ≤ v i (S_star i)) → p' ∈ calA :=
  Iff.rfl

/-- The core polytope $\mathsf{Core}(\vec{v})$ is upwards closed on winners within the
individually rational box (`mem_corePolytope_of_le_of_le_valuation`). -/
theorem isUpwardsClosedOnWinners_corePolytope (B : N → Finset (Finset M))
    (v : N → Finset M → ℝ) (S_star : N → Finset M) :
    IsUpwardsClosedOnWinners v S_star (corePolytope B v S_star) :=
  fun _ _ hp hle ↦ mem_corePolytope_of_le_of_le_valuation hp
    (fun i hi ↦ (hle i hi).1) (fun i hi ↦ (hle i hi).2)

/-- Lifting any pointwise price vector $\vec{q}$ at $\vec{v}$ to the WT-backed payment rule
that charges $\vec{q}$ at $\vec{v}$ and $\vec{p}^{\mathrm{WT}}(\vec{w})$ at all other profiles
$\vec{w} \neq \vec{v}$. -/
noncomputable def wtBackedPaymentRule
    (B : N → Finset (Finset M)) (Θ : Set (N → Finset M → ℝ))
    (S_rule : (N → Finset M → ℝ) → N → Finset M)
    (v : N → Finset M → ℝ) (q : N → ℝ) : (N → Finset M → ℝ) → N → ℝ :=
  fun w i ↦
    let _ := Classical.propDecidable (w = v)
    if w = v then q i else wtPayment B Θ w (S_rule w) i

omit [DecidableEq M] in
/-- Definitional equality for `wtBackedPaymentRule`. -/
theorem wtBackedPaymentRule_def
    (B : N → Finset (Finset M)) (Θ : Set (N → Finset M → ℝ))
    (S_rule : (N → Finset M → ℝ) → N → Finset M)
    (v : N → Finset M → ℝ) (q : N → ℝ) (w : N → Finset M → ℝ) (i : N) :
    wtBackedPaymentRule B Θ S_rule v q w i =
      let _ := Classical.propDecidable (w = v)
      if w = v then q i else wtPayment B Θ w (S_rule w) i := by rfl

omit [DecidableEq M] in
/-- Evaluating `wtBackedPaymentRule` at the target profile $\vec{v}$ recovers $\vec{q}$. -/
@[simp]
theorem wtBackedPaymentRule_self
    (B : N → Finset (Finset M)) (Θ : Set (N → Finset M → ℝ))
    (S_rule : (N → Finset M → ℝ) → N → Finset M)
    (v : N → Finset M → ℝ) (q : N → ℝ) :
    wtBackedPaymentRule B Θ S_rule v q v = q := by
  ext i
  simp only [wtBackedPaymentRule_def, ↓reduceIte]

omit [DecidableEq M] in
/-- Evaluating `wtBackedPaymentRule` at any profile $\vec{w} \neq \vec{v}$ yields
$\vec{p}^{\mathrm{WT}}(\vec{w})$. -/
theorem wtBackedPaymentRule_apply_of_ne
    (B : N → Finset (Finset M)) (Θ : Set (N → Finset M → ℝ))
    (S_rule : (N → Finset M → ℝ) → N → Finset M)
    {v w : N → Finset M → ℝ} (hw : w ≠ v) (q : N → ℝ) (i : N) :
    wtBackedPaymentRule B Θ S_rule v q w i = wtPayment B Θ w (S_rule w) i := by
  simp only [wtBackedPaymentRule_def, hw, ↓reduceIte]

/-- The WT-floor transformation $p'_i(\vec{w}) = \max(p_i(\vec{w}), p_i^{\mathrm{WT}}(\vec{w}))$
from the proof of Theorem 4.3 (`arxiv.tex`, lines 194–198). -/
noncomputable def wtFloorPaymentRule
    (B : N → Finset (Finset M)) (Θ : Set (N → Finset M → ℝ))
    (S_rule : (N → Finset M → ℝ) → N → Finset M)
    (p_rule : (N → Finset M → ℝ) → N → ℝ) : (N → Finset M → ℝ) → N → ℝ :=
  fun w i ↦ max (p_rule w i) (wtPayment B Θ w (S_rule w) i)

omit [DecidableEq M] in
/-- Definitional equality for `wtFloorPaymentRule`. -/
theorem wtFloorPaymentRule_def
    (B : N → Finset (Finset M)) (Θ : Set (N → Finset M → ℝ))
    (S_rule : (N → Finset M → ℝ) → N → Finset M)
    (p_rule : (N → Finset M → ℝ) → N → ℝ) (w : N → Finset M → ℝ) (i : N) :
    wtFloorPaymentRule B Θ S_rule p_rule w i =
      max (p_rule w i) (wtPayment B Θ w (S_rule w) i) := by rfl

omit [DecidableEq M] in
/-- Pointwise evaluation for `wtFloorPaymentRule`. -/
@[simp]
theorem wtFloorPaymentRule_apply
    (B : N → Finset (Finset M)) (Θ : Set (N → Finset M → ℝ))
    (S_rule : (N → Finset M → ℝ) → N → Finset M)
    (p_rule : (N → Finset M → ℝ) → N → ℝ) (w : N → Finset M → ℝ) (i : N) :
    wtFloorPaymentRule B Θ S_rule p_rule w i =
      max (p_rule w i) (wtPayment B Θ w (S_rule w) i) := by rfl

omit [DecidableEq M] in
/-- `wtFloorPaymentRule` always dominates `wtPayment`. -/
theorem wtPayment_le_wtFloorPaymentRule
    (B : N → Finset (Finset M)) (Θ : Set (N → Finset M → ℝ))
    (S_rule : (N → Finset M → ℝ) → N → Finset M)
    (p_rule : (N → Finset M → ℝ) → N → ℝ) (w : N → Finset M → ℝ) (i : N) :
    wtPayment B Θ w (S_rule w) i ≤ wtFloorPaymentRule B Θ S_rule p_rule w i :=
  le_max_right _ _

omit [DecidableEq M] in
/-- `wtFloorPaymentRule` always dominates `p_rule`. -/
theorem le_wtFloorPaymentRule
    (B : N → Finset (Finset M)) (Θ : Set (N → Finset M → ℝ))
    (S_rule : (N → Finset M → ℝ) → N → Finset M)
    (p_rule : (N → Finset M → ℝ) → N → ℝ) (w : N → Finset M → ℝ) (i : N) :
    p_rule w i ≤ wtFloorPaymentRule B Θ S_rule p_rule w i :=
  le_max_left _ _

omit [DecidableEq M] in
private lemma bddAbove_reportingUtilityOn_of_nonneg
    {D : Set (Finset M → ℝ)}
    {B : N → Finset (Finset M)} (h0 : ∀ j : N, ∅ ∈ B j)
    {S_rule : (N → Finset M → ℝ) → N → Finset M}
    (hEff : ∀ w, IsEfficientAllocation B w (S_rule w))
    {p_rule : (N → Finset M → ℝ) → N → ℝ}
    {v : N → Finset M → ℝ} {i : N}
    (hp_nonneg : ∀ v_hat ∈ D, v_hat ≠ v i → 0 ≤ p_rule (Function.update v i v_hat) i) :
    BddAbove ((fun v_hat : Finset M → ℝ ↦
      reportingUtility S_rule p_rule v i (Function.update v i v_hat)) '' D) := by
  have hBne : (B i).Nonempty := ⟨∅, h0 i⟩
  refine ⟨max (reportingUtility S_rule p_rule v i v) ((B i).sup' hBne (v i)), ?_⟩
  rintro _ ⟨v_hat, hv_hat, rfl⟩
  by_cases hvhat : v_hat = v i
  · subst hvhat; simp only [update_eq_self]; exact le_max_left _ _
  · have hmem : S_rule (Function.update v i v_hat) i ∈ B i :=
      (mem_feasibleAllocations_iff.mp
        (hEff (Function.update v i v_hat)).mem_feasibleAllocations).mem_bids i
    have hv_le : v i (S_rule (Function.update v i v_hat) i) ≤ (B i).sup' hBne (v i) :=
      Finset.le_sup' (v i) hmem
    have hnn := hp_nonneg v_hat hv_hat hvhat
    have hsub : reportingUtility S_rule p_rule v i (Function.update v i v_hat) ≤
        (B i).sup' hBne (v i) := by
      rw [reportingUtility_apply]
      linarith
    exact hsub.trans (le_max_right _ _)

omit [DecidableEq M] in
/-- Exact bid-domain proof property of `wtFloorPaymentRule` (`arxiv.tex`, line 200): replacing
$\vec{p}$ by $p'_i(\vec{w}) = \max(p_i(\vec{w}), p_i^{\mathrm{WT}}(\vec{w}))$ never increases any
bidder's deviation gain $\delta_{i, D}^{\vec{p}}(\vec{v})$. -/
theorem deviationGainOn_wtFloorPaymentRule_le
    {D : Set (Finset M → ℝ)}
    {B : N → Finset (Finset M)} {Θ : Set (N → Finset M → ℝ)}
    {S_rule : (N → Finset M → ℝ) → N → Finset M}
    (hEff : ∀ w, IsEfficientAllocation B w (S_rule w))
    {p_rule : (N → Finset M → ℝ) → N → ℝ}
    {v : N → Finset M → ℝ} {i : N} (hvi : v i ∈ D)
    (hbdd : BddAbove ((fun v_hat : Finset M → ℝ ↦
      reportingUtility S_rule p_rule v i (Function.update v i v_hat)) '' D)) :
    deviationGainOn D S_rule (wtFloorPaymentRule B Θ S_rule p_rule) v i ≤
      deviationGainOn D S_rule p_rule v i := by
  let p'_rule := wtFloorPaymentRule B Θ S_rule p_rule
  have hDne : D.Nonempty := ⟨v i, hvi⟩
  by_cases hcmp : p_rule v i ≤ wtPayment B Θ v (S_rule v) i
  · have hdev' : deviationGainOn D S_rule p'_rule v i ≤ 0 := by
      have hle := deviationGainOn_le_sub_wtPayment hDne hEff
        (p_hat := p'_rule) (v := v) (i := i)
        (fun v_hat _ ↦ wtPayment_le_wtFloorPaymentRule B Θ S_rule p_rule _ i)
      have hself : p'_rule v i = wtPayment B Θ v (S_rule v) i := by
        dsimp [p'_rule]
        rw [wtFloorPaymentRule_apply, max_eq_right hcmp]
      rw [hself, sub_self] at hle
      exact hle
    exact hdev'.trans (deviationGainOn_nonneg hvi hbdd)
  · push Not at hcmp
    have hself : p'_rule v i = p_rule v i := by
      dsimp [p'_rule]
      rw [wtFloorPaymentRule_apply, max_eq_left (le_of_lt hcmp)]
    have hsup : maxMisreportUtilityOn D S_rule p'_rule v i ≤
        maxMisreportUtilityOn D S_rule p_rule v i := by
      rw [maxMisreportUtilityOn_def, maxMisreportUtilityOn_def]
      refine csSup_le (hDne.image _) ?_
      rintro _ ⟨v_hat, hv_hat, rfl⟩
      have hutil_le : reportingUtility S_rule p'_rule v i (Function.update v i v_hat) ≤
          reportingUtility S_rule p_rule v i (Function.update v i v_hat) := by
        rw [reportingUtility_apply, reportingUtility_apply]
        exact sub_le_sub_left (le_wtFloorPaymentRule B Θ S_rule p_rule _ i) _
      exact hutil_le.trans (le_csSup hbdd ⟨v_hat, hv_hat, rfl⟩)
    change deviationGainOn D S_rule p'_rule v i ≤ deviationGainOn D S_rule p_rule v i
    rw [deviationGainOn_def, deviationGainOn_def, reportingUtility_apply, reportingUtility_apply,
      hself]
    linarith

omit [DecidableEq M] in
/-- Unrestricted bid-domain version of `deviationGainOn_wtFloorPaymentRule_le`. -/
theorem deviationGain_wtFloorPaymentRule_le
    {B : N → Finset (Finset M)} {Θ : Set (N → Finset M → ℝ)}
    {S_rule : (N → Finset M → ℝ) → N → Finset M}
    (hEff : ∀ w, IsEfficientAllocation B w (S_rule w))
    {p_rule : (N → Finset M → ℝ) → N → ℝ}
    {v : N → Finset M → ℝ} {i : N}
    (hbdd : BddAbove ((fun v_hat : Finset M → ℝ ↦
      reportingUtility S_rule p_rule v i (Function.update v i v_hat)) '' Set.univ)) :
    deviationGain S_rule (wtFloorPaymentRule B Θ S_rule p_rule) v i ≤
      deviationGain S_rule p_rule v i := by
  rw [deviationGain_def, deviationGain_def]
  exact deviationGainOn_wtFloorPaymentRule_le hEff (Set.mem_univ _) hbdd

/-- A payment rule $\vec{p}_{\mathrm{rule}}$ is globally core-selecting
(`IsGlobalCoreSelectingRule`) if on every normalized non-negative valuation profile $\vec{w}$,
it selects a non-negative core price vector $\vec{p}_{\mathrm{rule}}(\vec{w}) \in
\mathsf{Core}(\vec{w})$. -/
def IsGlobalCoreSelectingRule (B : N → Finset (Finset M))
    (S_rule : (N → Finset M → ℝ) → N → Finset M)
    (p_rule : (N → Finset M → ℝ) → N → ℝ) : Prop :=
  ∀ w : N → Finset M → ℝ, IsNonnegValuationMap w →
    p_rule w ∈ corePolytope B w (S_rule w) ∧ ∀ j : N, 0 ≤ p_rule w j

/-- Definitional equality for `IsGlobalCoreSelectingRule`. -/
theorem isGlobalCoreSelectingRule_def (B : N → Finset (Finset M))
    (S_rule : (N → Finset M → ℝ) → N → Finset M)
    (p_rule : (N → Finset M → ℝ) → N → ℝ) :
    IsGlobalCoreSelectingRule B S_rule p_rule =
      ∀ w : N → Finset M → ℝ, IsNonnegValuationMap w →
        p_rule w ∈ corePolytope B w (S_rule w) ∧ ∀ j : N, 0 ≤ p_rule w j := by rfl

/-- Logical characterization of `IsGlobalCoreSelectingRule`. -/
@[simp, grind =]
theorem isGlobalCoreSelectingRule_iff {B : N → Finset (Finset M)}
    {S_rule : (N → Finset M → ℝ) → N → Finset M}
    {p_rule : (N → Finset M → ℝ) → N → ℝ} :
    IsGlobalCoreSelectingRule B S_rule p_rule ↔
      ∀ w : N → Finset M → ℝ, IsNonnegValuationMap w →
        p_rule w ∈ corePolytope B w (S_rule w) ∧ ∀ j : N, 0 ≤ p_rule w j :=
  Iff.rfl

/-- Local core-selecting payment rules at profile $\vec{v}$: rules $\vec{p}_{\mathrm{rule}}$
that select a price vector in $\mathsf{Core}(\vec{v})$ at $\vec{v}$ and, for every winner
$i \in W(\vec{v})$ and normalized non-negative unilateral report $\hat{v}_i \in
\mathbb{R}_{\ge 0}^{2^M}$, charge a non-negative price satisfying individual rationality whenever
the WT payment is individually rational for $\hat{v}_i$. -/
def coreSelectingPaymentRules
    (B : N → Finset (Finset M)) (Θ : Set (N → Finset M → ℝ))
    (S_rule : (N → Finset M → ℝ) → N → Finset M)
    (v : N → Finset M → ℝ) : Set ((N → Finset M → ℝ) → N → ℝ) :=
  {p_rule : (N → Finset M → ℝ) → N → ℝ |
    p_rule v ∈ corePolytope B v (S_rule v) ∧
    (∀ i ∈ winningBidders (S_rule v), ∀ v_hat ∈ nonnegValuationSet M,
      0 ≤ p_rule (Function.update v i v_hat) i ∧
      (i ∈ winningBidders (S_rule (Function.update v i v_hat)) →
        wtPayment B Θ (Function.update v i v_hat) (S_rule (Function.update v i v_hat)) i ≤
          v_hat (S_rule (Function.update v i v_hat) i) →
        p_rule (Function.update v i v_hat) i ≤
          v_hat (S_rule (Function.update v i v_hat) i)))}

/-- Definitional equality for `coreSelectingPaymentRules`. -/
theorem coreSelectingPaymentRules_def
    (B : N → Finset (Finset M)) (Θ : Set (N → Finset M → ℝ))
    (S_rule : (N → Finset M → ℝ) → N → Finset M)
    (v : N → Finset M → ℝ) :
    coreSelectingPaymentRules B Θ S_rule v =
      {p_rule : (N → Finset M → ℝ) → N → ℝ |
        p_rule v ∈ corePolytope B v (S_rule v) ∧
        (∀ i ∈ winningBidders (S_rule v), ∀ v_hat ∈ nonnegValuationSet M,
          0 ≤ p_rule (Function.update v i v_hat) i ∧
          (i ∈ winningBidders (S_rule (Function.update v i v_hat)) →
            wtPayment B Θ (Function.update v i v_hat) (S_rule (Function.update v i v_hat)) i ≤
              v_hat (S_rule (Function.update v i v_hat) i) →
            p_rule (Function.update v i v_hat) i ≤
              v_hat (S_rule (Function.update v i v_hat) i)))} := by rfl

/-- Membership characterization for `coreSelectingPaymentRules`. -/
@[simp, grind =]
theorem mem_coreSelectingPaymentRules_iff
    {B : N → Finset (Finset M)} {Θ : Set (N → Finset M → ℝ)}
    {S_rule : (N → Finset M → ℝ) → N → Finset M}
    {v : N → Finset M → ℝ} {p_rule : (N → Finset M → ℝ) → N → ℝ} :
    p_rule ∈ coreSelectingPaymentRules B Θ S_rule v ↔
      p_rule v ∈ corePolytope B v (S_rule v) ∧
      (∀ i ∈ winningBidders (S_rule v), ∀ v_hat ∈ nonnegValuationSet M,
        0 ≤ p_rule (Function.update v i v_hat) i ∧
        (i ∈ winningBidders (S_rule (Function.update v i v_hat)) →
          wtPayment B Θ (Function.update v i v_hat) (S_rule (Function.update v i v_hat)) i ≤
            v_hat (S_rule (Function.update v i v_hat) i) →
          p_rule (Function.update v i v_hat) i ≤
            v_hat (S_rule (Function.update v i v_hat) i))) :=
  Iff.rfl

/-- Every global non-negative core-selecting rule (`IsGlobalCoreSelectingRule`, including vanilla
VCG-nearest, vanilla zero-nearest, WT-nearest, zero-nearest, and VCG-nearest) belongs to
`coreSelectingPaymentRules B Θ S_rule v` at any normalized non-negative valuation profile
$\vec{v}$. -/
theorem mem_coreSelectingPaymentRules_of_isGlobalCoreSelectingRule
    {B : N → Finset (Finset M)} {Θ : Set (N → Finset M → ℝ)}
    {S_rule : (N → Finset M → ℝ) → N → Finset M}
    {v : N → Finset M → ℝ} (hv : IsNonnegValuationMap v)
    {p_rule : (N → Finset M → ℝ) → N → ℝ}
    (hp : IsGlobalCoreSelectingRule B S_rule p_rule) :
    p_rule ∈ coreSelectingPaymentRules B Θ S_rule v := by
  refine ⟨(hp v hv).1, fun i _ v_hat hv_hat ↦ ?_⟩
  have hw : IsNonnegValuationMap (Function.update v i v_hat) := by
    rw [isNonnegValuationMap_iff]
    intro j
    by_cases hji : j = i
    · subst hji; rw [update_self]; exact mem_nonnegValuationSet_iff.mp hv_hat
    · rw [update_of_ne hji]; exact isNonnegValuationMap_iff.mp hv j
  refine ⟨(hp _ hw).2 i, fun hi_win _ ↦ ?_⟩
  simpa only [update_self] using le_valuation_of_mem_corePolytope (hp _ hw).1 hi_win

/-- Every WT-backed payment rule `wtBackedPaymentRule B Θ S_rule v p_star` with
`p_star ∈ irRegionAbove v (S_rule v) (corePolytope B v (S_rule v)) (wtPayment B Θ v (S_rule v))`
belongs to `coreSelectingPaymentRules B Θ S_rule v`. -/
theorem wtBackedPaymentRule_mem_coreSelectingPaymentRules
    {B : N → Finset (Finset M)} {Θ : Set (N → Finset M → ℝ)}
    {S_rule : (N → Finset M → ℝ) → N → Finset M}
    (hEff : ∀ w, IsEfficientAllocation B w (S_rule w))
    {v : N → Finset M → ℝ}
    (hvcg : ∀ i ∈ winningBidders (S_rule v),
      vcgPayment B v (S_rule v) i ≤ wtPayment B Θ v (S_rule v) i)
    {p_star : N → ℝ}
    (hp_star : p_star ∈ irRegionAbove v (S_rule v) (corePolytope B v (S_rule v))
      (fun i ↦ wtPayment B Θ v (S_rule v) i)) :
    wtBackedPaymentRule B Θ S_rule v p_star ∈ coreSelectingPaymentRules B Θ S_rule v := by
  rw [mem_irRegionAbove_iff] at hp_star
  refine ⟨(wtBackedPaymentRule_self B Θ S_rule v p_star).symm ▸ hp_star.1,
    fun i hi v_hat _ ↦ ?_⟩
  by_cases heq : Function.update v i v_hat = v
  · rw [heq, wtBackedPaymentRule_self]
    have hv_eq : v_hat = v i := by
      simpa only [update_self] using congr_fun heq i
    refine ⟨?_, fun _ _ ↦ ?_⟩
    · exact (vcgPayment_nonneg v (hEff v).mem_feasibleAllocations i).trans
        ((hvcg i hi).trans (hp_star.2 i hi).1)
    · rw [hv_eq]
      exact (hp_star.2 i hi).2
  · rw [wtBackedPaymentRule_apply_of_ne B Θ S_rule heq]
    refine ⟨?_, fun _ h ↦ h⟩
    rw [wtPayment_def, wtPivot_update_self, allocationWelfareWithout_update_self, sub_nonneg]
    have hpiv : efficientWelfare B (zeroBidderValuations i v) ≤ wtPivot B Θ v i := by
      simpa only [vcgPayment_def, wtPayment_def, sub_le_sub_iff_right] using hvcg i hi
    exact (allocationWelfareWithout_le_efficientWelfare_zeroBidderValuations v i
      (hEff (Function.update v i v_hat)).mem_feasibleAllocations).trans hpiv

private lemma wtPayment_update_weakestTypeEpsMisreport_le
    {B : N → Finset (Finset M)} {Θ : Set (N → Finset M → ℝ)}
    {S_rule : (N → Finset M → ℝ) → N → Finset M}
    (hEff : ∀ w, IsEfficientAllocation B w (S_rule w))
    {v : N → Finset M → ℝ} {i : N} (hi : i ∈ winningBidders (S_rule v))
    (hvcg : vcgPayment B v (S_rule v) i ≤ wtPayment B Θ v (S_rule v) i)
    {ε : ℝ} (hε : 0 < ε) :
    let v_e := weakestTypeEpsMisreport B Θ v (S_rule v) i ε
    i ∈ winningBidders (S_rule (Function.update v i v_e)) ∧
    wtPayment B Θ (Function.update v i v_e) (S_rule (Function.update v i v_e)) i ≤
      v_e (S_rule (Function.update v i v_e) i) := by
  intro v_e
  have hSi : S_rule (Function.update v i v_e) i = S_rule v i :=
    eq_of_isEfficientAllocation_weakestTypeEpsMisreport (hEff v) hvcg hε
      (hEff (Function.update v i v_e))
  have hi_win : i ∈ winningBidders (S_rule (Function.update v i v_e)) := by
    rw [mem_winningBidders_iff, hSi]
    exact mem_winningBidders_iff.mp hi
  have hwt_eq := wtPayment_update_weakestTypeEpsMisreport (hEff v) hvcg hε
    (hEff (Function.update v i v_e))
  refine ⟨hi_win, ?_⟩
  dsimp only [v_e] at hwt_eq hSi ⊢
  rw [hwt_eq, hSi, weakestTypeEpsMisreport_self]
  linarith

private lemma wtFloorPaymentRule_IR_eps
    {B : N → Finset (Finset M)} {Θ : Set (N → Finset M → ℝ)}
    {S_rule : (N → Finset M → ℝ) → N → Finset M}
    (hEff : ∀ w, IsEfficientAllocation B w (S_rule w))
    {v : N → Finset M → ℝ} {i : N} (hi : i ∈ winningBidders (S_rule v))
    (hvcg : vcgPayment B v (S_rule v) i ≤ wtPayment B Θ v (S_rule v) i)
    {p_rule : (N → Finset M → ℝ) → N → ℝ}
    (hp_ir_eps : ∀ ε : ℝ, 0 < ε →
      let v_e := weakestTypeEpsMisreport B Θ v (S_rule v) i ε
      p_rule (Function.update v i v_e) i ≤ v_e (S_rule (Function.update v i v_e) i))
    {ε : ℝ} (hε : 0 < ε) :
    let v_e := weakestTypeEpsMisreport B Θ v (S_rule v) i ε
    wtFloorPaymentRule B Θ S_rule p_rule (Function.update v i v_e) i ≤
      v_e (S_rule (Function.update v i v_e) i) := by
  intro v_e
  rw [wtFloorPaymentRule_apply]
  exact max_le (hp_ir_eps ε hε) (wtPayment_update_weakestTypeEpsMisreport_le hEff hi hvcg hε).2

private lemma deviationGainOn_wtFloorPaymentRule_eq
    {D : Set (Finset M → ℝ)} (hD : D.Nonempty)
    {B : N → Finset (Finset M)} {Θ : Set (N → Finset M → ℝ)}
    {S_rule : (N → Finset M → ℝ) → N → Finset M}
    (hEff : ∀ w, IsEfficientAllocation B w (S_rule w))
    {v : N → Finset M → ℝ} {i : N} (hi : i ∈ winningBidders (S_rule v))
    (hvcg : vcgPayment B v (S_rule v) i ≤ wtPayment B Θ v (S_rule v) i)
    {p_rule : (N → Finset M → ℝ) → N → ℝ}
    (hp_eps_D : ∀ ε : ℝ, 0 < ε →
      weakestTypeEpsMisreport B Θ v (S_rule v) i ε ∈ D)
    (hp_ir_eps : ∀ ε : ℝ, 0 < ε →
      let v_e := weakestTypeEpsMisreport B Θ v (S_rule v) i ε
      p_rule (Function.update v i v_e) i ≤ v_e (S_rule (Function.update v i v_e) i)) :
    deviationGainOn D S_rule (wtFloorPaymentRule B Θ S_rule p_rule) v i =
      max (p_rule v i) (wtPayment B Θ v (S_rule v) i) -
        wtPayment B Θ v (S_rule v) i := by
  rw [← wtFloorPaymentRule_apply B Θ S_rule p_rule v i]
  refine deviationGainOn_eq_sub_wtPayment hD hEff hvcg
    (fun _ _ ↦ wtPayment_le_wtFloorPaymentRule B Θ S_rule p_rule _ i) fun ε hε ↦ ?_
  exact ⟨hp_eps_D ε hε, wtFloorPaymentRule_IR_eps hEff hi hvcg hp_ir_eps hε⟩

/-- **Theorem 4.3 — bid-domain form**: let $\mathcal{A} \subseteq
\mathbb{R}^N$ be upwards closed on winners, and let
$\vec{p}^* \in \mathsf{MR}_{\mathcal{A}}(\vec{p}^{\mathrm{WT}}(\vec{v}))$. For any payment rule
$\vec{p}_{\mathrm{rule}}$ implementing the efficient allocation $S_{\mathrm{rule}}$ with
$\vec{p}_{\mathrm{rule}}(\vec{v}) \in \mathcal{A}$ that is IR at $\vec{v}$ on winners and
non-negative and IR above WT on unilateral reports in a bid domain $D$ containing $v_i$ and
the $\varepsilon$-perturbed weakest-type bids, the WT-backed rule selecting $\vec{p}^*$ at
$\vec{v}$ minimizes $\sum_{i \in W} \delta_{i,D}^{\vec{p}}(\vec{v})$. -/
theorem minRevenueAbove_subset_argmin_sum_deviationGainOn
    {D : Set (Finset M → ℝ)}
    {B : N → Finset (Finset M)} (h0 : ∀ j : N, ∅ ∈ B j)
    {Θ : Set (N → Finset M → ℝ)}
    {S_rule : (N → Finset M → ℝ) → N → Finset M}
    (hEff : ∀ w, IsEfficientAllocation B w (S_rule w))
    {v : N → Finset M → ℝ}
    (hvcg : ∀ i ∈ winningBidders (S_rule v),
      vcgPayment B v (S_rule v) i ≤ wtPayment B Θ v (S_rule v) i)
    {calA : Set (N → ℝ)} (hUp : IsUpwardsClosedOnWinners v (S_rule v) calA)
    {p_star : N → ℝ}
    (hp_star : p_star ∈ minRevenueAbove v (S_rule v) calA
      (fun i ↦ wtPayment B Θ v (S_rule v) i))
    {p_rule : (N → Finset M → ℝ) → N → ℝ}
    (hp_calA : p_rule v ∈ calA)
    (hp_IR : ∀ i ∈ winningBidders (S_rule v), p_rule v i ≤ v i (S_rule v i))
    (hp_dom : ∀ i ∈ winningBidders (S_rule v), v i ∈ D ∧
      ∀ ε : ℝ, 0 < ε → weakestTypeEpsMisreport B Θ v (S_rule v) i ε ∈ D)
    (hp_nonneg : ∀ i ∈ winningBidders (S_rule v), ∀ v_hat ∈ D,
      v_hat ≠ v i → 0 ≤ p_rule (Function.update v i v_hat) i)
    (hp_IR_above : ∀ i ∈ winningBidders (S_rule v), ∀ v_hat ∈ D,
      i ∈ winningBidders (S_rule (Function.update v i v_hat)) →
      wtPayment B Θ (Function.update v i v_hat) (S_rule (Function.update v i v_hat)) i ≤
        v_hat (S_rule (Function.update v i v_hat) i) →
      p_rule (Function.update v i v_hat) i ≤
        v_hat (S_rule (Function.update v i v_hat) i)) :
    ∑ i ∈ winningBidders (S_rule v),
      deviationGainOn D S_rule (wtBackedPaymentRule B Θ S_rule v p_star) v i ≤
    ∑ i ∈ winningBidders (S_rule v),
      deviationGainOn D S_rule p_rule v i := by
  rw [mem_minRevenueAbove_iff, mem_irRegionAbove_iff] at hp_star
  let W := winningBidders (S_rule v)
  let p_star_rule := wtBackedPaymentRule B Θ S_rule v p_star
  let p'_rule := wtFloorPaymentRule B Θ S_rule p_rule
  have hp'_mem : p'_rule v ∈ irRegionAbove v (S_rule v) calA
      (fun i ↦ wtPayment B Θ v (S_rule v) i) := by
    rw [mem_irRegionAbove_iff]
    refine ⟨(isUpwardsClosedOnWinners_iff.mp hUp) (p_rule v) (p'_rule v) hp_calA
        fun i hi ↦ ?_, fun i hi ↦ ?_⟩
    · dsimp only [p'_rule]
      rw [wtFloorPaymentRule_apply]
      refine ⟨le_max_left _ _, max_le (hp_IR i hi) ?_⟩
      exact (hp_star.1.2 i hi).1.trans (hp_star.1.2 i hi).2
    · dsimp only [p'_rule]
      rw [wtFloorPaymentRule_apply]
      refine ⟨le_max_right _ _, max_le (hp_IR i hi) ?_⟩
      exact (hp_star.1.2 i hi).1.trans (hp_star.1.2 i hi).2
  have hrev_le : winnerRevenue (S_rule v) p_star ≤ winnerRevenue (S_rule v) (p'_rule v) :=
    hp_star.2 (p'_rule v) hp'_mem
  have hstar_term : ∀ i ∈ W,
      deviationGainOn D S_rule p_star_rule v i ≤ p_star i - wtPayment B Θ v (S_rule v) i := by
    intro i hi
    have hDne : D.Nonempty := ⟨v i, (hp_dom i hi).1⟩
    have hge_i : ∀ v_hat ∈ D,
        wtPayment B Θ (Function.update v i v_hat) (S_rule (Function.update v i v_hat)) i ≤
          p_star_rule (Function.update v i v_hat) i := by
      intro v_hat _
      dsimp only [p_star_rule]
      by_cases heq : Function.update v i v_hat = v
      · rw [heq, wtBackedPaymentRule_self]; exact (hp_star.1.2 i hi).1
      · rw [wtBackedPaymentRule_apply_of_ne B Θ S_rule heq]
    have hle := deviationGainOn_le_sub_wtPayment hDne hEff hge_i
    have hself : p_star_rule v i = p_star i :=
      congr_fun (wtBackedPaymentRule_self B Θ S_rule v p_star) i
    rwa [hself] at hle
  have hp'_term : ∀ i ∈ W,
      p'_rule v i - wtPayment B Θ v (S_rule v) i ≤ deviationGainOn D S_rule p_rule v i := by
    intro i hi
    have hDne : D.Nonempty := ⟨v i, (hp_dom i hi).1⟩
    have hbdd : BddAbove ((fun v_hat : Finset M → ℝ ↦
        reportingUtility S_rule p_rule v i (Function.update v i v_hat)) '' D) :=
      bddAbove_reportingUtilityOn_of_nonneg h0 hEff (hp_nonneg i hi)
    have hp_ir_eps : ∀ ε : ℝ, 0 < ε →
        let v_e := weakestTypeEpsMisreport B Θ v (S_rule v) i ε
        p_rule (Function.update v i v_e) i ≤ v_e (S_rule (Function.update v i v_e) i) := by
      intro ε hε
      have hsub := wtPayment_update_weakestTypeEpsMisreport_le hEff hi (hvcg i hi) hε
      exact hp_IR_above i hi _ ((hp_dom i hi).2 ε hε) hsub.1 hsub.2
    have hfloor_eq := deviationGainOn_wtFloorPaymentRule_eq hDne hEff hi (hvcg i hi)
      ((hp_dom i hi).2) hp_ir_eps
    have hfloor_le := deviationGainOn_wtFloorPaymentRule_le (Θ := Θ) hEff (hp_dom i hi).1 hbdd
    rw [← wtFloorPaymentRule_apply B Θ S_rule p_rule v i] at hfloor_eq
    exact hfloor_eq.symm.trans_le hfloor_le
  have hsum1 : ∑ i ∈ W, deviationGainOn D S_rule p_star_rule v i ≤
      winnerRevenue (S_rule v) p_star - ∑ i ∈ W, wtPayment B Θ v (S_rule v) i := by
    rw [winnerRevenue_def, ← Finset.sum_sub_distrib]
    exact Finset.sum_le_sum hstar_term
  have hsum2 : winnerRevenue (S_rule v) (p'_rule v) - ∑ i ∈ W, wtPayment B Θ v (S_rule v) i ≤
      ∑ i ∈ W, deviationGainOn D S_rule p_rule v i := by
    rw [winnerRevenue_def, ← Finset.sum_sub_distrib]
    exact Finset.sum_le_sum hp'_term
  linarith

/-- **Theorem 4.3 — unrestricted bid-domain form**:
for any $\vec{p}^* \in \mathsf{MR}_{\mathcal{A}}(\vec{p}^{\mathrm{WT}}(\vec{v}))$ on an
upwards-closed region $\mathcal{A}$, the WT-backed rule selecting $\vec{p}^*$ at $\vec{v}$
minimizes $\sum_{i \in W} \delta_i^{\vec{p}}(\vec{v})$. -/
theorem minRevenueAbove_subset_argmin_sum_deviationGain
    {B : N → Finset (Finset M)} (h0 : ∀ j : N, ∅ ∈ B j)
    {Θ : Set (N → Finset M → ℝ)}
    {S_rule : (N → Finset M → ℝ) → N → Finset M}
    (hEff : ∀ w, IsEfficientAllocation B w (S_rule w))
    {v : N → Finset M → ℝ}
    (hvcg : ∀ i ∈ winningBidders (S_rule v),
      vcgPayment B v (S_rule v) i ≤ wtPayment B Θ v (S_rule v) i)
    {calA : Set (N → ℝ)} (hUp : IsUpwardsClosedOnWinners v (S_rule v) calA)
    {p_star : N → ℝ}
    (hp_star : p_star ∈ minRevenueAbove v (S_rule v) calA
      (fun i ↦ wtPayment B Θ v (S_rule v) i))
    {p_rule : (N → Finset M → ℝ) → N → ℝ}
    (hp_calA : p_rule v ∈ calA)
    (hp_IR : ∀ i ∈ winningBidders (S_rule v), p_rule v i ≤ v i (S_rule v i))
    (hp_nonneg : ∀ i ∈ winningBidders (S_rule v), ∀ v_hat : Finset M → ℝ,
      v_hat ≠ v i → 0 ≤ p_rule (Function.update v i v_hat) i)
    (hp_IR_above : ∀ i ∈ winningBidders (S_rule v), ∀ v_hat : Finset M → ℝ,
      i ∈ winningBidders (S_rule (Function.update v i v_hat)) →
      wtPayment B Θ (Function.update v i v_hat) (S_rule (Function.update v i v_hat)) i ≤
        v_hat (S_rule (Function.update v i v_hat) i) →
      p_rule (Function.update v i v_hat) i ≤
        v_hat (S_rule (Function.update v i v_hat) i)) :
    ∑ i ∈ winningBidders (S_rule v),
      deviationGain S_rule (wtBackedPaymentRule B Θ S_rule v p_star) v i ≤
    ∑ i ∈ winningBidders (S_rule v),
      deviationGain S_rule p_rule v i := by
  simp_rw [deviationGain_def]
  exact minRevenueAbove_subset_argmin_sum_deviationGainOn (D := Set.univ) h0 hEff hvcg hUp
    hp_star hp_calA hp_IR (fun _ _ ↦ ⟨Set.mem_univ _, fun _ _ ↦ Set.mem_univ _⟩)
    (fun i hi v_hat _ hne ↦ hp_nonneg i hi v_hat hne)
    (fun i hi v_hat _ hw hwt ↦ hp_IR_above i hi v_hat hw hwt)

/-- **Corollary 4.4** on normalized non-negative bids: any price vector
$\vec{p}^* \in \mathsf{MRC}(\vec{p}^{\mathrm{WT}}(\vec{v}))$ minimizes $\sum_{i \in W}
\delta_{i, \mathbb{R}_{\ge 0}^{2^M}}^{\vec{p}}(\vec{v})$ over all `coreSelectingPaymentRules`. -/
theorem minRevenueCoreAbove_subset_argmin_sum_deviationGain
    {B : N → Finset (Finset M)} (h0 : ∀ j : N, ∅ ∈ B j)
    {Θ : Set (N → Finset M → ℝ)}
    {S_rule : (N → Finset M → ℝ) → N → Finset M}
    (hEff : ∀ w, IsEfficientAllocation B w (S_rule w))
    {v : N → Finset M → ℝ} (hv : IsNonnegValuationMap v)
    (hvcg : ∀ i ∈ winningBidders (S_rule v),
      vcgPayment B v (S_rule v) i ≤ wtPayment B Θ v (S_rule v) i)
    {p_star : N → ℝ}
    (hp_star : p_star ∈ minRevenueCoreAbove B v (S_rule v)
      (fun i ↦ wtPayment B Θ v (S_rule v) i))
    {p_rule : (N → Finset M → ℝ) → N → ℝ}
    (hp_rule : p_rule ∈ coreSelectingPaymentRules B Θ S_rule v) :
    ∑ i ∈ winningBidders (S_rule v),
      deviationGainOn (nonnegValuationSet M) S_rule
        (wtBackedPaymentRule B Θ S_rule v p_star) v i ≤
    ∑ i ∈ winningBidders (S_rule v),
      deviationGainOn (nonnegValuationSet M) S_rule p_rule v i := by
  rw [minRevenueCoreAbove_def] at hp_star
  refine minRevenueAbove_subset_argmin_sum_deviationGainOn h0 hEff hvcg
    (isUpwardsClosedOnWinners_corePolytope B v (S_rule v)) hp_star hp_rule.1
    (fun _ hi ↦ le_valuation_of_mem_corePolytope hp_rule.1 hi) ?_
    (fun i hi v_hat hv_hat _ ↦ (hp_rule.2 i hi v_hat hv_hat).1)
    (fun i hi v_hat hv_hat ↦ (hp_rule.2 i hi v_hat hv_hat).2)
  intro i hi
  have hwt_nn : 0 ≤ wtPayment B Θ v (S_rule v) i :=
    (vcgPayment_nonneg v (hEff v).mem_feasibleAllocations i).trans (hvcg i hi)
  refine ⟨mem_nonnegValuationSet_of_isNonnegValuationMap hv i, fun ε hε ↦ ?_⟩
  exact mem_nonnegValuationSet_iff.mpr
    (isNonnegValuation_weakestTypeEpsMisreport hi hwt_nn (le_of_lt hε))

/-- Direct Corollary 4.4 specialization to all global non-negative core-selecting rules
`IsGlobalCoreSelectingRule` (no local side conditions needed). -/
theorem minRevenueCoreAbove_subset_argmin_sum_deviationGain_of_isGlobalCoreSelectingRule
    {B : N → Finset (Finset M)} (h0 : ∀ j : N, ∅ ∈ B j)
    {Θ : Set (N → Finset M → ℝ)}
    {S_rule : (N → Finset M → ℝ) → N → Finset M}
    (hEff : ∀ w, IsEfficientAllocation B w (S_rule w))
    {v : N → Finset M → ℝ} (hv : IsNonnegValuationMap v)
    (hvcg : ∀ i ∈ winningBidders (S_rule v),
      vcgPayment B v (S_rule v) i ≤ wtPayment B Θ v (S_rule v) i)
    {p_star : N → ℝ}
    (hp_star : p_star ∈ minRevenueCoreAbove B v (S_rule v)
      (fun i ↦ wtPayment B Θ v (S_rule v) i))
    {p_rule : (N → Finset M → ℝ) → N → ℝ}
    (hp_global : IsGlobalCoreSelectingRule B S_rule p_rule) :
    ∑ i ∈ winningBidders (S_rule v),
      deviationGainOn (nonnegValuationSet M) S_rule
        (wtBackedPaymentRule B Θ S_rule v p_star) v i ≤
    ∑ i ∈ winningBidders (S_rule v),
      deviationGainOn (nonnegValuationSet M) S_rule p_rule v i :=
  minRevenueCoreAbove_subset_argmin_sum_deviationGain h0 hEff hv hvcg hp_star
    (mem_coreSelectingPaymentRules_of_isGlobalCoreSelectingRule hv hp_global)

/-- Unrestricted bid-domain version of Corollary 4.4. -/
theorem minRevenueCoreAbove_subset_argmin_sum_deviationGain_univ
    {B : N → Finset (Finset M)} (h0 : ∀ j : N, ∅ ∈ B j)
    {Θ : Set (N → Finset M → ℝ)}
    {S_rule : (N → Finset M → ℝ) → N → Finset M}
    (hEff : ∀ w, IsEfficientAllocation B w (S_rule w))
    {v : N → Finset M → ℝ}
    (hvcg : ∀ i ∈ winningBidders (S_rule v),
      vcgPayment B v (S_rule v) i ≤ wtPayment B Θ v (S_rule v) i)
    {p_star : N → ℝ}
    (hp_star : p_star ∈ minRevenueCoreAbove B v (S_rule v)
      (fun i ↦ wtPayment B Θ v (S_rule v) i))
    {p_rule : (N → Finset M → ℝ) → N → ℝ}
    (hp_core : p_rule v ∈ corePolytope B v (S_rule v))
    (hp_nonneg : ∀ i ∈ winningBidders (S_rule v), ∀ v_hat : Finset M → ℝ,
      v_hat ≠ v i → 0 ≤ p_rule (Function.update v i v_hat) i)
    (hp_IR_above : ∀ i ∈ winningBidders (S_rule v), ∀ v_hat : Finset M → ℝ,
      i ∈ winningBidders (S_rule (Function.update v i v_hat)) →
      wtPayment B Θ (Function.update v i v_hat) (S_rule (Function.update v i v_hat)) i ≤
        v_hat (S_rule (Function.update v i v_hat) i) →
      p_rule (Function.update v i v_hat) i ≤
        v_hat (S_rule (Function.update v i v_hat) i)) :
    ∑ i ∈ winningBidders (S_rule v),
      deviationGain S_rule (wtBackedPaymentRule B Θ S_rule v p_star) v i ≤
    ∑ i ∈ winningBidders (S_rule v),
      deviationGain S_rule p_rule v i := by
  rw [minRevenueCoreAbove_def] at hp_star
  exact minRevenueAbove_subset_argmin_sum_deviationGain h0 hEff hvcg
    (isUpwardsClosedOnWinners_corePolytope B v (S_rule v)) hp_star hp_core
    (fun _ hi ↦ le_valuation_of_mem_corePolytope hp_core hi) hp_nonneg hp_IR_above

/-- **Pareto efficiency (`Multiobjective.IsEfficient`)** of every
$\vec{p}^* \in \mathsf{MRC}(\vec{p}^{\mathrm{WT}}(\vec{v}))$ (Corollary 4.4, line 209):
among all `coreSelectingPaymentRules` (which includes every `IsGlobalCoreSelectingRule`), the
WT-backed rule selecting $\vec{p}^*$ at $\vec{v}$ is Pareto efficient for the winners' deviation
profile $\{\delta_{i, \mathbb{R}_{\ge 0}^{2^M}}^{\vec{p}}(\vec{v})\}_{i \in W}$. -/
theorem minRevenueCoreAbove_paretoOptimal
    {B : N → Finset (Finset M)} (h0 : ∀ j : N, ∅ ∈ B j)
    {Θ : Set (N → Finset M → ℝ)}
    {S_rule : (N → Finset M → ℝ) → N → Finset M}
    (hEff : ∀ w, IsEfficientAllocation B w (S_rule w))
    {v : N → Finset M → ℝ} (hv : IsNonnegValuationMap v)
    (hvcg : ∀ i ∈ winningBidders (S_rule v),
      vcgPayment B v (S_rule v) i ≤ wtPayment B Θ v (S_rule v) i)
    {p_star : N → ℝ}
    (hp_star : p_star ∈ minRevenueCoreAbove B v (S_rule v)
      (fun i ↦ wtPayment B Θ v (S_rule v) i)) :
    let W := winningBidders (S_rule v)
    Multiobjective.IsEfficient (coreSelectingPaymentRules B Θ S_rule v)
      (fun p_rule (i : W) ↦ deviationGainOn (nonnegValuationSet M) S_rule p_rule v i.1)
      (wtBackedPaymentRule B Θ S_rule v p_star) := by
  intro W
  have hp_star_ir : p_star ∈ irRegionAbove v (S_rule v) (corePolytope B v (S_rule v))
      (fun i ↦ wtPayment B Θ v (S_rule v) i) := by
    have h := hp_star
    rw [minRevenueCoreAbove_def, mem_minRevenueAbove_iff] at h
    exact h.1
  refine Multiobjective.isEfficient_of_isMinOn_weightedObj (w := fun _ : W ↦ (1 : ℝ))
    (wtBackedPaymentRule_mem_coreSelectingPaymentRules hEff hvcg hp_star_ir)
    (fun _ ↦ zero_lt_one) ?_
  rintro p_rule hp_rule
  simp only [Multiobjective.weightedObj_apply, one_mul, Finset.sum_coe_sort]
  exact minRevenueCoreAbove_subset_argmin_sum_deviationGain h0 hEff hv hvcg hp_star hp_rule

/-- Direct Pareto non-domination against every global non-negative core-selecting rule
`IsGlobalCoreSelectingRule`: no `p_rule` satisfying `IsGlobalCoreSelectingRule B S_rule p_rule`
Pareto-dominates `wtBackedPaymentRule B Θ S_rule v p_star` on winner deviation gains. -/
theorem minRevenueCoreAbove_paretoOptimal_globalRules
    {B : N → Finset (Finset M)} (h0 : ∀ j : N, ∅ ∈ B j)
    {Θ : Set (N → Finset M → ℝ)}
    {S_rule : (N → Finset M → ℝ) → N → Finset M}
    (hEff : ∀ w, IsEfficientAllocation B w (S_rule w))
    {v : N → Finset M → ℝ} (hv : IsNonnegValuationMap v)
    (hvcg : ∀ i ∈ winningBidders (S_rule v),
      vcgPayment B v (S_rule v) i ≤ wtPayment B Θ v (S_rule v) i)
    {p_star : N → ℝ}
    (hp_star : p_star ∈ minRevenueCoreAbove B v (S_rule v)
      (fun i ↦ wtPayment B Θ v (S_rule v) i))
    {p_rule : (N → Finset M → ℝ) → N → ℝ}
    (hp_global : IsGlobalCoreSelectingRule B S_rule p_rule) :
    ¬ (fun (i : winningBidders (S_rule v)) ↦
          deviationGainOn (nonnegValuationSet M) S_rule p_rule v i.1) <
      (fun (i : winningBidders (S_rule v)) ↦
          deviationGainOn (nonnegValuationSet M) S_rule
            (wtBackedPaymentRule B Θ S_rule v p_star) v i.1) :=
  (minRevenueCoreAbove_paretoOptimal h0 hEff hv hvcg hp_star).not_lt
    (mem_coreSelectingPaymentRules_of_isGlobalCoreSelectingRule hv hp_global)

/-- Recovery of Day–Raghavan (2007) and Day–Cramton (2010): when
$\bTheta = \bigtimes_{i \in N} \mathbb{R}_{\ge 0}^{2^M}$ is unrestricted,
$\mathsf{MRC}(\vec{p}^{\mathrm{WT}}(\vec{v})) = \mathsf{MRC}(\vec{p}^{\mathrm{VCG}}(\vec{v}))$. -/
theorem minRevenueCoreAbove_wtPayment_eq_minRevenueCore_of_unrestricted
    {B : N → Finset (Finset M)} (h0 : ∀ j : N, ∅ ∈ B j)
    {v : N → Finset M → ℝ} (hv : v ∈ unrestrictedTypeSpace N M)
    (S_star : N → Finset M) :
    minRevenueCoreAbove B v S_star
        (fun i ↦ wtPayment B (unrestrictedTypeSpace N M) v S_star i) =
      minRevenueCore B v S_star := by
  have hwt : (fun i ↦ wtPayment B (unrestrictedTypeSpace N M) v S_star i) =
      vcgPayment B v S_star := by
    ext i
    exact wtPayment_unrestrictedTypeSpace h0 hv S_star i
  rw [hwt, minRevenueCore_def]

end Theorem43AndCorollary44

/-! ### 2. Alternate core-selecting rules (Section 6.2, lines 486–495) -/

section AlternateRules

variable {N M : Type*} [Fintype N] [DecidableEq N] [DecidableEq M]

/-- Impossibility of uniform proportional core-burden sharing: when a winner $i_0 \in W$ has a
singleton projected type space $\Theta_{i_0}(\vec{v}_{-i_0}) = \{v_{i_0}\}$ so that
$p_{i_0}^{\mathrm{WT}}(\vec{v}) = v_{i_0}(S_{i_0}^*)$, individual rationality forces
$p_{i_0} = p_{i_0}^{\mathrm{WT}}(\vec{v})$ for every core price vector
$\vec{p} \in \mathsf{Core}(\vec{v})$. Consequently, whenever $v_{i_0}(S_{i_0}^*) > 0$ and the
total core burden $\sum_{j \in W} (p_j - p_j^{\mathrm{WT}}(\vec{v}))$ is strictly positive,
there exists no $\alpha > 0$ satisfying
$$\frac{p_i - p_i^{\mathrm{WT}}(\vec{v})}{\sum_{j \in W} (p_j - p_j^{\mathrm{WT}}(\vec{v}))} \ge
\alpha \cdot \frac{v_i(S_i^*)}{\sum_{j \in W} v_j(S_j^*)} \quad \forall i \in W.$$ -/
theorem not_exists_uniform_proportional_coreBurden
    {B : N → Finset (Finset M)} {Θ : Set (N → Finset M → ℝ)}
    {v : N → Finset M → ℝ} {S_star : N → Finset M}
    (hS : IsEfficientAllocation B v S_star)
    {i₀ : N} (hi₀ : i₀ ∈ winningBidders S_star)
    (hproj : projectedTypeSpace Θ v i₀ = {v i₀})
    (hv_pos : 0 < v i₀ (S_star i₀))
    {p : N → ℝ} (hp : p ∈ corePolytope B v S_star)
    (hwt_le : ∀ i ∈ winningBidders S_star, wtPayment B Θ v S_star i ≤ p i)
    (hburden_pos : 0 < ∑ j ∈ winningBidders S_star, (p j - wtPayment B Θ v S_star j)) :
    ¬ ∃ α : ℝ, 0 < α ∧ ∀ i ∈ winningBidders S_star,
      (p i - wtPayment B Θ v S_star i) /
        (∑ j ∈ winningBidders S_star, (p j - wtPayment B Θ v S_star j)) ≥
        α * (v i (S_star i) / (∑ j ∈ winningBidders S_star, v j (S_star j))) := by
  have hwt_eq : wtPayment B Θ v S_star i₀ = v i₀ (S_star i₀) := by
    rw [wtPayment_def, wtPivot_def, hproj, Set.image_singleton, csInf_singleton,
      update_eq_self, ← hS.allocationWelfare_eq,
      allocationWelfare_eq_add_allocationWelfareWithout i₀ v S_star, add_sub_cancel_right]
  have hp_eq : p i₀ = wtPayment B Θ v S_star i₀ :=
    le_antisymm (hwt_eq ▸ le_valuation_of_mem_corePolytope hp hi₀) (hwt_le i₀ hi₀)
  have hsum_v_pos : 0 < ∑ j ∈ winningBidders S_star, v j (S_star j) := by
    refine Finset.sum_pos' (fun j hj ↦ ?_) ⟨i₀, hi₀, hv_pos⟩
    have hj_core := le_valuation_of_mem_corePolytope hp hj
    exact (vcgPayment_nonneg v hS.mem_feasibleAllocations j).trans
      ((vcgPayment_le_of_mem_corePolytope hp hj).trans hj_core)
  rintro ⟨α, hα, hprop⟩
  have hmul_le := (le_div_iff₀ hburden_pos).mp (hprop i₀ hi₀)
  rw [hp_eq, sub_self] at hmul_le
  have hpos : 0 < α * (v i₀ (S_star i₀) / (∑ j ∈ winningBidders S_star, v j (S_star j))) *
      (∑ j ∈ winningBidders S_star, (p j - wtPayment B Θ v S_star j)) :=
    mul_pos (mul_pos hα (div_pos hv_pos hsum_v_pos)) hburden_pos
  linarith

private lemma sub_wtPayment_le_max_floor
    {B : N → Finset (Finset M)} (h0 : ∀ j : N, ∅ ∈ B j)
    {Θ : Set (N → Finset M → ℝ)}
    {S_rule : (N → Finset M → ℝ) → N → Finset M}
    (hEff : ∀ w, IsEfficientAllocation B w (S_rule w))
    {v : N → Finset M → ℝ} (hv : IsNonnegValuationMap v)
    {i : N} (hi : i ∈ winningBidders (S_rule v))
    (hvcg : vcgPayment B v (S_rule v) i ≤ wtPayment B Θ v (S_rule v) i)
    {p_rule : (N → Finset M → ℝ) → N → ℝ}
    (hp_rule : p_rule ∈ coreSelectingPaymentRules B Θ S_rule v) :
    max (p_rule v i) (wtPayment B Θ v (S_rule v) i) - wtPayment B Θ v (S_rule v) i ≤
      deviationGainOn (nonnegValuationSet M) S_rule p_rule v i := by
  have hwt_nn : 0 ≤ wtPayment B Θ v (S_rule v) i :=
    (vcgPayment_nonneg v (hEff v).mem_feasibleAllocations i).trans hvcg
  have hvi : v i ∈ nonnegValuationSet M := mem_nonnegValuationSet_of_isNonnegValuationMap hv i
  have hDne : (nonnegValuationSet M).Nonempty := ⟨v i, hvi⟩
  have hbdd : BddAbove ((fun v_hat : Finset M → ℝ ↦
      reportingUtility S_rule p_rule v i (Function.update v i v_hat)) '' nonnegValuationSet M) :=
    bddAbove_reportingUtilityOn_of_nonneg h0 hEff
      (fun v_hat hv_hat _ ↦ (hp_rule.2 i hi v_hat hv_hat).1)
  have hp_ir_eps : ∀ ε : ℝ, 0 < ε →
      let v_e := weakestTypeEpsMisreport B Θ v (S_rule v) i ε
      p_rule (Function.update v i v_e) i ≤ v_e (S_rule (Function.update v i v_e) i) := by
    intro ε hε
    let v_e := weakestTypeEpsMisreport B Θ v (S_rule v) i ε
    have hv_e_mem : v_e ∈ nonnegValuationSet M :=
      mem_nonnegValuationSet_iff.mpr
        (isNonnegValuation_weakestTypeEpsMisreport hi hwt_nn (le_of_lt hε))
    have hsub := wtPayment_update_weakestTypeEpsMisreport_le hEff hi hvcg hε
    exact (hp_rule.2 i hi v_e hv_e_mem).2 hsub.1 hsub.2
  have heq := deviationGainOn_wtFloorPaymentRule_eq hDne hEff hi hvcg
    (fun ε hε ↦ mem_nonnegValuationSet_iff.mpr
      (isNonnegValuation_weakestTypeEpsMisreport hi hwt_nn (le_of_lt hε)))
    hp_ir_eps
  exact heq.symm.trans_le (deviationGainOn_wtFloorPaymentRule_le hEff hvi hbdd)

private lemma wtBackedPaymentRule_deviationGainOn_eq
    {B : N → Finset (Finset M)} {Θ : Set (N → Finset M → ℝ)}
    {S_rule : (N → Finset M → ℝ) → N → Finset M}
    (hEff : ∀ w, IsEfficientAllocation B w (S_rule w))
    {v : N → Finset M → ℝ}
    (hvcg : ∀ i ∈ winningBidders (S_rule v),
      vcgPayment B v (S_rule v) i ≤ wtPayment B Θ v (S_rule v) i)
    {p_star : N → ℝ}
    (hp_star : p_star ∈ irRegionAbove v (S_rule v) (corePolytope B v (S_rule v))
      (fun i ↦ wtPayment B Θ v (S_rule v) i))
    {i : N} (hi : i ∈ winningBidders (S_rule v)) :
    deviationGainOn (nonnegValuationSet M) S_rule
        (wtBackedPaymentRule B Θ S_rule v p_star) v i =
      p_star i - wtPayment B Θ v (S_rule v) i := by
  have hstar_mem := wtBackedPaymentRule_mem_coreSelectingPaymentRules hEff hvcg hp_star
  rw [mem_irRegionAbove_iff] at hp_star
  have hge_i : ∀ v_hat ∈ nonnegValuationSet M,
      wtPayment B Θ (Function.update v i v_hat) (S_rule (Function.update v i v_hat)) i ≤
        wtBackedPaymentRule B Θ S_rule v p_star (Function.update v i v_hat) i := by
    intro v_hat _
    by_cases heq : Function.update v i v_hat = v
    · rw [heq, wtBackedPaymentRule_self]; exact (hp_star.2 i hi).1
    · rw [wtBackedPaymentRule_apply_of_ne B Θ S_rule heq]
  have hir_eps : ∀ ε : ℝ, 0 < ε →
      let v_e := weakestTypeEpsMisreport B Θ v (S_rule v) i ε
      wtBackedPaymentRule B Θ S_rule v p_star (Function.update v i v_e) i ≤
        v_e (S_rule (Function.update v i v_e) i) := by
    intro ε hε
    let v_e := weakestTypeEpsMisreport B Θ v (S_rule v) i ε
    have hwt_nn : 0 ≤ wtPayment B Θ v (S_rule v) i :=
      (vcgPayment_nonneg v (hEff v).mem_feasibleAllocations i).trans (hvcg i hi)
    have hv_e_mem : v_e ∈ nonnegValuationSet M :=
      mem_nonnegValuationSet_iff.mpr
        (isNonnegValuation_weakestTypeEpsMisreport hi hwt_nn (le_of_lt hε))
    have hsub := wtPayment_update_weakestTypeEpsMisreport_le hEff hi (hvcg i hi) hε
    exact (hstar_mem.2 i hi v_e hv_e_mem).2 hsub.1 hsub.2
  have heq := deviationGainOn_nonnegValuationSet_eq_sub_wtPayment hEff hi (hvcg i hi)
    hge_i hir_eps
  have hself : wtBackedPaymentRule B Θ S_rule v p_star v i = p_star i :=
    congr_fun (wtBackedPaymentRule_self B Θ S_rule v p_star) i
  rwa [hself] at heq

private lemma wtFloor_mem_irRegionAbove_corePolytope
    {B : N → Finset (Finset M)} {Θ : Set (N → Finset M → ℝ)}
    {S_rule : (N → Finset M → ℝ) → N → Finset M}
    {v : N → Finset M → ℝ}
    {p_star : N → ℝ}
    (hp_star : p_star ∈ irRegionAbove v (S_rule v) (corePolytope B v (S_rule v))
      (fun i ↦ wtPayment B Θ v (S_rule v) i))
    {p_rule : (N → Finset M → ℝ) → N → ℝ}
    (hp_core : p_rule v ∈ corePolytope B v (S_rule v)) :
    (fun i ↦ max (p_rule v i) (wtPayment B Θ v (S_rule v) i)) ∈
      irRegionAbove v (S_rule v) (corePolytope B v (S_rule v))
        (fun i ↦ wtPayment B Θ v (S_rule v) i) := by
  have hp_star_ir := mem_irRegionAbove_iff.mp hp_star
  rw [mem_irRegionAbove_iff]
  refine ⟨(isUpwardsClosedOnWinners_iff.mp (isUpwardsClosedOnWinners_corePolytope B v (S_rule v)))
      (p_rule v) _ hp_core fun i hi ↦ ?_, fun i hi ↦ ?_⟩
  · refine ⟨le_max_left _ _, max_le (le_valuation_of_mem_corePolytope hp_core hi) ?_⟩
    exact (hp_star_ir.2 i hi).1.trans (hp_star_ir.2 i hi).2
  · refine ⟨le_max_right _ _, max_le (le_valuation_of_mem_corePolytope hp_core hi) ?_⟩
    exact (hp_star_ir.2 i hi).1.trans (hp_star_ir.2 i hi).2

/-- Any price vector $\vec{p}^* \in \mathsf{Core}(\vec{v})$ with $\vec{p}^* \ge
\vec{p}^{\mathrm{WT}}(\vec{v})$ minimizing the worst-case winner deviation
$\max_{i \in W} \delta_i^{\vec{p}}(\vec{v})$ (equivalently
$\max_{i \in W} (p_i - p_i^{\mathrm{WT}}(\vec{v}))$) is weakly Pareto efficient
(`Multiobjective.IsWeaklyEfficient`) for the winners' deviation profile over core-selecting
payment rules. -/
theorem minimaxDeviation_weaklyParetoOptimal
    {B : N → Finset (Finset M)} (h0 : ∀ j : N, ∅ ∈ B j)
    {Θ : Set (N → Finset M → ℝ)}
    {S_rule : (N → Finset M → ℝ) → N → Finset M}
    (hEff : ∀ w, IsEfficientAllocation B w (S_rule w))
    {v : N → Finset M → ℝ} (hv : IsNonnegValuationMap v)
    (hW_ne : (winningBidders (S_rule v)).Nonempty)
    (hvcg : ∀ i ∈ winningBidders (S_rule v),
      vcgPayment B v (S_rule v) i ≤ wtPayment B Θ v (S_rule v) i)
    {p_star : N → ℝ}
    (hp_star : p_star ∈ irRegionAbove v (S_rule v) (corePolytope B v (S_rule v))
      (fun i ↦ wtPayment B Θ v (S_rule v) i))
    (hminimax : ∀ q ∈ irRegionAbove v (S_rule v) (corePolytope B v (S_rule v))
        (fun i ↦ wtPayment B Θ v (S_rule v) i),
      (winningBidders (S_rule v)).sup' hW_ne
        (fun i ↦ p_star i - wtPayment B Θ v (S_rule v) i) ≤
      (winningBidders (S_rule v)).sup' hW_ne
        (fun i ↦ q i - wtPayment B Θ v (S_rule v) i)) :
    let W := winningBidders (S_rule v)
    Multiobjective.IsWeaklyEfficient (coreSelectingPaymentRules B Θ S_rule v)
      (fun p_rule (i : W) ↦ deviationGainOn (nonnegValuationSet M) S_rule p_rule v i.1)
      (wtBackedPaymentRule B Θ S_rule v p_star) := by
  intro W
  have hstar_mem := wtBackedPaymentRule_mem_coreSelectingPaymentRules hEff hvcg hp_star
  rw [Multiobjective.isWeaklyEfficient_iff]
  refine ⟨hstar_mem, ?_⟩
  rintro p_rule hp_rule hdom
  rw [Multiobjective.stronglyDominates_iff] at hdom
  let p' : N → ℝ := fun i ↦ max (p_rule v i) (wtPayment B Θ v (S_rule v) i)
  have hp'_mem : p' ∈ irRegionAbove v (S_rule v) (corePolytope B v (S_rule v))
      (fun i ↦ wtPayment B Θ v (S_rule v) i) :=
    wtFloor_mem_irRegionAbove_corePolytope hp_star hp_rule.1
  have hp'_lt : ∀ i ∈ W,
      p' i - wtPayment B Θ v (S_rule v) i <
        p_star i - wtPayment B Θ v (S_rule v) i := by
    intro i hi
    have hlt_i : deviationGainOn (nonnegValuationSet M) S_rule p_rule v i <
        deviationGainOn (nonnegValuationSet M) S_rule
          (wtBackedPaymentRule B Θ S_rule v p_star) v i :=
      hdom ⟨i, hi⟩
    rw [wtBackedPaymentRule_deviationGainOn_eq hEff hvcg hp_star hi] at hlt_i
    exact (sub_wtPayment_le_max_floor h0 hEff hv hi (hvcg i hi) hp_rule).trans_lt hlt_i
  have hsup_lt :
      W.sup' hW_ne (fun i ↦ p' i - wtPayment B Θ v (S_rule v) i) <
      W.sup' hW_ne (fun i ↦ p_star i - wtPayment B Θ v (S_rule v) i) := by
    rw [Finset.sup'_lt_iff]
    intro i hi
    exact (hp'_lt i hi).trans_le (Finset.le_sup'
      (fun j ↦ p_star j - wtPayment B Θ v (S_rule v) j) hi)
  exact not_lt_of_ge (hminimax p' hp'_mem) hsup_lt

/-- If $\vec{p}^* \in \mathsf{Core}(\vec{v}) \cap \{\vec{p} \ge \vec{p}^{\mathrm{WT}}\}$ is the
unique minimizer on $W$ of $\max_{i \in W} (p_i - p_i^{\mathrm{WT}}(\vec{v}))$, then it is
strictly Pareto efficient (`Multiobjective.IsEfficient`) for the winners' deviation profile. -/
theorem minimaxDeviation_isEfficient_of_unique
    {B : N → Finset (Finset M)} (h0 : ∀ j : N, ∅ ∈ B j)
    {Θ : Set (N → Finset M → ℝ)}
    {S_rule : (N → Finset M → ℝ) → N → Finset M}
    (hEff : ∀ w, IsEfficientAllocation B w (S_rule w))
    {v : N → Finset M → ℝ} (hv : IsNonnegValuationMap v)
    (hW_ne : (winningBidders (S_rule v)).Nonempty)
    (hvcg : ∀ i ∈ winningBidders (S_rule v),
      vcgPayment B v (S_rule v) i ≤ wtPayment B Θ v (S_rule v) i)
    {p_star : N → ℝ}
    (hp_star : p_star ∈ irRegionAbove v (S_rule v) (corePolytope B v (S_rule v))
      (fun i ↦ wtPayment B Θ v (S_rule v) i))
    (hminimax_uniq : ∀ q ∈ irRegionAbove v (S_rule v) (corePolytope B v (S_rule v))
        (fun i ↦ wtPayment B Θ v (S_rule v) i),
      (winningBidders (S_rule v)).sup' hW_ne
          (fun i ↦ q i - wtPayment B Θ v (S_rule v) i) ≤
        (winningBidders (S_rule v)).sup' hW_ne
          (fun i ↦ p_star i - wtPayment B Θ v (S_rule v) i) →
      ∀ i ∈ winningBidders (S_rule v), q i = p_star i) :
    let W := winningBidders (S_rule v)
    Multiobjective.IsEfficient (coreSelectingPaymentRules B Θ S_rule v)
      (fun p_rule (i : W) ↦ deviationGainOn (nonnegValuationSet M) S_rule p_rule v i.1)
      (wtBackedPaymentRule B Θ S_rule v p_star) := by
  intro W
  have hstar_mem := wtBackedPaymentRule_mem_coreSelectingPaymentRules hEff hvcg hp_star
  rw [Multiobjective.isEfficient_iff_eq_of_le]
  refine ⟨hstar_mem, ?_⟩
  rintro p_rule hp_rule hle
  ext ⟨i, hi⟩
  let p' : N → ℝ := fun j ↦ max (p_rule v j) (wtPayment B Θ v (S_rule v) j)
  have hp'_mem : p' ∈ irRegionAbove v (S_rule v) (corePolytope B v (S_rule v))
      (fun j ↦ wtPayment B Θ v (S_rule v) j) :=
    wtFloor_mem_irRegionAbove_corePolytope hp_star hp_rule.1
  have hp'_le : ∀ j ∈ W,
      p' j - wtPayment B Θ v (S_rule v) j ≤
        p_star j - wtPayment B Θ v (S_rule v) j := by
    intro j hj
    have hle_j : deviationGainOn (nonnegValuationSet M) S_rule p_rule v j ≤
        deviationGainOn (nonnegValuationSet M) S_rule
          (wtBackedPaymentRule B Θ S_rule v p_star) v j :=
      hle ⟨j, hj⟩
    rw [wtBackedPaymentRule_deviationGainOn_eq hEff hvcg hp_star hj] at hle_j
    exact (sub_wtPayment_le_max_floor h0 hEff hv hj (hvcg j hj) hp_rule).trans hle_j
  have hsup_le :
      W.sup' hW_ne (fun j ↦ p' j - wtPayment B Θ v (S_rule v) j) ≤
      W.sup' hW_ne (fun j ↦ p_star j - wtPayment B Θ v (S_rule v) j) := by
    rw [Finset.sup'_le_iff]
    intro j hj
    exact (hp'_le j hj).trans (Finset.le_sup'
      (fun k ↦ p_star k - wtPayment B Θ v (S_rule v) k) hj)
  have hp'_eq_star : p' i = p_star i := hminimax_uniq p' hp'_mem hsup_le i hi
  have hdev_le : deviationGainOn (nonnegValuationSet M) S_rule p_rule v i ≤
      p_star i - wtPayment B Θ v (S_rule v) i := by
    have hle_i : deviationGainOn (nonnegValuationSet M) S_rule p_rule v i ≤
        deviationGainOn (nonnegValuationSet M) S_rule
          (wtBackedPaymentRule B Θ S_rule v p_star) v i := hle ⟨i, hi⟩
    rwa [wtBackedPaymentRule_deviationGainOn_eq hEff hvcg hp_star hi] at hle_i
  have hdev_ge : p_star i - wtPayment B Θ v (S_rule v) i ≤
      deviationGainOn (nonnegValuationSet M) S_rule p_rule v i := by
    rw [← hp'_eq_star]
    exact sub_wtPayment_le_max_floor h0 hEff hv hi (hvcg i hi) hp_rule
  rw [wtBackedPaymentRule_deviationGainOn_eq hEff hvcg hp_star hi]
  exact le_antisymm hdev_le hdev_ge

end AlternateRules

end Papers.arxiv_2505_13680

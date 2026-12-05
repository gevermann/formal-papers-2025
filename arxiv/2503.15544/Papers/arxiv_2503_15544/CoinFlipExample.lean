module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adam Bjorndahl, "A Logic of Uncertain
   Interpretation", arXiv:2503.15544, https://arxiv.org/abs/2503.15544. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_15544.DempsterShafer
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.Tactic.NormNum

/-!
# Running Coin-Flip Example, Counterexamples, and Non-Vacuity Witnesses

This module formalizes the 6-state coin-flip running example from Sections 2.2, 2.3, 3.1, and 3.2
of Adam Bjorndahl, *"A Logic of Uncertain Interpretation"* (`arXiv:2503.15544`), including:

- the initial incoherent valuation `p` and its coherent refinement `p̄` (`main.tex:190-220`),
- comparison of the material conditional `p̄ → h` and meaning entailment `p̄ ⇒ h`
  (`main.tex:233-244`),
- priors `π` (Table 1) and `π'` (Table 3) together with their Bayesian posteriors (Tables 2 and 4,
  `main.tex:264-318`),
- evidentially supported beliefs `Bel^π_{p̄}(⟦h⟧) = 3/5`, `Bel^π_{p̄}(⟦a⟧) = 0`,
  `Bel^{π'}_{p̄}(⟦h⟧) = 1` (demonstrating non-factiveness), and `Bel^{π'}_{p̄}(⟦a⟧) = 0`
  (demonstrating the maximal gap `1` below conditional probability, `main.tex:364-378`),
- explicit counterexamples (`counterexample_prop_3_1_b_neg_coherent` and
  `counterexample_prop_3_1_b_incoherent_atom`) showing that `Bel^π_ψ(⟦ψ⟧) = 1` in Proposition 3.1(b)
  (`main.tex:355-356`) fails without coherence of `ψ` even when every atomic valuation is coherent
  and the prior `π` has full support, and
- an unconditional joint non-vacuity witness (`nonvacuity_main_theorems`) for the main theorems.
-/

public section

namespace Papers.arxiv_2503_15544

open Cslib.Logic.PL MeasureTheory ProbabilityTheory

/-- Outcome of the coin flip (`main.tex:192`). -/
inductive Coin : Type
  /-- The coin landed heads (`H`). -/
  | heads
  /-- The coin landed tails (`T`). -/
  | tails
  deriving DecidableEq

/-- Friend's reporting disposition (`main.tex:192`). -/
inductive Disposition : Type
  /-- Reports the coin outcome accurately (`accurate`). -/
  | accurate
  /-- Always says "Heads" regardless of the coin (`sayheads`). -/
  | sayheads
  /-- Always says "Tails" regardless of the coin (`saytails`). -/
  | saytails
  deriving DecidableEq

/-- Primitive propositions in the coin-flip scenario. -/
inductive CoinAtom : Type
  /-- Initial (incoherent) report "Heads" (`p`). -/
  | p
  /-- Coherent refinement of the report "Heads" (`p̄`). -/
  | pBar
  /-- Unambiguous statement that the coin landed heads (`h`). -/
  | h
  /-- Unambiguous statement that the friend is accurate (`a`). -/
  | a
  deriving DecidableEq

instance : Fintype Coin where
  elems := {.heads, .tails}
  complete c := by cases c <;> simp

instance : Fintype Disposition where
  elems := {.accurate, .sayheads, .saytails}
  complete d := by cases d <;> simp

instance : MeasurableSpace Coin := ⊤

instance : DiscreteMeasurableSpace Coin := ⟨fun _ ↦ trivial⟩

instance : MeasurableSpace Disposition := ⊤

instance : DiscreteMeasurableSpace Disposition := ⟨fun _ ↦ trivial⟩

/-- The six-world state space `X = {H, T} × {accurate, sayheads, saytails}` (`main.tex:193`). -/
abbrev CoinState : Type := Coin × Disposition

/-- The event `P = {(H, accurate), (H, sayheads), (T, sayheads)}` where the friend says "Heads"
(`main.tex:196`). -/
def eventP : Set CoinState :=
  {(.heads, .accurate), (.heads, .sayheads), (.tails, .sayheads)}

/-- The event `{(H, accurate), (H, sayheads), (H, saytails)}` that the coin landed heads
(`main.tex:203, 233`). -/
def eventH : Set CoinState :=
  {(.heads, .accurate), (.heads, .sayheads), (.heads, .saytails)}

/-- The event `{(H, accurate), (T, accurate)}` that the friend is accurate (`main.tex:368`). -/
def eventA : Set CoinState :=
  {(.heads, .accurate), (.tails, .accurate)}

/-- Initial variable valuation `p` for the friend's report "Heads" (`main.tex:201-206`). -/
def coinP : CoinState → Set CoinState
  | (_, .accurate) => eventH
  | (_, .sayheads) => Set.univ
  | (_, .saytails) => ∅

/-- Coherent variable valuation `p̄` for the friend's report "Heads" (`main.tex:213-218`). -/
def coinPBar : CoinState → Set CoinState
  | (_, .accurate) => {(.heads, .accurate), (.heads, .sayheads)}
  | (_, .sayheads) => eventP
  | (_, .saytails) => ∅

/-- Variable valuation assignment for the coin-flip language (`coinVal .p = coinP`,
`coinVal .pBar = coinPBar`, and constant `h`, `a`). -/
def coinVal : CoinAtom → CoinState → Set CoinState
  | .p => coinP
  | .pBar => coinPBar
  | .h => Function.const CoinState eventH
  | .a => Function.const CoinState eventA

/-- Variant valuation assignment in which every primitive proposition is coherent. -/
def coherentCoinVal : CoinAtom → CoinState → Set CoinState
  | .p => coinPBar
  | .pBar => coinPBar
  | .h => Function.const CoinState eventH
  | .a => Function.const CoinState eventA

/-- `⟦p⟧ = P` (`main.tex:209`). -/
theorem truthSet_coinP : truthSet coinP = eventP := by
  ext ⟨c, d⟩
  cases c <;> cases d <;> simp [mem_truthSet_iff, coinP, eventP, eventH]

/-- `p` is not coherent, since `(H, saytails) ∈ p(H, accurate)` yet `(H, saytails) ∉ ⟦p⟧`
(`main.tex:211`). -/
theorem not_isCoherent_coinP : ¬ IsCoherent coinP := by
  intro h
  have hmem : (.heads, .saytails) ∈ coinP (.heads, .accurate) := by
    simp [coinP, eventH]
  have hself : (.heads, .saytails) ∈ truthSet coinP :=
    h.subset_truthSet (.heads, .accurate) hmem
  rw [mem_truthSet_iff] at hself
  simp [coinP] at hself

/-- Coherification transforms `coinP` into `coinPBar` (`main.tex:213-218`). -/
theorem coherify_coinP_eq_coinPBar : coherify coinP = coinPBar := by
  ext ⟨c, d⟩ ⟨c', d'⟩
  rw [mem_coherify_iff]
  cases c <;> cases d <;> cases c' <;> cases d' <;>
    simp [coinP, coinPBar, eventP, eventH]

/-- `coinPBar` is coherent (`main.tex:211-220`). -/
theorem isCoherent_coinPBar : IsCoherent coinPBar := by
  rw [← coherify_coinP_eq_coinPBar]
  exact isCoherent_coherify coinP

/-- `⟦p̄⟧ = P` (`main.tex:211-220`). -/
theorem truthSet_coinPBar : truthSet coinPBar = eventP := by
  rw [← coherify_coinP_eq_coinPBar, truthSet_coherify, truthSet_coinP]

/-- Every primitive proposition under `coherentCoinVal` is coherent. -/
theorem isCoherent_coherentCoinVal (q : CoinAtom) : IsCoherent (coherentCoinVal q) := by
  cases q with
  | p => exact isCoherent_coinPBar
  | pBar => exact isCoherent_coinPBar
  | h => exact isCoherent_const eventH
  | a => exact isCoherent_const eventA

/-- Material conditional truth set `⟦p̄ → h⟧ = X \ {(T, sayheads)}` (`main.tex:237-238`). -/
theorem truthSet_pBar_imp_h :
    truthSet (eval coinVal ((Proposition.atom CoinAtom.pBar).imp (Proposition.atom CoinAtom.h))) =
      ({(.tails, .sayheads)} : Set CoinState)ᶜ := by
  rw [truthSet_eval_imp]
  have hp : truthSet (eval coinVal (Proposition.atom CoinAtom.pBar)) = eventP := by
    have : eval coinVal (Proposition.atom CoinAtom.pBar) = coinPBar := by
      ext s
      rw [eval_atom]
      rfl
    rw [this, truthSet_coinPBar]
  have hh : truthSet (eval coinVal (Proposition.atom CoinAtom.h)) = eventH := by
    have : eval coinVal (Proposition.atom CoinAtom.h) = Function.const CoinState eventH := by
      ext s
      rw [eval_atom]
      rfl
    rw [this, truthSet_const]
  rw [hp, hh]
  ext ⟨c, d⟩
  cases c <;> cases d <;> simp [eventP, eventH]

/-- Meaning entailment truth set `⟦p̄ ⇒ h⟧ = {(x, y) | y ≠ sayheads}` (`main.tex:240`). -/
theorem meaningEntails_pBar_h :
    meaningEntails coinPBar (Function.const CoinState eventH) =
      {s : CoinState | s.2 ≠ .sayheads} := by
  ext ⟨c, d⟩
  cases d with
  | accurate =>
    simp only [mem_meaningEntails_iff, coinPBar, Function.const_apply, Set.mem_ofPred_eq, ne_eq,
      reduceCtorEq, not_false_eq_true, iff_true]
    intro s hs
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hs
    rcases hs with rfl | rfl <;> simp [eventH]
  | sayheads =>
    simp only [mem_meaningEntails_iff, coinPBar, Function.const_apply, Set.mem_ofPred_eq, ne_eq,
      not_true_eq_false, iff_false]
    intro hsub
    have hmem : (.tails, .sayheads) ∈ eventH := hsub (by simp [eventP])
    simp [eventH] at hmem
  | saytails =>
    simp [mem_meaningEntails_iff, coinPBar]

/-- Worlds where `p̄` and `p̄ → h` both hold: `{(H, accurate), (H, sayheads)}` (`main.tex:241`). -/
theorem inter_truthSet_pBar_imp_h :
    truthSet coinPBar ∩
      truthSet (eval coinVal ((Proposition.atom CoinAtom.pBar).imp (Proposition.atom CoinAtom.h))) =
      {(.heads, .accurate), (.heads, .sayheads)} := by
  rw [truthSet_coinPBar, truthSet_pBar_imp_h]
  ext ⟨c, d⟩
  cases c <;> cases d <;> simp [eventP]

/-- Worlds where `p̄` and `p̄ ⇒ h` both hold: `{(H, accurate)}` (`main.tex:243`). -/
theorem inter_truthSet_pBar_meaningEntails_h :
    truthSet coinPBar ∩ meaningEntails coinPBar (Function.const CoinState eventH) =
      {(.heads, .accurate)} := by
  rw [truthSet_coinPBar, meaningEntails_pBar_h]
  ext ⟨c, d⟩
  cases c <;> cases d <;> simp [eventP]

private theorem sum_coinState_eq {M : Type*} [AddCommMonoid M] (f : CoinState → M) :
    ∑ s : CoinState, f s =
      f (.heads, .accurate) + f (.heads, .sayheads) + f (.heads, .saytails) +
      f (.tails, .accurate) + f (.tails, .sayheads) + f (.tails, .saytails) := by
  rw [Fintype.sum_prod_type]
  have hc : (Finset.univ : Finset Coin) = {.heads, .tails} := rfl
  have hd : (Finset.univ : Finset Disposition) = {.accurate, .sayheads, .saytails} := rfl
  simp only [hc, hd, Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, reduceCtorEq,
    or_self, not_false_eq_true, Finset.sum_singleton, add_assoc]

/-- Point mass function of the prior `π` in Table 1 (`main.tex:267-273`). -/
noncomputable def priorPiWeight : CoinState → ENNReal
  | (_, .accurate) => 3 / 10
  | (_, .sayheads) => 1 / 10
  | (_, .saytails) => 1 / 10

private theorem sum_priorPiWeight : ∑ s : CoinState, priorPiWeight s = 1 := by
  rw [sum_coinState_eq]
  simp only [priorPiWeight]
  have h10 : (10 : ENNReal) ≠ 0 := by norm_num
  have h10top : (10 : ENNReal) ≠ ⊤ := ENNReal.natCast_ne_top 10
  rw [← ENNReal.add_div, ← ENNReal.add_div, ← ENNReal.add_div, ← ENNReal.add_div,
    ← ENNReal.add_div]
  norm_num
  exact ENNReal.div_self h10 h10top

/-- The prior probability measure `π` from Table 1 (`main.tex:267-273`). -/
noncomputable def priorPi : Measure CoinState :=
  Measure.sum fun s : CoinState ↦ priorPiWeight s • Measure.dirac s

instance : IsProbabilityMeasure priorPi := by
  constructor
  unfold priorPi
  rw [Measure.sum_apply _ MeasurableSet.univ, tsum_fintype]
  simp only [smul_apply, Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ,
    Pi.one_apply, smul_eq_mul, mul_one]
  exact sum_priorPiWeight

/-- Point mass function of the prior `π'` in Table 3 (`main.tex:296-302`). -/
noncomputable def priorPi'Weight : CoinState → ENNReal
  | (_, .accurate) => 1 / 2
  | (_, .sayheads) => 0
  | (_, .saytails) => 0

private theorem sum_priorPi'Weight : ∑ s : CoinState, priorPi'Weight s = 1 := by
  rw [sum_coinState_eq]
  simp [priorPi'Weight, ENNReal.inv_two_add_inv_two]

/-- The prior probability measure `π'` from Table 3 (`main.tex:296-302`). -/
noncomputable def priorPi' : Measure CoinState :=
  Measure.sum fun s : CoinState ↦ priorPi'Weight s • Measure.dirac s

instance : IsProbabilityMeasure priorPi' := by
  constructor
  unfold priorPi'
  rw [Measure.sum_apply _ MeasurableSet.univ, tsum_fintype]
  simp only [smul_apply, Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ,
    Pi.one_apply, smul_eq_mul, mul_one]
  exact sum_priorPi'Weight

private theorem priorPi_singleton_eq (s : CoinState) : priorPi {s} = priorPiWeight s := by
  unfold priorPi
  rw [Measure.sum_apply _ MeasurableSet.of_discrete, tsum_fintype]
  simp [Measure.dirac_apply' _ MeasurableSet.of_discrete, Set.indicator]

private theorem priorPi'_singleton_eq (s : CoinState) : priorPi' {s} = priorPi'Weight s := by
  unfold priorPi'
  rw [Measure.sum_apply _ MeasurableSet.of_discrete, tsum_fintype]
  simp [Measure.dirac_apply' _ MeasurableSet.of_discrete, Set.indicator]

/-- Every world in `CoinState` has strictly positive probability under `priorPi` (Table 1). -/
theorem priorPi_singleton_pos (s : CoinState) : 0 < priorPi {s} := by
  rw [priorPi_singleton_eq]
  rcases s with ⟨c, d⟩
  cases d <;> simp [priorPiWeight, ENNReal.div_pos_iff]

/-- Real singleton probabilities of `priorPi` (Table 1, `main.tex:267-273`). -/
theorem priorPi_real_singleton (s : CoinState) :
    priorPi.real {s} =
      match s.2 with
      | .accurate => 3 / 10
      | .sayheads => 1 / 10
      | .saytails => 1 / 10 := by
  unfold Measure.real
  rw [priorPi_singleton_eq]
  rcases s with ⟨c, d⟩
  cases d <;> simp [priorPiWeight, ENNReal.toReal_div]

/-- Real singleton probabilities of `priorPi'` (Table 3, `main.tex:296-302`). -/
theorem priorPi'_real_singleton (s : CoinState) :
    priorPi'.real {s} =
      match s.2 with
      | .accurate => 1 / 2
      | .sayheads => 0
      | .saytails => 0 := by
  unfold Measure.real
  rw [priorPi'_singleton_eq]
  rcases s with ⟨c, d⟩
  cases d <;> simp [priorPi'Weight]

private theorem measureReal_eq_sum_coinState (μ : Measure CoinState) [IsFiniteMeasure μ]
    (A : Set CoinState) :
    μ.real A = ∑ s : CoinState, A.indicator (fun t ↦ μ.real {t}) s := by
  classical
  let F : Finset CoinState := Finset.univ.filter (· ∈ A)
  have hA : A = ↑F := by
    ext s
    simp [F]
  rw [hA, ← sum_measureReal_singleton F]
  simp only [F, Finset.sum_filter]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  by_cases hs : s ∈ A <;> simp [Set.indicator, hs]

private theorem priorPi_real_eventP : priorPi.real eventP = 1 / 2 := by
  rw [measureReal_eq_sum_coinState, sum_coinState_eq]
  simp [Set.indicator, eventP, priorPi_real_singleton]
  norm_num

private theorem priorPi'_real_eventP : priorPi'.real eventP = 1 / 2 := by
  rw [measureReal_eq_sum_coinState, sum_coinState_eq]
  simp [Set.indicator, eventP, priorPi'_real_singleton]

/-- `π(⟦p̄⟧) ≠ 0`. -/
theorem priorPi_truthSet_coinPBar_ne_zero : priorPi (truthSet coinPBar) ≠ 0 := by
  rw [← measureReal_ne_zero_iff (measure_ne_top priorPi _), truthSet_coinPBar, priorPi_real_eventP]
  norm_num

/-- `π'(⟦p̄⟧) ≠ 0`. -/
theorem priorPi'_truthSet_coinPBar_ne_zero : priorPi' (truthSet coinPBar) ≠ 0 := by
  rw [← measureReal_ne_zero_iff (measure_ne_top priorPi' _), truthSet_coinPBar,
    priorPi'_real_eventP]
  norm_num

/-- Posterior `π(· | ⟦p̄⟧)` from Table 2 (`main.tex:282-290`). -/
theorem condProb_priorPi_pBar_singleton (s : CoinState) :
    condProb priorPi {s} (truthSet coinPBar) =
      match s with
      | (.heads, .accurate) => 3 / 5
      | (.heads, .sayheads) => 1 / 5
      | (.tails, .sayheads) => 1 / 5
      | _ => 0 := by
  rw [condProb_eq_div, truthSet_coinPBar, priorPi_real_eventP]
  rcases s with ⟨c, d⟩
  cases c <;> cases d
  · rw [Set.inter_eq_right.mpr (by simp [eventP]), priorPi_real_singleton]
    norm_num
  · rw [Set.inter_eq_right.mpr (by simp [eventP]), priorPi_real_singleton]
    norm_num
  · rw [show eventP ∩ {(.heads, .saytails)} = ∅ by
      ext ⟨x, y⟩; cases x <;> cases y <;> simp [eventP]]
    simp
  · rw [show eventP ∩ {(.tails, .accurate)} = ∅ by
      ext ⟨x, y⟩; cases x <;> cases y <;> simp [eventP]]
    simp
  · rw [Set.inter_eq_right.mpr (by simp [eventP]), priorPi_real_singleton]
    norm_num
  · rw [show eventP ∩ {(.tails, .saytails)} = ∅ by
      ext ⟨x, y⟩; cases x <;> cases y <;> simp [eventP]]
    simp

/-- Posterior `π'(· | ⟦p̄⟧)` from Table 4 (`main.tex:309-317`). -/
theorem condProb_priorPi'_pBar_singleton (s : CoinState) :
    condProb priorPi' {s} (truthSet coinPBar) =
      if s = (.heads, .accurate) then 1 else 0 := by
  rw [condProb_eq_div, truthSet_coinPBar, priorPi'_real_eventP]
  rcases s with ⟨c, d⟩
  cases c <;> cases d <;>
    (rw [measureReal_eq_sum_coinState, sum_coinState_eq];
      simp [Set.indicator, eventP, priorPi'_real_singleton])

/-- `π(⟦h⟧) = 1/2` (`main.tex:364`). -/
theorem priorPi_real_h : priorPi.real eventH = 1 / 2 := by
  rw [measureReal_eq_sum_coinState, sum_coinState_eq]
  simp [Set.indicator, eventH, priorPi_real_singleton]
  norm_num

/-- `π(⟦h⟧ | ⟦p̄⟧) = 4/5` (`main.tex:364`). -/
theorem condProb_priorPi_h_pBar : condProb priorPi eventH (truthSet coinPBar) = 4 / 5 := by
  rw [condProb_eq_div, truthSet_coinPBar, priorPi_real_eventP,
    measureReal_eq_sum_coinState, sum_coinState_eq]
  simp [Set.indicator, eventP, eventH, priorPi_real_singleton]
  norm_num

/-- `Bel^π_{p̄}(⟦h⟧) = 3/5` (`main.tex:365`). -/
theorem evidentialBelief_priorPi_pBar_h :
    evidentialBelief priorPi coinPBar eventH = 3 / 5 := by
  rw [evidentialBelief_eq_div, inter_truthSet_pBar_meaningEntails_h, truthSet_coinPBar,
    priorPi_real_eventP, priorPi_real_singleton]
  norm_num

/-- `π(⟦a⟧) = 3/5` (`main.tex:368`). -/
theorem priorPi_real_a : priorPi.real eventA = 3 / 5 := by
  rw [measureReal_eq_sum_coinState, sum_coinState_eq]
  simp [Set.indicator, eventA, priorPi_real_singleton]
  norm_num

/-- `π(⟦a⟧ | ⟦p̄⟧) = 3/5` (`main.tex:368`). -/
theorem condProb_priorPi_a_pBar : condProb priorPi eventA (truthSet coinPBar) = 3 / 5 := by
  rw [condProb_eq_div, truthSet_coinPBar, priorPi_real_eventP,
    measureReal_eq_sum_coinState, sum_coinState_eq]
  simp [Set.indicator, eventP, eventA, priorPi_real_singleton]
  norm_num

private theorem inter_truthSet_pBar_meaningEntails_a :
    truthSet coinPBar ∩ meaningEntails coinPBar (Function.const CoinState eventA) = ∅ := by
  ext ⟨c, d⟩
  simp only [Set.mem_inter_iff, truthSet_coinPBar, mem_meaningEntails_iff, Function.const_apply,
    Set.mem_empty_iff_false, iff_false, not_and]
  intro hP hsub
  cases c <;> cases d <;> simp [eventP] at hP
  · have hmem : (.heads, .sayheads) ∈ eventA := hsub (by simp [coinPBar])
    simp [eventA] at hmem
  · have hmem : (.heads, .sayheads) ∈ eventA := hsub (by simp [coinPBar, eventP])
    simp [eventA] at hmem
  · have hmem : (.heads, .sayheads) ∈ eventA := hsub (by simp [coinPBar, eventP])
    simp [eventA] at hmem

/-- `Bel^π_{p̄}(⟦a⟧) = 0` (`main.tex:369`). -/
theorem evidentialBelief_priorPi_pBar_a :
    evidentialBelief priorPi coinPBar eventA = 0 := by
  rw [evidentialBelief_eq_div, inter_truthSet_pBar_meaningEntails_a, measureReal_empty, zero_div]

/-- `π'(⟦h⟧) = 1/2` (`main.tex:372`). -/
theorem priorPi'_real_h : priorPi'.real eventH = 1 / 2 := by
  rw [measureReal_eq_sum_coinState, sum_coinState_eq]
  simp [Set.indicator, eventH, priorPi'_real_singleton]

/-- `π'(⟦h⟧ | ⟦p̄⟧) = 1` (`main.tex:372`). -/
theorem condProb_priorPi'_h_pBar : condProb priorPi' eventH (truthSet coinPBar) = 1 := by
  rw [condProb_eq_div, truthSet_coinPBar, priorPi'_real_eventP,
    measureReal_eq_sum_coinState, sum_coinState_eq]
  simp [Set.indicator, eventP, eventH, priorPi'_real_singleton]

/-- `Bel^{π'}_{p̄}(⟦h⟧) = 1` (`main.tex:373`). -/
theorem evidentialBelief_priorPi'_pBar_h :
    evidentialBelief priorPi' coinPBar eventH = 1 := by
  rw [evidentialBelief_eq_div, inter_truthSet_pBar_meaningEntails_h, truthSet_coinPBar,
    priorPi'_real_eventP, priorPi'_real_singleton]
  norm_num

/-- Non-factiveness of `Bel^{π'}_{p̄}` (`main.tex:374`): `Bel^{π'}_{p̄}(⟦h⟧) = 1` even though
`(T, sayheads) ∈ ⟦p̄⟧ \ ⟦h⟧`. -/
theorem evidentialBelief_not_factive :
    evidentialBelief priorPi' coinPBar eventH = 1 ∧
      (.tails, .sayheads) ∈ truthSet coinPBar ∧ (.tails, .sayheads) ∉ eventH := by
  refine ⟨evidentialBelief_priorPi'_pBar_h, ?_, ?_⟩
  · rw [truthSet_coinPBar]
    simp [eventP]
  · simp [eventH]

/-- `π'(⟦a⟧) = 1` (`main.tex:376`). -/
theorem priorPi'_real_a : priorPi'.real eventA = 1 := by
  rw [measureReal_eq_sum_coinState, sum_coinState_eq]
  simp [Set.indicator, eventA, priorPi'_real_singleton]
  norm_num

/-- `π'(⟦a⟧ | ⟦p̄⟧) = 1` (`main.tex:376`). -/
theorem condProb_priorPi'_a_pBar : condProb priorPi' eventA (truthSet coinPBar) = 1 := by
  rw [condProb_eq_div, truthSet_coinPBar, priorPi'_real_eventP,
    measureReal_eq_sum_coinState, sum_coinState_eq]
  simp [Set.indicator, eventP, eventA, priorPi'_real_singleton]

/-- `Bel^{π'}_{p̄}(⟦a⟧) = 0` (`main.tex:377`). -/
theorem evidentialBelief_priorPi'_pBar_a :
    evidentialBelief priorPi' coinPBar eventA = 0 := by
  rw [evidentialBelief_eq_div, inter_truthSet_pBar_meaningEntails_a, measureReal_empty, zero_div]

/-- Maximal shortfall below conditional probability (`main.tex:378`):
`π'(⟦a⟧ | ⟦p̄⟧) - Bel^{π'}_{p̄}(⟦a⟧) = 1`. -/
theorem evidentialBelief_maximal_gap :
    condProb priorPi' eventA (truthSet coinPBar) -
      evidentialBelief priorPi' coinPBar eventA = 1 := by
  rw [condProb_priorPi'_a_pBar, evidentialBelief_priorPi'_pBar_a, sub_zero]

/-- The negated coherent formula `¬p̄` under the coherent atomic valuation `coherentCoinVal`. -/
def negCoinPBar : CoinState → Set CoinState :=
  eval coherentCoinVal (Proposition.atom CoinAtom.pBar).neg

/-- **Counterexample 1 to unguarded Proposition 3.1(b)** (`main.tex:355-356`):
even when the finite state space has a strictly positive prior (`priorPi`) and **every** primitive
proposition is coherent (`coherentCoinVal`), taking `ψ = ¬p̄ ∈ ℒ` (`negCoinPBar`) satisfies
`π(⟦ψ⟧) ≠ 0` yet `Bel^π_ψ(⟦ψ⟧) = 0 ≠ 1`. -/
theorem counterexample_prop_3_1_b_neg_coherent :
    (∀ s : CoinState, 0 < priorPi {s}) ∧
      (∀ q : CoinAtom, IsCoherent (coherentCoinVal q)) ∧
      priorPi (truthSet negCoinPBar) ≠ 0 ∧
      evidentialBelief priorPi negCoinPBar (truthSet negCoinPBar) = 0 := by
  have htruth : truthSet negCoinPBar = eventPᶜ := by
    unfold negCoinPBar
    rw [truthSet_eval_neg]
    have hp : eval coherentCoinVal (.atom .pBar) = coinPBar := by
      ext s
      rw [eval_atom]
      rfl
    rw [hp, truthSet_coinPBar]
  have hpos_truth : priorPi (truthSet negCoinPBar) ≠ 0 := by
    rw [← measureReal_ne_zero_iff (measure_ne_top priorPi _), htruth,
      probReal_compl_eq_one_sub MeasurableSet.of_discrete, priorPi_real_eventP]
    norm_num
  refine ⟨priorPi_singleton_pos, isCoherent_coherentCoinVal, hpos_truth, ?_⟩
  rw [evidentialBelief_eq_div]
  have hinter :
      truthSet negCoinPBar ∩
        meaningEntails negCoinPBar (Function.const CoinState (truthSet negCoinPBar)) = ∅ := by
    ext ⟨c, d⟩
    simp only [Set.mem_inter_iff, mem_meaningEntails_iff, Function.const_apply,
      Set.mem_empty_iff_false, iff_false, not_and]
    intro hmem hsub
    rw [htruth] at hmem hsub
    have hts : (.tails, .sayheads) ∈ eventP := by simp [eventP]
    have hψ_eq : negCoinPBar (c, d) = (coinPBar (c, d))ᶜ := by
      unfold negCoinPBar
      rw [eval_neg, eval_atom]
      rfl
    rw [hψ_eq] at hsub
    cases c <;> cases d <;> simp [eventP] at hmem
    · have hnotin : (.tails, .sayheads) ∉ coinPBar (.heads, .saytails) := by simp [coinPBar]
      exact hsub hnotin hts
    · have hnotin : (.tails, .sayheads) ∉ coinPBar (.tails, .accurate) := by simp [coinPBar]
      exact hsub hnotin hts
    · have hnotin : (.tails, .sayheads) ∉ coinPBar (.tails, .saytails) := by simp [coinPBar]
      exact hsub hnotin hts
  rw [hinter, measureReal_empty, zero_div]

/-- **Counterexample 2 to unguarded Proposition 3.1(b)** (`main.tex:355-356`):
for the paper's own initial (incoherent) atomic valuation `coinP` under the strictly positive
prior `priorPi`, `π(⟦p⟧) ≠ 0` yet `Bel^π_p(⟦p⟧) = 0 ≠ 1`. -/
theorem counterexample_prop_3_1_b_incoherent_atom :
    (∀ s : CoinState, 0 < priorPi {s}) ∧
      priorPi (truthSet coinP) ≠ 0 ∧
      evidentialBelief priorPi coinP (truthSet coinP) = 0 := by
  have hpos_truth : priorPi (truthSet coinP) ≠ 0 := by
    rw [← measureReal_ne_zero_iff (measure_ne_top priorPi _), truthSet_coinP, priorPi_real_eventP]
    norm_num
  refine ⟨priorPi_singleton_pos, hpos_truth, ?_⟩
  rw [evidentialBelief_eq_div]
  have hinter :
      truthSet coinP ∩ meaningEntails coinP (Function.const CoinState (truthSet coinP)) = ∅ := by
    ext ⟨c, d⟩
    simp only [Set.mem_inter_iff, truthSet_coinP, mem_meaningEntails_iff, Function.const_apply,
      Set.mem_empty_iff_false, iff_false, not_and]
    intro hmem hsub
    cases c <;> cases d <;> simp [eventP] at hmem
    · have : (.heads, .saytails) ∈ eventP := hsub (by simp [coinP, eventH])
      simp [eventP] at this
    · have : (.heads, .saytails) ∈ eventP := hsub (by simp [coinP])
      simp [eventP] at this
    · have : (.heads, .saytails) ∈ eventP := hsub (by simp [coinP])
      simp [eventP] at this
  rw [hinter, measureReal_empty, zero_div]

/-- Joint intended-domain non-vacuity witness for the main theorems of `arxiv-2503.15544`:
on the 6-state space `CoinState` with full-support probability measure `priorPi` and coherent
non-constant valuation `coinPBar`, `priorPi(⟦p̄⟧) ≠ 0`, `Bel^π_{p̄}(⟦h⟧) = 3/5` strictly lies
between `0` and `π(⟦h⟧ | ⟦p̄⟧) = 4/5`, `Bel^π_{p̄}(⟦p̄⟧) = 1`, and the Dempster–Shafer belief
function of `m^π_{p̄}` agrees with `Bel^π_{p̄}` at `eventH`. -/
theorem nonvacuity_main_theorems :
    (∀ s : CoinState, 0 < priorPi {s}) ∧
      IsCoherent coinPBar ∧
      (∀ U : Set CoinState, coinPBar ≠ Function.const CoinState U) ∧
      0 < evidentialBelief priorPi coinPBar eventH ∧
      evidentialBelief priorPi coinPBar eventH < condProb priorPi eventH (truthSet coinPBar) ∧
      evidentialBelief priorPi coinPBar (truthSet coinPBar) = 1 ∧
      (inducedMass priorPi coinPBar priorPi_truthSet_coinPBar_ne_zero).belief eventH = 3 / 5 := by
  refine ⟨priorPi_singleton_pos, isCoherent_coinPBar, ?_, ?_, ?_, ?_, ?_⟩
  · intro U hU
    have h1 : coinPBar (.heads, .accurate) = U := congrFun hU (.heads, .accurate)
    have h2 : coinPBar (.heads, .saytails) = U := congrFun hU (.heads, .saytails)
    have hmem : (.heads, .accurate) ∈ coinPBar (.heads, .saytails) := by
      rw [h2, ← h1]
      simp [coinPBar]
    simp [coinPBar] at hmem
  · rw [evidentialBelief_priorPi_pBar_h]
    norm_num
  · rw [evidentialBelief_priorPi_pBar_h, condProb_priorPi_h_pBar]
    norm_num
  · exact evidentialBelief_truthSet_of_isCoherent priorPi priorPi_truthSet_coinPBar_ne_zero
      isCoherent_coinPBar
  · rw [belief_inducedMass_apply, evidentialBelief_priorPi_pBar_h]

end Papers.arxiv_2503_15544

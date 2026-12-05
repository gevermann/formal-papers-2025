module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sebastian Stock, Michael Leuschel, Atif
   Mashkoor, "Failure divergence refinement for Event-B", arXiv:2505.19069,
   https://arxiv.org/abs/2505.19069. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Prod
public import Papers.arxiv_2505_19069.Refinement
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

/-!
# Failure Divergence Refinement for Event-B: Examples and Sharpness Witnesses

This module formalizes the concrete Event-B machine examples, intended-domain non-vacuity
witnesses, and hypothesis-sharpness counterexamples from:

* Sebastian Stock, Michael Leuschel, and Atif Mashkoor,
  *Failure divergence refinement for Event-B*, `arXiv:2505.19069`, Sections 2–4.

## Main definitions and results

- `vendingAbstract` (`lst:vending`, `main.tex:162-192`), `vendingConcrete` (`lst:vending2` matching
  Table 1's 29 states / 47 transitions and Example `main.tex:450-463`), and `vendingMapping`:
  finite-state vending machine refinement with `Fintype.card VendingAbstractState = 10`,
  `Fintype.card VendingConcreteState = 29`, `vendingAbstract_eventDeterministic`,
  `vendingConcrete_failureDivergenceRefines`, and `vending_trace_equivalence` (providing a
  non-degenerate intended-domain joint witness for Propositions 1 and 2, including a periodic
  infinite trace).
- `vendingConcreteLiteral` and `vendingConcreteLiteral_not_failureRefines`: proves that the
  literal `selectedDrink = none` guard printed in `lst:vending2` (`main.tex:214`) causes
  `insert_coin` to be refused after `select_drink`, refuting failure trace refinement against
  `lst:vending`.
- `nondetAbstract` (`lst:nondet`), `nondetConcrete` (`lst:concrete`), `detAbstract` (`lst:evdet`),
  `nondet_failureDivergenceRefines`, `nondetAbstract_not_eventDeterministic`,
  `nondet_trace_not_preserved`, and `detAbstract_eventDeterministic` (`main.tex:522-623`):
  formalizes the paper's nondeterminism counterexample and proves sharpness of `EventDeterministic`.
- `sharpness_divergence_free`, `sharpness_finite_concrete`, `sharpness_concrete_init_nonempty`,
  and `sharpness_finite_abstract_infTraces`: proves sharpness of each remaining hypothesis.

All declarations are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public section

namespace Papers.arxiv_2505_19069

open Cslib

/-! ## Section 1: Vending Machine Example (`lst:vending` and `lst:vending2`) -/

/-- Events of the abstract vending machine `m0` (`lst:vending`, `main.tex:162-192`). -/
inductive VendingAbstractEvent : Type
  | insertCoin
  | vend
  | restock
  deriving DecidableEq

/-- Reachable state space of the abstract vending machine `m0` (`lst:vending`, `main.tex:162-192`):
`stock ∈ {0, 1, 2, 3}` and `coin ≤ stock`. -/
@[ext]
structure VendingAbstractState : Type where
  /-- Current beverage stock (`0 ≤ stock ≤ 3`). -/
  stock : Fin 4
  /-- Currently inserted coins (`0 ≤ coin ≤ stock`). -/
  coin : Fin 4
  /-- Invariant `coin ≤ stock`. -/
  coin_le : coin.1 ≤ stock.1
  deriving DecidableEq

/-- The initial state `(stock = 3, coin = 0)` of `m0` (`lst:vending`, `main.tex:168-171`). -/
def vendingAbstractInit : VendingAbstractState :=
  ⟨⟨3, by omega⟩, ⟨0, by omega⟩, by decide⟩

/-- `VendingAbstractState` is finite with cardinality `10`, matching Table 1 (`main.tex:790`). -/
instance instFintypeVendingAbstractState : Fintype VendingAbstractState :=
  let valid : Finset (Fin 4 × Fin 4) := Finset.univ.filter fun p ↦ p.2.1 ≤ p.1.1
  let hvalid : ∀ p : Fin 4 × Fin 4, p ∈ valid ↔ p.2.1 ≤ p.1.1 := fun p ↦ by
    simp [valid]
  let _ : Fintype { p : Fin 4 × Fin 4 // p.2.1 ≤ p.1.1 } := Fintype.subtype valid hvalid
  Fintype.ofEquiv { p : Fin 4 × Fin 4 // p.2.1 ≤ p.1.1 }
    { toFun := fun ⟨⟨s, c⟩, h⟩ ↦ ⟨s, c, h⟩
      invFun := fun s ↦ ⟨⟨s.stock, s.coin⟩, s.coin_le⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      right_inv := fun ⟨_, _, _⟩ ↦ rfl }

/-- The reachable state space of `m0` has exactly 10 states (`main.tex:790`). -/
theorem card_vendingAbstractState : Fintype.card VendingAbstractState = 10 := by
  let valid : Finset (Fin 4 × Fin 4) := Finset.univ.filter fun p ↦ p.2.1 ≤ p.1.1
  have hvalid : ∀ p : Fin 4 × Fin 4, p ∈ valid ↔ p.2.1 ≤ p.1.1 := fun p ↦ by
    simp [valid]
  let _ : Fintype { p : Fin 4 × Fin 4 // p.2.1 ≤ p.1.1 } := Fintype.subtype valid hvalid
  have h1 : Fintype.card VendingAbstractState =
      Fintype.card { p : Fin 4 × Fin 4 // p.2.1 ≤ p.1.1 } :=
    Fintype.card_congr
      { toFun := fun s ↦ ⟨⟨s.stock, s.coin⟩, s.coin_le⟩
        invFun := fun ⟨⟨s, c⟩, h⟩ ↦ ⟨s, c, h⟩
        left_inv := fun ⟨_, _, _⟩ ↦ rfl
        right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl }
  rw [h1, Fintype.subtype_card valid hvalid]
  decide

/-- The abstract vending machine `m0` (`lst:vending`, `main.tex:162-192`). -/
def vendingAbstract : Machine VendingAbstractState VendingAbstractEvent where
  Tr s e s' :=
    match e with
    | .insertCoin =>
        0 < s.stock.1 ∧ s.coin.1 + 1 ≤ s.stock.1 ∧
        s'.stock = s.stock ∧ s'.coin.1 = s.coin.1 + 1
    | .vend =>
        0 < s.coin.1 ∧ 0 < s.stock.1 ∧
        s'.stock.1 = s.stock.1 - 1 ∧ s'.coin.1 = s.coin.1 - 1
    | .restock =>
        s.stock.1 = 0 ∧ s'.stock.1 = 3 ∧ s'.coin = s.coin
  init := {vendingAbstractInit}

/-- `vendingAbstract` is a deterministic LTS. -/
theorem vendingAbstract_deterministic : vendingAbstract.toLTS.Deterministic := by
  constructor
  intro s e s₁ s₂ h₁ h₂
  cases e with
  | insertCoin =>
    rcases h₁ with ⟨_, _, hs₁, hc₁⟩
    rcases h₂ with ⟨_, _, hs₂, hc₂⟩
    ext
    · rw [hs₁, hs₂]
    · omega
  | vend =>
    rcases h₁ with ⟨_, _, hs₁, hc₁⟩
    rcases h₂ with ⟨_, _, hs₂, hc₂⟩
    ext <;> omega
  | restock =>
    rcases h₁ with ⟨_, hs₁, hc₁⟩
    rcases h₂ with ⟨_, hs₂, hc₂⟩
    ext
    · omega
    · rw [hc₁, hc₂]

/-- `vendingAbstract` is event deterministic (`def:evdet`, `main.tex:628-631`). -/
theorem vendingAbstract_eventDeterministic : vendingAbstract.EventDeterministic :=
  Machine.eventDeterministic_of_deterministic
    vendingAbstract_deterministic Set.subsingleton_singleton

/-- Example traces of `m0` (`main.tex:339`): `[]`, `[insertCoin]`, `[insertCoin, insertCoin]`,
and `[insertCoin, vend]` all belong to `traces(m0)`. -/
theorem vendingAbstract_example_traces :
    [] ∈ vendingAbstract.traces ∧
    [.insertCoin] ∈ vendingAbstract.traces ∧
    [.insertCoin, .insertCoin] ∈ vendingAbstract.traces ∧
    [.insertCoin, .vend] ∈ vendingAbstract.traces := by
  let s1 : VendingAbstractState := ⟨⟨3, by omega⟩, ⟨1, by omega⟩, by decide⟩
  let s2 : VendingAbstractState := ⟨⟨3, by omega⟩, ⟨2, by omega⟩, by decide⟩
  let s3 : VendingAbstractState := ⟨⟨2, by omega⟩, ⟨0, by omega⟩, by decide⟩
  have h01 : vendingAbstract.Tr vendingAbstractInit .insertCoin s1 :=
    ⟨by decide, by decide, rfl, by decide⟩
  have h12 : vendingAbstract.Tr s1 .insertCoin s2 :=
    ⟨by decide, by decide, rfl, by decide⟩
  have h13 : vendingAbstract.Tr s1 .vend s3 :=
    ⟨by decide, by decide, by decide, by decide⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (vendingAbstract.mem_traces_iff _).mpr ⟨vendingAbstractInit, rfl, vendingAbstractInit,
      .refl⟩
  · exact (vendingAbstract.mem_traces_iff _).mpr ⟨vendingAbstractInit, rfl, s1,
      LTS.MTr.single _ h01⟩
  · exact (vendingAbstract.mem_traces_iff _).mpr ⟨vendingAbstractInit, rfl, s2,
      LTS.MTr.stepL h01 (LTS.MTr.single _ h12)⟩
  · exact (vendingAbstract.mem_traces_iff _).mpr ⟨vendingAbstractInit, rfl, s3,
      LTS.MTr.stepL h01 (LTS.MTr.single _ h13)⟩

/-- Example failure traces of `m0` (`exmp:failure1`, `main.tex:427-430`):
`([], {vend, restock})` and `([insertCoin], {restock})` belong to `failure(m0)`. -/
theorem vendingAbstract_example_failures :
    ([], {.vend, .restock}) ∈ vendingAbstract.failures ∅ ∧
    ([.insertCoin], {.restock}) ∈ vendingAbstract.failures ∅ := by
  let s1 : VendingAbstractState := ⟨⟨3, by omega⟩, ⟨1, by omega⟩, by decide⟩
  let s2 : VendingAbstractState := ⟨⟨3, by omega⟩, ⟨2, by omega⟩, by decide⟩
  let s3 : VendingAbstractState := ⟨⟨2, by omega⟩, ⟨0, by omega⟩, by decide⟩
  have h01 : vendingAbstract.Tr vendingAbstractInit .insertCoin s1 :=
    ⟨by decide, by decide, rfl, by decide⟩
  have h12 : vendingAbstract.Tr s1 .insertCoin s2 :=
    ⟨by decide, by decide, rfl, by decide⟩
  have h13 : vendingAbstract.Tr s1 .vend s3 :=
    ⟨by decide, by decide, by decide, by decide⟩
  constructor
  · rw [vendingAbstract.mem_failures_empty_iff]
    refine ⟨vendingAbstractInit, rfl, vendingAbstractInit, .refl, ?_⟩
    ext e
    rw [vendingAbstract.mem_refusal_iff]
    cases e with
    | insertCoin =>
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, reduceCtorEq, or_self, false_iff]
      intro hall
      exact hall s1 h01
    | vend =>
      simp only [Set.mem_insert_iff, true_or, true_iff]
      intro s' htr
      exact absurd htr.1 (by decide)
    | restock =>
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, or_true, true_iff]
      intro s' htr
      exact absurd htr.1 (by decide)
  · rw [vendingAbstract.mem_failures_empty_iff]
    refine ⟨vendingAbstractInit, rfl, s1, LTS.MTr.single _ h01, ?_⟩
    ext e
    rw [vendingAbstract.mem_refusal_iff]
    cases e with
    | insertCoin =>
      simp only [Set.mem_singleton_iff, reduceCtorEq, false_iff]
      intro hall
      exact hall s2 h12
    | vend =>
      simp only [Set.mem_singleton_iff, reduceCtorEq, false_iff]
      intro hall
      exact hall s3 h13
    | restock =>
      simp only [Set.mem_singleton_iff, true_iff]
      intro s' htr
      exact absurd htr.1 (by decide)

/-- Drink selection state in `m1` (`lst:vending2`, `main.tex:203`). -/
inductive DrinkSelection : Type
  | none
  | soda
  | water
  deriving DecidableEq

/-- `DrinkSelection` is finite with cardinality `3`. -/
instance instFintypeDrinkSelection : Fintype DrinkSelection :=
  Fintype.ofEquiv (Fin 3)
    { toFun := fun i ↦ match i.1 with | 0 => .none | 1 => .soda | _ => .water
      invFun := fun d ↦
        (match d with
        | .none => ⟨0, by omega⟩
        | .soda => ⟨1, by omega⟩
        | .water => ⟨2, by omega⟩)
      left_inv := fun i ↦ by fin_cases i <;> rfl
      right_inv := fun d ↦ by cases d <;> rfl }

/-- Concrete events of `m1` (`lst:vending2`, `main.tex:205-250`). -/
inductive VendingConcreteEvent : Type
  | insertCoin
  | selectDrink
  | vendSoda
  | vendWater
  | restock
  deriving DecidableEq

/-- Refinement event mapping `(𝒩_{m1}, ψ_{m1,m0})` between `m1` and `m0` (`main.tex:152, 382`):
`selectDrink ∈ 𝒩_{m1}` refines `skip`, both `vendSoda` and `vendWater` refine `vend`, and
`insertCoin`, `restock` refine themselves. -/
def vendingMapping : EventMapping VendingConcreteEvent VendingAbstractEvent where
  eventMap e :=
    match e with
    | .insertCoin => some .insertCoin
    | .selectDrink => none
    | .vendSoda => some .vend
    | .vendWater => some .vend
    | .restock => some .restock
  surjective a := by
    cases a with
    | insertCoin => exact ⟨.insertCoin, rfl⟩
    | vend => exact ⟨.vendSoda, rfl⟩
    | restock => exact ⟨.restock, rfl⟩

/-- Example concealment and renaming (`main.tex:382`):
`τ_{m1,m0}(⟨insert_coin, select_drink⟩) = ⟨insert_coin⟩`. -/
theorem vendingMapping_example_concealRename :
    vendingMapping.concealRename [.insertCoin, .selectDrink] = [.insertCoin] := by
  rw [vendingMapping.concealRename_cons_visible rfl,
    vendingMapping.concealRename_cons_new ((vendingMapping.mem_newEvents_iff _).mpr rfl),
    vendingMapping.concealRename_nil]

/-- Reachable state space of `m1` (`lst:vending2`, `main.tex:198-251`):
`soda ∈ {0,1,2}`, `water ∈ {0,1}`, `coin ≤ soda + water`, and a selected drink is in stock
with at least one coin inserted. -/
@[ext]
structure VendingConcreteState : Type where
  /-- Current soda stock (`0 ≤ soda ≤ 2`). -/
  soda : Fin 3
  /-- Current water stock (`0 ≤ water ≤ 1`). -/
  water : Fin 2
  /-- Currently inserted coins (`0 ≤ coin ≤ soda + water`). -/
  coin : Fin 4
  /-- Currently selected drink (`none`, `soda`, or `water`). -/
  selected : DrinkSelection
  /-- Invariant `coin ≤ soda + water`. -/
  coin_le : coin.1 ≤ soda.1 + water.1
  /-- Invariant: selecting soda requires `soda > 0` and `coin > 0`. -/
  soda_pos : selected = .soda → 0 < soda.1 ∧ 0 < coin.1
  /-- Invariant: selecting water requires `water > 0` and `coin > 0`. -/
  water_pos : selected = .water → 0 < water.1 ∧ 0 < coin.1
  deriving DecidableEq

/-- Initial state `(soda = 2, water = 1, coin = 0, selected = none)` of `m1`. -/
def vendingConcreteInit : VendingConcreteState :=
  ⟨⟨2, by omega⟩, ⟨1, by omega⟩, ⟨0, by omega⟩, .none, by decide,
    (fun h ↦ by cases h), (fun h ↦ by cases h)⟩

/-- `VendingConcreteState` is finite with cardinality `29`, matching Table 1 (`main.tex:791`). -/
instance instFintypeVendingConcreteState : Fintype VendingConcreteState :=
  let valid : Finset ((Fin 3 × Fin 2) × (Fin 4 × DrinkSelection)) :=
    Finset.univ.filter fun p ↦
      p.2.1.1 ≤ p.1.1.1 + p.1.2.1 ∧
      (p.2.2 = .soda → 0 < p.1.1.1 ∧ 0 < p.2.1.1) ∧
      (p.2.2 = .water → 0 < p.1.2.1 ∧ 0 < p.2.1.1)
  let hvalid : ∀ p : (Fin 3 × Fin 2) × (Fin 4 × DrinkSelection),
      p ∈ valid ↔
        p.2.1.1 ≤ p.1.1.1 + p.1.2.1 ∧
        (p.2.2 = .soda → 0 < p.1.1.1 ∧ 0 < p.2.1.1) ∧
        (p.2.2 = .water → 0 < p.1.2.1 ∧ 0 < p.2.1.1) := fun p ↦ by simp [valid]
  let _ : Fintype { p : (Fin 3 × Fin 2) × (Fin 4 × DrinkSelection) //
      p.2.1.1 ≤ p.1.1.1 + p.1.2.1 ∧
      (p.2.2 = .soda → 0 < p.1.1.1 ∧ 0 < p.2.1.1) ∧
      (p.2.2 = .water → 0 < p.1.2.1 ∧ 0 < p.2.1.1) } := Fintype.subtype valid hvalid
  Fintype.ofEquiv
    { p : (Fin 3 × Fin 2) × (Fin 4 × DrinkSelection) //
      p.2.1.1 ≤ p.1.1.1 + p.1.2.1 ∧
      (p.2.2 = .soda → 0 < p.1.1.1 ∧ 0 < p.2.1.1) ∧
      (p.2.2 = .water → 0 < p.1.2.1 ∧ 0 < p.2.1.1) }
    { toFun := fun ⟨⟨⟨so, wa⟩, ⟨co, se⟩⟩, h1, h2, h3⟩ ↦ ⟨so, wa, co, se, h1, h2, h3⟩
      invFun := fun s ↦ ⟨⟨⟨s.soda, s.water⟩, ⟨s.coin, s.selected⟩⟩,
        s.coin_le, s.soda_pos, s.water_pos⟩
      left_inv := fun ⟨⟨⟨_, _⟩, ⟨_, _⟩⟩, _, _, _⟩ ↦ rfl
      right_inv := fun ⟨_, _, _, _, _, _, _⟩ ↦ rfl }

/-- The reachable state space of `m1` has exactly 29 states (`main.tex:791`). -/
theorem card_vendingConcreteState : Fintype.card VendingConcreteState = 29 := by
  let valid : Finset ((Fin 3 × Fin 2) × (Fin 4 × DrinkSelection)) :=
    Finset.univ.filter fun p ↦
      p.2.1.1 ≤ p.1.1.1 + p.1.2.1 ∧
      (p.2.2 = .soda → 0 < p.1.1.1 ∧ 0 < p.2.1.1) ∧
      (p.2.2 = .water → 0 < p.1.2.1 ∧ 0 < p.2.1.1)
  have hvalid : ∀ p : (Fin 3 × Fin 2) × (Fin 4 × DrinkSelection),
      p ∈ valid ↔
        p.2.1.1 ≤ p.1.1.1 + p.1.2.1 ∧
        (p.2.2 = .soda → 0 < p.1.1.1 ∧ 0 < p.2.1.1) ∧
        (p.2.2 = .water → 0 < p.1.2.1 ∧ 0 < p.2.1.1) := fun p ↦ by simp [valid]
  let _ : Fintype { p : (Fin 3 × Fin 2) × (Fin 4 × DrinkSelection) //
      p.2.1.1 ≤ p.1.1.1 + p.1.2.1 ∧
      (p.2.2 = .soda → 0 < p.1.1.1 ∧ 0 < p.2.1.1) ∧
      (p.2.2 = .water → 0 < p.1.2.1 ∧ 0 < p.2.1.1) } := Fintype.subtype valid hvalid
  have h1 : Fintype.card VendingConcreteState =
      Fintype.card { p : (Fin 3 × Fin 2) × (Fin 4 × DrinkSelection) //
        p.2.1.1 ≤ p.1.1.1 + p.1.2.1 ∧
        (p.2.2 = .soda → 0 < p.1.1.1 ∧ 0 < p.2.1.1) ∧
        (p.2.2 = .water → 0 < p.1.2.1 ∧ 0 < p.2.1.1) } :=
    Fintype.card_congr
      { toFun := fun s ↦ ⟨⟨⟨s.soda, s.water⟩, ⟨s.coin, s.selected⟩⟩,
          s.coin_le, s.soda_pos, s.water_pos⟩
        invFun := fun ⟨⟨⟨so, wa⟩, ⟨co, se⟩⟩, h1, h2, h3⟩ ↦ ⟨so, wa, co, se, h1, h2, h3⟩
        left_inv := fun ⟨_, _, _, _, _, _, _⟩ ↦ rfl
        right_inv := fun ⟨⟨⟨_, _⟩, ⟨_, _⟩⟩, _, _, _⟩ ↦ rfl }
  rw [h1, Fintype.subtype_card valid hvalid]
  decide

/-- Concrete vending machine `m1` matching the 29-state, 47-transition ProB benchmark in Table 1
(`main.tex:791`) and the failure-trace example (`main.tex:450-463`), where `insert_coin` remains
enabled after `select_drink` as long as `coin + 1 ≤ soda + water`. -/
def vendingConcrete : Machine VendingConcreteState VendingConcreteEvent where
  Tr s e s' :=
    match e with
    | .insertCoin =>
        0 < s.soda.1 + s.water.1 ∧ s.coin.1 + 1 ≤ s.soda.1 + s.water.1 ∧
        s'.soda = s.soda ∧ s'.water = s.water ∧
        s'.coin.1 = s.coin.1 + 1 ∧ s'.selected = s.selected
    | .selectDrink =>
        s.selected = .none ∧ 0 < s.coin.1 ∧
        s'.soda = s.soda ∧ s'.water = s.water ∧ s'.coin = s.coin ∧
        ((s'.selected = .soda ∧ 0 < s.soda.1) ∨ (s'.selected = .water ∧ 0 < s.water.1))
    | .vendSoda =>
        s.selected = .soda ∧ s'.soda.1 = s.soda.1 - 1 ∧ s'.water = s.water ∧
        s'.coin.1 = s.coin.1 - 1 ∧ s'.selected = .none
    | .vendWater =>
        s.selected = .water ∧ s'.soda = s.soda ∧ s'.water.1 = s.water.1 - 1 ∧
        s'.coin.1 = s.coin.1 - 1 ∧ s'.selected = .none
    | .restock =>
        s.soda.1 + s.water.1 = 0 ∧ s'.soda.1 = 2 ∧ s'.water.1 = 1 ∧
        s'.coin = s.coin ∧ s'.selected = s.selected
  init := {vendingConcreteInit}

/-- Gluing projection from concrete states of `m1` to abstract states of `m0`
(`stock = soda + water`, `coin = coin`, `main.tex:202`). -/
def vendingAbsState (s : VendingConcreteState) : VendingAbstractState :=
  ⟨⟨s.soda.1 + s.water.1, by omega⟩, s.coin, s.coin_le⟩

/-- `vendingConcrete` has no divergent states (`selectDrink` switches `selected` from `none` to
`soda`/`water`, after which `selectDrink` is disabled). -/
theorem vendingConcrete_divergence_empty :
    vendingConcrete.divergence vendingMapping.newEvents = ∅ := by
  ext s
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hdiv
  rw [vendingConcrete.mem_divergence_iff] at hdiv
  obtain ⟨σ, hne, hmem, hmtr⟩ := hdiv
  cases σ with
  | nil => exact hne rfl
  | cons e es =>
    have he_eq : e = .selectDrink := by
      have h := (vendingMapping.mem_newEvents_iff e).mp (hmem e List.mem_cons_self)
      cases e <;> simp [vendingMapping] at h ⊢
    subst he_eq
    rw [LTS.MTr.cons_iff] at hmtr
    obtain ⟨s₁, htr₁, hmtr₁⟩ := hmtr
    have hs_none : s.selected = .none := htr₁.1
    have hs₁_ne : s₁.selected ≠ .none := by
      rcases htr₁.2.2.2.2.2 with ⟨h, _⟩ | ⟨h, _⟩ <;> simp [h]
    cases es with
    | nil =>
      obtain rfl := hmtr₁.nil_eq
      exact hs₁_ne hs_none
    | cons e₂ es₂ =>
      have he₂_eq : e₂ = .selectDrink := by
        have h := (vendingMapping.mem_newEvents_iff e₂).mp
          (hmem e₂ (List.mem_cons_of_mem _ List.mem_cons_self))
        cases e₂ <;> simp [vendingMapping] at h ⊢
      subst he₂_eq
      rw [LTS.MTr.cons_iff] at hmtr₁
      obtain ⟨_, htr₂, _⟩ := hmtr₁
      exact hs₁_ne htr₂.1

/-- Characterization of stable states in `vendingConcrete`: a state is stable iff either
`coin = 0` or a drink has already been selected (`selected ≠ none`). -/
private theorem vendingConcrete_stable_iff (s : VendingConcreteState) :
    s ∈ vendingConcrete.stable vendingMapping.newEvents ↔
      s.selected ≠ .none ∨ s.coin.1 = 0 := by
  rw [vendingConcrete.mem_stable_iff]
  constructor
  · intro hstab
    by_cases hsel : s.selected = .none
    · right
      by_contra hpos
      have hcoin : 0 < s.coin.1 := by omega
      have hstock : 0 < s.soda.1 + s.water.1 := by have := s.coin_le; omega
      by_cases hsoda : 0 < s.soda.1
      · let s' : VendingConcreteState :=
          ⟨s.soda, s.water, s.coin, .soda, s.coin_le,
            (fun _ ↦ ⟨hsoda, hcoin⟩), (fun h ↦ by cases h)⟩
        exact hstab .selectDrink ((vendingMapping.mem_newEvents_iff _).mpr rfl) s'
          ⟨hsel, hcoin, rfl, rfl, rfl, Or.inl ⟨rfl, hsoda⟩⟩
      · have hwater : 0 < s.water.1 := by omega
        let s' : VendingConcreteState :=
          ⟨s.soda, s.water, s.coin, .water, s.coin_le,
            (fun h ↦ by cases h), (fun _ ↦ ⟨hwater, hcoin⟩)⟩
        exact hstab .selectDrink ((vendingMapping.mem_newEvents_iff _).mpr rfl) s'
          ⟨hsel, hcoin, rfl, rfl, rfl, Or.inr ⟨rfl, hwater⟩⟩
    · exact Or.inl hsel
  · intro h e he s' htr
    have he_eq : e = .selectDrink := by
      have hm := (vendingMapping.mem_newEvents_iff e).mp he
      cases e <;> simp [vendingMapping] at hm ⊢
    subst he_eq
    rcases h with hsel | hcoin
    · exact hsel htr.1
    · exact absurd htr.2.1 (by omega)

/-- Coupled-exploration invariant check establishing `CoupledFDCheck` for `vendingAbstract` and
`vendingConcrete`. -/
theorem vendingConcrete_coupledFDCheck :
    CoupledFDCheck vendingMapping vendingAbstract vendingConcrete
      vendingConcreteInit vendingAbstractInit := by
  have hinv : ∀ p, p ∈ CoupledReachable vendingMapping vendingAbstract vendingConcrete
      vendingConcreteInit vendingAbstractInit → p.2 = vendingAbsState p.1 := by
    intro p hp
    rw [mem_coupledReachable_iff] at hp
    induction hp with
    | refl =>
      ext <;> rfl
    | @tail q₁ q₂ _ hstep ih =>
      rw [coupledStep_iff] at hstep
      rcases hstep with ⟨e_c, he_new, htrC, heq⟩ | ⟨e_c, e_a, hmap, htrC, htrA⟩
      · have he_eq : e_c = .selectDrink := by
          have hm := (vendingMapping.mem_newEvents_iff e_c).mp he_new
          cases e_c <;> simp [vendingMapping] at hm ⊢
        subst he_eq
        rw [heq, ih]
        ext
        · simp [vendingAbsState, htrC.2.2.1, htrC.2.2.2.1]
        · simp [vendingAbsState, htrC.2.2.2.2.1]
      · cases e_c with
        | insertCoin =>
          have ha : e_a = .insertCoin := Option.some.inj hmap.symm
          subst ha
          ext
          · simp [vendingAbsState, htrA.2.2.1, ih, htrC.2.2.1, htrC.2.2.2.1]
          · simp [vendingAbsState, htrA.2.2.2, ih, htrC.2.2.2.2.1]
        | selectDrink => simp [vendingMapping] at hmap
        | vendSoda =>
          have ha : e_a = .vend := Option.some.inj hmap.symm
          subst ha
          have hsoda_pos : 0 < q₁.1.soda.1 := (q₁.1.soda_pos htrC.1).1
          ext
          · simp only [vendingAbsState, htrA.2.2.1, ih, htrC.2.1, htrC.2.2.1]
            omega
          · simp [vendingAbsState, htrA.2.2.2, ih, htrC.2.2.2.1]
        | vendWater =>
          have ha : e_a = .vend := Option.some.inj hmap.symm
          subst ha
          have hwater_pos : 0 < q₁.1.water.1 := (q₁.1.water_pos htrC.1).1
          ext
          · simp only [vendingAbsState, htrA.2.2.1, ih, htrC.2.1, htrC.2.2.1]
            omega
          · simp [vendingAbsState, htrA.2.2.2, ih, htrC.2.2.2.1]
        | restock =>
          have ha : e_a = .restock := Option.some.inj hmap.symm
          subst ha
          ext
          · simp [vendingAbsState, htrA.2.1, htrC.2.1, htrC.2.2.1]
          · simp [vendingAbsState, htrA.2.2, ih, htrC.2.2.2.1]
  rw [coupledFDCheck_iff]
  intro s_c s_a hreach
  have hsa : s_a = vendingAbsState s_c := hinv (s_c, s_a) hreach
  subst hsa
  refine ⟨?_, ?_, ?_⟩
  · -- Condition 1: visible step simulation.
    intro e_c e_a s_c' hmap htrC
    refine ⟨vendingAbsState s_c', ?_⟩
    cases e_c with
    | insertCoin =>
      have ha : e_a = .insertCoin := Option.some.inj hmap.symm
      subst ha
      refine ⟨htrC.1, htrC.2.1, ?_, htrC.2.2.2.2.1⟩
      ext
      simp [vendingAbsState, htrC.2.2.1, htrC.2.2.2.1]
    | selectDrink => simp [vendingMapping] at hmap
    | vendSoda =>
      have ha : e_a = .vend := Option.some.inj hmap.symm
      subst ha
      have hpos := s_c.soda_pos htrC.1
      refine ⟨hpos.2, ?_, ?_, htrC.2.2.2.1⟩
      · simp only [vendingAbsState]; omega
      · simp only [vendingAbsState, htrC.2.1, htrC.2.2.1]; omega
    | vendWater =>
      have ha : e_a = .vend := Option.some.inj hmap.symm
      subst ha
      have hpos := s_c.water_pos htrC.1
      refine ⟨hpos.2, ?_, ?_, htrC.2.2.2.1⟩
      · simp only [vendingAbsState]; omega
      · simp only [vendingAbsState, htrC.2.1, htrC.2.2.1]; omega
    | restock =>
      have ha : e_a = .restock := Option.some.inj hmap.symm
      subst ha
      refine ⟨htrC.1, ?_, htrC.2.2.2.1⟩
      simp only [vendingAbsState, htrC.2.1, htrC.2.2.1]
  · -- Condition 2: at stable states, `AbsRefusal(refusal(s_c)) = refusal(s_a)`.
    intro hstab
    rw [vendingConcrete_stable_iff] at hstab
    ext a
    rw [← not_iff_not, vendingMapping.not_mem_absRefusal_refusal_iff,
      Machine.not_mem_refusal_iff, vendingAbstract.mem_enabled_iff]
    cases a with
    | insertCoin =>
      constructor
      · rintro ⟨e, hmap, hen⟩
        rw [vendingConcrete.mem_enabled_iff] at hen
        obtain ⟨s_c', htrC⟩ := hen
        have he : e = .insertCoin := by cases e <;> simp [vendingMapping] at hmap ⊢
        subst he
        refine ⟨vendingAbsState s_c', htrC.1, htrC.2.1, ?_, htrC.2.2.2.2.1⟩
        ext
        simp [vendingAbsState, htrC.2.2.1, htrC.2.2.2.1]
      · rintro ⟨_, hst, hle, _, _⟩
        simp only [vendingAbsState] at hst hle
        have hlt : s_c.coin.1 + 1 < 4 := by
          have := s_c.soda.2; have := s_c.water.2; omega
        let s_c' : VendingConcreteState :=
          ⟨s_c.soda, s_c.water, ⟨s_c.coin.1 + 1, hlt⟩, s_c.selected, hle,
            (fun h ↦ ⟨(s_c.soda_pos h).1, Nat.succ_pos _⟩),
            (fun h ↦ ⟨(s_c.water_pos h).1, Nat.succ_pos _⟩)⟩
        exact ⟨.insertCoin, rfl, (vendingConcrete.mem_enabled_iff _ _).mpr
          ⟨s_c', hst, hle, rfl, rfl, rfl, rfl⟩⟩
    | vend =>
      constructor
      · rintro ⟨e, hmap, hen⟩
        rw [vendingConcrete.mem_enabled_iff] at hen
        obtain ⟨s_c', htrC⟩ := hen
        cases e with
        | insertCoin | selectDrink | restock => simp [vendingMapping] at hmap
        | vendSoda =>
          have hpos := s_c.soda_pos htrC.1
          refine ⟨vendingAbsState s_c', hpos.2, ?_, ?_, htrC.2.2.2.1⟩
          · simp only [vendingAbsState]; omega
          · simp only [vendingAbsState, htrC.2.1, htrC.2.2.1]; omega
        | vendWater =>
          have hpos := s_c.water_pos htrC.1
          refine ⟨vendingAbsState s_c', hpos.2, ?_, ?_, htrC.2.2.2.1⟩
          · simp only [vendingAbsState]; omega
          · simp only [vendingAbsState, htrC.2.1, htrC.2.2.1]; omega
      · rintro ⟨_, hcoin, _, _, _⟩
        simp only [vendingAbsState] at hcoin
        have hsel : s_c.selected ≠ .none := by
          rcases hstab with h | hc
          · exact h
          · exact absurd hc (by omega)
        cases hs : s_c.selected with
        | none => exact absurd hs hsel
        | soda =>
          have hpos := s_c.soda_pos hs
          have hle' : s_c.coin.1 - 1 ≤ (s_c.soda.1 - 1) + s_c.water.1 := by
            have := s_c.coin_le; omega
          let s_c' : VendingConcreteState :=
            ⟨⟨s_c.soda.1 - 1, by omega⟩, s_c.water, ⟨s_c.coin.1 - 1, by omega⟩, .none,
              hle', (fun h ↦ by cases h), (fun h ↦ by cases h)⟩
          exact ⟨.vendSoda, rfl, (vendingConcrete.mem_enabled_iff _ _).mpr
            ⟨s_c', hs, rfl, rfl, rfl, rfl⟩⟩
        | water =>
          have hpos := s_c.water_pos hs
          have hle' : s_c.coin.1 - 1 ≤ s_c.soda.1 + (s_c.water.1 - 1) := by
            have := s_c.coin_le; omega
          let s_c' : VendingConcreteState :=
            ⟨s_c.soda, ⟨s_c.water.1 - 1, by omega⟩, ⟨s_c.coin.1 - 1, by omega⟩, .none,
              hle', (fun h ↦ by cases h), (fun h ↦ by cases h)⟩
          exact ⟨.vendWater, rfl, (vendingConcrete.mem_enabled_iff _ _).mpr
            ⟨s_c', hs, rfl, rfl, rfl, rfl⟩⟩
    | restock =>
      constructor
      · rintro ⟨e, hmap, hen⟩
        rw [vendingConcrete.mem_enabled_iff] at hen
        obtain ⟨s_c', htrC⟩ := hen
        have he : e = .restock := by cases e <;> simp [vendingMapping] at hmap ⊢
        subst he
        exact ⟨vendingAbsState s_c', htrC.1, by simp [vendingAbsState, htrC.2.1, htrC.2.2.1],
          htrC.2.2.2.1⟩
      · rintro ⟨_, hzero, _, _⟩
        simp only [vendingAbsState] at hzero
        have hcoin0 : s_c.coin.1 = 0 := by have := s_c.coin_le; omega
        have hsel0 : s_c.selected = .none := by
          cases hs : s_c.selected with
          | none => rfl
          | soda => exact absurd (s_c.soda_pos hs).2 (by omega)
          | water => exact absurd (s_c.water_pos hs).2 (by omega)
        let s_c' : VendingConcreteState :=
          ⟨⟨2, by omega⟩, ⟨1, by omega⟩, s_c.coin, s_c.selected, by omega,
            (fun h ↦ by rw [hsel0] at h; cases h),
            (fun h ↦ by rw [hsel0] at h; cases h)⟩
        exact ⟨.restock, rfl, (vendingConcrete.mem_enabled_iff _ _).mpr
          ⟨s_c', hzero, rfl, rfl, rfl, rfl⟩⟩
  · -- Condition 3: no divergence.
    intro _ hdiv
    rw [vendingConcrete_divergence_empty] at hdiv
    exact hdiv

/-- `vendingConcrete` is a failure divergence refinement of `vendingAbstract` (`A ⊑_fd C`),
matching `main.tex:804`. -/
theorem vendingConcrete_failureDivergenceRefines :
    FailureDivergenceRefines vendingMapping vendingAbstract vendingConcrete := by
  have hsound := coupledFDCheck_sound rfl rfl vendingConcrete_coupledFDCheck
  exact (failureDivergenceRefines_iff _ _ _).mpr ⟨hsound.2.1, vendingConcrete_divergence_empty⟩

/-- By Proposition 2 (`failureDivergenceRefines_implies_trace_equivalence`), `vendingAbstract` and
`vendingConcrete` are finite- and infinite-trace equivalent. -/
theorem vending_trace_equivalence :
    vendingAbstract.traces = vendingMapping.concealRenameSet vendingConcrete.traces ∧
    vendingAbstract.infTraces = vendingMapping.concealRenameInfSet vendingConcrete.infTraces :=
  failureDivergenceRefines_implies_trace_equivalence vendingMapping vendingAbstract vendingConcrete
    ⟨vendingConcreteInit, rfl⟩ vendingAbstract_eventDeterministic
    vendingConcrete_failureDivergenceRefines

/-- Intended-domain joint non-vacuity witness for Propositions 1 and 2 on the paper's vending
machine pair `(m0, m1)` (10 and 29 states, nonempty `𝒩_C`, non-injective `ψ`, unstable states,
and a genuine infinite cyclic vending trace). -/
theorem vending_nonvacuity_witness :
    Fintype.card VendingAbstractState = 10 ∧
    Fintype.card VendingConcreteState = 29 ∧
    vendingMapping.newEvents.Nonempty ∧
    vendingAbstract.EventDeterministic ∧
    FailureDivergenceRefines vendingMapping vendingAbstract vendingConcrete ∧
    (∃ σ ∈ vendingAbstract.infTraces, σ ∈ vendingMapping.concealRenameInfSet
      vendingConcrete.infTraces) := by
  let s30 : VendingAbstractState := vendingAbstractInit
  let s31 : VendingAbstractState := ⟨⟨3, by omega⟩, ⟨1, by omega⟩, by decide⟩
  let s20 : VendingAbstractState := ⟨⟨2, by omega⟩, ⟨0, by omega⟩, by decide⟩
  let s21 : VendingAbstractState := ⟨⟨2, by omega⟩, ⟨1, by omega⟩, by decide⟩
  let s10 : VendingAbstractState := ⟨⟨1, by omega⟩, ⟨0, by omega⟩, by decide⟩
  let s11 : VendingAbstractState := ⟨⟨1, by omega⟩, ⟨1, by omega⟩, by decide⟩
  let s00 : VendingAbstractState := ⟨⟨0, by omega⟩, ⟨0, by omega⟩, by decide⟩
  let st : ωSequence VendingAbstractState := ωSequence.mk fun n ↦
    match n % 7 with
    | 0 => s30 | 1 => s31 | 2 => s20 | 3 => s21 | 4 => s10 | 5 => s11 | _ => s00
  let ev : ωSequence VendingAbstractEvent := ωSequence.mk fun n ↦
    match n % 7 with
    | 0 => .insertCoin | 1 => .vend | 2 => .insertCoin | 3 => .vend
    | 4 => .insertCoin | 5 => .vend | _ => .restock
  have hexec : vendingAbstract.toLTS.OmegaExecution st ev := by
    intro n
    have hmod : n % 7 < 7 := Nat.mod_lt n (by decide)
    have hnext : (n + 1) % 7 = (n % 7 + 1) % 7 := by omega
    change vendingAbstract.Tr (st n) (ev n) (st (n + 1))
    simp only [st, ev, ωSequence.get_fun, hnext]
    interval_cases (n % 7)
    · exact ⟨by decide, by decide, rfl, by decide⟩
    · exact ⟨by decide, by decide, by decide, by decide⟩
    · exact ⟨by decide, by decide, rfl, by decide⟩
    · exact ⟨by decide, by decide, by decide, by decide⟩
    · exact ⟨by decide, by decide, rfl, by decide⟩
    · exact ⟨by decide, by decide, by decide, by decide⟩
    · exact ⟨by decide, by decide, rfl⟩
  have hev_inf : ev ∈ vendingAbstract.infTraces :=
    (vendingAbstract.mem_infTraces_iff ev).mpr ⟨st, rfl, hexec⟩
  refine ⟨card_vendingAbstractState, card_vendingConcreteState,
    ⟨.selectDrink, (vendingMapping.mem_newEvents_iff _).mpr rfl⟩,
    vendingAbstract_eventDeterministic, vendingConcrete_failureDivergenceRefines,
    ⟨ev, hev_inf, vending_trace_equivalence.2 ▸ hev_inf⟩⟩

/-- Example failure-trace observations on `m1` (`main.tex:450-463`):
1. `([insertCoin], _)` is not in `failure(m1)` because the state reached after `insertCoin`
   is unstable (`selectDrink` is enabled).
2. `([insertCoin, selectDrink], {restock, vendWater, selectDrink})` is in `failure(m1)` with
   `AbsRefusal = {restock}`. -/
theorem vendingConcrete_example_failure_observations :
    (∀ X, ([.insertCoin], X) ∉ vendingConcrete.failures vendingMapping.newEvents) ∧
    ∃ X, ([.insertCoin, .selectDrink], X) ∈ vendingConcrete.failures vendingMapping.newEvents ∧
      vendingMapping.absRefusal X = {.restock} := by
  let c1 : VendingConcreteState :=
    ⟨⟨2, by omega⟩, ⟨1, by omega⟩, ⟨1, by omega⟩, .none, by decide,
      (fun h ↦ by cases h), (fun h ↦ by cases h)⟩
  let c2 : VendingConcreteState :=
    ⟨⟨2, by omega⟩, ⟨1, by omega⟩, ⟨1, by omega⟩, .soda, by decide,
      (fun _ ↦ ⟨by decide, by decide⟩), (fun h ↦ by cases h)⟩
  have h01 : vendingConcrete.Tr vendingConcreteInit .insertCoin c1 :=
    ⟨by decide, by decide, rfl, rfl, by decide, rfl⟩
  have h12 : vendingConcrete.Tr c1 .selectDrink c2 :=
    ⟨rfl, by decide, rfl, rfl, rfl, Or.inl ⟨rfl, by decide⟩⟩
  constructor
  · intro X hfail
    rw [vendingConcrete.mem_failures_iff] at hfail
    obtain ⟨s₀, hs₀, s, hmtr, hstab, _⟩ := hfail
    change s₀ = vendingConcreteInit at hs₀
    subst hs₀
    have htr := (LTS.MTr.singleton_iff vendingConcrete.toLTS _ _ _).mp hmtr
    have hs_eq : s = c1 := by
      ext
      · exact congrArg Fin.val htr.2.2.1
      · exact congrArg Fin.val htr.2.2.2.1
      · exact htr.2.2.2.2.1
      · exact htr.2.2.2.2.2
    subst hs_eq
    rw [vendingConcrete_stable_iff] at hstab
    rcases hstab with hsel | hcoin
    · exact hsel rfl
    · exact absurd hcoin (by decide)
  · refine ⟨vendingConcrete.refusal c2, ?_, ?_⟩
    · rw [vendingConcrete.mem_failures_iff]
      refine ⟨vendingConcreteInit, rfl, c2, LTS.MTr.stepL h01 (LTS.MTr.single _ h12), ?_, rfl⟩
      rw [vendingConcrete_stable_iff]
      exact Or.inl (by decide)
    · have hreach : (c2, vendingAbsState c2) ∈
          CoupledReachable vendingMapping vendingAbstract vendingConcrete
            vendingConcreteInit vendingAbstractInit := by
        have htrA : vendingAbstract.Tr vendingAbstractInit .insertCoin (vendingAbsState c1) :=
          ⟨by decide, by decide, rfl, by decide⟩
        have hstep1 : CoupledStep vendingMapping vendingAbstract vendingConcrete
            (vendingConcreteInit, vendingAbstractInit) (c1, vendingAbsState c1) :=
          (coupledStep_iff _ _ _ _ _).mpr (Or.inr ⟨.insertCoin, .insertCoin, rfl, h01, htrA⟩)
        have hstep2 : CoupledStep vendingMapping vendingAbstract vendingConcrete
            (c1, vendingAbsState c1) (c2, vendingAbsState c2) :=
          (coupledStep_iff _ _ _ _ _).mpr
            (Or.inl ⟨.selectDrink, (vendingMapping.mem_newEvents_iff _).mpr rfl, h12, rfl⟩)
        exact (mem_coupledReachable_iff _ _ _ _ _ _).mpr
          (Relation.ReflTransGen.tail (Relation.ReflTransGen.single hstep1) hstep2)
      have hstab : c2 ∈ vendingConcrete.stable vendingMapping.newEvents := by
        rw [vendingConcrete_stable_iff]
        exact Or.inl (by decide)
      rw [((coupledFDCheck_iff _ _ _ _ _).mp vendingConcrete_coupledFDCheck
        c2 (vendingAbsState c2) hreach).2.1 hstab]
      ext a
      rw [vendingAbstract.mem_refusal_iff]
      cases a with
      | insertCoin =>
        simp only [Set.mem_singleton_iff, reduceCtorEq, iff_false, not_forall, Classical.not_not]
        let s32 : VendingAbstractState := ⟨⟨3, by omega⟩, ⟨2, by omega⟩, by decide⟩
        exact ⟨s32, by decide, by decide, rfl, by decide⟩
      | vend =>
        simp only [Set.mem_singleton_iff, reduceCtorEq, iff_false, not_forall, Classical.not_not]
        let s20 : VendingAbstractState := ⟨⟨2, by omega⟩, ⟨0, by omega⟩, by decide⟩
        exact ⟨s20, by decide, by decide, by decide, by decide⟩
      | restock =>
        simp only [Set.mem_singleton_iff, iff_true]
        intro s' htr
        exact absurd htr.1 (by decide)

/-! ### Formalization Note Witness: Literal `lst:vending2` (`main.tex:214`) -/

/-- Literal version of `lst:vending2` (`main.tex:198-251`) including the printed guard
`selectedDrink = none` on `insert_coin` (`main.tex:214`). -/
def vendingConcreteLiteral : Machine VendingConcreteState VendingConcreteEvent where
  Tr s e s' :=
    match e with
    | .insertCoin =>
        0 < s.soda.1 + s.water.1 ∧ s.coin.1 + 1 ≤ s.soda.1 + s.water.1 ∧
        s.selected = .none ∧
        s'.soda = s.soda ∧ s'.water = s.water ∧
        s'.coin.1 = s.coin.1 + 1 ∧ s'.selected = s.selected
    | _ => vendingConcrete.Tr s e s'
  init := {vendingConcreteInit}

/-- Disproof for the literal `lst:vending2` guard (`main.tex:214`): with `selectedDrink = none`
present in the guard of `insert_coin`, the stable state reached after `[insertCoin, selectDrink]`
refuses `insertCoin`, giving `insertCoin ∈ AbsRefusal(refusal(c2))`, whereas `vendingAbstract`
enables `insertCoin` after `[insertCoin]`. Hence `vendingConcreteLiteral` does not failure-refine
`vendingAbstract`. -/
theorem vendingConcreteLiteral_not_failureRefines :
    ¬ FailureRefines vendingMapping vendingAbstract vendingConcreteLiteral := by
  intro hfail
  let c1 : VendingConcreteState :=
    ⟨⟨2, by omega⟩, ⟨1, by omega⟩, ⟨1, by omega⟩, .none, by decide,
      (fun h ↦ by cases h), (fun h ↦ by cases h)⟩
  let c2 : VendingConcreteState :=
    ⟨⟨2, by omega⟩, ⟨1, by omega⟩, ⟨1, by omega⟩, .soda, by decide,
      (fun _ ↦ ⟨by decide, by decide⟩), (fun h ↦ by cases h)⟩
  have h01 : vendingConcreteLiteral.Tr vendingConcreteInit .insertCoin c1 :=
    ⟨by decide, by decide, rfl, rfl, rfl, by decide, rfl⟩
  have h12 : vendingConcreteLiteral.Tr c1 .selectDrink c2 :=
    ⟨rfl, by decide, rfl, rfl, rfl, Or.inl ⟨rfl, by decide⟩⟩
  have hstab : c2 ∈ vendingConcreteLiteral.stable vendingMapping.newEvents := by
    rw [vendingConcreteLiteral.mem_stable_iff]
    intro e he s' htr
    have he_eq : e = .selectDrink := by
      have hm := (vendingMapping.mem_newEvents_iff e).mp he
      cases e <;> simp [vendingMapping] at hm ⊢
    subst he_eq
    exact absurd htr.1 (by decide)
  have hfailC : ([.insertCoin, .selectDrink], vendingConcreteLiteral.refusal c2) ∈
      vendingConcreteLiteral.failures vendingMapping.newEvents :=
    (vendingConcreteLiteral.mem_failures_iff _ _ _).mpr
      ⟨vendingConcreteInit, rfl, c2, LTS.MTr.stepL h01 (LTS.MTr.single _ h12), hstab, rfl⟩
  have hfailA := (failureRefines_iff _ _ _).mp hfail _ _ hfailC
  rw [vendingMapping_example_concealRename, vendingAbstract.mem_failures_empty_iff] at hfailA
  obtain ⟨a₀, ha₀, s_a, hmtrA, hrefA⟩ := hfailA
  change a₀ = vendingAbstractInit at ha₀
  subst ha₀
  let s31 : VendingAbstractState := ⟨⟨3, by omega⟩, ⟨1, by omega⟩, by decide⟩
  let s32 : VendingAbstractState := ⟨⟨3, by omega⟩, ⟨2, by omega⟩, by decide⟩
  have h01A : vendingAbstract.Tr vendingAbstractInit .insertCoin s31 :=
    ⟨by decide, by decide, rfl, by decide⟩
  have hsa : s_a = s31 := by
    let _ : vendingAbstract.toLTS.Deterministic := vendingAbstract_deterministic
    exact LTS.Deterministic.eq_of_mTr hmtrA (LTS.MTr.single _ h01A)
  subst hsa
  have hins_ref : VendingAbstractEvent.insertCoin ∈
      vendingMapping.absRefusal (vendingConcreteLiteral.refusal c2) := by
    rw [vendingMapping.mem_absRefusal_iff]
    intro e hmap
    have he : e = .insertCoin := by cases e <;> simp [vendingMapping] at hmap ⊢
    subst he
    rw [vendingConcreteLiteral.mem_refusal_iff]
    intro s' htr
    exact absurd htr.2.2.1 (by decide)
  rw [hrefA, vendingAbstract.mem_refusal_iff] at hins_ref
  exact hins_ref s32 ⟨by decide, by decide, rfl, by decide⟩

/-! ## Section 2: Nondeterministic vs. Event-Deterministic Example (`lst:nondet`–`lst:evdet`) -/

/-- Events `{a, b}` for `lst:nondet` and `lst:concrete` (`main.tex:552-597`). -/
inductive ABEvent : Type
  | a
  | b
  deriving DecidableEq

/-- Non-deterministic abstract machine `A` (`lst:nondet`, `main.tex:552-573`):
`pc = 0 -a-> pc ∈ {1, 2}` and `pc = 2 -b-> pc = 3`. -/
def nondetAbstract : Machine (Fin 4) ABEvent where
  Tr s e s' :=
    match e with
    | .a => s.1 = 0 ∧ (s'.1 = 1 ∨ s'.1 = 2)
    | .b => s.1 = 2 ∧ s'.1 = 3
  init := {⟨0, by omega⟩}

/-- Concrete refinement `C` (`lst:concrete`, `main.tex:576-597`):
`pc = 0 -a-> pc = 1` and `pc = 2 -b-> pc = 3`. -/
def nondetConcrete : Machine (Fin 4) ABEvent where
  Tr s e s' :=
    match e with
    | .a => s.1 = 0 ∧ s'.1 = 1
    | .b => s.1 = 2 ∧ s'.1 = 3
  init := {⟨0, by omega⟩}

/-- `nondetConcrete` is a failure divergence refinement of `nondetAbstract` (`main.tex:533`). -/
theorem nondet_failureDivergenceRefines :
    FailureDivergenceRefines (EventMapping.id ABEvent) nondetAbstract nondetConcrete := by
  rw [failureDivergenceRefines_iff]
  refine ⟨?_, by rw [EventMapping.newEvents_id, nondetConcrete.divergence_empty]⟩
  rw [failureRefines_iff]
  intro σ X hfail
  rw [nondetConcrete.mem_failures_iff] at hfail
  obtain ⟨s₀, hs₀, s, hmtr, _, rfl⟩ := hfail
  change s₀ = ⟨0, by omega⟩ at hs₀
  subst hs₀
  rw [EventMapping.concealRename_id, EventMapping.absRefusal_id,
    nondetAbstract.mem_failures_empty_iff]
  cases σ with
  | nil =>
    obtain rfl := hmtr.nil_eq
    refine ⟨⟨0, by omega⟩, rfl, ⟨0, by omega⟩, .refl, ?_⟩
    ext e
    rw [nondetConcrete.mem_refusal_iff, nondetAbstract.mem_refusal_iff]
    cases e with
    | a =>
      constructor
      · intro h
        exact absurd (h ⟨1, by omega⟩ ⟨rfl, rfl⟩) id
      · intro h
        exact absurd (h ⟨1, by omega⟩ ⟨rfl, Or.inl rfl⟩) id
    | b =>
      constructor
      · intro _ s' htr; exact absurd htr.1 (by decide)
      · intro _ s' htr; exact absurd htr.1 (by decide)
  | cons e es =>
    rw [LTS.MTr.cons_iff] at hmtr
    obtain ⟨s₁, htr₁, hmtr₁⟩ := hmtr
    cases e with
    | b => exact absurd htr₁.1 (by decide)
    | a =>
      have hs₁ : s₁ = ⟨1, by omega⟩ := Fin.ext htr₁.2
      subst hs₁
      cases es with
      | nil =>
        obtain rfl := hmtr₁.nil_eq
        refine ⟨⟨0, by omega⟩, rfl, ⟨1, by omega⟩,
          LTS.MTr.single _ ⟨rfl, Or.inl rfl⟩, ?_⟩
        ext e
        rw [nondetConcrete.mem_refusal_iff, nondetAbstract.mem_refusal_iff]
        cases e <;> simp [nondetConcrete, nondetAbstract]
      | cons e₂ es₂ =>
        rw [LTS.MTr.cons_iff] at hmtr₁
        obtain ⟨_, htr₂, _⟩ := hmtr₁
        cases e₂ <;> exact absurd htr₂.1 (by decide)

/-- `nondetAbstract` is NOT event deterministic (`main.tex:535`): after `[a]`, state `1` refuses
`{a, b}` while state `2` refuses `{a}`. -/
theorem nondetAbstract_not_eventDeterministic : ¬ nondetAbstract.EventDeterministic := by
  intro hdet
  have h1 : ([ABEvent.a], nondetAbstract.refusal ⟨1, by omega⟩) ∈ nondetAbstract.failures ∅ :=
    (nondetAbstract.mem_failures_empty_iff _ _).mpr
      ⟨⟨0, by omega⟩, rfl, ⟨1, by omega⟩, LTS.MTr.single _ ⟨rfl, Or.inl rfl⟩, rfl⟩
  have h2 : ([ABEvent.a], nondetAbstract.refusal ⟨2, by omega⟩) ∈ nondetAbstract.failures ∅ :=
    (nondetAbstract.mem_failures_empty_iff _ _).mpr
      ⟨⟨0, by omega⟩, rfl, ⟨2, by omega⟩, LTS.MTr.single _ ⟨rfl, Or.inr rfl⟩, rfl⟩
  have heq := (nondetAbstract.eventDeterministic_iff).mp hdet [ABEvent.a] _ _ h1 h2
  have hb1 : ABEvent.b ∈ nondetAbstract.refusal ⟨1, by omega⟩ := by
    rw [nondetAbstract.mem_refusal_iff]
    intro s' htr
    exact absurd htr.1 (by decide)
  rw [heq, nondetAbstract.mem_refusal_iff] at hb1
  exact hb1 ⟨3, by omega⟩ ⟨rfl, rfl⟩

/-- **Sharpness of `EventDeterministic` in Proposition 2** (`main.tex:533-535`):
`nondetConcrete` failure-divergence refines `nondetAbstract`, yet `[a, b]` is a trace of
`nondetAbstract` with no counterpart in `nondetConcrete`. -/
theorem nondet_trace_not_preserved :
    [ABEvent.a, ABEvent.b] ∈ nondetAbstract.traces ∧
    [ABEvent.a, ABEvent.b] ∉
      (EventMapping.id ABEvent).concealRenameSet nondetConcrete.traces := by
  constructor
  · exact (nondetAbstract.mem_traces_iff _).mpr
      ⟨⟨0, by omega⟩, rfl, ⟨3, by omega⟩,
        LTS.MTr.stepL (s2 := ⟨2, by omega⟩) ⟨rfl, Or.inr rfl⟩ (LTS.MTr.single _ ⟨rfl, rfl⟩)⟩
  · rw [EventMapping.concealRenameSet_id, nondetConcrete.mem_traces_iff]
    rintro ⟨s₀, hs₀, s, hmtr⟩
    change s₀ = ⟨0, by omega⟩ at hs₀
    subst hs₀
    rw [LTS.MTr.cons_iff] at hmtr
    obtain ⟨s₁, htr₁, hmtr₁⟩ := hmtr
    have hs₁ : s₁ = ⟨1, by omega⟩ := Fin.ext htr₁.2
    subst hs₁
    rw [LTS.MTr.cons_iff] at hmtr₁
    obtain ⟨_, htr₂, _⟩ := hmtr₁
    exact absurd htr₂.1 (by decide)

/-- Events of the parameterized event-deterministic rewrite `ADet` (`lst:evdet`,
`main.tex:600-622`): `a(1)`, `a(2)`, and `b`. -/
inductive DetABEvent : Type
  | a1
  | a2
  | b
  deriving DecidableEq

/-- Event-deterministic rewrite `ADet` of `A` (`lst:evdet`, `main.tex:600-622`). -/
def detAbstract : Machine (Fin 4) DetABEvent where
  Tr s e s' :=
    match e with
    | .a1 => s.1 = 0 ∧ s'.1 = 1
    | .a2 => s.1 = 0 ∧ s'.1 = 2
    | .b => s.1 = 2 ∧ s'.1 = 3
  init := {⟨0, by omega⟩}

/-- `detAbstract` (`lst:evdet`) is event deterministic (`main.tex:635`). -/
theorem detAbstract_eventDeterministic : detAbstract.EventDeterministic := by
  have hdet : detAbstract.toLTS.Deterministic := by
    constructor
    intro s e s₁ s₂ h₁ h₂
    cases e <;> exact Fin.ext (by rw [h₁.2, h₂.2])
  exact Machine.eventDeterministic_of_deterministic hdet Set.subsingleton_singleton

/-! ### CSP Internal Choice Example (`main.tex:503-518`) -/

/-- Events `{tau, a, b}` modeling the CSP internal-choice example
`A = a → STOP ⊓ b → STOP` vs. `C = a → STOP` (`main.tex:503-518`). -/
inductive CSPChoiceEvent : Type
  | tau
  | a
  | b
  deriving DecidableEq

/-- Event mapping concealing CSP internal `tau` while preserving `a` and `b`. -/
def cspChoiceMapping : EventMapping CSPChoiceEvent ABEvent where
  eventMap e := match e with | .tau => none | .a => some .a | .b => some .b
  surjective e := match e with | .a => ⟨.a, rfl⟩ | .b => ⟨.b, rfl⟩

/-- CSP process `A = a → STOP ⊓ b → STOP` (`main.tex:504`): initial state `0` branches via `tau`
to `1` (enabling `a` to `3`) and `2` (enabling `b` to `4`). -/
def cspInternalChoiceAbstract : Machine (Fin 5) CSPChoiceEvent where
  Tr s e s' :=
    match e with
    | .tau => s.1 = 0 ∧ (s'.1 = 1 ∨ s'.1 = 2)
    | .a => s.1 = 1 ∧ s'.1 = 3
    | .b => s.1 = 2 ∧ s'.1 = 4
  init := {⟨0, by omega⟩}

/-- CSP process `C = a → STOP` (`main.tex:504`). -/
def cspInternalChoiceConcrete : Machine (Fin 2) ABEvent where
  Tr s e s' := match e with | .a => s.1 = 0 ∧ s'.1 = 1 | .b => False
  init := {⟨0, by omega⟩}

/-- Formalization of the CSP internal-choice example (`main.tex:503-518`): when internal `tau`
actions are permitted in the abstract process `A = a → STOP ⊓ b → STOP`, every failure trace of
`C = a → STOP` appears among the concealed failure traces of `A`, yet `[b]` is a concealed trace
of `A` with no counterpart in `C`. -/
theorem cspInternalChoice_example :
    (∀ σ X, (σ, X) ∈ cspInternalChoiceConcrete.failures ∅ →
      ∃ σ' X', (σ', X') ∈ cspInternalChoiceAbstract.failures cspChoiceMapping.newEvents ∧
        cspChoiceMapping.concealRename σ' = σ ∧ cspChoiceMapping.absRefusal X' = X) ∧
    [ABEvent.b] ∈ cspChoiceMapping.concealRenameSet cspInternalChoiceAbstract.traces ∧
    [ABEvent.b] ∉ cspInternalChoiceConcrete.traces := by
  have hstab1 : (⟨1, by omega⟩ : Fin 5) ∈
      cspInternalChoiceAbstract.stable cspChoiceMapping.newEvents := by
    rw [cspInternalChoiceAbstract.mem_stable_iff]
    intro e he s' htr
    have htau : e = .tau := by
      have hm := (cspChoiceMapping.mem_newEvents_iff e).mp he
      cases e <;> simp [cspChoiceMapping] at hm ⊢
    subst htau
    exact absurd htr.1 (by decide)
  have hstab3 : (⟨3, by omega⟩ : Fin 5) ∈
      cspInternalChoiceAbstract.stable cspChoiceMapping.newEvents := by
    rw [cspInternalChoiceAbstract.mem_stable_iff]
    intro e he s' htr
    have htau : e = .tau := by
      have hm := (cspChoiceMapping.mem_newEvents_iff e).mp he
      cases e <;> simp [cspChoiceMapping] at hm ⊢
    subst htau
    exact absurd htr.1 (by decide)
  refine ⟨?_, ?_, ?_⟩
  · intro σ X hfail
    rw [cspInternalChoiceConcrete.mem_failures_empty_iff] at hfail
    obtain ⟨s₀, hs₀, s, hmtr, rfl⟩ := hfail
    change s₀ = ⟨0, by omega⟩ at hs₀
    subst hs₀
    cases σ with
    | nil =>
      obtain rfl := hmtr.nil_eq
      refine ⟨[.tau], cspInternalChoiceAbstract.refusal ⟨1, by omega⟩,
        (cspInternalChoiceAbstract.mem_failures_iff _ _ _).mpr
          ⟨⟨0, by omega⟩, rfl, ⟨1, by omega⟩, LTS.MTr.single _ ⟨rfl, Or.inl rfl⟩, hstab1, rfl⟩,
        ?_, ?_⟩
      · rw [cspChoiceMapping.concealRename_cons_new
          ((cspChoiceMapping.mem_newEvents_iff _).mpr rfl), cspChoiceMapping.concealRename_nil]
      · ext e
        rw [cspChoiceMapping.mem_absRefusal_iff, cspInternalChoiceConcrete.mem_refusal_iff]
        cases e with
        | a =>
          constructor
          · intro h s' htr
            have ha := h .a rfl
            rw [cspInternalChoiceAbstract.mem_refusal_iff] at ha
            exact ha ⟨3, by omega⟩ ⟨rfl, rfl⟩
          · intro h
            exact absurd (h ⟨1, by omega⟩ ⟨rfl, rfl⟩) id
        | b =>
          constructor
          · intro _ _ htr; exact htr
          · intro _ e' hmap
            have he' : e' = .b := by cases e' <;> simp [cspChoiceMapping] at hmap ⊢
            subst he'
            rw [cspInternalChoiceAbstract.mem_refusal_iff]
            intro _ htr
            exact absurd htr.1 (by decide)
    | cons e es =>
      rw [LTS.MTr.cons_iff] at hmtr
      obtain ⟨s₁, htr₁, hmtr₁⟩ := hmtr
      cases e with
      | b => exact htr₁.elim
      | a =>
        have hs₁ : s₁ = ⟨1, by omega⟩ := Fin.ext htr₁.2
        subst hs₁
        cases es with
        | nil =>
          obtain rfl := hmtr₁.nil_eq
          refine ⟨[.tau, .a], cspInternalChoiceAbstract.refusal ⟨3, by omega⟩,
            (cspInternalChoiceAbstract.mem_failures_iff _ _ _).mpr
              ⟨⟨0, by omega⟩, rfl, ⟨3, by omega⟩,
                LTS.MTr.stepL (s2 := ⟨1, by omega⟩) ⟨rfl, Or.inl rfl⟩ (LTS.MTr.single _ ⟨rfl, rfl⟩),
                hstab3, rfl⟩,
            ?_, ?_⟩
          · rw [cspChoiceMapping.concealRename_cons_new
              ((cspChoiceMapping.mem_newEvents_iff _).mpr rfl),
              cspChoiceMapping.concealRename_cons_visible rfl, cspChoiceMapping.concealRename_nil]
          · ext e
            rw [cspChoiceMapping.mem_absRefusal_iff, cspInternalChoiceConcrete.mem_refusal_iff]
            cases e with
            | a =>
              constructor
              · intro _ _ htr; exact absurd htr.1 (by decide)
              · intro _ e' hmap
                have he' : e' = .a := by cases e' <;> simp [cspChoiceMapping] at hmap ⊢
                subst he'
                rw [cspInternalChoiceAbstract.mem_refusal_iff]
                intro _ htr
                exact absurd htr.1 (by decide)
            | b =>
              constructor
              · intro _ _ htr; exact htr
              · intro _ e' hmap
                have he' : e' = .b := by cases e' <;> simp [cspChoiceMapping] at hmap ⊢
                subst he'
                rw [cspInternalChoiceAbstract.mem_refusal_iff]
                intro _ htr
                exact absurd htr.1 (by decide)
        | cons e₂ es₂ =>
          rw [LTS.MTr.cons_iff] at hmtr₁
          obtain ⟨_, htr₂, _⟩ := hmtr₁
          cases e₂ with
          | a => exact absurd htr₂.1 (by decide)
          | b => exact htr₂.elim
  · rw [cspChoiceMapping.mem_concealRenameSet_iff]
    refine ⟨[.tau, .b], (cspInternalChoiceAbstract.mem_traces_iff _).mpr
      ⟨⟨0, by omega⟩, rfl, ⟨4, by omega⟩,
        LTS.MTr.stepL (s2 := ⟨2, by omega⟩) ⟨rfl, Or.inr rfl⟩ (LTS.MTr.single _ ⟨rfl, rfl⟩)⟩, ?_⟩
    rw [cspChoiceMapping.concealRename_cons_new ((cspChoiceMapping.mem_newEvents_iff _).mpr rfl),
      cspChoiceMapping.concealRename_cons_visible rfl, cspChoiceMapping.concealRename_nil]
  · rw [cspInternalChoiceConcrete.mem_traces_iff]
    rintro ⟨s₀, _, _, hmtr⟩
    rw [LTS.MTr.cons_iff] at hmtr
    obtain ⟨_, htr, _⟩ := hmtr
    exact htr.elim

/-! ## Section 3: Sharpness of Remaining Hypotheses in Propositions 1 and 2 -/

/-- Events `{tau, act}` used for sharpness counterexamples (`tau ∈ 𝒩_C`, `act ↦ ()`). -/
inductive SkipActEvent : Type
  | tau
  | act
  deriving DecidableEq

/-- Event mapping sending `tau` to `skip` (`none`) and `act` to `()`. -/
def skipActMapping : EventMapping SkipActEvent Unit where
  eventMap e := match e with | .tau => none | .act => some ()
  surjective _ := ⟨.act, rfl⟩

/-- Abstract 2-state machine with a single transition `0 -()-> 1`. -/
def unitStepAbstract : Machine (Fin 2) Unit where
  Tr s _ s' := s.1 = 0 ∧ s'.1 = 1
  init := {⟨0, by omega⟩}

/-- `unitStepAbstract` is event deterministic. -/
private theorem unitStepAbstract_eventDeterministic : unitStepAbstract.EventDeterministic := by
  have hdet : unitStepAbstract.toLTS.Deterministic := by
    constructor
    intro s _ s₁ s₂ h₁ h₂
    exact Fin.ext (by rw [h₁.2, h₂.2])
  exact Machine.eventDeterministic_of_deterministic hdet Set.subsingleton_singleton

/-- **Sharpness of `divergence_C = ∅`** in Propositions 1 and 2: a 1-state concrete machine with a
`skip` self-loop satisfies `FailureRefines`, `TraceRefines`, `Finite S_C`, `C.init.Nonempty`, and
`A.EventDeterministic`, yet violates both Proposition 1 (no stable-ending trace in `Π`) and
Proposition 2 (`[()] ∈ traces(A) \ τ(traces(C))`). -/
theorem sharpness_divergence_free :
    ∃ (C : Machine Unit SkipActEvent),
      C.init.Nonempty ∧
      unitStepAbstract.EventDeterministic ∧
      TraceRefines skipActMapping unitStepAbstract C ∧
      FailureRefines skipActMapping unitStepAbstract C ∧
      C.divergence skipActMapping.newEvents ≠ ∅ ∧
      ({ π ∈ C.traces | skipActMapping.concealRename π = [] }.Nonempty ∧
        ¬ ∃ π ∈ { π ∈ C.traces | skipActMapping.concealRename π = [] },
            ∃ s₀ ∈ C.init, ∃ s, C.MTr s₀ π s ∧ s ∈ C.stable skipActMapping.newEvents) ∧
      ¬ (unitStepAbstract.traces ⊆ skipActMapping.concealRenameSet C.traces) := by
  let C : Machine Unit SkipActEvent :=
    { Tr := fun _ e _ ↦ e = .tau
      init := {()} }
  have hno_stab : ∀ s : Unit, s ∉ C.stable skipActMapping.newEvents := by
    intro s hstab
    rw [C.mem_stable_iff] at hstab
    exact hstab .tau ((skipActMapping.mem_newEvents_iff _).mpr rfl) () rfl
  have honly_tau : ∀ s₀ π s, C.MTr s₀ π s → ∀ e ∈ π, e ∈ skipActMapping.newEvents := by
    intro s₀ π s hmtr
    induction hmtr with
    | refl => intro _ h; exact absurd h List.not_mem_nil
    | stepL htr _ ih =>
      intro e he
      rcases List.mem_cons.mp he with rfl | htl
      · have htau : e = .tau := htr
        rw [htau]
        exact (skipActMapping.mem_newEvents_iff _).mpr rfl
      · exact ih e htl
  refine ⟨C, ⟨(), rfl⟩, unitStepAbstract_eventDeterministic, ?_, ?_, ?_, ⟨?_, ?_⟩, ?_⟩
  · rw [traceRefines_iff]
    intro π hπ
    rw [C.mem_traces_iff] at hπ
    obtain ⟨s₀, _, s, hmtr⟩ := hπ
    rw [skipActMapping.concealRename_eq_nil_of_mem_newEvents (honly_tau s₀ π s hmtr)]
    exact Machine.nil_mem_traces ⟨⟨0, by omega⟩, rfl⟩
  · rw [failureRefines_iff]
    intro σ X hfail
    rw [C.mem_failures_iff] at hfail
    obtain ⟨_, _, s, _, hstab, _⟩ := hfail
    exact absurd hstab (hno_stab s)
  · intro hemp
    have hmem : () ∈ C.divergence skipActMapping.newEvents :=
      (C.mem_divergence_iff _ _).mpr
        ⟨[.tau], List.cons_ne_nil _ _,
          fun e he ↦ by
            simp only [List.mem_singleton] at he
            exact he ▸ (skipActMapping.mem_newEvents_iff _).mpr rfl,
          LTS.MTr.single _ rfl⟩
    rw [hemp] at hmem
    exact hmem
  · exact ⟨[], (C.mem_traces_iff _).mpr ⟨(), rfl, (), .refl⟩, skipActMapping.concealRename_nil⟩
  · rintro ⟨_, _, _, _, s, _, hstab⟩
    exact hno_stab s hstab
  · intro hsub
    have hunit : [()] ∈ unitStepAbstract.traces :=
      (unitStepAbstract.mem_traces_iff _).mpr
        ⟨⟨0, by omega⟩, rfl, ⟨1, by omega⟩, LTS.MTr.single _ ⟨rfl, rfl⟩⟩
    have hmem := (skipActMapping.mem_concealRenameSet_iff _ _).mp (hsub hunit)
    obtain ⟨π, hπ, hτ⟩ := hmem
    rw [C.mem_traces_iff] at hπ
    obtain ⟨s₀, _, s, hmtr⟩ := hπ
    rw [skipActMapping.concealRename_eq_nil_of_mem_newEvents (honly_tau s₀ π s hmtr)] at hτ
    cases hτ

/-- **Sharpness of `Finite S_C`** in Propositions 1 and 2: an infinite-state concrete machine on
`ℕ` with `n -tau-> n + 1` has `divergence_C = ∅`, satisfies `FailureDivergenceRefines` and
`TraceDivergenceRefines` against `unitStepAbstract`, yet violates both Proposition 1 and
Proposition 2. -/
theorem sharpness_finite_concrete :
    ∃ (C : Machine ℕ SkipActEvent),
      C.init.Nonempty ∧
      unitStepAbstract.EventDeterministic ∧
      TraceDivergenceRefines skipActMapping unitStepAbstract C ∧
      FailureDivergenceRefines skipActMapping unitStepAbstract C ∧
      ({ π ∈ C.traces | skipActMapping.concealRename π = [] }.Nonempty ∧
        ¬ ∃ π ∈ { π ∈ C.traces | skipActMapping.concealRename π = [] },
            ∃ s₀ ∈ C.init, ∃ s, C.MTr s₀ π s ∧ s ∈ C.stable skipActMapping.newEvents) ∧
      ¬ (unitStepAbstract.traces ⊆ skipActMapping.concealRenameSet C.traces) := by
  let C : Machine ℕ SkipActEvent :=
    { Tr := fun n e m ↦ e = .tau ∧ m = n + 1
      init := {0} }
  have hno_stab : ∀ n : ℕ, n ∉ C.stable skipActMapping.newEvents := by
    intro n hstab
    rw [C.mem_stable_iff] at hstab
    exact hstab .tau ((skipActMapping.mem_newEvents_iff _).mpr rfl) (n + 1) ⟨rfl, rfl⟩
  have hmtr_add : ∀ n π m, C.MTr n π m →
      m = n + π.length ∧ ∀ e ∈ π, e ∈ skipActMapping.newEvents := by
    intro n π m hmtr
    induction hmtr with
    | refl => exact ⟨by simp, fun _ h ↦ absurd h List.not_mem_nil⟩
    | stepL htr _ ih =>
      refine ⟨by simp [ih.1, htr.2]; omega, ?_⟩
      intro e he
      rcases List.mem_cons.mp he with rfl | htl
      · have htau : e = .tau := htr.1
        rw [htau]
        exact (skipActMapping.mem_newEvents_iff _).mpr rfl
      · exact ih.2 e htl
  have hdiv : C.divergence skipActMapping.newEvents = ∅ := by
    ext n
    simp only [Set.mem_empty_iff_false, iff_false]
    intro hd
    rw [C.mem_divergence_iff] at hd
    obtain ⟨σ, hne, _, hmtr⟩ := hd
    have hlen : 0 < σ.length := List.length_pos_of_ne_nil hne
    have hadd := (hmtr_add n σ n hmtr).1
    omega
  have htr_ref : TraceRefines skipActMapping unitStepAbstract C := by
    rw [traceRefines_iff]
    intro π hπ
    rw [C.mem_traces_iff] at hπ
    obtain ⟨s₀, _, s, hmtr⟩ := hπ
    rw [skipActMapping.concealRename_eq_nil_of_mem_newEvents (hmtr_add s₀ π s hmtr).2]
    exact Machine.nil_mem_traces ⟨⟨0, by omega⟩, rfl⟩
  have hfail_ref : FailureRefines skipActMapping unitStepAbstract C := by
    rw [failureRefines_iff]
    intro σ X hfail
    rw [C.mem_failures_iff] at hfail
    obtain ⟨_, _, s, _, hstab, _⟩ := hfail
    exact absurd hstab (hno_stab s)
  refine ⟨C, ⟨0, rfl⟩, unitStepAbstract_eventDeterministic,
    (traceDivergenceRefines_iff _ _ _).mpr ⟨htr_ref, hdiv⟩,
    (failureDivergenceRefines_iff _ _ _).mpr ⟨hfail_ref, hdiv⟩,
    ⟨⟨[], (C.mem_traces_iff _).mpr ⟨0, rfl, 0, .refl⟩, skipActMapping.concealRename_nil⟩, ?_⟩,
    ?_⟩
  · rintro ⟨_, _, _, _, s, _, hstab⟩
    exact hno_stab s hstab
  · intro hsub
    have hunit : [()] ∈ unitStepAbstract.traces :=
      (unitStepAbstract.mem_traces_iff _).mpr
        ⟨⟨0, by omega⟩, rfl, ⟨1, by omega⟩, LTS.MTr.single _ ⟨rfl, rfl⟩⟩
    have hmem := (skipActMapping.mem_concealRenameSet_iff _ _).mp (hsub hunit)
    obtain ⟨π, hπ, hτ⟩ := hmem
    rw [C.mem_traces_iff] at hπ
    obtain ⟨s₀, _, s, hmtr⟩ := hπ
    rw [skipActMapping.concealRename_eq_nil_of_mem_newEvents (hmtr_add s₀ π s hmtr).2] at hτ
    cases hτ

/-- **Sharpness of `C.init.Nonempty`** in Proposition 2: a finite concrete machine with empty
initial set satisfies `FailureDivergenceRefines` vacuously while failing `traces(A) ⊆ τ(traces(C))`.
-/
theorem sharpness_concrete_init_nonempty :
    ∃ (C : Machine Unit Unit),
      unitStepAbstract.EventDeterministic ∧
      FailureDivergenceRefines (EventMapping.id Unit) unitStepAbstract C ∧
      ¬ (unitStepAbstract.traces ⊆ (EventMapping.id Unit).concealRenameSet C.traces) := by
  let C : Machine Unit Unit := { Tr := fun _ _ _ ↦ False, init := ∅ }
  refine ⟨C, unitStepAbstract_eventDeterministic, ?_, ?_⟩
  · rw [failureDivergenceRefines_iff]
    refine ⟨?_, by rw [EventMapping.newEvents_id, C.divergence_empty]⟩
    rw [failureRefines_iff]
    intro σ X hfail
    rw [C.mem_failures_iff] at hfail
    obtain ⟨_, hs₀, _⟩ := hfail
    exact hs₀.elim
  · intro hsub
    have hnil : [] ∈ unitStepAbstract.traces := Machine.nil_mem_traces ⟨⟨0, by omega⟩, rfl⟩
    have hmem := ((EventMapping.id Unit).mem_concealRenameSet_iff _ _).mp (hsub hnil)
    obtain ⟨π, hπ, _⟩ := hmem
    rw [C.mem_traces_iff] at hπ
    obtain ⟨_, hs₀, _⟩ := hπ
    exact hs₀.elim

/-- **Sharpness of `Finite S_A`** for reverse infinite-trace inclusion under
`TraceDivergenceRefines`: an infinite-state abstract machine with disjoint finite chains of every
length `n : ℕ` admits every finite trace `()^n` (so `A ⊑_td C` for the 1-state `()`-loop `C`),
yet `A` has no infinite trace. -/
theorem sharpness_finite_abstract_infTraces :
    ∃ (A : Machine (ℕ × ℕ) Unit) (C : Machine Unit Unit),
      TraceDivergenceRefines (EventMapping.id Unit) A C ∧
      ¬ ((EventMapping.id Unit).concealRenameInfSet C.infTraces ⊆ A.infTraces) := by
  let A : Machine (ℕ × ℕ) Unit :=
    { Tr := fun p _ q ↦ p.1 = q.1 ∧ p.2 = q.2 + 1
      init := { p | p.2 = p.1 } }
  let C : Machine Unit Unit :=
    { Tr := fun _ _ _ ↦ True
      init := {()} }
  have hreach : ∀ n k, A.MTr (n, k) (List.replicate k ()) (n, 0) := by
    intro n k
    induction k with
    | zero => exact .refl
    | succ k ih =>
      exact LTS.MTr.stepL (s2 := (n, k)) ⟨rfl, rfl⟩ ih
  have hlist_rep : ∀ σ : List Unit, σ = List.replicate σ.length () := by
    intro σ
    induction σ with
    | nil => rfl
    | cons u us ih =>
      cases u
      simp only [List.length_cons, List.replicate_succ]
      exact congrArg (List.cons ()) ih
  refine ⟨A, C, ?_, ?_⟩
  · rw [traceDivergenceRefines_iff]
    refine ⟨?_, by rw [EventMapping.newEvents_id, C.divergence_empty]⟩
    rw [traceRefines_iff]
    intro π _
    rw [EventMapping.concealRename_id, A.mem_traces_iff]
    refine ⟨(π.length, π.length), rfl, (π.length, 0), ?_⟩
    have hrep := hlist_rep π
    have hmtr := hreach π.length π.length
    rwa [← hrep] at hmtr
  · intro hsub
    have hc : ωSequence.const () ∈ C.infTraces :=
      (C.mem_infTraces_iff _).mpr ⟨ωSequence.const (), rfl, fun _ ↦ trivial⟩
    have hrel : (EventMapping.id Unit).ConcealRenameInf (ωSequence.const ()) (ωSequence.const ()) :=
      ((EventMapping.id Unit).concealRenameInf_iff _ _).mpr
        ⟨id, strictMono_id, fun _ ↦ EventMapping.eventMap_id _,
          fun k hk ↦ absurd rfl (hk k)⟩
    have hmem : ωSequence.const () ∈ A.infTraces :=
      hsub (((EventMapping.id Unit).mem_concealRenameInfSet_iff _ _).mpr
        ⟨ωSequence.const (), hc, hrel⟩)
    rw [A.mem_infTraces_iff] at hmem
    obtain ⟨ss, _, hexec⟩ := hmem
    have hdec : ∀ k, (ss 0).2 = (ss k).2 + k := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        have htr := (hexec k).2
        omega
    have hbad := hdec ((ss 0).2 + 1)
    omega

end Papers.arxiv_2505_19069

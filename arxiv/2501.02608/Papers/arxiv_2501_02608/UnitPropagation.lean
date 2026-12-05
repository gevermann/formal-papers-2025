module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Basel Khouri, Yakir Vizel, "Revisiting
   DRUP-based Interpolants with CaDiCaL 2.0", arXiv:2501.02608,
   https://arxiv.org/abs/2501.02608. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Logics.Propositional.CNF.UnitPropagation
public import Papers.arxiv_2501_02608.Defs

import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Dedup

/-!
# Unit Propagation, Conflict Analysis, and the RUP–TVR Equivalence (`arXiv:2501.02608`)

This module formalizes operational unit propagation with reason clauses, strategy-parameterized
unit propagation (including standard UP, core-prioritized UP, and color-ordered propagation from
Section 3.3 of `arXiv:2501.02608`), conflict analysis (`RUP()` / `analyze_core()`), the
equivalence between Reverse Unit Propagation and trivial resolution (Lemma `[\cite{21}]`,
`main.tex:227-229`), and the bridge to `Cslib.Logic.PL.CNF.unitPropagate`.

## Main definitions

- `trailOf`, `UPReasonTrace`: operational unit propagation traces recording reason clauses
  (`main.tex:214-215, 285-287`).
- `UnitSelectionStrategy`, `standardUnitStrategy`, `coreFirstUnitStrategy`,
  `colorOrderedUnitStrategy`, `runUPWithStrategy`, `checkRUP`: computable strategy-parameterized
  unit propagation and RUP checking (`main.tex:363-368`).
- `analyzeConflictTail`: backward conflict analysis extracting a trivial resolution chain and
  distinct pivots from a conflict trace (`main.tex:285-287, 343, 359`).

## Main results

- `rup_sound`: soundness of Reverse Unit Propagation (`G ⊢_UP c → G ⊨ c`).
- `runUPWithStrategy_isSome_iff`: confluence / order-independence of UP across all valid
  unit-selection strategies, including `colorOrderedUnitStrategy` and `coreFirstUnitStrategy`.
- `rup_iff_derivesTVR` and `rup_nil_iff_derivesTVRExact`: Lemma `[\cite{21}]` (`main.tex:227-229`),
  showing `G ⊢_UP c ↔ G ⊢_TVR c` for non-tautological `c`, and exact equivalence for `c = []`.
- `hasRUP_iff_nil_mem_unitPropagate` and `hasRUP_iff_nil_mem_unitPropagate_dedup`: equivalence
  with `Cslib.Logic.PL.CNF.unitPropagate`.
- `exists_rup_not_derivesTVRExact`, `exists_tautology_rup_not_derivesTVR`,
  `exists_distinct_chain_derivations`: formalization-note counterexamples for subsumption and
  tautologies, and witness for non-uniqueness of derivation witnesses (`main.tex:364`).
-/

public section

namespace Papers.arxiv_2501_02608

open Cslib.Logic.PL

section SoundnessAndTraces

variable {V : Type*}

/-- Every literal derived by UP is true under any assignment satisfying both `G` and `τ₀`. -/
theorem UPDerives.eval_eq_true {G : CNF V} {τ₀ : List (Literal V)} {l : Literal V}
    (h : UPDerives G τ₀ l) {σ : V → Bool} (hG : G.eval σ = true)
    (hτ : ∀ m ∈ τ₀, Literal.eval σ m = true) : Literal.eval σ l = true := by
  induction h with
  | init hl => exact hτ _ hl
  | @unit d l hd hl _ ih =>
    have hc : d.eval σ = true := (CNF.eval_eq_true_iff σ G).1 hG d hd
    rw [Clause.eval_eq_true_iff] at hc
    obtain ⟨m, hm, hσm⟩ := hc
    by_cases hml : m = l
    · subst hml
      exact (Literal.eval_eq_true_iff σ m).2 hσm
    · have hneg := ih m hm hml
      rw [Literal.eval_negate, Bool.not_eq_true'] at hneg
      have hmtrue : Literal.eval σ m = true := (Literal.eval_eq_true_iff σ m).2 hσm
      exact Bool.noConfusion (hmtrue.symm.trans hneg)

/-- If UP derives a conflict from `G` and `τ₀`, no assignment satisfies both `G` and `τ₀`. -/
theorem UPConflict.not_eval {G : CNF V} {τ₀ : List (Literal V)} (h : UPConflict G τ₀)
    {σ : V → Bool} (hG : G.eval σ = true) (hτ : ∀ m ∈ τ₀, Literal.eval σ m = true) : False := by
  cases h with
  | complementary h₁ h₂ =>
    have e₁ := h₁.eval_eq_true hG hτ
    have e₂ := h₂.eval_eq_true hG hτ
    rw [Literal.eval_negate, e₁] at e₂
    exact Bool.noConfusion e₂
  | falsified hd hf =>
    have hc : Clause.eval σ _ = true := (CNF.eval_eq_true_iff σ G).1 hG _ hd
    rw [Clause.eval_eq_true_iff] at hc
    obtain ⟨m, hm, hσm⟩ := hc
    have hneg := (hf m hm).eval_eq_true hG hτ
    rw [Literal.eval_negate, (Literal.eval_eq_true_iff σ m).2 hσm] at hneg
    exact Bool.noConfusion hneg

/-- **Soundness of RUP** (`def:rup`, `main.tex:221-223`): if `G ⊢_UP c`, then `G ⊨ c`. -/
theorem rup_sound {G : CNF V} {c : Clause V} (h : HasRUP G c) {σ : V → Bool}
    (hG : G.eval σ = true) : c.eval σ = true := by
  by_contra hc
  have hcf : c.eval σ = false := Bool.eq_false_iff.2 hc
  apply UPConflict.not_eval (hasRUP_iff.1 h) hG
  intro m hm
  rw [List.mem_map] at hm
  obtain ⟨l, hl, rfl⟩ := hm
  rw [Literal.eval_negate, Bool.not_eq_true']
  by_contra hlt
  have hlt' : Literal.eval σ l = true := Bool.eq_true_of_not_eq_false hlt
  have : c.eval σ = true :=
    (Clause.eval_eq_true_iff σ c).2 ⟨l, hl, (Literal.eval_eq_true_iff σ l).1 hlt'⟩
  exact Bool.noConfusion (hcf.symm.trans this)

/-- The trail obtained by prepending propagated literals in `steps` onto initial trail `τ₀`. -/
@[expose] def trailOf (τ₀ : List (Literal V)) (steps : List (Literal V × Clause V)) :
    List (Literal V) :=
  steps.map Prod.fst ++ τ₀

/-- `trailOf` on an empty step list is `τ₀`. -/
@[simp] theorem trailOf_nil (τ₀ : List (Literal V)) : trailOf τ₀ [] = τ₀ := rfl

/-- `trailOf` on a cons step prepends the propagated literal. -/
@[simp] theorem trailOf_cons (τ₀ : List (Literal V)) (l : Literal V) (d : Clause V)
    (steps : List (Literal V × Clause V)) :
    trailOf τ₀ ((l, d) :: steps) = l :: trailOf τ₀ steps := rfl

/-- Operational unit propagation trace with reason clauses (`main.tex:214-215, 285-287`).
Newest propagated literals are at the head of `steps`. -/
inductive UPReasonTrace (G : CNF V) (τ₀ : List (Literal V)) :
    List (Literal V × Clause V) → Prop
  /-- Empty trace before any unit propagation step. -/
  | nil : UPReasonTrace G τ₀ []
  /-- Propagate fresh literal `l` using reason clause `reason ∈ G`. -/
  | cons {steps : List (Literal V × Clause V)} {l : Literal V} {reason : Clause V}
      (htrace : UPReasonTrace G τ₀ steps)
      (hmem : reason ∈ G)
      (hl : l ∈ reason)
      (hfresh : l.1 ∉ (trailOf τ₀ steps).map Prod.fst)
      (hfalse : ∀ m ∈ reason, m ≠ l → m.negate ∈ trailOf τ₀ steps) :
      UPReasonTrace G τ₀ ((l, reason) :: steps)

/-- A literal whose variable does not appear in `τ.map Prod.fst` is neither in `τ` nor negated in
`τ`. -/
theorem not_mem_and_negate_of_fst_not_mem {τ : List (Literal V)} {l : Literal V}
    (h : l.1 ∉ τ.map Prod.fst) : l ∉ τ ∧ l.negate ∉ τ := by
  constructor
  · intro hl
    exact h (List.mem_map_of_mem (f := Prod.fst) hl)
  · intro hl
    have h1 : l.negate.1 ∈ τ.map Prod.fst := List.mem_map_of_mem (f := Prod.fst) hl
    simpa [Std.Sat.Literal.negate] using h h1

/-- Conversely, if neither `l` nor `l.negate` is in `τ`, then `l.1 ∉ τ.map Prod.fst`. -/
theorem fst_not_mem_of_not_mem_and_negate {τ : List (Literal V)} {l : Literal V}
    (h₁ : l ∉ τ) (h₂ : l.negate ∉ τ) : l.1 ∉ τ.map Prod.fst := by
  intro h
  rw [List.mem_map] at h
  obtain ⟨⟨v, b⟩, hmem, hv⟩ := h
  rcases l with ⟨v', b'⟩
  dsimp at hv
  subst hv
  cases b <;> cases b'
  · exact h₁ hmem
  · exact h₂ (by simpa [Std.Sat.Literal.negate] using hmem)
  · exact h₂ (by simpa [Std.Sat.Literal.negate] using hmem)
  · exact h₁ hmem

/-- Under a consistent trail `τ`, `IsUnitClause τ c l` is equivalent to `l ∈ c`, `l.1` unassigned
in `τ`, and all other literals of `c` falsified by `τ`. -/
theorem isUnitClause_iff_of_consistent {τ : List (Literal V)} (hcons : IsConsistentTrail τ)
    {c : Clause V} {l : Literal V} :
    IsUnitClause τ c l ↔
      l ∈ c ∧ l.1 ∉ τ.map Prod.fst ∧ ∀ m ∈ c, m ≠ l → m.negate ∈ τ := by
  rw [isUnitClause_iff]
  constructor
  · rintro ⟨hl, h1, h2, hall⟩
    exact ⟨hl, fst_not_mem_of_not_mem_and_negate h1 h2, fun m hm hne ↦ (hall m hm hne).2⟩
  · rintro ⟨hl, hfresh, hall⟩
    have ⟨h1, h2⟩ := not_mem_and_negate_of_fst_not_mem hfresh
    refine ⟨hl, h1, h2, fun m hm hne ↦ ⟨?_, hall m hm hne⟩⟩
    intro hmτ
    exact isConsistentTrail_iff.1 hcons m hmτ (hall m hm hne)

/-- Operational unit propagation preserves trail consistency. -/
theorem UPReasonTrace.consistent {G : CNF V} {τ₀ : List (Literal V)}
    {steps : List (Literal V × Clause V)}
    (htrace : UPReasonTrace G τ₀ steps) (hcons : IsConsistentTrail τ₀) :
    IsConsistentTrail (trailOf τ₀ steps) := by
  induction htrace with
  | nil => exact hcons
  | @cons steps' l reason _ _ _ hfresh _ ih =>
    rw [isConsistentTrail_iff] at ih ⊢
    intro m hm hmneg
    simp only [trailOf_cons, List.mem_cons] at hm hmneg
    have ⟨hn1, hn2⟩ := not_mem_and_negate_of_fst_not_mem hfresh
    rcases hm with rfl | hm'
    · rcases hmneg with hself | hmneg'
      · rcases m with ⟨v, b⟩
        cases b <;> simp [Std.Sat.Literal.negate] at hself
      · exact hn2 hmneg'
    · rcases hmneg with heq | hmneg'
      · have : m = l.negate := by
          calc m = m.negate.negate := (negate_negate m).symm
            _ = l.negate := congrArg Std.Sat.Literal.negate heq
        exact hn2 (this ▸ hm')
      · exact ih m hm' hmneg'

/-- Every literal on an operational UP trace is derivable via `UPDerives`. -/
theorem UPReasonTrace.upDerives {G : CNF V} {τ₀ : List (Literal V)}
    {steps : List (Literal V × Clause V)} (htrace : UPReasonTrace G τ₀ steps) :
    ∀ l ∈ trailOf τ₀ steps, UPDerives G τ₀ l := by
  induction htrace with
  | nil => exact fun _ hl ↦ UPDerives.init hl
  | @cons steps' l reason _ hmem hl _ hfalse ih =>
    intro m hm
    simp only [trailOf_cons, List.mem_cons] at hm
    rcases hm with rfl | hm'
    · exact UPDerives.unit hmem hl (fun k hk hne ↦ ih k.negate (hfalse k hk hne))
    · exact ih m hm'

/-- Every reason clause recorded in a trace belongs to `G`. -/
theorem UPReasonTrace.reason_mem {G : CNF V} {τ₀ : List (Literal V)}
    {steps : List (Literal V × Clause V)} (htrace : UPReasonTrace G τ₀ steps) :
    ∀ p ∈ steps, p.2 ∈ G := by
  induction htrace with
  | nil => intro p hp; simp at hp
  | cons _ hmem _ _ _ ih =>
    intro p hp
    rcases List.mem_cons.1 hp with rfl | hp'
    · exact hmem
    · exact ih p hp'

/-- **Confluence / fixed-point completeness of UP**: if an operational UP trace reaches a
consistent fixed point with no falsified clause and no unit clause in `G`, then `G` has no UP
conflict from `τ₀` under *any* propagation order. -/
theorem not_upConflict_of_fixedPoint {G : CNF V} {τ₀ : List (Literal V)}
    {steps : List (Literal V × Clause V)}
    (htrace : UPReasonTrace G τ₀ steps) (hcons : IsConsistentTrail τ₀)
    (hnofals : ∀ d ∈ G, ¬ IsFalsifiedClause (trailOf τ₀ steps) d)
    (hnounit : ∀ d ∈ G, ∀ l ∈ d, l.1 ∉ (trailOf τ₀ steps).map Prod.fst →
      ¬ (∀ m ∈ d, m ≠ l → m.negate ∈ trailOf τ₀ steps)) :
    ¬ UPConflict G τ₀ := by
  set τ := trailOf τ₀ steps
  have hτcons : IsConsistentTrail τ := htrace.consistent hcons
  have hτ₀sub : τ₀ ⊆ τ := List.subset_append_right _ _
  have hclosed : ∀ l, UPDerives G τ₀ l → l ∈ τ := by
    intro l hl
    induction hl with
    | init hm => exact hτ₀sub hm
    | @unit d l hd hl _ ih =>
      by_cases hmem : l ∈ τ
      · exact hmem
      · by_cases hneg : l.negate ∈ τ
        · exfalso
          apply hnofals d hd
          rw [isFalsifiedClause_iff]
          intro m hm
          by_cases hml : m = l
          · exact hml ▸ hneg
          · exact ih m hm hml
        · exfalso
          exact hnounit d hd l hl (fst_not_mem_of_not_mem_and_negate hmem hneg) ih
  intro hconf
  cases hconf with
  | complementary h₁ h₂ => exact isConsistentTrail_iff.1 hτcons _ (hclosed _ h₁) (hclosed _ h₂)
  | falsified hd hf =>
    exact hnofals _ hd (isFalsifiedClause_iff.2 (fun m hm ↦ hclosed _ (hf m hm)))

end SoundnessAndTraces

section StrategiesAndComputableUP

variable {V : Type*} [DecidableEq V]

/-- Decidable check for whether clause `c` is falsified by trail `τ`. -/
@[expose] def isFalsifiedBool (τ : List (Literal V)) (c : Clause V) : Bool :=
  c.all (fun l ↦ decide (l.negate ∈ τ))

/-- `isFalsifiedBool` reflects `IsFalsifiedClause`. -/
theorem isFalsifiedBool_eq_true_iff {τ : List (Literal V)} {c : Clause V} :
    isFalsifiedBool τ c = true ↔ IsFalsifiedClause τ c := by
  rw [isFalsifiedBool, isFalsifiedClause_iff, List.all_eq_true]
  simp only [decide_eq_true_eq]

/-- Find a falsified clause in `G` under trail `τ`, if one exists. -/
@[expose] def findFalsified (G : CNF V) (τ : List (Literal V)) : Option (Clause V) :=
  G.find? (isFalsifiedBool τ)

/-- `findFalsified` returns `some d` only for a falsified clause `d ∈ G`. -/
theorem findFalsified_eq_some {G : CNF V} {τ : List (Literal V)} {d : Clause V}
    (h : findFalsified G τ = some d) : d ∈ G ∧ IsFalsifiedClause τ d := by
  have hmem := List.mem_of_find?_eq_some h
  have hpred := List.find?_some h
  exact ⟨hmem, isFalsifiedBool_eq_true_iff.1 hpred⟩

/-- `findFalsified` returns `none` iff no clause of `G` is falsified by `τ`. -/
theorem findFalsified_eq_none_iff {G : CNF V} {τ : List (Literal V)} :
    findFalsified G τ = none ↔ ∀ d ∈ G, ¬ IsFalsifiedClause τ d := by
  rw [findFalsified, List.find?_eq_none]
  constructor
  · intro h d hd hf
    exact h d hd (isFalsifiedBool_eq_true_iff.2 hf)
  · intro h d hd hbool
    exact h d hd (isFalsifiedBool_eq_true_iff.1 hbool)

/-- Find a unit literal in clause `c` under trail `τ`. -/
@[expose] def findUnitInClause (τ : List (Literal V)) (c : Clause V) : Option (Literal V) :=
  c.find? (fun l ↦ decide (l.1 ∉ τ.map Prod.fst) && c.all (fun m ↦ decide (m = l ∨ m.negate ∈ τ)))

/-- Soundness of `findUnitInClause`. -/
theorem findUnitInClause_eq_some {τ : List (Literal V)} {c : Clause V} {l : Literal V}
    (h : findUnitInClause τ c = some l) :
    l ∈ c ∧ l.1 ∉ τ.map Prod.fst ∧ ∀ m ∈ c, m ≠ l → m.negate ∈ τ := by
  have hl := List.mem_of_find?_eq_some h
  have hp := List.find?_some h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hp
  refine ⟨hl, hp.1, fun m hm hne ↦ ?_⟩
  rcases hp.2 m hm with rfl | hneg
  · exact absurd rfl hne
  · exact hneg

/-- Completeness of `findUnitInClause`. -/
theorem findUnitInClause_eq_none {τ : List (Literal V)} {c : Clause V}
    (h : findUnitInClause τ c = none) :
    ∀ l ∈ c, l.1 ∉ τ.map Prod.fst → ¬ (∀ m ∈ c, m ≠ l → m.negate ∈ τ) := by
  rw [findUnitInClause, List.find?_eq_none] at h
  intro l hl hfresh hall
  apply h l hl
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  refine ⟨hfresh, fun m hm ↦ ?_⟩
  by_cases hml : m = l
  · exact Or.inl hml
  · exact Or.inr (hall m hm hml)

/-- Scan a clause list in order for the first unit clause under trail `τ`. -/
@[expose] def findUnitInList (τ : List (Literal V)) : CNF V → Option (Literal V × Clause V)
  | [] => none
  | c :: cs =>
    match findUnitInClause τ c with
    | some l => some (l, c)
    | none => findUnitInList τ cs

/-- Soundness of `findUnitInList`. -/
theorem findUnitInList_eq_some {τ : List (Literal V)} {G : CNF V} {l : Literal V} {d : Clause V}
    (h : findUnitInList τ G = some (l, d)) :
    d ∈ G ∧ l ∈ d ∧ l.1 ∉ τ.map Prod.fst ∧ ∀ m ∈ d, m ≠ l → m.negate ∈ τ := by
  induction G with
  | nil => simp [findUnitInList] at h
  | cons c cs ih =>
    simp only [findUnitInList] at h
    cases hc : findUnitInClause τ c with
    | some l' =>
      rw [hc] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      exact ⟨List.mem_cons_self, findUnitInClause_eq_some hc⟩
    | none =>
      rw [hc] at h
      obtain ⟨hd, hrest⟩ := ih h
      exact ⟨List.mem_cons_of_mem _ hd, hrest⟩

/-- Completeness of `findUnitInList`. -/
theorem findUnitInList_eq_none {τ : List (Literal V)} {G : CNF V}
    (h : findUnitInList τ G = none) :
    ∀ d ∈ G, ∀ l ∈ d, l.1 ∉ τ.map Prod.fst → ¬ (∀ m ∈ d, m ≠ l → m.negate ∈ τ) := by
  induction G with
  | nil => intro d hd; simp at hd
  | cons c cs ih =>
    simp only [findUnitInList] at h
    cases hc : findUnitInClause τ c with
    | some l' => rw [hc] at h; simp at h
    | none =>
      rw [hc] at h
      intro d hd
      rcases List.mem_cons.1 hd with rfl | hd'
      · exact findUnitInClause_eq_none hc
      · exact ih h d hd'

end StrategiesAndComputableUP

/-- A pluggable unit-clause selection strategy for `UP()` (`main.tex:363-368`), capturing standard
order, core-prioritized UP, and color-ordered propagation. -/
structure UnitSelectionStrategy (V : Type*) [DecidableEq V] where
  /-- Select an unassigned unit literal and its reason clause from `G` under trail `τ`. -/
  select : CNF V → List (Literal V) → Option (Literal V × Clause V)
  /-- Soundness: any returned `(l, d)` is a genuine unit clause of `G` under `τ`. -/
  select_sound : ∀ {G : CNF V} {τ : List (Literal V)} {l : Literal V} {d : Clause V},
    select G τ = some (l, d) →
      d ∈ G ∧ l ∈ d ∧ l.1 ∉ τ.map Prod.fst ∧ ∀ m ∈ d, m ≠ l → m.negate ∈ τ
  /-- Completeness: returning `none` certifies no clause of `G` is unit under `τ`. -/
  select_complete : ∀ {G : CNF V} {τ : List (Literal V)},
    select G τ = none →
      ∀ d ∈ G, ∀ l ∈ d, l.1 ∉ τ.map Prod.fst → ¬ (∀ m ∈ d, m ≠ l → m.negate ∈ τ)

section StrategyInstancesAndComputableUP

variable {V : Type*} [DecidableEq V]

/-- Standard unit propagation strategy scanning clauses in list order (`main.tex:214`). -/
@[expose] def standardUnitStrategy : UnitSelectionStrategy V where
  select G τ := findUnitInList τ G
  select_sound h := findUnitInList_eq_some h
  select_complete h := findUnitInList_eq_none h

/-- Core-prioritized unit propagation strategy (`main.tex:365`): prioritizes clauses marked `core`
before falling back to non-core clauses. -/
@[expose] def coreFirstUnitStrategy (isCore : Clause V → Bool) : UnitSelectionStrategy V where
  select G τ :=
    match findUnitInList τ (G.filter isCore) with
    | some p => some p
    | none => findUnitInList τ G
  select_sound {G τ l d} h := by
    cases h1 : findUnitInList τ (G.filter isCore) with
    | some p =>
      rw [h1] at h
      simp only [Option.some.injEq] at h
      subst h
      obtain ⟨hd, hrest⟩ := findUnitInList_eq_some h1
      exact ⟨(List.mem_filter.1 hd).1, hrest⟩
    | none =>
      rw [h1] at h
      exact findUnitInList_eq_some h
  select_complete {G τ} h := by
    cases h1 : findUnitInList τ (G.filter isCore) with
    | some p => rw [h1] at h; simp at h
    | none =>
      rw [h1] at h
      exact findUnitInList_eq_none h

/-- Color-ordered unit propagation strategy (`main.tex:367`): iterates over colors
`0, 1, ..., N - 1`, propagating `i`-colored clauses before `(i + 1)`-colored clauses. -/
@[expose] def colorOrderedUnitStrategy {N : ℕ} (colorOf : Clause V → Fin N) :
    UnitSelectionStrategy V where
  select G τ :=
    (List.finRange N).findSome?
      (fun i ↦ findUnitInList τ (G.filter (fun c ↦ decide (colorOf c = i))))
  select_sound {G τ l d} h := by
    rw [List.findSome?_eq_some_iff] at h
    obtain ⟨_, i, _, _, hi, _⟩ := h
    obtain ⟨hd, hrest⟩ := findUnitInList_eq_some hi
    exact ⟨(List.mem_filter.1 hd).1, hrest⟩
  select_complete {G τ} h d hd l hl hfresh hall := by
    rw [List.findSome?_eq_none_iff] at h
    have hnone := h (colorOf d) (List.mem_finRange (colorOf d))
    have hd' : d ∈ G.filter (fun c ↦ decide (colorOf c = colorOf d)) :=
      List.mem_filter.2 ⟨hd, by simp⟩
    exact findUnitInList_eq_none hnone d hd' l hl hfresh hall

/-- Fuel-bounded unit propagation loop parameterized by `strat`. -/
@[expose] def runUPAux (strat : UnitSelectionStrategy V) (G : CNF V) (τ₀ : List (Literal V)) :
    ℕ → List (Literal V × Clause V) → Option (List (Literal V × Clause V) × Clause V)
  | fuel, steps =>
    match findFalsified G (trailOf τ₀ steps) with
    | some d => some (steps, d)
    | none =>
      match fuel with
      | 0 => none
      | fuel' + 1 =>
        match strat.select G (trailOf τ₀ steps) with
        | none => none
        | some (l, d) => runUPAux strat G τ₀ fuel' ((l, d) :: steps)

/-- Execute strategy-parameterized unit propagation on `G` starting from `τ₀`. -/
@[expose] def runUPWithStrategy (strat : UnitSelectionStrategy V) (G : CNF V)
    (τ₀ : List (Literal V)) : Option (List (Literal V × Clause V) × Clause V) :=
  runUPAux strat G τ₀ G.vars.toFinset.card []

private def unassignedVars (G : CNF V) (τ : List (Literal V)) : Finset V :=
  G.vars.toFinset \ (τ.map Prod.fst).toFinset

private theorem unassignedVars_card_lt {G : CNF V} {τ : List (Literal V)} {l : Literal V}
    {d : Clause V} (hd : d ∈ G) (hl : l ∈ d) (hfresh : l.1 ∉ τ.map Prod.fst) :
    (unassignedVars G (l :: τ)).card < (unassignedVars G τ).card := by
  have hmem : l.1 ∈ unassignedVars G τ := by
    rw [unassignedVars, Finset.mem_sdiff, List.mem_toFinset, List.mem_toFinset]
    exact ⟨CNF.mem_vars.2 ⟨d, hd, l.2, hl⟩, hfresh⟩
  have hsub : unassignedVars G (l :: τ) ⊆ (unassignedVars G τ).erase l.1 := by
    intro v hv
    rw [unassignedVars, Finset.mem_sdiff, List.mem_toFinset, List.mem_toFinset] at hv
    rw [Finset.mem_erase, unassignedVars, Finset.mem_sdiff, List.mem_toFinset, List.mem_toFinset]
    refine ⟨?_, hv.1, ?_⟩
    · intro hveq
      exact hv.2 (hveq ▸ List.mem_cons_self)
    · intro hvm
      exact hv.2 (List.mem_cons_of_mem _ hvm)
  exact Nat.lt_of_le_of_lt (Finset.card_le_card hsub) (Finset.card_erase_lt_of_mem hmem)

private theorem runUPAux_sound {strat : UnitSelectionStrategy V} {G : CNF V}
    {τ₀ : List (Literal V)} {fuel : ℕ} {steps : List (Literal V × Clause V)}
    {res : List (Literal V × Clause V) × Clause V}
    (htrace : UPReasonTrace G τ₀ steps)
    (hres : runUPAux strat G τ₀ fuel steps = some res) :
    UPReasonTrace G τ₀ res.1 ∧ res.2 ∈ G ∧ IsFalsifiedClause (trailOf τ₀ res.1) res.2 := by
  induction fuel generalizing steps with
  | zero =>
    unfold runUPAux at hres
    cases hf : findFalsified G (trailOf τ₀ steps) with
    | some d =>
      rw [hf] at hres
      simp only [Option.some.injEq] at hres
      subst hres
      obtain ⟨hd, hfd⟩ := findFalsified_eq_some hf
      exact ⟨htrace, hd, hfd⟩
    | none => rw [hf] at hres; simp at hres
  | succ fuel' ih =>
    unfold runUPAux at hres
    cases hf : findFalsified G (trailOf τ₀ steps) with
    | some d =>
      rw [hf] at hres
      simp only [Option.some.injEq] at hres
      subst hres
      obtain ⟨hd, hfd⟩ := findFalsified_eq_some hf
      exact ⟨htrace, hd, hfd⟩
    | none =>
      rw [hf] at hres
      cases hs : strat.select G (trailOf τ₀ steps) with
      | none => rw [hs] at hres; simp at hres
      | some p =>
        rcases p with ⟨l, d⟩
        rw [hs] at hres
        obtain ⟨hd, hl, hfresh, hfalse⟩ := strat.select_sound hs
        exact ih (UPReasonTrace.cons htrace hd hl hfresh hfalse) hres

private theorem runUPAux_none_not_conflict {strat : UnitSelectionStrategy V} {G : CNF V}
    {τ₀ : List (Literal V)} {fuel : ℕ} {steps : List (Literal V × Clause V)}
    (htrace : UPReasonTrace G τ₀ steps) (hcons : IsConsistentTrail τ₀)
    (hfuel : (unassignedVars G (trailOf τ₀ steps)).card ≤ fuel)
    (hnone : runUPAux strat G τ₀ fuel steps = none) :
    ¬ UPConflict G τ₀ := by
  induction fuel generalizing steps with
  | zero =>
    unfold runUPAux at hnone
    cases hf : findFalsified G (trailOf τ₀ steps) with
    | some d => rw [hf] at hnone; simp at hnone
    | none =>
      apply not_upConflict_of_fixedPoint htrace hcons (findFalsified_eq_none_iff.1 hf)
      intro d hd l hl hfresh _
      have hmem : l.1 ∈ unassignedVars G (trailOf τ₀ steps) := by
        rw [unassignedVars, Finset.mem_sdiff, List.mem_toFinset, List.mem_toFinset]
        exact ⟨CNF.mem_vars.2 ⟨d, hd, l.2, hl⟩, hfresh⟩
      have hpos : 0 < (unassignedVars G (trailOf τ₀ steps)).card := Finset.card_pos.2 ⟨l.1, hmem⟩
      omega
  | succ fuel' ih =>
    unfold runUPAux at hnone
    cases hf : findFalsified G (trailOf τ₀ steps) with
    | some d => rw [hf] at hnone; simp at hnone
    | none =>
      rw [hf] at hnone
      cases hs : strat.select G (trailOf τ₀ steps) with
      | none =>
        exact not_upConflict_of_fixedPoint htrace hcons
          (findFalsified_eq_none_iff.1 hf) (strat.select_complete hs)
      | some p =>
        rcases p with ⟨l, d⟩
        rw [hs] at hnone
        obtain ⟨hd, hl, hfresh, hfalse⟩ := strat.select_sound hs
        have hlt := unassignedVars_card_lt hd hl hfresh
        rw [← trailOf_cons (d := d)] at hlt
        exact ih (UPReasonTrace.cons htrace hd hl hfresh hfalse) (by omega) hnone

/-- Soundness specification of `runUPWithStrategy`: any returned `(steps, d)` is a valid
operational UP trace ending in a falsified conflict clause `d ∈ G`. -/
theorem runUPWithStrategy_spec {strat : UnitSelectionStrategy V} {G : CNF V}
    {τ₀ : List (Literal V)} {steps : List (Literal V × Clause V)} {d : Clause V}
    (h : runUPWithStrategy strat G τ₀ = some (steps, d)) :
    UPReasonTrace G τ₀ steps ∧ d ∈ G ∧ IsFalsifiedClause (trailOf τ₀ steps) d :=
  runUPAux_sound UPReasonTrace.nil h

/-- **Confluence / order-independence of Unit Propagation (`main.tex:214-215, 363-368`)**: for any
valid `UnitSelectionStrategy` (including `standardUnitStrategy`, `coreFirstUnitStrategy`, and
`colorOrderedUnitStrategy`) and any consistent `τ₀`, `runUPWithStrategy` finds a conflict if and
only if `UPConflict G τ₀` holds. -/
theorem runUPWithStrategy_isSome_iff (strat : UnitSelectionStrategy V) {G : CNF V}
    {τ₀ : List (Literal V)} (hcons : IsConsistentTrail τ₀) :
    (runUPWithStrategy strat G τ₀).isSome ↔ UPConflict G τ₀ := by
  cases h : runUPWithStrategy strat G τ₀ with
  | some res =>
    simp only [Option.isSome_some, true_iff]
    obtain ⟨htrace, hd, hfd⟩ := runUPWithStrategy_spec h
    exact UPConflict.falsified hd (fun l hl ↦ htrace.upDerives l.negate
      (isFalsifiedClause_iff.1 hfd l hl))
  | none =>
    simp only [Option.isSome_none, Bool.false_eq_true, false_iff]
    have hcard : (unassignedVars G (trailOf τ₀ [])).card ≤ G.vars.toFinset.card :=
      Finset.card_le_card Finset.sdiff_subset
    exact runUPAux_none_not_conflict UPReasonTrace.nil hcons hcard h

/-- **Soundness and completeness of color-ordered propagation (`main.tex:367`)**: propagating
clauses in increasing color order detects conflicts identically to standard UP. -/
theorem colorOrdered_conflict_iff {N : ℕ} (colorOf : Clause V → Fin N) {G : CNF V}
    {τ₀ : List (Literal V)} (hcons : IsConsistentTrail τ₀) :
    (runUPWithStrategy (colorOrderedUnitStrategy colorOf) G τ₀).isSome ↔ UPConflict G τ₀ :=
  runUPWithStrategy_isSome_iff (colorOrderedUnitStrategy colorOf) hcons

/-- Decidable non-tautology check for clauses. -/
@[expose] def isNonTautBool (c : Clause V) : Bool :=
  c.all (fun l ↦ decide (l.negate ∉ c))

/-- `isNonTautBool` reflects `NonTaut`. -/
theorem isNonTautBool_eq_true_iff {c : Clause V} : isNonTautBool c = true ↔ NonTaut c := by
  rw [isNonTautBool, nonTaut_iff, List.all_eq_true]
  simp only [decide_eq_true_eq]

/-- Computable RUP check (`main.tex:221-223`). -/
@[expose] def checkRUP (G : CNF V) (c : Clause V) : Bool :=
  if isNonTautBool c then
    (runUPWithStrategy standardUnitStrategy G (c.map Std.Sat.Literal.negate)).isSome
  else
    true

/-- `checkRUP G c = true` iff `HasRUP G c`. -/
theorem checkRUP_eq_true_iff {G : CNF V} {c : Clause V} : checkRUP G c = true ↔ HasRUP G c := by
  rw [checkRUP, hasRUP_iff]
  cases hnt : isNonTautBool c with
  | true =>
    simp only [↓reduceIte]
    have hcons : IsConsistentTrail (c.map Std.Sat.Literal.negate) :=
      isConsistentTrail_map_negate_iff.2 (isNonTautBool_eq_true_iff.1 hnt)
    exact runUPWithStrategy_isSome_iff standardUnitStrategy hcons
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, true_iff]
    have hnot : ¬ NonTaut c := fun h ↦ by
      have := isNonTautBool_eq_true_iff.2 h
      exact Bool.noConfusion (hnt.symm.trans this)
    rw [nonTaut_iff] at hnot
    push Not at hnot
    obtain ⟨l, hl, hneg⟩ := hnot
    exact UPConflict.complementary
      (UPDerives.init (List.mem_map_of_mem (f := Std.Sat.Literal.negate) hl))
      (UPDerives.init (by
        rw [negate_negate]
        simpa [negate_negate] using List.mem_map_of_mem (f := Std.Sat.Literal.negate) hneg))

end StrategyInstancesAndComputableUP

section ConflictAnalysisAndTVR

variable {V : Type*} [DecidableEq V]

/-- Backward conflict analysis (`RUP()` / `analyze_core()`, `main.tex:285-287, 343, 359`):
given an operational UP trace `steps` and a falsified clause `D`, returns
`(reasonTail, pivots, derivedClause)` such that `D :: reasonTail ⊢_TVR^pivots derivedClause`
and every literal of `derivedClause` has its negation in `τ₀`. -/
@[expose] def analyzeConflictTail :
    List (Literal V × Clause V) → Clause V → List (Clause V) × List V × Clause V
  | [], D => ([], [], D)
  | (l, reason) :: rest, D =>
    if l.negate ∈ D then
      let res := analyzeConflictTail rest (resolveOn D reason l.negate)
      (reason :: res.1, l.1 :: res.2.1, res.2.2)
    else
      analyzeConflictTail rest D

/-- Specification of `analyzeConflictTail`: extracts a genuine trivial resolution derivation
starting at `D` with distinct pivots from `steps` and ending at a clause falsified by `τ₀`. -/
theorem analyzeConflictTail_spec {G : CNF V} {τ₀ : List (Literal V)}
    {steps : List (Literal V × Clause V)} (htrace : UPReasonTrace G τ₀ steps)
    {D : Clause V} (hD : IsFalsifiedClause (trailOf τ₀ steps) D) :
    let res := analyzeConflictTail steps D
    (∀ c ∈ res.1, c ∈ steps.map Prod.snd) ∧
    (∀ x ∈ res.2.1, x ∈ steps.map (fun p ↦ p.1.1)) ∧
    ChainResolves (D :: res.1) res.2.1 res.2.2 ∧
    IsFalsifiedClause τ₀ res.2.2 := by
  induction htrace generalizing D with
  | nil =>
    exact ⟨fun _ hc ↦ absurd hc List.not_mem_nil, fun _ hx ↦ absurd hx List.not_mem_nil,
      ChainResolves.single D, hD⟩
  | @cons steps' l reason htr hmem hl hfresh hfalse ih =>
    by_cases hneg : l.negate ∈ D
    · have hD₁ : IsFalsifiedClause (trailOf τ₀ steps') (resolveOn D reason l.negate) := by
        rw [isFalsifiedClause_iff]
        intro m hm
        rcases mem_resolveOn.1 hm with ⟨hmD, hne⟩ | ⟨hmr, hne⟩
        · have hm' := isFalsifiedClause_iff.1 hD m hmD
          simp only [trailOf_cons, List.mem_cons] at hm'
          rcases hm' with heq | hm''
          · exfalso
            apply hne
            calc m = m.negate.negate := (negate_negate m).symm
              _ = l.negate := congrArg Std.Sat.Literal.negate heq
          · exact hm''
        · rw [negate_negate] at hne
          exact hfalse m hmr hne
      obtain ⟨hc, hp, hcr, hf⟩ := ih hD₁
      simp only [analyzeConflictTail, hneg, ↓reduceIte]
      refine ⟨?_, ?_, ?_, hf⟩
      · intro c hcm
        rcases List.mem_cons.1 hcm with rfl | hcm'
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (hc c hcm')
      · intro x hxm
        rcases List.mem_cons.1 hxm with rfl | hxm'
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (hp x hxm')
      · have hxnot : l.1 ∉ (analyzeConflictTail steps' (resolveOn D reason l.negate)).2.1 := by
          intro hxl
          have hmem' := hp l.1 hxl
          rw [List.mem_map] at hmem'
          obtain ⟨p, hpsteps, hpv⟩ := hmem'
          apply hfresh
          rw [trailOf, List.map_append, List.mem_append]
          left
          rw [List.mem_map]
          exact ⟨p.1, List.mem_map_of_mem hpsteps, hpv⟩
        rcases l with ⟨v, b⟩
        have h0 : (v, !b) ∈ D := hneg
        have h1 : (v, !!b) ∈ reason := by simpa using hl
        have hcr' : ChainResolves
            (resolveOn D reason (v, !b) ::
              (analyzeConflictTail steps' (resolveOn D reason (v, !b))).1)
            (analyzeConflictTail steps' (resolveOn D reason (v, !b))).2.1
            (analyzeConflictTail steps' (resolveOn D reason (v, !b))).2.2 := hcr
        exact ChainResolves.step h0 h1 hxnot hcr'
    · have hD' : IsFalsifiedClause (trailOf τ₀ steps') D := by
        rw [isFalsifiedClause_iff]
        intro m hm
        have hm' := isFalsifiedClause_iff.1 hD m hm
        simp only [trailOf_cons, List.mem_cons] at hm'
        rcases hm' with heq | hm''
        · exfalso
          apply hneg
          have : m = l.negate := by
            calc m = m.negate.negate := (negate_negate m).symm
              _ = l.negate := congrArg Std.Sat.Literal.negate heq
          exact this ▸ hm
        · exact hm''
      obtain ⟨hc, hp, hcr, hf⟩ := ih hD'
      simp only [analyzeConflictTail, hneg, ↓reduceIte]
      exact ⟨fun c hcm ↦ List.mem_cons_of_mem _ (hc c hcm),
        fun x hxm ↦ List.mem_cons_of_mem _ (hp x hxm), hcr, hf⟩

/-- Right-end (snoc) inversion for `ChainResolves`, used to prove `G ⊢_TVR c → G ⊢_UP c`. -/
private theorem ChainResolves.cases_snoc {chain : List (Clause V)} {pivots : List V} {α : Clause V}
    (h : ChainResolves chain pivots α) :
    (chain = [α] ∧ pivots = []) ∨
    ∃ chain' pivots' r c_last x b,
      chain = chain' ++ [c_last] ∧
      pivots = pivots' ++ [x] ∧
      ChainResolves chain' pivots' r ∧
      (x, b) ∈ r ∧ (x, !b) ∈ c_last ∧ x ∉ pivots' ∧
      α = resolveOn r c_last (x, b) := by
  induction h with
  | single c => exact Or.inl ⟨rfl, rfl⟩
  | @step c₀ c₁ cs x₀ b₀ xs α h0 h1 hx₀ htail ih =>
    rcases ih with ⟨hcs, hxs⟩ | ⟨chain', pivots', r, c_last, x, b, hch, hpiv, hcr, hr, hc, hnx, hα⟩
    · simp only [List.cons.injEq] at hcs
      rcases hcs with ⟨rfl, rfl⟩
      subst hxs
      refine Or.inr ⟨[c₀], [], c₀, c₁, x₀, b₀, rfl, rfl, ChainResolves.single c₀, h0, h1,
        List.not_mem_nil, rfl⟩
    · cases chain' with
      | nil => exact absurd rfl hcr.chain_ne_nil
      | cons head tail =>
        simp only [List.cons_append, List.cons.injEq] at hch
        rcases hch with ⟨hhead, rfl⟩
        subst hhead
        subst hpiv
        have hx₀' : x₀ ∉ pivots' := fun hm ↦ hx₀ (List.mem_append_left _ hm)
        have hxne : x₀ ≠ x := fun heq ↦
          hx₀ (List.mem_append_right _ (heq ▸ List.mem_singleton_self _))
        have hnx' : x ∉ x₀ :: pivots' := by
          intro hm
          rcases List.mem_cons.1 hm with rfl | hm'
          · exact hxne rfl
          · exact hnx hm'
        refine Or.inr ⟨c₀ :: c₁ :: tail, x₀ :: pivots', r, c_last, x, b, rfl, rfl,
          ChainResolves.step h0 h1 hx₀' hcr, hr, hc, hnx', hα⟩

/-- Strong-induction helper: any chain resolution from `G` whose derived clause is falsified under
`UPDerives G τ₀` yields `UPConflict G τ₀`. -/
theorem ChainResolves.upConflict_of_falsified {G : CNF V} {τ₀ : List (Literal V)}
    {chain : List (Clause V)} {pivots : List V} {α : Clause V}
    (h : ChainResolves chain pivots α) (hG : ∀ d ∈ chain, d ∈ G)
    (hf : ∀ l ∈ α, UPDerives G τ₀ l.negate) : UPConflict G τ₀ := by
  induction hn : pivots.length generalizing chain pivots α with
  | zero =>
    rcases h.cases_snoc with ⟨rfl, rfl⟩ | ⟨_, pivots', _, _, _, _, _, hpiv, _, _, _, _, _⟩
    · exact UPConflict.falsified (hG α List.mem_cons_self) hf
    · rw [hpiv, List.length_append, List.length_singleton] at hn
      omega
  | succ k ih =>
    rcases h.cases_snoc with ⟨_, hpiv⟩ |
        ⟨chain', pivots', r, c_last, x, b, hch, hpiv, hcr, hr, hc, _, hα⟩
    · rw [hpiv] at hn; simp at hn
    · subst hch
      subst hpiv
      subst hα
      have hk : pivots'.length = k := by
        simp only [List.length_append, List.length_singleton] at hn
        omega
      have hcG : c_last ∈ G := hG c_last (List.mem_append_right _ List.mem_cons_self)
      have hG' : ∀ d ∈ chain', d ∈ G := fun d hd ↦ hG d (List.mem_append_left _ hd)
      have hxb : UPDerives G τ₀ (x, !b) := by
        apply UPDerives.unit hcG hc
        intro m hm hne
        have hmem : m ∈ resolveOn r c_last (x, b) := by
          rw [mem_resolveOn]
          right
          exact ⟨hm, by simpa [Std.Sat.Literal.negate] using hne⟩
        exact hf m hmem
      have hfr : ∀ l ∈ r, UPDerives G τ₀ l.negate := by
        intro l hl
        by_cases hle : l = (x, b)
        · subst hle
          simpa [Std.Sat.Literal.negate] using hxb
        · exact hf l (mem_resolveOn.2 (Or.inl ⟨hl, hle⟩))
      exact ih hcr hG' hfr hk

/-- **Lemma (`\cite{21}`, `main.tex:227-229`)**: for any CNF `G` and non-tautological clause `c`,
`c` is deducible from `G` by Reverse Unit Propagation iff `c` is deducible from `G` by trivial
resolution (up to subsumption): `G ⊢_UP c ↔ G ⊢_TVR c`. -/
theorem rup_iff_derivesTVR {G : CNF V} {c : Clause V} (hnt : NonTaut c) :
    HasRUP G c ↔ DerivesTVR G c := by
  rw [hasRUP_iff, derivesTVR_iff]
  constructor
  · intro hrup
    have hcons : IsConsistentTrail (c.map Std.Sat.Literal.negate) :=
      isConsistentTrail_map_negate_iff.2 hnt
    have hsome := (runUPWithStrategy_isSome_iff standardUnitStrategy hcons).2 hrup
    obtain ⟨⟨steps, d_conf⟩, hrun⟩ := Option.isSome_iff_exists.1 hsome
    obtain ⟨htrace, hdG, hfd⟩ := runUPWithStrategy_spec hrun
    obtain ⟨hcs, _, hcr, hf0⟩ := analyzeConflictTail_spec htrace hfd
    refine ⟨(analyzeConflictTail steps d_conf).2.2,
      derivesTVRExact_iff.2 ⟨d_conf :: (analyzeConflictTail steps d_conf).1,
      (analyzeConflictTail steps d_conf).2.1, ?_, hcr⟩, subsumes_iff.2 ?_⟩
    · intro d hd
      rcases List.mem_cons.1 hd with rfl | hd'
      · exact hdG
      · have hm := hcs d hd'
        rw [List.mem_map] at hm
        obtain ⟨p, hp, rfl⟩ := hm
        exact htrace.reason_mem p hp
    · intro l hl
      have hneg := isFalsifiedClause_iff.1 hf0 l hl
      rw [List.mem_map] at hneg
      obtain ⟨m, hm, heq⟩ := hneg
      have : l = m := by
        calc l = l.negate.negate := (negate_negate l).symm
          _ = m.negate.negate := congrArg Std.Sat.Literal.negate heq.symm
          _ = m := negate_negate m
      exact this ▸ hm
  · rintro ⟨c', hexact, hsub⟩
    obtain ⟨chain, pivots, hG, hcr⟩ := derivesTVRExact_iff.1 hexact
    apply hcr.upConflict_of_falsified hG
    intro l hl
    exact UPDerives.init (List.mem_map_of_mem (f := Std.Sat.Literal.negate)
      (subsumes_iff.1 hsub l hl))

/-- **Exact RUP–TVR equivalence for the empty clause (`main.tex:227-229`)**:
`G ⊢_UP □ ↔ G ⊢_TVR^exact □`. -/
theorem rup_nil_iff_derivesTVRExact {G : CNF V} :
    HasRUP G [] ↔ DerivesTVRExact G [] := by
  rw [rup_iff_derivesTVR nonTaut_nil, derivesTVR_nil_iff_exact]

end ConflictAnalysisAndTVR

section BridgeToCslibUnitPropagation

variable {V : Type*} [DecidableEq V]

private theorem upDerives_dedup_iff {G : CNF V} {τ₀ : List (Literal V)} {l : Literal V} :
    UPDerives (G.map List.dedup) τ₀ l ↔ UPDerives G τ₀ l := by
  constructor
  · intro h
    induction h with
    | init hl => exact UPDerives.init hl
    | unit hd hl _ ih =>
      rw [List.mem_map] at hd
      obtain ⟨d, hdG, rfl⟩ := hd
      exact UPDerives.unit hdG (List.mem_dedup.1 hl)
        (fun m hm hne ↦ ih m (List.mem_dedup.2 hm) hne)
  · intro h
    induction h with
    | init hl => exact UPDerives.init hl
    | unit hd hl _ ih =>
      exact UPDerives.unit (List.mem_map_of_mem hd) (List.mem_dedup.2 hl)
        (fun m hm hne ↦ ih m (List.mem_dedup.1 hm) hne)

/-- Deduplicating literals inside each clause of `G` preserves `UPConflict`. -/
theorem upConflict_dedup_iff {G : CNF V} {τ₀ : List (Literal V)} :
    UPConflict (G.map List.dedup) τ₀ ↔ UPConflict G τ₀ := by
  constructor
  · intro h
    cases h with
    | complementary h₁ h₂ =>
      exact UPConflict.complementary (upDerives_dedup_iff.1 h₁) (upDerives_dedup_iff.1 h₂)
    | falsified hd hf =>
      rw [List.mem_map] at hd
      obtain ⟨d, hdG, rfl⟩ := hd
      exact UPConflict.falsified hdG (fun l hl ↦ upDerives_dedup_iff.1 (hf l (List.mem_dedup.2 hl)))
  · intro h
    cases h with
    | complementary h₁ h₂ =>
      exact UPConflict.complementary (upDerives_dedup_iff.2 h₁) (upDerives_dedup_iff.2 h₂)
    | falsified hd hf =>
      exact UPConflict.falsified (List.mem_map_of_mem hd)
        (fun l hl ↦ upDerives_dedup_iff.2 (hf l (List.mem_dedup.1 hl)))

private theorem upDerives_of_mem_restrict {φ : CNF V} {τ₀ : List (Literal V)} {v : V} {b : Bool}
    (hvb : UPDerives φ τ₀ (v, b)) {l : Literal V}
    (hl : UPDerives (φ.restrict v b) τ₀ l) : UPDerives φ τ₀ l := by
  induction hl with
  | init hm => exact UPDerives.init hm
  | unit hd hmem _ ih =>
    obtain ⟨d, hdφ, hsub, hrest⟩ := CNF.exists_of_mem_restrict hd
    apply UPDerives.unit hdφ (hsub _ hmem)
    intro m hm hne
    rcases hrest m hm with hmc | rfl
    · exact ih m hmc hne
    · simpa [Std.Sat.Literal.negate] using hvb

private theorem upConflict_of_restrict {φ : CNF V} {τ₀ : List (Literal V)} {v : V} {b : Bool}
    (hvb : UPDerives φ τ₀ (v, b)) (h : UPConflict (φ.restrict v b) τ₀) : UPConflict φ τ₀ := by
  cases h with
  | complementary h₁ h₂ =>
    exact UPConflict.complementary (upDerives_of_mem_restrict hvb h₁)
      (upDerives_of_mem_restrict hvb h₂)
  | falsified hd hf =>
    obtain ⟨d, hdφ, _, hrest⟩ := CNF.exists_of_mem_restrict hd
    apply UPConflict.falsified hdφ
    intro m hm
    rcases hrest m hm with hmc | rfl
    · exact upDerives_of_mem_restrict hvb (hf m hmc)
    · simpa [Std.Sat.Literal.negate] using hvb

private theorem upConflict_of_nil_mem_unitPropagate {φ : CNF V}
    (h : [] ∈ φ.unitPropagate) : UPConflict φ [] := by
  induction φ using CNF.unitPropagate_ind with
  | base φ hnone =>
    have heq : φ.unitPropagate = φ := by
      have := CNF.unitPropagate_eq_restrictList φ
      have htr : φ.unitTrail = [] := by
        cases hlen : φ.length with
        | zero =>
          simp [CNF.unitTrail, CNF.unitPropagateWithTrail, hlen, CNF.unitPropagateWithTrailAux]
        | succ k =>
          simp [CNF.unitTrail, CNF.unitPropagateWithTrail, hlen, CNF.unitPropagateWithTrailAux,
            hnone]
      simpa [htr] using this
    rw [heq] at h
    exact UPConflict.falsified h (fun _ hl ↦ by simp at hl)
  | step φ l hunit ih =>
    have hmem : [l] ∈ φ := CNF.mem_of_findUnit?_eq_some hunit
    have hstep : φ.unitPropagate = (φ.restrict l.1 l.2).unitPropagate := by
      have hne : φ.length ≠ 0 := Nat.ne_of_gt (List.length_pos_of_mem hmem)
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hne
      have hlt : (φ.restrict l.1 l.2).length < φ.length :=
        CNF.length_restrict_lt hmem List.mem_cons_self
      have haux : ∀ n m (ψ : CNF V), ψ.length ≤ n → ψ.length ≤ m →
          CNF.unitPropagateWithTrailAux n ψ = CNF.unitPropagateWithTrailAux m ψ := by
        intro n
        induction n with
        | zero =>
          intro m ψ hn _
          obtain rfl : ψ = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hn)
          cases m <;> rfl
        | succ n' ihn =>
          intro m ψ hn hm
          cases hψ : ψ.findUnit? with
          | none =>
            cases m with
            | zero =>
              obtain rfl : ψ = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hm)
              simp [CNF.unitPropagateWithTrailAux, hψ]
            | succ m' => simp [CNF.unitPropagateWithTrailAux, hψ]
          | some u =>
            have hpos : 0 < ψ.length := List.length_pos_of_mem (CNF.mem_of_findUnit?_eq_some hψ)
            obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
            have hlt' : (ψ.restrict u.1 u.2).length < ψ.length :=
              CNF.length_restrict_lt (CNF.mem_of_findUnit?_eq_some hψ) List.mem_cons_self
            simp [CNF.unitPropagateWithTrailAux, hψ, ihn m' (ψ.restrict u.1 u.2) (by omega)
              (by omega)]
      simp only [CNF.unitPropagate, CNF.unitPropagateWithTrail]
      conv_lhs => rw [hk]
      simp only [CNF.unitPropagateWithTrailAux, hunit]
      exact congrArg Prod.snd (haux k (φ.restrict l.1 l.2).length _ (by omega) le_rfl)
    rw [hstep] at h
    have hl_der : UPDerives φ [] l :=
      UPDerives.unit hmem List.mem_cons_self (fun _ hm hne ↦ absurd (List.mem_singleton.1 hm) hne)
    exact upConflict_of_restrict hl_der (ih h)

omit [DecidableEq V] in
private theorem upDerives_append_negUnits_iff {G : CNF V} {c : Clause V} {l : Literal V} :
    UPDerives (G ++ c.map (fun m ↦ [m.negate])) [] l ↔
      UPDerives G (c.map Std.Sat.Literal.negate) l := by
  constructor
  · intro h
    induction h with
    | init hl => simp at hl
    | unit hd hl _ ih =>
      rcases List.mem_append.1 hd with hdG | hdc
      · exact UPDerives.unit hdG hl ih
      · rw [List.mem_map] at hdc
        obtain ⟨m, hm, rfl⟩ := hdc
        rw [List.mem_singleton] at hl
        subst hl
        exact UPDerives.init (List.mem_map_of_mem hm)
  · intro h
    induction h with
    | init hl =>
      rw [List.mem_map] at hl
      obtain ⟨m, hm, rfl⟩ := hl
      exact UPDerives.unit
        (List.mem_append_right _ (List.mem_map_of_mem (f := fun k ↦ [k.negate]) hm))
        List.mem_cons_self
        (fun k hk hne ↦ absurd (List.mem_singleton.1 hk) hne)
    | unit hd hl _ ih =>
      exact UPDerives.unit (List.mem_append_left _ hd) hl ih

omit [DecidableEq V] in
private theorem upConflict_append_negUnits_iff {G : CNF V} {c : Clause V} :
    UPConflict (G ++ c.map (fun m ↦ [m.negate])) [] ↔ HasRUP G c := by
  rw [hasRUP_iff]
  constructor
  · intro h
    cases h with
    | complementary h₁ h₂ =>
      exact UPConflict.complementary (upDerives_append_negUnits_iff.1 h₁)
        (upDerives_append_negUnits_iff.1 h₂)
    | falsified hd hf =>
      rcases List.mem_append.1 hd with hdG | hdc
      · exact UPConflict.falsified hdG (fun l hl ↦ upDerives_append_negUnits_iff.1 (hf l hl))
      · rw [List.mem_map] at hdc
        obtain ⟨m, hm, rfl⟩ := hdc
        have h1 : UPDerives G (c.map Std.Sat.Literal.negate) m.negate :=
          UPDerives.init (List.mem_map_of_mem hm)
        have h2 : UPDerives G (c.map Std.Sat.Literal.negate) m.negate.negate :=
          upDerives_append_negUnits_iff.1 (hf m.negate List.mem_cons_self)
        exact UPConflict.complementary h1 h2
  · intro h
    cases h with
    | complementary h₁ h₂ =>
      exact UPConflict.complementary (upDerives_append_negUnits_iff.2 h₁)
        (upDerives_append_negUnits_iff.2 h₂)
    | falsified hd hf =>
      exact UPConflict.falsified (List.mem_append_left _ hd)
        (fun l hl ↦ upDerives_append_negUnits_iff.2 (hf l hl))

private theorem nil_mem_unitPropagate_of_upConflict {φ : CNF V} (hnodup : ∀ d ∈ φ, d.Nodup)
    (h : UPConflict φ []) : [] ∈ φ.unitPropagate := by
  by_contra hnot
  set τ := φ.unitTrail
  have htr_nodup : (τ.map Prod.fst).Nodup := CNF.unitTrail_nodup_vars φ
  have hcons : IsConsistentTrail τ := by
    rw [isConsistentTrail_iff]
    intro l hl hneg
    have hne : l ≠ l.negate := by
      rcases l with ⟨v, b⟩
      cases b <;> simp [Std.Sat.Literal.negate]
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hl
    obtain ⟨j, hj, hjeq⟩ := List.getElem_of_mem hneg
    have hij : i ≠ j := by
      rintro rfl
      exact hne hjeq
    have hveq : (τ.map Prod.fst)[i]'(by simpa using hi) =
        (τ.map Prod.fst)[j]'(by simpa using hj) := by
      simp only [List.getElem_map]
      have : τ[j].1 = τ[i].negate.1 := congrArg Prod.fst hjeq
      simpa [Std.Sat.Literal.negate] using this.symm
    have hfin : (⟨i, by simpa using hi⟩ : Fin (τ.map Prod.fst).length) =
        ⟨j, by simpa using hj⟩ :=
      (List.nodup_iff_injective_getElem.1 htr_nodup) hveq
    exact hij (congrArg Fin.val hfin)
  have hmem_res : ∀ d ∈ φ, (∀ l ∈ d, l ∉ τ) →
      d.filter (fun l ↦ decide (l.negate ∉ τ)) ∈ φ.unitPropagate := by
    have hgen : ∀ (tr : List (Literal V)) (ψ : CNF V) (d : Clause V),
        d ∈ ψ → (∀ l ∈ d, l ∉ tr) →
        d.filter (fun l ↦ decide (l.negate ∉ tr)) ∈ ψ.restrictList tr := by
      intro tr
      induction tr with
      | nil =>
        intro ψ d hd _
        simpa [CNF.restrictList] using hd
      | cons u rest ih =>
        intro ψ d hd hnotin
        have hu : u ∉ d := fun hm ↦ hnotin u hm List.mem_cons_self
        have hd' : d.filter (fun x ↦ decide (x ≠ u.negate)) ∈ ψ.restrict u.1 u.2 :=
          CNF.mem_restrict.2 ⟨d, hd, hu, by
            rcases u with ⟨v, b⟩
            refine List.filter_congr (fun l _ ↦ ?_)
            by_cases hl : l = (v, !b) <;> simp [Std.Sat.Literal.negate, hl]⟩
        have hnotin' : ∀ l ∈ d.filter (fun x ↦ decide (x ≠ u.negate)), l ∉ rest := fun l hl hmr ↦
          hnotin l (List.mem_filter.1 hl).1 (List.mem_cons_of_mem _ hmr)
        have hres := ih (ψ.restrict u.1 u.2) (d.filter (fun x ↦ decide (x ≠ u.negate))) hd' hnotin'
        have hfeq :
            (d.filter (fun x ↦ decide (x ≠ u.negate))).filter (fun l ↦ decide (l.negate ∉ rest)) =
            d.filter (fun l ↦ decide (l.negate ∉ u :: rest)) := by
          rw [List.filter_filter]
          refine List.filter_congr (fun l _ ↦ ?_)
          apply Bool.eq_iff_iff.2
          simp only [Bool.and_eq_true, decide_eq_true_eq, List.mem_cons, not_or]
          constructor
          · rintro ⟨h1, h2⟩
            refine ⟨?_, h1⟩
            intro heq
            apply h2
            calc l = l.negate.negate := (negate_negate l).symm
              _ = u.negate := congrArg Std.Sat.Literal.negate heq
          · rintro ⟨h1, h2⟩
            refine ⟨h2, ?_⟩
            intro heq
            apply h1
            rw [heq, negate_negate]
        rw [hfeq] at hres
        exact hres
    intro d hd hnotin
    rw [CNF.unitPropagate_eq_restrictList]
    exact hgen τ φ d hd hnotin
  have hclosed : ∀ l, UPDerives φ [] l → l ∈ τ := by
    intro l hl
    induction hl with
    | init hm => simp at hm
    | @unit d l hd hld _ ih =>
      by_cases hlτ : l ∈ τ
      · exact hlτ
      · have hall_notin : ∀ m ∈ d, m ∉ τ := by
          intro m hm hmτ
          by_cases hml : m = l
          · exact hlτ (hml ▸ hmτ)
          · exact isConsistentTrail_iff.1 hcons m hmτ (ih m hm hml)
        have hfmem := hmem_res d hd hall_notin
        by_cases hneg : l.negate ∈ τ
        · have hempty : d.filter (fun m ↦ decide (m.negate ∉ τ)) = [] := by
            rw [List.filter_eq_nil_iff]
            intro m hm
            simp only [decide_eq_true_eq, not_not]
            by_cases hml : m = l
            · exact hml ▸ hneg
            · exact ih m hm hml
          exact absurd (hempty ▸ hfmem) hnot
        · have hsub : d.filter (fun m ↦ decide (m.negate ∉ τ)) = [l] := by
            have hnod := (hnodup d hd).filter (fun m ↦ decide (m.negate ∉ τ))
            have hmeml : l ∈ d.filter (fun m ↦ decide (m.negate ∉ τ)) :=
              List.mem_filter.2 ⟨hld, decide_eq_true hneg⟩
            have huniq : ∀ m ∈ d.filter (fun k ↦ decide (k.negate ∉ τ)), m = l := by
              intro m hm
              rw [List.mem_filter] at hm
              by_contra hne
              have := ih m hm.1 hne
              simp [this] at hm
            cases hfilt : d.filter (fun m ↦ decide (m.negate ∉ τ)) with
            | nil => rw [hfilt] at hmeml; simp at hmeml
            | cons x xs =>
              rw [hfilt] at huniq hnod
              have hx : x = l := huniq x List.mem_cons_self
              subst hx
              cases xs with
              | nil => rfl
              | cons y ys =>
                have hy : y = x := huniq y (List.mem_cons_of_mem _ List.mem_cons_self)
                subst hy
                exact absurd List.mem_cons_self (List.nodup_cons.1 hnod).1
          have hlen1 := CNF.length_ne_one_of_mem_unitPropagate (hsub ▸ hfmem)
          exact absurd rfl hlen1
  cases h with
  | complementary h₁ h₂ => exact isConsistentTrail_iff.1 hcons _ (hclosed _ h₁) (hclosed _ h₂)
  | @falsified d hd hf =>
    have hall_notin : ∀ m ∈ d, m ∉ τ := fun m hm hmτ ↦
      isConsistentTrail_iff.1 hcons m hmτ (hclosed _ (hf m hm))
    have hfmem := hmem_res d hd hall_notin
    have hempty : d.filter (fun m ↦ decide (m.negate ∉ τ)) = [] := by
      rw [List.filter_eq_nil_iff]
      intro m hm
      simp [hclosed _ (hf m hm)]
    exact hnot (hempty ▸ hfmem)

/-- **Bridge to `Cslib.Logic.PL.CNF.unitPropagate`**: when every clause of `G` has no duplicate
literals, `HasRUP G c` holds iff `Cslib.Logic.PL.CNF.unitPropagate` derives `[]` from
`G ++ negUnits c`. -/
theorem hasRUP_iff_nil_mem_unitPropagate {G : CNF V} {c : Clause V}
    (hnodup : ∀ d ∈ G, d.Nodup) :
    HasRUP G c ↔ [] ∈ (G ++ c.map (fun l ↦ [l.negate])).unitPropagate := by
  rw [← upConflict_append_negUnits_iff]
  have hnodup' : ∀ d ∈ G ++ c.map (fun l ↦ [l.negate]), d.Nodup := by
    intro d hd
    rcases List.mem_append.1 hd with hdG | hdc
    · exact hnodup d hdG
    · rw [List.mem_map] at hdc
      obtain ⟨l, _, rfl⟩ := hdc
      exact List.nodup_singleton _
  exact ⟨nil_mem_unitPropagate_of_upConflict hnodup', upConflict_of_nil_mem_unitPropagate⟩

/-- **Unconditional bridge to `Cslib.Logic.PL.CNF.unitPropagate`**: for any CNF `G` and clause `c`,
`HasRUP G c` holds iff `unitPropagate` derives `[]` on `G.map List.dedup ++ negUnits c`. -/
theorem hasRUP_iff_nil_mem_unitPropagate_dedup {G : CNF V} {c : Clause V} :
    HasRUP G c ↔ [] ∈ CNF.unitPropagate (G.map List.dedup ++ c.map (fun l ↦ [l.negate])) := by
  have hnod : ∀ d ∈ G.map List.dedup, d.Nodup := by
    intro d hd
    rw [List.mem_map] at hd
    obtain ⟨c', _, rfl⟩ := hd
    exact List.nodup_dedup c'
  rw [← hasRUP_iff_nil_mem_unitPropagate hnod, hasRUP_iff, hasRUP_iff]
  exact upConflict_dedup_iff.symm

end BridgeToCslibUnitPropagation

section FormalizationNotesAndWitnesses

/-- **Formalization-note witness (subsumption in Lemma `[\cite{21}]`, `main.tex:227-229`)**:
without allowing subsumption/weakening in `⊢_TVR`, a non-tautological clause `c` over `Var(G)`
can satisfy `G ⊢_UP c` while failing exact `DerivesTVRExact G c`. Specifically, for
`G = [[(0, true)], [(1, true), (2, true)]]` and `c = [(0, true), (1, true)]`, `HasRUP G c` holds
(subsumed by `[(0, true)]`), yet `G` admits no resolution steps at all and `c ∉ G`. -/
theorem exists_rup_not_derivesTVRExact :
    ∃ (G : CNF ℕ) (c : Clause ℕ),
      NonTaut c ∧ (∀ l ∈ c, l.1 ∈ G.vars) ∧ HasRUP G c ∧ ¬ DerivesTVRExact G c := by
  refine ⟨[[(0, true)], [(1, true), (2, true)]], [(0, true), (1, true)], ?_, ?_, ?_, ?_⟩
  · rw [nonTaut_iff]
    intro l hl hneg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl hneg
    rcases hl with rfl | rfl <;> simp [Std.Sat.Literal.negate] at hneg
  · intro l hl
    rcases List.mem_cons.1 hl with rfl | hl'
    · exact CNF.mem_vars.2 ⟨[(0, true)], List.mem_cons_self, true, List.mem_cons_self⟩
    · rw [List.mem_singleton] at hl'
      subst hl'
      exact CNF.mem_vars.2
        ⟨[(1, true), (2, true)], List.mem_cons_of_mem _ List.mem_cons_self,
          true, List.mem_cons_self⟩
  · rw [hasRUP_iff]
    exact UPConflict.falsified (d := [(0, true)]) List.mem_cons_self (fun l hl ↦ by
      rw [List.mem_singleton] at hl
      subst hl
      exact UPDerives.init List.mem_cons_self)
  · intro hex
    obtain ⟨chain, pivots, hG, hcr⟩ := derivesTVRExact_iff.1 hex
    cases hcr with
    | single c₀ =>
      have hc := hG _ List.mem_cons_self
      simp at hc
    | @step c₀ c₁ cs x b xs α h0 h1 _ _ =>
      have hc₀ := hG c₀ List.mem_cons_self
      have hc₁ := hG c₁ (List.mem_cons_of_mem _ List.mem_cons_self)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc₀ hc₁
      rcases hc₀ with rfl | rfl <;> rcases hc₁ with rfl | rfl <;>
        cases b <;> simp at h0 h1

/-- **Formalization-note witness (tautological clauses in Lemma `[\cite{21}]`,
`main.tex:227-229`)**: for a tautological clause `c = [(0, true), (0, false)]` and `G = []`,
`HasRUP G c` holds vacuously because `¬c` already contains complementary literals, whereas
`DerivesTVR G c` fails since `G` has no clauses. -/
theorem exists_tautology_rup_not_derivesTVR :
    ∃ (G : CNF ℕ) (c : Clause ℕ), HasRUP G c ∧ ¬ DerivesTVR G c := by
  refine ⟨[], [(0, true), (0, false)], ?_, ?_⟩
  · rw [hasRUP_iff]
    exact UPConflict.complementary (l := (0, false))
      (UPDerives.init List.mem_cons_self)
      (UPDerives.init (List.mem_cons_of_mem _ List.mem_cons_self))
  · intro htvr
    obtain ⟨c', hex, _⟩ := derivesTVR_iff.1 htvr
    obtain ⟨chain, pivots, hG, hcr⟩ := derivesTVRExact_iff.1 hex
    cases hcr with
    | single => exact List.not_mem_nil (hG _ List.mem_cons_self)
    | step _ _ _ _ => exact List.not_mem_nil (hG _ List.mem_cons_self)

/-- **Non-uniqueness of derivation witnesses (`main.tex:364`)**: a single unsatisfiable CNF `G` can
admit two distinct valid trivial resolution chains (with distinct pivots) deriving `[]`. -/
theorem exists_distinct_chain_derivations :
    ∃ (G : CNF ℕ) (chain₁ chain₂ : List (Clause ℕ)) (piv₁ piv₂ : List ℕ),
      (∀ d ∈ chain₁, d ∈ G) ∧ (∀ d ∈ chain₂, d ∈ G) ∧
      ChainResolves chain₁ piv₁ [] ∧ ChainResolves chain₂ piv₂ [] ∧
      chain₁ ≠ chain₂ ∧ piv₁ ≠ piv₂ := by
  let G : CNF ℕ := [[(0, true)], [(0, false)], [(1, true)], [(1, false)]]
  refine ⟨G, [[(0, true)], [(0, false)]], [[(1, true)], [(1, false)]], [0], [1],
    ?_, ?_, ?_, ?_, by decide, by decide⟩
  · intro d hd; simp [G] at hd ⊢; tauto
  · intro d hd; simp [G] at hd ⊢; tauto
  · exact ChainResolves.step (x := 0) (b := true) List.mem_cons_self List.mem_cons_self
      List.not_mem_nil (by simpa [resolveOn_true, Clause.resolvent] using ChainResolves.single [])
  · exact ChainResolves.step (x := 1) (b := true) List.mem_cons_self List.mem_cons_self
      List.not_mem_nil (by simpa [resolveOn_true, Clause.resolvent] using ChainResolves.single [])

end FormalizationNotesAndWitnesses

end Papers.arxiv_2501_02608

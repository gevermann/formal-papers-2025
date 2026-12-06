module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Alexander V. Gheorghiu, "On an inferential semantics for intuitionistic sentential logic",
arXiv:2503.05360, https://arxiv.org/abs/2503.05360 (Journal of Logic and Computation, 2025).
Original paper copyright (c) 2025 the author, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2503_05360.BaseSemantics
public import Papers.arxiv_2503_05360.ClausalTranslation

import Mathlib.Data.Set.Lattice.Indexed

/-!
# Base-Clause Correspondence and Soundness/Completeness of Base-Extension Semantics

Formalization of the second half of Section 4 ("Soundness and Completeness") of Alexander V.
Gheorghiu, *On an inferential semantics for intuitionistic sentential logic* (`arXiv:2503.05360`),
establishing the injective embedding `[-]` from atomic rules and bases into basic clauses,
equation `(*)`, the bridge base `modMintsBase`, the repaired correspondence lemma
(Lemma 6, `main.tex:318–323`), Theorem 1 (`⊩ φ ↔ ⊢ φ`) for any infinite carrier `P` of basic
sentences, and a finite-context corollary.

## Main declarations

- `BaseExtension.AtomicRule.atomSet`, `BaseExtension.Base.Avoids`,
  `BaseExtension.freshAtoms`: atom occurrence set without `DecidableEq`, base freshness avoidance,
  and auxiliary flattening atoms `freshAtoms flat Ξ`.
- `BaseExtension.prFormula`, `BaseExtension.ruleToFormula`, `BaseExtension.baseToClauses`,
  `BaseExtension.ruleToFormula_injective`, `BaseExtension.baseToClauses_subset_iff`,
  `BaseExtension.baseToClauses_injective`: faithful embedding `[-]` of atomic rules and bases into
  basic clauses (`main.tex:300–313`).
- `BaseExtension.baseToClauses_intProvable_iff`: equation `(*)` (`[B] ⊢ p ↔ ⊢_B p`,
  `main.tex:311`).
- `BaseExtension.modMintsComplexRules`, `BaseExtension.modMintsBase`,
  `BaseExtension.suppEmpty_iff_baseDerives_flat`: internal base realization of modified Mints
  clauses and semantic support equivalence over extensions of `modMintsBase`.
- `BaseExtension.correspondence_backward`, `BaseExtension.correspondence_forward`,
  `BaseExtension.correspondence_iff`, `BaseExtension.correspondence_empty_iff`: repaired
  Lemma 6 (`main.tex:318–323`), requiring `B.Avoids (freshAtoms flat Ξ)` for the forward
  direction and holding unconditionally for `B = ∅`.
- `BaseExtension.suppValid_empty_iff_intProvable_empty`: Theorem 1 (`⊩ φ ↔ ⊢ φ`) for any
  `[Infinite P]`.
- `BaseExtension.suppValid_finset_iff_intProvable`: finite-context soundness and completeness
  (`Γ ⊩ φ ↔ Γ ⊢ φ` for `Γ : Finset (IntFormula P)`).

## Source correspondence

- `main.tex` (Section 4, lines 300–369):
  - Translation `[-]` and `B ⊆ C ↔ [B] ⊆ [C]`: `BaseExtension.prFormula`,
    `BaseExtension.ruleToFormula`, `BaseExtension.baseToClauses`,
    `BaseExtension.baseToClauses_subset_iff`, `BaseExtension.baseToClauses_injective`.
  - Equation `(*)`: `BaseExtension.baseToClauses_intProvable_iff`.
  - Lemma 6 (`main.tex:318–323`, repaired): `BaseExtension.correspondence_iff`,
    `BaseExtension.correspondence_empty_iff`.
  - Theorem 1 (`main.tex:358–360`, `⊩ φ` iff `⊢ φ`):
    `BaseExtension.suppValid_empty_iff_intProvable_empty`,
    `BaseExtension.suppValid_finset_iff_intProvable`.

## Formalization notes

- Repaired Lemma 6 (`main.tex:318–323`) by adding the freshness side condition
  `B.Avoids (freshAtoms flat Ξ)` preventing `B` from directly asserting auxiliary flattening atoms
  `flat χ` (`χ` compound or `⊥`). Without this restriction, the forward implication fails even for
  `φ = p ∧ q` or `φ = ⊥`; see `Errata.lean`.
- Uses the repaired implication clauses in `ClausalTranslation.modMintsClauses` (`main.tex:210`).
-/

public section

universe u

namespace Papers.arxiv_2503_05360

namespace BaseExtension

/-! ### Atom Occurrence Sets and Freshness Avoidance -/

namespace AtomicRule

section AtomSet

variable {P : Type u}

/-- Set of all basic sentences occurring in an atomic rule `r`, defined without requiring
`DecidableEq P`. -/
@[expose] def atomSet (r : AtomicRule P) : Set P :=
  {r.conclusion} ∪ {p | ∃ pr ∈ r.premises, p ∈ pr.1 ∨ p = pr.2}

/-- Definitional unfolding of `AtomicRule.atomSet`. -/
lemma atomSet_def (r : AtomicRule P) :
    r.atomSet = {r.conclusion} ∪ {p | ∃ pr ∈ r.premises, p ∈ pr.1 ∨ p = pr.2} := rfl

/-- Membership in `r.atomSet` holds iff `p` is the conclusion or appears in a premise of `r`. -/
@[simp, grind =] lemma mem_atomSet_iff {r : AtomicRule P} {p : P} :
    p ∈ r.atomSet ↔ p = r.conclusion ∨ ∃ pr ∈ r.premises, p ∈ pr.1 ∨ p = pr.2 := Iff.rfl

/-- The atom set of a nullary rule `ε ⇒ c` is `{c}`. -/
@[simp, grind =] lemma atomSet_nullary (c : P) : (nullary c).atomSet = {c} := by
  ext p
  simp

/-- When `P` has decidable equality, `r.atomSet` coincides with `(r.atoms : Set P)`. -/
theorem atomSet_eq_atoms [DecidableEq P] (r : AtomicRule P) : r.atomSet = (r.atoms : Set P) := by
  ext p
  simp [mem_atomSet_iff (r := r), mem_atoms_iff (r := r)]

end AtomSet

end AtomicRule

section Freshness

variable {P : Type u}

/-- Predicate stating that no rule in a base `B` mentions any atom in `F : Set P`. -/
@[expose] def Base.Avoids (B : Base P) (F : Set P) : Prop :=
  ∀ r ∈ B, ∀ a ∈ r.atomSet, a ∉ F

/-- Definitional unfolding of `Base.Avoids`. -/
lemma base_avoids_def (B : Base P) (F : Set P) :
    B.Avoids F = ∀ r ∈ B, ∀ a ∈ r.atomSet, a ∉ F := rfl

/-- The empty base `∅` avoids every set of atoms `F`. -/
@[simp] lemma base_avoids_empty (F : Set P) : (∅ : Base P).Avoids F :=
  fun _ hr ↦ hr.elim

/-- Avoidance is antitone in the base `B` and in the forbidden atom set `F`. -/
theorem Base.Avoids.mono {B B' : Base P} {F F' : Set P} (hBB' : B' ⊆ B) (hFF' : F' ⊆ F)
    (h : B.Avoids F) : B'.Avoids F' :=
  fun r hr a ha haF' ↦ h r (hBB' hr) a ha (hFF' haF')

/-- Set of auxiliary flattening atoms `flat χ` introduced for `⊥` and non-atomic formulas
`χ ∈ Ξ`. -/
@[expose] def freshAtoms (flat : IntFormula P → P) (Ξ : Set (IntFormula P)) : Set P :=
  {a | a = flat .bot ∨ ∃ χ ∈ Ξ, (∀ p : P, χ ≠ .var p) ∧ flat χ = a}

/-- Definitional unfolding of `freshAtoms`. -/
lemma freshAtoms_def (flat : IntFormula P → P) (Ξ : Set (IntFormula P)) :
    freshAtoms flat Ξ =
      {a | a = flat .bot ∨ ∃ χ ∈ Ξ, (∀ p : P, χ ≠ .var p) ∧ flat χ = a} := rfl

/-- Characterization of membership in `freshAtoms flat Ξ`. -/
@[simp, grind =] lemma mem_freshAtoms_iff {flat : IntFormula P → P} {Ξ : Set (IntFormula P)}
    {a : P} :
    a ∈ freshAtoms flat Ξ ↔ a = flat .bot ∨ ∃ χ ∈ Ξ, (∀ p : P, χ ≠ .var p) ∧ flat χ = a :=
  Iff.rfl

end Freshness

/-! ### Embedding `[-]` of Atomic Rules and Bases into Basic Clauses -/

section RuleTranslation

variable {P : Type u}

/-- Translates a discharged premise `(Pᵢ, pᵢ)` into the intuitionistic formula `(⋀ Pᵢ) → pᵢ`,
defaulting directly to `var pᵢ` when `Pᵢ = ∅`. -/
@[expose] noncomputable def prFormula (pr : Finset P × P) : IntFormula P :=
  match pr.1.toList with
  | [] => .var pr.2
  | a :: l => (IntFormula.conjFormulas ((a :: l).map IntFormula.var)).imp (.var pr.2)

/-- Definitional unfolding of `prFormula`. -/
lemma prFormula_def (pr : Finset P × P) :
    prFormula pr =
      match pr.1.toList with
      | [] => .var pr.2
      | a :: l => (IntFormula.conjFormulas ((a :: l).map IntFormula.var)).imp (.var pr.2) := rfl

/-- A premise `(∅, p)` with no discharged assumptions translates to `IntFormula.var p`. -/
@[simp, grind =] lemma prFormula_empty (p : P) : prFormula ((∅ : Finset P), p) = .var p := by
  simp [prFormula]

/-- A singleton-discharged premise `({q}, p)` translates to `(var q).imp (var p)`. -/
@[simp, grind =] lemma prFormula_singleton (q p : P) :
    prFormula (({q} : Finset P), p) = (IntFormula.var q).imp (.var p) := by
  simp [prFormula]

/-- Every translated premise `prFormula pr` is a non-conjunction non-top formula. -/
theorem isNonConjNonTop_prFormula (pr : Finset P × P) :
    IntFormula.IsNonConjNonTop (prFormula pr) := by
  rw [prFormula_def]
  cases h : pr.1.toList <;> simp

/-- Every translated premise `prFormula pr` is a valid clause premise. -/
theorem isClausePremise_prFormula (pr : Finset P × P) :
    IntFormula.IsClausePremise (prFormula pr) := by
  rw [prFormula_def]
  cases h : pr.1.toList with
  | nil => exact trivial
  | cons a l =>
    clear h
    induction l generalizing a with
    | nil => exact trivial
    | cons b l ih => exact ⟨trivial, ih b⟩

private lemma isClauseBody_prFormula (pr : Finset P × P) :
    IntFormula.IsClauseBody (prFormula pr) := by
  have hp := isClausePremise_prFormula pr
  rw [prFormula_def] at hp ⊢
  cases h : pr.1.toList with
  | nil => exact trivial
  | cons a l =>
    rw [h] at hp
    exact hp

private lemma varSet_conjFormulas_map_var (l : List P) (hne : l ≠ []) :
    (IntFormula.conjFormulas (l.map IntFormula.var)).varSet = {p | p ∈ l} := by
  match l with
  | [] => exact (hne rfl).elim
  | [p] =>
    ext x
    simp
  | p :: q :: rest =>
    rw [List.map_cons, List.map_cons, IntFormula.conjFormulas_cons_cons, IntFormula.varSet_and,
      IntFormula.varSet_var]
    have ih := varSet_conjFormulas_map_var (q :: rest) (List.cons_ne_nil q rest)
    rw [List.map_cons] at ih
    rw [ih]
    ext x
    simp

/-- Variables occurring in `prFormula pr` are precisely the atoms in `pr.1` together with
`pr.2`. -/
theorem varSet_prFormula (pr : Finset P × P) :
    (prFormula pr).varSet = {a | a ∈ pr.1 ∨ a = pr.2} := by
  rw [prFormula_def]
  cases h : pr.1.toList with
  | nil =>
    have hempty : pr.1 = ∅ := Finset.toList_eq_nil.mp h
    ext a
    simp [hempty]
  | cons x l =>
    rw [IntFormula.varSet_imp, IntFormula.varSet_var,
      varSet_conjFormulas_map_var (x :: l) (List.cons_ne_nil x l)]
    ext a
    simp [← Finset.mem_toList, h, or_comm]

/-- `prFormula` is injective on `Finset P × P`. -/
theorem prFormula_injective : Function.Injective (prFormula : Finset P × P → IntFormula P) := by
  rintro ⟨P₁, p₁⟩ ⟨P₂, p₂⟩ heq
  simp only [prFormula_def] at heq
  cases h₁ : P₁.toList with
  | nil =>
    rw [h₁] at heq
    cases h₂ : P₂.toList with
    | nil =>
      rw [h₂] at heq
      rcases IntFormula.var.inj heq with rfl
      have hP₁ : P₁ = ∅ := Finset.toList_eq_nil.mp h₁
      have hP₂ : P₂ = ∅ := Finset.toList_eq_nil.mp h₂
      rw [hP₁, hP₂]
    | cons b l₂ =>
      rw [h₂] at heq
      cases heq
  | cons a l₁ =>
    rw [h₁] at heq
    cases h₂ : P₂.toList with
    | nil =>
      rw [h₂] at heq
      cases heq
    | cons b l₂ =>
      rw [h₂] at heq
      rcases IntFormula.imp.inj heq with ⟨hconj, hp⟩
      rcases IntFormula.var.inj hp with rfl
      have hnon₁ : ∀ θ ∈ ((a :: l₁).map IntFormula.var : List (IntFormula P)),
          IntFormula.IsNonConjNonTop θ := by
        intro θ hθ
        rcases List.mem_map.mp hθ with ⟨x, _, rfl⟩
        exact IntFormula.isNonConjNonTop_var x
      have hnon₂ : ∀ θ ∈ ((b :: l₂).map IntFormula.var : List (IntFormula P)),
          IntFormula.IsNonConjNonTop θ := by
        intro θ hθ
        rcases List.mem_map.mp hθ with ⟨x, _, rfl⟩
        exact IntFormula.isNonConjNonTop_var x
      have hmap : (a :: l₁).map IntFormula.var = (b :: l₂).map IntFormula.var :=
        IntFormula.conjFormulas_inj_of_nonConjNonTop hnon₁ hnon₂ hconj
      have hlist : a :: l₁ = b :: l₂ :=
        List.map_injective_iff.mpr (fun _ _ h ↦ IntFormula.var.inj h) hmap
      have hP : P₁ = P₂ := by
        ext x
        rw [← Finset.mem_toList, h₁, hlist, ← h₂, Finset.mem_toList]
      rw [hP]

/-- Equality of translated premises holds iff the premises are equal. -/
@[simp] lemma prFormula_inj {pr₁ pr₂ : Finset P × P} : prFormula pr₁ = prFormula pr₂ ↔ pr₁ = pr₂ :=
  prFormula_injective.eq_iff

private lemma suppEmpty_conjFormulas_iff {B : Base P} {l : List (IntFormula P)} :
    suppEmpty B (IntFormula.conjFormulas l) ↔ ∀ θ ∈ l, suppEmpty B θ := by
  match l with
  | [] =>
    refine ⟨fun _ _ hmem ↦ (List.not_mem_nil hmem).elim, fun _ ↦ ?_⟩
    rw [IntFormula.conjFormulas_nil, IntFormula.top_def, suppEmpty_imp]
    exact fun _ _ hbot ↦ hbot
  | [θ] => simp
  | θ₁ :: θ₂ :: rest =>
    rw [IntFormula.conjFormulas_cons_cons, suppEmpty_and, suppEmpty_conjFormulas_iff]
    refine ⟨fun ⟨h₁, h₂⟩ χ hχ ↦ ?_, fun h ↦ ⟨h θ₁ List.mem_cons_self, fun χ hχ ↦
        h χ (List.mem_cons_of_mem _ hχ)⟩⟩
    rcases List.mem_cons.mp hχ with rfl | hmem
    · exact h₁
    · exact h₂ χ hmem

/-- Base support of `prFormula pr` coincides with base derivability `pr.1 ⊢_C pr.2`. -/
theorem suppEmpty_prFormula_iff (C : Base P) (pr : Finset P × P) :
    suppEmpty C (prFormula pr) ↔ BaseDerives C (pr.1 : Set P) pr.2 := by
  rw [prFormula_def]
  cases h : pr.1.toList with
  | nil =>
    have hempty : pr.1 = ∅ := Finset.toList_eq_nil.mp h
    rw [hempty, Finset.coe_empty, suppEmpty_var]
  | cons a l =>
    rw [suppEmpty_imp, baseDerives_iff_forall_extension]
    refine ⟨fun hC D hCD hQ ↦ ?_, fun hC D hCD hconj ↦ ?_⟩
    · refine (suppEmpty_var D pr.2).mp (hC D hCD ?_)
      rw [suppEmpty_conjFormulas_iff]
      intro θ hθ
      rcases List.mem_map.mp hθ with ⟨x, hx, rfl⟩
      rw [suppEmpty_var]
      exact hQ x (Finset.mem_coe.mpr (Finset.mem_toList.mp (h ▸ hx)))
    · rw [suppEmpty_var]
      refine hC D hCD fun x hx ↦ ?_
      rw [suppEmpty_conjFormulas_iff] at hconj
      exact (suppEmpty_var D x).mp (hconj (.var x)
        (List.mem_map.mpr ⟨x, h ▸ Finset.mem_toList.mpr (Finset.mem_coe.mp hx), rfl⟩))

/-- Translates an atomic rule `r` into its corresponding intuitionistic basic clause `[r]`. -/
@[expose] noncomputable def ruleToFormula (r : AtomicRule P) : IntFormula P :=
  match r.premises with
  | [] => .var r.conclusion
  | pr :: rest => (IntFormula.conjFormulas ((pr :: rest).map prFormula)).imp (.var r.conclusion)

/-- Definitional unfolding of `ruleToFormula`. -/
lemma ruleToFormula_def (r : AtomicRule P) :
    ruleToFormula r =
      match r.premises with
      | [] => .var r.conclusion
      | pr :: rest =>
        (IntFormula.conjFormulas ((pr :: rest).map prFormula)).imp (.var r.conclusion) := rfl

/-- A nullary atomic rule `ε ⇒ c` translates to `IntFormula.var c`. -/
@[simp, grind =] lemma ruleToFormula_nullary (c : P) :
    ruleToFormula (AtomicRule.nullary c) = .var c := rfl

/-- A general atomic rule with nonempty premises `pr :: rest` translates to
`(⋀ᵢ prFormula prᵢ) → var c`. -/
lemma ruleToFormula_cons (pr : Finset P × P) (rest : List (Finset P × P)) (c : P) :
    ruleToFormula ⟨pr :: rest, c⟩ =
      (IntFormula.conjFormulas ((pr :: rest).map prFormula)).imp (.var c) := rfl

private lemma isClauseBody_conjFormulas_map_prFormula (l : List (Finset P × P)) (hne : l ≠ []) :
    IntFormula.IsClauseBody (IntFormula.conjFormulas (l.map prFormula)) := by
  match l with
  | [] => exact (hne rfl).elim
  | [pr] =>
    rw [List.map_singleton, IntFormula.conjFormulas_singleton]
    exact isClauseBody_prFormula pr
  | pr₁ :: pr₂ :: rest =>
    rw [List.map_cons, List.map_cons, IntFormula.conjFormulas_cons_cons]
    have h1 : IntFormula.IsClauseBody (prFormula pr₁) := isClauseBody_prFormula pr₁
    have ih := isClauseBody_conjFormulas_map_prFormula (pr₂ :: rest) (List.cons_ne_nil pr₂ rest)
    rw [List.map_cons] at ih
    have hnd : ¬ ∃ a b, prFormula pr₁ = IntFormula.and a b := by
      rw [prFormula_def]
      cases h : pr₁.1.toList <;> exact fun ⟨_, _, heq⟩ ↦ by cases heq
    cases h : prFormula pr₁ with
    | and a b => exact (hnd ⟨a, b, h⟩).elim
    | var _ | bot | or _ _ | imp _ _ => exact ⟨h ▸ h1, ih⟩

/-- Every clause `ruleToFormula r` is a basic intuitionistic clause. -/
theorem isBasicClause_ruleToFormula (r : AtomicRule P) :
    IntFormula.IsBasicClause (ruleToFormula r) := by
  rw [ruleToFormula_def]
  cases h : r.premises with
  | nil => exact trivial
  | cons pr rest =>
    have hbody := isClauseBody_conjFormulas_map_prFormula (pr :: rest) (List.cons_ne_nil pr rest)
    change IntFormula.IsBasicClause
      ((IntFormula.conjFormulas ((pr :: rest).map prFormula)).imp (.var r.conclusion))
    generalize IntFormula.conjFormulas ((pr :: rest).map prFormula) = φ at hbody ⊢
    cases φ <;> exact hbody

private lemma varSet_conjFormulas_map_prFormula (l : List (Finset P × P)) (hne : l ≠ []) :
    (IntFormula.conjFormulas (l.map prFormula)).varSet ⊆
      {a | ∃ pr ∈ l, a ∈ pr.1 ∨ a = pr.2} := by
  match l with
  | [] => exact (hne rfl).elim
  | [pr] =>
    rw [List.map_singleton, IntFormula.conjFormulas_singleton, varSet_prFormula]
    intro a ha
    exact ⟨pr, List.mem_singleton_self pr, ha⟩
  | pr₁ :: pr₂ :: rest =>
    rw [List.map_cons, List.map_cons, IntFormula.conjFormulas_cons_cons, IntFormula.varSet_and,
      varSet_prFormula]
    have ih := varSet_conjFormulas_map_prFormula (pr₂ :: rest) (List.cons_ne_nil pr₂ rest)
    rw [List.map_cons] at ih
    intro a ha
    rcases ha with ha₁ | ha₂
    · exact ⟨pr₁, List.mem_cons_self, ha₁⟩
    · rcases ih ha₂ with ⟨pr, hpr, hap⟩
      exact ⟨pr, List.mem_cons_of_mem _ hpr, hap⟩

/-- Every propositional variable occurring in `ruleToFormula r` belongs to `r.atomSet`. -/
theorem varSet_ruleToFormula_subset (r : AtomicRule P) :
    (ruleToFormula r).varSet ⊆ r.atomSet := by
  rw [ruleToFormula_def]
  cases h : r.premises with
  | nil =>
    intro a ha
    rw [IntFormula.varSet_var, Set.mem_singleton_iff] at ha
    exact AtomicRule.mem_atomSet_iff.mpr (Or.inl ha)
  | cons pr rest =>
    intro a ha
    rw [IntFormula.varSet_imp, IntFormula.varSet_var] at ha
    rcases ha with ha | ha
    · have hsub := varSet_conjFormulas_map_prFormula (pr :: rest) (List.cons_ne_nil pr rest) ha
      rcases hsub with ⟨pr', hpr', hap⟩
      exact AtomicRule.mem_atomSet_iff.mpr (Or.inr ⟨pr', h ▸ hpr', hap⟩)
    · rw [Set.mem_singleton_iff] at ha
      exact AtomicRule.mem_atomSet_iff.mpr (Or.inl ha)

/-- `ruleToFormula` (`[-]`) is injective on `AtomicRule P`. -/
theorem ruleToFormula_injective :
    Function.Injective (ruleToFormula : AtomicRule P → IntFormula P) := by
  rintro ⟨prems₁, conc₁⟩ ⟨prems₂, conc₂⟩ heq
  simp only [ruleToFormula_def] at heq
  cases prems₁ with
  | nil =>
    cases prems₂ with
    | nil =>
      rcases IntFormula.var.inj heq with rfl
      rfl
    | cons _ _ => cases heq
  | cons pr₁ rest₁ =>
    cases prems₂ with
    | nil => cases heq
    | cons pr₂ rest₂ =>
      rcases IntFormula.imp.inj heq with ⟨hconj, hconc⟩
      rcases IntFormula.var.inj hconc with rfl
      have hnon₁ : ∀ θ ∈ ((pr₁ :: rest₁).map prFormula : List (IntFormula P)),
          IntFormula.IsNonConjNonTop θ := by
        intro θ hθ
        rcases List.mem_map.mp hθ with ⟨pr, _, rfl⟩
        exact isNonConjNonTop_prFormula pr
      have hnon₂ : ∀ θ ∈ ((pr₂ :: rest₂).map prFormula : List (IntFormula P)),
          IntFormula.IsNonConjNonTop θ := by
        intro θ hθ
        rcases List.mem_map.mp hθ with ⟨pr, _, rfl⟩
        exact isNonConjNonTop_prFormula pr
      have hmap : (pr₁ :: rest₁).map prFormula = (pr₂ :: rest₂).map prFormula :=
        IntFormula.conjFormulas_inj_of_nonConjNonTop hnon₁ hnon₂ hconj
      have hprems : pr₁ :: rest₁ = pr₂ :: rest₂ :=
        List.map_injective_iff.mpr prFormula_injective hmap
      exact AtomicRule.ext hprems rfl

/-- Equality of translated atomic rules holds iff the rules are equal. -/
@[simp] lemma ruleToFormula_inj {r₁ r₂ : AtomicRule P} :
    ruleToFormula r₁ = ruleToFormula r₂ ↔ r₁ = r₂ :=
  ruleToFormula_injective.eq_iff

/-- Every rule `r ∈ B` has its clausal translation `ruleToFormula r` supported in `B`. -/
theorem suppEmpty_ruleToFormula {B : Base P} {r : AtomicRule P} (hr : r ∈ B) :
    suppEmpty B (ruleToFormula r) := by
  rw [ruleToFormula_def]
  cases h : r.premises with
  | nil =>
    rw [suppEmpty_var]
    have hnull : AtomicRule.nullary r.conclusion = r := AtomicRule.ext h.symm rfl
    exact .nullary (hnull ▸ hr)
  | cons pr rest =>
    rw [suppEmpty_imp]
    intro C hBC hconj
    rw [suppEmpty_var]
    refine .rule (hBC hr) fun pr' hpr' ↦ ?_
    rw [suppEmpty_conjFormulas_iff] at hconj
    have hmem : pr' ∈ pr :: rest := h ▸ hpr'
    have hsupp := hconj (prFormula pr') (List.mem_map.mpr ⟨pr', hmem, rfl⟩)
    rw [suppEmpty_prFormula_iff] at hsupp
    simpa only [Set.empty_union] using hsupp

/-- Pointwise clausal translation `[B] := { [r] | r ∈ B }` of a base `B : Base P`. -/
@[expose] noncomputable def baseToClauses (B : Base P) : Set (IntFormula P) :=
  ruleToFormula '' B

/-- Definitional unfolding of `baseToClauses`. -/
lemma baseToClauses_def (B : Base P) : baseToClauses B = ruleToFormula '' B := rfl

/-- Membership characterization for `baseToClauses B`. -/
@[simp, grind =] lemma mem_baseToClauses_iff {B : Base P} {θ : IntFormula P} :
    θ ∈ baseToClauses B ↔ ∃ r ∈ B, ruleToFormula r = θ := Iff.rfl

/-- Clausal translation of the empty base is the empty set. -/
@[simp, grind =] lemma baseToClauses_empty : baseToClauses (∅ : Base P) = ∅ := by
  simp [baseToClauses]

/-- Clausal translation distributes over union of bases. -/
@[simp, grind =] lemma baseToClauses_union (B C : Base P) :
    baseToClauses (B ∪ C) = baseToClauses B ∪ baseToClauses C :=
  Set.image_union ruleToFormula B C

/-- Every formula in `baseToClauses B` is a basic intuitionistic clause. -/
theorem isBasicClause_of_mem_baseToClauses {B : Base P} {θ : IntFormula P}
    (h : θ ∈ baseToClauses B) : IntFormula.IsBasicClause θ := by
  rcases h with ⟨r, _, rfl⟩
  exact isBasicClause_ruleToFormula r

/-- Base inclusion coincides with inclusion of clausal translations: `B ⊆ C ↔ [B] ⊆ [C]`. -/
theorem baseToClauses_subset_iff {B C : Base P} : B ⊆ C ↔ baseToClauses B ⊆ baseToClauses C :=
  ⟨fun h _ ⟨r, hr, hEq⟩ ↦ ⟨r, h hr, hEq⟩,
   fun h r hr ↦ by
     rcases h ⟨r, hr, rfl⟩ with ⟨r', hr', heq⟩
     rwa [← ruleToFormula_injective heq]⟩

/-- The clausal embedding `baseToClauses` is injective on `Base P`. -/
theorem baseToClauses_injective :
    Function.Injective (baseToClauses : Base P → Set (IntFormula P)) :=
  fun _ _ h ↦ Set.Subset.antisymm (baseToClauses_subset_iff.mpr h.subset)
    (baseToClauses_subset_iff.mpr h.symm.subset)

private lemma intProvable_baseToClauses_of_baseDerives {B : Base P} {Q : Set P} {p : P}
    (h : BaseDerives B Q p) :
    IntProvable (baseToClauses B ∪ IntFormula.var '' Q) (.var p) := by
  induction h with
  | hyp hp =>
    exact .hyp (Set.mem_union_right _ ⟨_, hp, rfl⟩)
  | nullary hc =>
    exact .hyp (Set.mem_union_left _ ⟨_, hc, ruleToFormula_nullary _⟩)
  | @rule Q r hr hpre ih =>
    cases hprems : r.premises with
    | nil =>
      have hnull : AtomicRule.nullary r.conclusion = r := AtomicRule.ext hprems.symm rfl
      exact .hyp (Set.mem_union_left _ ⟨r, hr, by rw [← hnull, ruleToFormula_nullary]⟩)
    | cons pr₁ rest =>
      have hrule : (IntFormula.conjFormulas ((pr₁ :: rest).map prFormula)).imp
          (.var r.conclusion) ∈ baseToClauses B ∪ IntFormula.var '' Q := by
        refine Set.mem_union_left _ ⟨r, hr, ?_⟩
        rw [ruleToFormula_def, hprems]
      refine .mp (.hyp hrule) (IntProvable.conjFormulas_iff.mpr fun θ hθ ↦ ?_)
      rcases List.mem_map.mp hθ with ⟨pr, hpr, rfl⟩
      have hih : IntProvable (baseToClauses B ∪ IntFormula.var '' (Q ∪ (pr.1 : Set P)))
          (.var pr.2) :=
        ih pr (hprems ▸ hpr)
      rw [prFormula_def]
      cases hlist : pr.1.toList with
      | nil =>
        have hempty : (pr.1 : Set P) = ∅ := by
          rw [Finset.toList_eq_nil.mp hlist, Finset.coe_empty]
        simpa [hempty] using hih
      | cons a l =>
        rw [← IntProvable.insert_iff]
        refine hih.of_forall_provable fun α hα ↦ ?_
        rcases hα with hαB | ⟨x, hx, rfl⟩
        · exact .hyp (Set.mem_insert_of_mem _ (Set.mem_union_left _ hαB))
        · rcases hx with hxQ | hxpr
          · exact .hyp (Set.mem_insert_of_mem _ (Set.mem_union_right _ ⟨x, hxQ, rfl⟩))
          · have hxlist : x ∈ a :: l := hlist ▸ Finset.mem_toList.mpr (Finset.mem_coe.mp hxpr)
            have hconj : IntProvable
                (insert (IntFormula.conjFormulas ((a :: l).map IntFormula.var))
                  (baseToClauses B ∪ IntFormula.var '' Q))
                (IntFormula.conjFormulas ((a :: l).map IntFormula.var)) :=
              .hyp (Set.mem_insert _ _)
            exact (IntProvable.conjFormulas_iff.mp hconj) (.var x)
              (List.mem_map.mpr ⟨x, hxlist, rfl⟩)

/-- Base-clause derivability equivalence: `[B] ⊢ p ↔ ∅ ⊢_B p`. -/
theorem baseToClauses_intProvable_iff {B : Base P} {p : P} :
    IntProvable (baseToClauses B) (.var p) ↔ BaseDerives B ∅ p := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hsupp := suppCtx_of_intProvable (B := B) h B Set.Subset.rfl fun θ hθ ↦ by
      rcases hθ with ⟨r, hr, rfl⟩
      exact suppEmpty_ruleToFormula hr
    exact (suppEmpty_var B p).mp hsupp
  · simpa using intProvable_baseToClauses_of_baseDerives h

end RuleTranslation

/-! ### Modified Mints Base Realization and Repaired Correspondence Lemma -/

section Correspondence

variable {P : Type u}

/-- Atomic rules realizing the complex clauses `M_B(χ)` as rules of a Sandqvist base. -/
@[expose] def modMintsComplexRules (flat : IntFormula P → P) : IntFormula P → Base P
  | .var _ | .bot => ∅
  | .and φ₁ φ₂ =>
    { ⟨[(∅, flat (φ₁.and φ₂))], flat φ₁⟩,
      ⟨[(∅, flat (φ₁.and φ₂))], flat φ₂⟩,
      ⟨[(∅, flat φ₁), (∅, flat φ₂)], flat (φ₁.and φ₂)⟩ }
  | .or φ₁ φ₂ =>
    { ⟨[(∅, flat φ₁)], flat (φ₁.or φ₂)⟩,
      ⟨[(∅, flat φ₂)], flat (φ₁.or φ₂)⟩ } ∪
    { r | ∃ x : P, r = ⟨[(∅, flat (φ₁.or φ₂)), ({flat φ₁}, x), ({flat φ₂}, x)], x⟩ }
  | .imp φ₁ φ₂ =>
    { ⟨[(∅, flat (φ₁.imp φ₂)), (∅, flat φ₁)], flat φ₂⟩,
      ⟨[({flat φ₁}, flat φ₂)], flat (φ₁.imp φ₂)⟩ }

/-- Complex-subformula bridge rules for an atomic variable are empty. -/
@[simp] lemma modMintsComplexRules_var (flat : IntFormula P → P) (p : P) :
    modMintsComplexRules flat (.var p) = ∅ := rfl

/-- Complex-subformula bridge rules for falsum `⊥` are empty. -/
@[simp] lemma modMintsComplexRules_bot (flat : IntFormula P → P) :
    modMintsComplexRules flat .bot = ∅ := rfl

/-- Definitional unfolding of `modMintsComplexRules` on conjunctions. -/
lemma modMintsComplexRules_and (flat : IntFormula P → P) (φ₁ φ₂ : IntFormula P) :
    modMintsComplexRules flat (φ₁.and φ₂) =
      { ⟨[(∅, flat (φ₁.and φ₂))], flat φ₁⟩,
        ⟨[(∅, flat (φ₁.and φ₂))], flat φ₂⟩,
        ⟨[(∅, flat φ₁), (∅, flat φ₂)], flat (φ₁.and φ₂)⟩ } := rfl

/-- Definitional unfolding of `modMintsComplexRules` on disjunctions. -/
lemma modMintsComplexRules_or (flat : IntFormula P → P) (φ₁ φ₂ : IntFormula P) :
    modMintsComplexRules flat (φ₁.or φ₂) =
      { ⟨[(∅, flat φ₁)], flat (φ₁.or φ₂)⟩,
        ⟨[(∅, flat φ₂)], flat (φ₁.or φ₂)⟩ } ∪
      { r | ∃ x : P, r = ⟨[(∅, flat (φ₁.or φ₂)), ({flat φ₁}, x), ({flat φ₂}, x)], x⟩ } := rfl

/-- Definitional unfolding of `modMintsComplexRules` on implications. -/
lemma modMintsComplexRules_imp (flat : IntFormula P → P) (φ₁ φ₂ : IntFormula P) :
    modMintsComplexRules flat (φ₁.imp φ₂) =
      { ⟨[(∅, flat (φ₁.imp φ₂)), (∅, flat φ₁)], flat φ₂⟩,
        ⟨[({flat φ₁}, flat φ₂)], flat (φ₁.imp φ₂)⟩ } := rfl

/-- Sandqvist base `modMintsBase flat Ξ` whose rules realize every clause in
`ClausalTranslation.modMintsClauses flat Ξ`. -/
@[expose] def modMintsBase (flat : IntFormula P → P) (Ξ : Set (IntFormula P)) : Base P :=
  (⋃ χ ∈ Ξ, modMintsComplexRules flat χ) ∪ { r | ∃ x : P, r = ⟨[(∅, flat .bot)], x⟩ }

/-- Definitional unfolding of `modMintsBase`. -/
lemma modMintsBase_def (flat : IntFormula P → P) (Ξ : Set (IntFormula P)) :
    modMintsBase flat Ξ =
      (⋃ χ ∈ Ξ, modMintsComplexRules flat χ) ∪
        { r | ∃ x : P, r = ⟨[(∅, flat .bot)], x⟩ } := rfl

private lemma baseDerives_single_prem {C : Base P} {Q : Set P} {a b : P}
    (hr : ⟨[(∅, a)], b⟩ ∈ C) (ha : BaseDerives C Q a) : BaseDerives C Q b :=
  .rule hr fun pr hpr ↦ by
    rcases List.mem_singleton.mp hpr with rfl
    simpa only [Finset.coe_empty, Set.union_empty] using ha

private lemma baseDerives_pair_prem {C : Base P} {Q : Set P} {a b c : P}
    (hr : ⟨[(∅, a), (∅, b)], c⟩ ∈ C) (ha : BaseDerives C Q a) (hb : BaseDerives C Q b) :
    BaseDerives C Q c :=
  .rule hr fun pr hpr ↦ by
    rcases List.mem_cons.mp hpr with rfl | hpr
    · simpa only [Finset.coe_empty, Set.union_empty] using ha
    · rcases List.mem_singleton.mp hpr with rfl
      simpa only [Finset.coe_empty, Set.union_empty] using hb

/-- Over any base extension `C ⊇ modMintsBase flat Ξ`, empty-context support of any formula
`ψ ∈ Ξ` coincides with base derivability of its flattened atom `flat ψ`. -/
theorem suppEmpty_iff_baseDerives_flat {C : Base P} {Ξ : Set (IntFormula P)}
    {flat : IntFormula P → P}
    (hclosed : IntFormula.IsSubformulaClosed Ξ)
    (hflatVar : ∀ p : P, flat (.var p) = p)
    (hC : modMintsBase flat Ξ ⊆ C)
    {ψ : IntFormula P} (hψ : ψ ∈ Ξ) :
    suppEmpty C ψ ↔ BaseDerives C ∅ (flat ψ) := by
  induction hn : IntFormula.logicalWeight ψ using Nat.strong_induction_on generalizing C ψ with
  | ind n ih =>
    cases ψ with
    | var p =>
      rw [suppEmpty_var, hflatVar p]
    | bot =>
      rw [suppEmpty_bot]
      refine ⟨fun h ↦ (suppEmpty_var C (flat .bot)).mp (h (flat .bot)), fun h p ↦ ?_⟩
      rw [suppEmpty_var]
      exact baseDerives_single_prem (hC (Set.mem_union_right _ ⟨p, rfl⟩)) h
    | and ψ₁ ψ₂ =>
      have hψ₁ : ψ₁ ∈ Ξ := hclosed (IntFormula.IsSubformula.and_left ψ₂ (.refl ψ₁)) hψ
      have hψ₂ : ψ₂ ∈ Ξ := hclosed (IntFormula.IsSubformula.and_right ψ₁ (.refl ψ₂)) hψ
      have hlt₁ : IntFormula.logicalWeight ψ₁ < n := by rw [← hn]; simp; omega
      have hlt₂ : IntFormula.logicalWeight ψ₂ < n := by rw [← hn]; simp; omega
      rw [suppEmpty_and, ih _ hlt₁ hC hψ₁ rfl, ih _ hlt₂ hC hψ₂ rfl]
      have hmem : ∀ r ∈ modMintsComplexRules flat (ψ₁.and ψ₂), r ∈ C := fun r hr ↦
        hC (Set.mem_union_left _ (Set.mem_iUnion₂.mpr ⟨ψ₁.and ψ₂, hψ, hr⟩))
      refine ⟨fun ⟨h₁, h₂⟩ ↦ ?_, fun h ↦ ?_⟩
      · exact baseDerives_pair_prem (hmem _ (by simp [modMintsComplexRules_and])) h₁ h₂
      · exact ⟨baseDerives_single_prem (hmem _ (by simp [modMintsComplexRules_and])) h,
          baseDerives_single_prem (hmem _ (by simp [modMintsComplexRules_and])) h⟩
    | imp ψ₁ ψ₂ =>
      have hψ₁ : ψ₁ ∈ Ξ := hclosed (IntFormula.IsSubformula.imp_left ψ₂ (.refl ψ₁)) hψ
      have hψ₂ : ψ₂ ∈ Ξ := hclosed (IntFormula.IsSubformula.imp_right ψ₁ (.refl ψ₂)) hψ
      have hlt₁ : IntFormula.logicalWeight ψ₁ < n := by rw [← hn]; simp; omega
      have hlt₂ : IntFormula.logicalWeight ψ₂ < n := by rw [← hn]; simp; omega
      have hstep : suppEmpty C (ψ₁.imp ψ₂) ↔ BaseDerives C {flat ψ₁} (flat ψ₂) := by
        rw [suppEmpty_imp, baseDerives_singleton_iff]
        refine ⟨fun h D hCD h₁ ↦ ?_, fun h D hCD h₁ ↦ ?_⟩
        · exact (ih _ hlt₂ (hC.trans hCD) hψ₂ rfl).mp
            (h D hCD ((ih _ hlt₁ (hC.trans hCD) hψ₁ rfl).mpr h₁))
        · exact (ih _ hlt₂ (hC.trans hCD) hψ₂ rfl).mpr
            (h D hCD ((ih _ hlt₁ (hC.trans hCD) hψ₁ rfl).mp h₁))
      rw [hstep]
      have hmem : ∀ r ∈ modMintsComplexRules flat (ψ₁.imp ψ₂), r ∈ C := fun r hr ↦
        hC (Set.mem_union_left _ (Set.mem_iUnion₂.mpr ⟨ψ₁.imp ψ₂, hψ, hr⟩))
      have hrIntro : (⟨[({flat ψ₁}, flat ψ₂)], flat (ψ₁.imp ψ₂)⟩ : AtomicRule P) ∈ C :=
        hmem _ (by simp [modMintsComplexRules_imp])
      have hrElim : (⟨[(∅, flat (ψ₁.imp ψ₂)), (∅, flat ψ₁)], flat ψ₂⟩ : AtomicRule P) ∈ C :=
        hmem _ (by simp [modMintsComplexRules_imp])
      refine ⟨fun h ↦ .rule hrIntro fun pr hpr ↦ ?_,
          fun h ↦ baseDerives_pair_prem hrElim
            (h.mono_ctx (Set.empty_subset _)) (.hyp (Set.mem_singleton _))⟩
      rcases List.mem_singleton.mp hpr with rfl
      simpa only [Finset.coe_singleton, Set.empty_union] using h
    | or ψ₁ ψ₂ =>
      have hψ₁ : ψ₁ ∈ Ξ := hclosed (IntFormula.IsSubformula.or_left ψ₂ (.refl ψ₁)) hψ
      have hψ₂ : ψ₂ ∈ Ξ := hclosed (IntFormula.IsSubformula.or_right ψ₁ (.refl ψ₂)) hψ
      have hlt₁ : IntFormula.logicalWeight ψ₁ < n := by rw [← hn]; simp; omega
      have hlt₂ : IntFormula.logicalWeight ψ₂ < n := by rw [← hn]; simp; omega
      have hstep : suppEmpty C (ψ₁.or ψ₂) ↔
          ∀ D : Base P, C ⊆ D → ∀ p : P,
            BaseDerives D {flat ψ₁} p → BaseDerives D {flat ψ₂} p → BaseDerives D ∅ p := by
        rw [suppEmpty_or]
        refine ⟨fun h D hCD p h₁ h₂ ↦ ?_, fun h D hCD p h₁ h₂ ↦ ?_⟩
        · rw [← suppEmpty_var]
          refine h D hCD p (fun E hDE hE₁ ↦ ?_) (fun E hDE hE₂ ↦ ?_)
          · rw [suppEmpty_var]
            exact baseDerives_singleton_iff.mp h₁ E hDE
              ((ih _ hlt₁ (hC.trans (hCD.trans hDE)) hψ₁ rfl).mp hE₁)
          · rw [suppEmpty_var]
            exact baseDerives_singleton_iff.mp h₂ E hDE
              ((ih _ hlt₂ (hC.trans (hCD.trans hDE)) hψ₂ rfl).mp hE₂)
        · rw [suppEmpty_var]
          refine h D hCD p (baseDerives_singleton_iff.mpr fun E hDE hE₁ ↦ ?_)
            (baseDerives_singleton_iff.mpr fun E hDE hE₂ ↦ ?_)
          · exact (suppEmpty_var E p).mp
              (h₁ E hDE ((ih _ hlt₁ (hC.trans (hCD.trans hDE)) hψ₁ rfl).mpr hE₁))
          · exact (suppEmpty_var E p).mp
              (h₂ E hDE ((ih _ hlt₂ (hC.trans (hCD.trans hDE)) hψ₂ rfl).mpr hE₂))
      rw [hstep]
      have hmem : ∀ r ∈ modMintsComplexRules flat (ψ₁.or ψ₂), r ∈ C := fun r hr ↦
        hC (Set.mem_union_left _ (Set.mem_iUnion₂.mpr ⟨ψ₁.or ψ₂, hψ, hr⟩))
      refine ⟨fun h ↦ h C Set.Subset.rfl (flat (ψ₁.or ψ₂)) ?_ ?_, fun h D hCD p h₁ h₂ ↦ ?_⟩
      · exact baseDerives_single_prem (hmem _ (by simp [modMintsComplexRules_or]))
          (.hyp (Set.mem_singleton _))
      · exact baseDerives_single_prem (hmem _ (by simp [modMintsComplexRules_or]))
          (.hyp (Set.mem_singleton _))
      · refine .rule (hCD (hmem _ (Set.mem_union_right _ ⟨p, rfl⟩))) fun pr hpr ↦ ?_
        rcases List.mem_cons.mp hpr with rfl | hpr
        · simpa only [Finset.coe_empty, Set.union_empty] using h.mono_base hCD
        · rcases List.mem_cons.mp hpr with rfl | hpr
          · simpa only [Finset.coe_singleton, Set.empty_union] using h₁
          · rcases List.mem_singleton.mp hpr with rfl
            simpa only [Finset.coe_singleton, Set.empty_union] using h₂

private lemma intProvable_of_mem_baseToClauses_modMintsBase
    {flat : IntFormula P → P} {Ξ : Set (IntFormula P)} {θ : IntFormula P}
    (hθ : θ ∈ baseToClauses (modMintsBase flat Ξ)) :
    IntProvable (ClausalTranslation.modMintsClauses flat Ξ) θ := by
  rcases hθ with ⟨r, hr, rfl⟩
  rcases hr with hrComplex | ⟨x, rfl⟩
  · rcases Set.mem_iUnion₂.mp hrComplex with ⟨χ, hχ, hrχ⟩
    have hsub : ∀ α ∈ ClausalTranslation.mintsComplexClauses flat Set.univ χ,
        α ∈ ClausalTranslation.modMintsClauses flat Ξ := fun α hα ↦
      Set.mem_union_left _ (Set.mem_iUnion₂.mpr ⟨χ, hχ, hα⟩)
    cases χ with
    | var _ | bot => exact hrχ.elim
    | and a b =>
      rcases hrχ with rfl | rfl | rfl
      · exact .hyp (hsub _ (by
          simp [ruleToFormula_cons, ClausalTranslation.mintsComplexClauses_and]))
      · exact .hyp (hsub _ (by
          simp [ruleToFormula_cons, ClausalTranslation.mintsComplexClauses_and]))
      · exact .hyp (hsub _ (by
          simp [ruleToFormula_cons, ClausalTranslation.mintsComplexClauses_and]))
    | imp a b =>
      rcases hrχ with rfl | rfl
      · exact .hyp (hsub _ (by
          simp [ruleToFormula_cons, ClausalTranslation.mintsComplexClauses_imp]))
      · exact .hyp (hsub _ (by
          simp [ruleToFormula_cons, ClausalTranslation.mintsComplexClauses_imp]))
    | or a b =>
      rcases hrχ with (rfl | rfl) | ⟨x, rfl⟩
      · exact .hyp (hsub _ (by
          simp [ruleToFormula_cons, ClausalTranslation.mintsComplexClauses_or]))
      · exact .hyp (hsub _ (by
          simp [ruleToFormula_cons, ClausalTranslation.mintsComplexClauses_or]))
      · have hcl : (((IntFormula.var (flat (a.or b))).and ((IntFormula.var (flat a)).imp
            (.var x))).and ((IntFormula.var (flat b)).imp (.var x))).imp (.var x) ∈
            ClausalTranslation.modMintsClauses flat Ξ :=
          hsub _ (Set.mem_union_right _ ⟨x, Set.mem_univ x, rfl⟩)
        rw [ruleToFormula_cons, List.map_cons, List.map_cons, List.map_singleton,
          prFormula_empty, prFormula_singleton, prFormula_singleton,
          IntFormula.conjFormulas_cons_cons, IntFormula.conjFormulas_cons_cons,
          IntFormula.conjFormulas_singleton, ← IntProvable.insert_iff]
        have htop : IntProvable (insert ((IntFormula.var (flat (a.or b))).and
            (((IntFormula.var (flat a)).imp (.var x)).and
              ((IntFormula.var (flat b)).imp (.var x))))
            (ClausalTranslation.modMintsClauses flat Ξ))
            ((IntFormula.var (flat (a.or b))).and
              (((IntFormula.var (flat a)).imp (.var x)).and
                ((IntFormula.var (flat b)).imp (.var x)))) :=
          .hyp (Set.mem_insert _ _)
        exact .mp (.hyp (Set.mem_insert_of_mem _ hcl))
          (.and_intro (.and_intro htop.and_elim_left htop.and_elim_right.and_elim_left)
            htop.and_elim_right.and_elim_right)
  · refine .hyp (Set.mem_union_right _ ⟨x, ?_⟩)
    rw [ruleToFormula_cons, List.map_singleton, prFormula_empty, IntFormula.conjFormulas_singleton]

private lemma bind_eq_self_of_forall_varSet {σ : P → IntFormula P} {φ : IntFormula P}
    (h : ∀ p ∈ φ.varSet, σ p = .var p) : φ.bind σ = φ := by
  induction φ with
  | var p => exact h p (Set.mem_singleton p)
  | bot => rfl
  | and a b iha ihb =>
    rw [IntFormula.bind_and,
      iha fun p hp ↦ h p (Set.mem_union_left _ hp),
      ihb fun p hp ↦ h p (Set.mem_union_right _ hp)]
  | or a b iha ihb =>
    rw [IntFormula.bind_or,
      iha fun p hp ↦ h p (Set.mem_union_left _ hp),
      ihb fun p hp ↦ h p (Set.mem_union_right _ hp)]
  | imp a b iha ihb =>
    rw [IntFormula.bind_imp,
      iha fun p hp ↦ h p (Set.mem_union_left _ hp),
      ihb fun p hp ↦ h p (Set.mem_union_right _ hp)]

private lemma unflatSubst_of_notMem_freshAtoms {flat : IntFormula P → P} {Ξ : Set (IntFormula P)}
    (hflatVar : ∀ p : P, flat (.var p) = p)
    (hinj : Set.InjOn flat (insert .bot Ξ))
    {a : P} (ha : a ∉ freshAtoms flat Ξ) :
    ClausalTranslation.unflatSubst flat Ξ ∅ a = .var a := by
  have hdisj : ∀ b ∈ (∅ : Set P), b ∉ flat '' insert .bot Ξ := fun _ hb ↦ hb.elim
  by_cases himg : a ∈ flat '' insert .bot Ξ
  · rcases himg with ⟨χ, hχ, hflatχ⟩
    rcases Set.mem_insert_iff.mp hχ with rfl | hχΞ
    · exact False.elim (ha (Or.inl hflatχ.symm))
    · have hvar : ∃ p : P, χ = .var p := by
        by_contra hno
        push Not at hno
        exact ha (Or.inr ⟨χ, hχΞ, hno, hflatχ⟩)
      rcases hvar with ⟨p, rfl⟩
      have hap : p = a := by rw [← hflatχ, hflatVar p]
      subst hap
      simpa only [hflatVar p] using
        ClausalTranslation.unflatSubst_flat_of_mem hinj hdisj hχΞ
  · exact ClausalTranslation.unflatSubst_of_notMem himg (fun h ↦ h)

/-- Unconditional backward correspondence: for any base `B`, subformula-closed `Ξ`,
variable-fixing `flat`, and `ψ ∈ Ξ`, if `⊩_B ψ` then `[B], N ⊢ ♭ψ`. -/
theorem correspondence_backward {B : Base P} {Ξ : Set (IntFormula P)}
    {flat : IntFormula P → P} {ψ : IntFormula P}
    (hclosed : IntFormula.IsSubformulaClosed Ξ)
    (hflatVar : ∀ p : P, flat (.var p) = p)
    (hψ : ψ ∈ Ξ)
    (hsupp : suppEmpty B ψ) :
    IntProvable (baseToClauses B ∪ ClausalTranslation.modMintsClauses flat Ξ)
      (.var (flat ψ)) := by
  have hsupp' : suppEmpty (B ∪ modMintsBase flat Ξ) ψ :=
    suppEmpty_mono Set.subset_union_left hsupp
  have hder : BaseDerives (B ∪ modMintsBase flat Ξ) ∅ (flat ψ) :=
    (suppEmpty_iff_baseDerives_flat hclosed hflatVar Set.subset_union_right hψ).mp hsupp'
  have hcl : IntProvable (baseToClauses (B ∪ modMintsBase flat Ξ)) (.var (flat ψ)) :=
    baseToClauses_intProvable_iff.mpr hder
  rw [baseToClauses_union] at hcl
  refine hcl.of_forall_provable fun θ hθ ↦ ?_
  rcases hθ with hB | hM
  · exact .hyp (Set.mem_union_left _ hB)
  · exact (intProvable_of_mem_baseToClauses_modMintsBase hM).mono Set.subset_union_right

/-- Forward correspondence under atom avoidance: when `B` avoids `freshAtoms flat Ξ` (`Ξ`
subformula-closed, `flat` variable-fixing and injective on `insert .bot Ξ`), `[B], N ⊢ ♭ψ`
implies `⊩_B ψ` for `ψ ∈ Ξ`. -/
theorem correspondence_forward {B : Base P} {Ξ : Set (IntFormula P)}
    {flat : IntFormula P → P} {ψ : IntFormula P}
    (hclosed : IntFormula.IsSubformulaClosed Ξ)
    (hflatVar : ∀ p : P, flat (.var p) = p)
    (hinj : Set.InjOn flat (insert .bot Ξ))
    (hB : B.Avoids (freshAtoms flat Ξ))
    (hψ : ψ ∈ Ξ)
    (hprov : IntProvable (baseToClauses B ∪ ClausalTranslation.modMintsClauses flat Ξ)
      (.var (flat ψ))) :
    suppEmpty B ψ := by
  let σ := ClausalTranslation.unflatSubst flat Ξ ∅
  have hdisj : ∀ a ∈ (∅ : Set P), a ∉ flat '' insert .bot Ξ := fun _ ha ↦ ha.elim
  have hbind := hprov.bind σ
  dsimp only [σ] at hbind
  rw [IntFormula.bind_var, ClausalTranslation.unflatSubst_flat_of_mem hinj hdisj hψ] at hbind
  have hprovB : IntProvable (baseToClauses B) ψ := by
    refine hbind.of_forall_provable fun θ hθ ↦ ?_
    rcases hθ with ⟨α, hα, rfl⟩
    rcases hα with hαB | hαN
    · rcases hαB with ⟨r, hr, rfl⟩
      have hfix : (ruleToFormula r).bind σ = ruleToFormula r :=
        bind_eq_self_of_forall_varSet fun a ha ↦
          unflatSubst_of_notMem_freshAtoms hflatVar hinj
            (hB r hr a (varSet_ruleToFormula_subset r ha))
      change IntProvable (baseToClauses B) ((ruleToFormula r).bind σ)
      rw [hfix]
      exact .hyp ⟨r, hr, rfl⟩
    · rcases hαN with hcomplex | ⟨x, rfl⟩
      · rcases Set.mem_iUnion₂.mp hcomplex with ⟨χ, hχ, hα'⟩
        exact (ClausalTranslation.intProvable_bind_unflatSubst_mintsComplexClauses
          hclosed hinj hdisj hχ hα').mono (Set.empty_subset _)
      · simp only [IntFormula.bind_imp, IntFormula.bind_var,
          ClausalTranslation.unflatSubst_flat_bot]
        exact .axEFQ (σ x)
  exact suppCtx_of_intProvable (B := B) hprovB B Set.Subset.rfl fun θ hθ ↦ by
    rcases hθ with ⟨r, hr, rfl⟩
    exact suppEmpty_ruleToFormula hr

/-- Correspondence equivalence under atom avoidance: when `B` avoids auxiliary flattening atoms
`freshAtoms flat Ξ` (`Ξ` subformula-closed, `flat` variable-fixing and injective on
`insert .bot Ξ`), `[B], N ⊢ ♭ψ ↔ ⊩_B ψ` for `ψ ∈ Ξ`. -/
theorem correspondence_iff {B : Base P} {Ξ : Set (IntFormula P)}
    {flat : IntFormula P → P} {ψ : IntFormula P}
    (hclosed : IntFormula.IsSubformulaClosed Ξ)
    (hflatVar : ∀ p : P, flat (.var p) = p)
    (hinj : Set.InjOn flat (insert .bot Ξ))
    (hB : B.Avoids (freshAtoms flat Ξ))
    (hψ : ψ ∈ Ξ) :
    IntProvable (baseToClauses B ∪ ClausalTranslation.modMintsClauses flat Ξ) (.var (flat ψ)) ↔
      suppEmpty B ψ :=
  ⟨correspondence_forward hclosed hflatVar hinj hB hψ,
   correspondence_backward hclosed hflatVar hψ⟩

/-- Empty-base correspondence equivalence: `N ⊢ ♭ψ ↔ ⊩_∅ ψ` for `ψ ∈ Ξ` when `Ξ` is
subformula-closed and `flat` fixes variables and is injective on `insert .bot Ξ`. -/
theorem correspondence_empty_iff {Ξ : Set (IntFormula P)}
    {flat : IntFormula P → P} {ψ : IntFormula P}
    (hclosed : IntFormula.IsSubformulaClosed Ξ)
    (hflatVar : ∀ p : P, flat (.var p) = p)
    (hinj : Set.InjOn flat (insert .bot Ξ))
    (hψ : ψ ∈ Ξ) :
    IntProvable (ClausalTranslation.modMintsClauses flat Ξ) (.var (flat ψ)) ↔
      suppEmpty (∅ : Base P) ψ := by
  have hiff := correspondence_iff (B := (∅ : Base P)) hclosed hflatVar hinj
    (base_avoids_empty _) hψ
  simpa only [baseToClauses_empty, Set.empty_union] using hiff

end Correspondence

/-! ### Main Theorem: Soundness and Completeness of Base-Extension Semantics -/

section MainTheorem

/-- Soundness and completeness of Sandqvist's base-extension semantics over any infinite carrier `P`
of basic sentences: a formula `φ` is universally base-valid iff it is intuitionistically provable,
`∅ ⊩ φ ↔ ∅ ⊢_IPC φ`. -/
theorem suppValid_empty_iff_intProvable_empty {P : Type u} [Infinite P] (φ : IntFormula P) :
    SuppValid (∅ : Set (IntFormula P)) φ ↔ IntProvable (∅ : Set (IntFormula P)) φ := by
  obtain ⟨flat, hflatVar, hinj⟩ := IntFormula.exists_flat_injOn φ
  have hclosed := IntFormula.isSubformulaClosed_subformulaList φ
  have hφ : φ ∈ {χ | χ ∈ IntFormula.subformulaList φ} := IntFormula.self_mem_subformulaList φ
  calc
    SuppValid (∅ : Set (IntFormula P)) φ ↔ suppEmpty (∅ : Base P) φ :=
      suppValid_empty_iff_suppEmpty_empty
    _ ↔ IntProvable
          (ClausalTranslation.modMintsClauses flat {χ | χ ∈ IntFormula.subformulaList φ})
          (.var (flat φ)) :=
      (correspondence_empty_iff hclosed hflatVar hinj hφ).symm
    _ ↔ IntProvable (∅ : Set (IntFormula P)) φ :=
      (ClausalTranslation.intProvable_modMints_iff hclosed hφ hinj).symm

/-- Finite-context soundness and completeness of Sandqvist's base-extension semantics over any
infinite carrier `P` of basic sentences: `(↑Γ) ⊩ φ ↔ (↑Γ) ⊢_IPC φ` for every `Γ : Finset`. -/
theorem suppValid_finset_iff_intProvable {P : Type u} [Infinite P]
    (Γ : Finset (IntFormula P)) (φ : IntFormula P) :
    SuppValid (↑Γ : Set (IntFormula P)) φ ↔ IntProvable (↑Γ : Set (IntFormula P)) φ := by
  classical
  induction Γ using Finset.induction_on generalizing φ with
  | empty =>
    simpa only [Finset.coe_empty] using suppValid_empty_iff_intProvable_empty φ
  | @insert θ s hnot ih =>
    rw [Finset.coe_insert, suppValid_iff_suppCtx_empty, suppCtx_insert_iff,
      ← suppValid_iff_suppCtx_empty, ih (θ.imp φ), ← IntProvable.insert_iff]

end MainTheorem

/-! ### Non-Vacuity and Sanity Checks -/

section SanityChecks

/-- Excluded middle `p ∨ ¬p` is neither intuitionistically provable nor base-valid over any
infinite atom carrier `P`. -/
theorem not_suppValid_empty_em {P : Type u} [Infinite P] (p : P) :
    ¬ SuppValid (∅ : Set (IntFormula P)) ((IntFormula.var p).or (IntFormula.var p).neg) := by
  rw [suppValid_empty_iff_intProvable_empty]
  exact IntProvable.not_intProvable_empty_em p

/-- Positive sanity check over any infinite carrier `P`: `p → p` is universally base-valid. -/
theorem suppValid_empty_imp_self {P : Type u} [Infinite P] (p : P) :
    SuppValid (∅ : Set (IntFormula P)) ((IntFormula.var p).imp (IntFormula.var p)) :=
  (suppValid_empty_iff_intProvable_empty _).mpr (IntProvable.imp_refl (.var p))

/-- Concrete non-vacuous base check on `ℕ`: a nonempty base `B` containing a discharged premise
rule avoids `freshAtoms flat Ξ` and satisfies both `⊩_B ψ` and `[B], N ⊢ ♭ψ` for `ψ = 0 → 1`. -/
theorem exists_avoids_correspondence_witness :
    ∃ (B : Base ℕ) (flat : IntFormula ℕ → ℕ),
      let ψ : IntFormula ℕ := (IntFormula.var 0).imp (.var 1)
      let Ξ : Set (IntFormula ℕ) := {χ | χ ∈ IntFormula.subformulaList ψ}
      B.Nonempty ∧
      B.Avoids (freshAtoms flat Ξ) ∧
      suppEmpty B ψ ∧
      IntProvable (baseToClauses B ∪ ClausalTranslation.modMintsClauses flat Ξ)
        (.var (flat ψ)) := by
  let ψ : IntFormula ℕ := (IntFormula.var 0).imp (.var 1)
  let Ξ : Set (IntFormula ℕ) := {χ | χ ∈ IntFormula.subformulaList ψ}
  let r : AtomicRule ℕ := ⟨[(∅, 0)], 1⟩
  let B : Base ℕ := {r}
  obtain ⟨flat, hflatVar, hinj⟩ := IntFormula.exists_flat_injOn ψ
  have hclosed : IntFormula.IsSubformulaClosed Ξ := IntFormula.isSubformulaClosed_subformulaList ψ
  have hψ : ψ ∈ Ξ := IntFormula.self_mem_subformulaList ψ
  have hAvoids : B.Avoids (freshAtoms flat Ξ) := by
    intro r' hr' a ha haf
    rcases Set.mem_singleton_iff.mp hr' with rfl
    have ha01 : a = 0 ∨ a = 1 := by
      rcases AtomicRule.mem_atomSet_iff.mp ha with rfl | ⟨pr, hpr, hap⟩
      · exact Or.inr rfl
      · rcases List.mem_singleton.mp hpr with rfl
        rcases hap with hmem | rfl
        · exact (Finset.notMem_empty a hmem).elim
        · exact Or.inl rfl
    have haMem : IntFormula.var a ∈ insert (.bot : IntFormula ℕ) Ξ := by
      refine Set.mem_insert_of_mem _ (IntFormula.mem_subformulaList_iff.mpr ?_)
      rcases ha01 with rfl | rfl
      · exact .imp_left (.var 1) (.refl (.var 0))
      · exact .imp_right (.var 0) (.refl (.var 1))
    rcases haf with heqBot | ⟨χ, hχ, hnoVar, hflatχ⟩
    · have heq := hinj haMem (Set.mem_insert _ _) (by rw [hflatVar a, heqBot])
      cases heq
    · have heq := hinj haMem (Set.mem_insert_of_mem _ hχ) (by rw [hflatVar a, hflatχ])
      exact hnoVar a heq.symm
  have hsupp : suppEmpty B ψ := by
    rw [suppEmpty_imp]
    intro C hBC h0
    rw [suppEmpty_var] at h0 ⊢
    exact baseDerives_single_prem (hBC (Set.mem_singleton r)) h0
  exact ⟨B, flat, ⟨r, Set.mem_singleton r⟩, hAvoids, hsupp,
    (correspondence_iff hclosed hflatVar hinj hAvoids hψ).mpr hsupp⟩

end SanityChecks

end BaseExtension

end Papers.arxiv_2503_05360

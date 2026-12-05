module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikolai Sergeev, "Generative Logic: A
   Deterministic Reasoning Engine", arXiv:2508.00017, https://arxiv.org/abs/2508.00017. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Logics.Propositional.NaturalDeduction.Lemmas
public import Mathlib.Basic.Finite.Defs
public import Mathlib.Logic.Relation
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.OfMap
import Mathlib.Data.List.Perm.Basic
import Mathlib.Data.List.Sort

/-!
# Regularized Conjectures, Lexicographical Normalization, Acyclicity, and CE Filtering

This module formalizes the conjecture creation and counterexample (CE) filtering stages of the
Generative Logic pipeline (`main.tex`, Section 2 items 2–3, lines
170–173, and Sections 3.3–3.4, lines 382–415).

## Main definitions

- `Papers.arxiv_2508_00017.regularizedImp`: right-nested implication chain
  `A₁ → (A₂ → … → (Aₖ → D))` over `Cslib.Logic.PL.Proposition` (`main.tex:170, 386`).
- `Papers.arxiv_2508_00017.evalProp`: classical Boolean semantics of
  `Cslib.Logic.PL.Proposition`.
- `Papers.arxiv_2508_00017.normalizePremises`: canonical sorting normalization selecting the
  lexicographically smallest permutation of a premise list (`main.tex:390`).
- `Papers.arxiv_2508_00017.IsAcyclic` and `Papers.arxiv_2508_00017.IsTopologicalRank`:
  topological dependency acyclicity filter (`main.tex:394`).

## Main results

- `Papers.arxiv_2508_00017.nd_sound`: semantic soundness of classical natural deduction
  (`Cslib.Logic.PL.NaturalDeduction.Derivation`) over `CPL Atom`.
- `Papers.arxiv_2508_00017.nd_imp_swap` and
  `Papers.arxiv_2508_00017.nd_regularizedImp_perm`: syntactic equivalence in `Cslib` natural
  deduction of `A → (B → C)` with `B → (A → C)` and, more generally, of any premise permutation
  (`main.tex:390`).
- `Papers.arxiv_2508_00017.normalizePremises_eq_of_perm`, `normalizePremises_idem`, and
  `normalizePremises_lex_min`: uniqueness, idempotence, and lexicographical minimality of
  normalized premise lists across all permutations (`main.tex:390`).
- `Papers.arxiv_2508_00017.isAcyclic_iff_exists_topologicalRank`: on finite LE dependency
  graphs, acyclicity is equivalent to the existence of a strict topological ranking
  (`main.tex:394`).
- `Papers.arxiv_2508_00017.ceFilter_sound_nd` and `ceFilter_preserves_valid`: soundness of CE
  filtering (`main.tex:399-415`) — any conjecture yielding a contradiction against a consistent
  ground fact table is false in every model of the table, so no true theorem is rejected.
-/

public section

namespace Papers.arxiv_2508_00017

open Cslib.Logic.InferenceSystem Cslib.Logic.PL Cslib.Logic.PL.NaturalDeduction

/-! ### Section 3.3: Regularized Implication Chains and Classical Natural Deduction Soundness -/

/-- Right-nested regularized theorem structure `A₁ → (A₂ → … → (Aₖ → D))` over
`Cslib.Logic.PL.Proposition` (`main.tex:170, 386`). -/
def regularizedImp {Atom : Type*} (ps : List (Proposition Atom))
    (concl : Proposition Atom) : Proposition Atom :=
  ps.foldr Proposition.imp concl

/-- Empty premise list reduces `regularizedImp` to the conclusion itself. -/
@[simp]
theorem regularizedImp_nil {Atom : Type*} (concl : Proposition Atom) :
    regularizedImp [] concl = concl := by
  rfl

/-- Consing a premise onto `regularizedImp` prepends an implication. -/
@[simp]
theorem regularizedImp_cons {Atom : Type*} (p : Proposition Atom)
    (ps : List (Proposition Atom)) (concl : Proposition Atom) :
    regularizedImp (p :: ps) concl = Proposition.imp p (regularizedImp ps concl) := by
  rfl

/-- Classical propositional truth evaluation of `Cslib.Logic.PL.Proposition` under an atomic
valuation `v : Atom → Prop`. -/
def evalProp {Atom : Type*} (v : Atom → Prop) : Proposition Atom → Prop
  | .atom a => v a
  | .falsum => False
  | .and φ ψ => evalProp v φ ∧ evalProp v ψ
  | .or φ ψ => evalProp v φ ∨ evalProp v ψ
  | .imp φ ψ => evalProp v φ → evalProp v ψ

/-- Semantic evaluation of `Proposition.neg`: equivalent to classical negation. -/
@[simp]
theorem evalProp_neg {Atom : Type*} (v : Atom → Prop) (φ : Proposition Atom) :
    evalProp v (Proposition.neg φ) ↔ ¬ evalProp v φ := by
  rfl

/-- Semantic evaluation of `regularizedImp`: true iff all premises in `ps` entail `concl`. -/
theorem evalProp_regularizedImp_iff {Atom : Type*} (v : Atom → Prop)
    (ps : List (Proposition Atom)) (concl : Proposition Atom) :
    evalProp v (regularizedImp ps concl) ↔ (∀ p ∈ ps, evalProp v p) → evalProp v concl := by
  induction ps with
  | nil =>
    simp [regularizedImp]
  | cons p rest ih =>
    simp only [regularizedImp, List.foldr_cons, evalProp]
    rw [show rest.foldr Proposition.imp concl = regularizedImp rest concl from rfl, ih]
    constructor
    · intro h hall
      exact h (hall p List.mem_cons_self) (fun q hq ↦ hall q (List.mem_cons_of_mem p hq))
    · intro h hp hrest
      apply h
      intro q hq
      rcases List.mem_cons.mp hq with rfl | hmem
      · exact hp
      · exact hrest q hmem

/-- Semantic invariance of regularized implication chains under arbitrary permutations of premises
(`main.tex:390`). -/
theorem evalProp_regularizedImp_perm {Atom : Type*} (v : Atom → Prop)
    {ps₁ ps₂ : List (Proposition Atom)} (hperm : ps₁.Perm ps₂) (concl : Proposition Atom) :
    evalProp v (regularizedImp ps₁ concl) ↔ evalProp v (regularizedImp ps₂ concl) := by
  rw [evalProp_regularizedImp_iff, evalProp_regularizedImp_iff]
  constructor
  · intro h hall
    exact h (fun p hp ↦ hall p (hperm.subset hp))
  · intro h hall
    exact h (fun p hp ↦ hall p (hperm.symm.subset hp))

/-- Every double-negation-elimination axiom in `CPL Atom` is classically valid under `evalProp`. -/
theorem evalProp_cpl {Atom : Type*} (v : Atom → Prop) {φ : Proposition Atom}
    (hφ : φ ∈ CPL Atom) : evalProp v φ := by
  classical
  rcases hφ with ⟨A, rfl⟩
  change ((evalProp v A → False) → False) → evalProp v A
  intro hnn
  by_contra hA
  exact hnn (fun h ↦ hA h)

/-- Semantic soundness of `Cslib.Logic.PL.NaturalDeduction.Derivation`: if a valuation `v` models
every axiom in `T` and every hypothesis in `Γ`, then it models any derivable conclusion `φ`. -/
theorem nd_sound {Atom : Type*} [DecidableEq Atom] {T : Set (Proposition Atom)}
    {Γ : Ctx Atom} {φ : Proposition Atom}
    (D : Derivation T Γ φ) (v : Atom → Prop)
    (hT : ∀ ψ ∈ T, evalProp v ψ) (hΓ : ∀ ψ ∈ Γ, evalProp v ψ) :
    evalProp v φ := by
  induction D with
  | ax hmem => exact hT _ hmem
  | ass hmem => exact hΓ _ hmem
  | efq _ _ ih => exact False.elim (ih hΓ)
  | andI _ _ ih₁ ih₂ => exact ⟨ih₁ hΓ, ih₂ hΓ⟩
  | andE₁ _ ih => exact (ih hΓ).1
  | andE₂ _ ih => exact (ih hΓ).2
  | orI₁ _ ih => exact Or.inl (ih hΓ)
  | orI₂ _ ih => exact Or.inr (ih hΓ)
  | orE _ _ _ ih ih₁ ih₂ =>
    rcases ih hΓ with hA | hB
    · apply ih₁
      intro ψ hψ
      rcases Finset.mem_insert.mp hψ with rfl | hmem
      · exact hA
      · exact hΓ ψ hmem
    · apply ih₂
      intro ψ hψ
      rcases Finset.mem_insert.mp hψ with rfl | hmem
      · exact hB
      · exact hΓ ψ hmem
  | impI _ _ ih =>
    intro hA
    apply ih
    intro ψ hψ
    rcases Finset.mem_insert.mp hψ with rfl | hmem
    · exact hA
    · exact hΓ ψ hmem
  | impE _ _ ih₁ ih₂ => exact (ih₁ hΓ) (ih₂ hΓ)

private def derivImpSwap {Atom : Type*} [DecidableEq Atom] {T : Set (Proposition Atom)}
    (A B C : Proposition Atom) :
    Derivation T {Proposition.imp A (Proposition.imp B C)}
      (Proposition.imp B (Proposition.imp A C)) :=
  Derivation.impI _ <|
    Derivation.impI _ <|
      Derivation.impE (A := B)
        (Derivation.impE (A := A)
          (Derivation.ass (by
            simp only [Finset.mem_insert, Finset.mem_singleton]
            exact Or.inr (Or.inr rfl)))
          (Derivation.ass (by simp)))
        (Derivation.ass (by simp))

/-- Syntactic equivalence of `A → (B → C)` and `B → (A → C)` in `Cslib` natural deduction
(`main.tex:390`). -/
theorem nd_imp_swap {Atom : Type*} [DecidableEq Atom] {T : Set (Proposition Atom)}
    (A B C : Proposition Atom) :
    Equiv T (Proposition.imp A (Proposition.imp B C))
      (Proposition.imp B (Proposition.imp A C)) :=
  equiv_iff.mpr ⟨⟨derivImpSwap A B C⟩, ⟨derivImpSwap B A C⟩⟩

/-- Lifting a natural-deduction derivation from context `Γ ∪ ps.toFinset` into a regularized
implication chain `Γ ⊢ regularizedImp ps concl`. -/
theorem deriv_regularizedImp_of_ctx {Atom : Type*} [DecidableEq Atom]
    {T : Set (Proposition Atom)} (ps : List (Proposition Atom))
    {Γ : Ctx Atom} {concl : Proposition Atom}
    (h : DerivableIn (ND T) ((Γ ∪ ps.toFinset) ⊢ concl)) :
    DerivableIn (ND T) (Γ ⊢ regularizedImp ps concl) := by
  induction ps generalizing Γ with
  | nil =>
    simpa [regularizedImp] using h
  | cons p rest ih =>
    simp only [regularizedImp, List.foldr_cons]
    have hsub : Γ ∪ (p :: rest).toFinset ⊆ insert p Γ ∪ rest.toFinset := by
      intro x hx
      simp only [Finset.mem_union, List.toFinset_cons, Finset.mem_insert] at hx ⊢
      rcases hx with hx | rfl | hx
      · exact Or.inl (Or.inr hx)
      · exact Or.inl (Or.inl rfl)
      · exact Or.inr hx
    have h' : DerivableIn (ND T) ((insert p Γ ∪ rest.toFinset) ⊢ concl) :=
      derivableIn_weaken_ctx h hsub
    obtain ⟨D⟩ := ih h'
    exact ⟨Derivation.impI Γ D⟩

private theorem deriv_ctx_of_regularizedImp {Atom : Type*} [DecidableEq Atom]
    {T : Set (Proposition Atom)} (ps : List (Proposition Atom))
    {Γ : Ctx Atom} {concl : Proposition Atom}
    (h : DerivableIn (ND T) (Γ ⊢ regularizedImp ps concl)) :
    DerivableIn (ND T) ((Γ ∪ ps.toFinset) ⊢ concl) := by
  induction ps generalizing Γ with
  | nil =>
    simpa [regularizedImp] using h
  | cons p rest ih =>
    simp only [regularizedImp, List.foldr_cons] at h
    have h1 : DerivableIn (ND T) ((insert p Γ) ⊢ regularizedImp rest concl) := by
      obtain ⟨D⟩ := h
      refine ⟨Derivation.impE
        (D.weakenCtx (by intro x hx; exact Finset.mem_insert_of_mem hx))
        (Derivation.ass (Finset.mem_insert_self p Γ))⟩
    have h2 := ih h1
    have hsub : insert p Γ ∪ rest.toFinset ⊆ Γ ∪ (p :: rest).toFinset := by
      intro x hx
      simp only [Finset.mem_union, List.toFinset_cons, Finset.mem_insert] at hx ⊢
      rcases hx with (rfl | hx) | hx
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl hx
      · exact Or.inr (Or.inr hx)
    exact derivableIn_weaken_ctx h2 hsub

/-- Syntactic premise-permutation equivalence in `Cslib` natural deduction (`main.tex:390`): any
permutation of the premise blocks of a regularized conjecture yields an inter-derivable formula. -/
theorem nd_regularizedImp_perm {Atom : Type*} [DecidableEq Atom] {T : Set (Proposition Atom)}
    {ps₁ ps₂ : List (Proposition Atom)} (hperm : ps₁.Perm ps₂) (concl : Proposition Atom) :
    Equiv T (regularizedImp ps₁ concl) (regularizedImp ps₂ concl) := by
  have hfin : ps₁.toFinset = ps₂.toFinset := by
    ext x
    simp only [List.mem_toFinset]
    exact hperm.mem_iff
  rw [equiv_iff]
  constructor
  · apply deriv_regularizedImp_of_ctx
    rw [← hfin]
    exact deriv_ctx_of_regularizedImp ps₁ ⟨Derivation.ass (Finset.mem_singleton_self _)⟩
  · apply deriv_regularizedImp_of_ctx
    rw [hfin]
    exact deriv_ctx_of_regularizedImp ps₂ ⟨Derivation.ass (Finset.mem_singleton_self _)⟩

/-! ### Section 3.3: Canonical Lexicographical Normalization of Premise Blocks -/

/-- Canonical premise normalization (`main.tex:390`): sorts the premise list under a total linear
order so that every permutation of a conjecture's premise blocks maps to a single unique
lexicographically smallest representative. -/
def normalizePremises {α : Type*} [LinearOrder α] (ps : List α) : List α :=
  ps.mergeSort (fun a b ↦ decide (a ≤ b))

/-- `normalizePremises ps` is a permutation of `ps`. -/
theorem normalizePremises_perm {α : Type*} [LinearOrder α] (ps : List α) :
    (normalizePremises ps).Perm ps :=
  List.mergeSort_perm ps (fun a b ↦ decide (a ≤ b))

/-- `normalizePremises ps` is pairwise sorted with respect to `(· ≤ ·)`. -/
theorem normalizePremises_pairwise {α : Type*} [LinearOrder α] (ps : List α) :
    (normalizePremises ps).Pairwise (· ≤ ·) := by
  have h :
      (ps.mergeSort (fun a b ↦ decide (a ≤ b))).Pairwise (fun a b ↦ decide (a ≤ b) = true) :=
    List.pairwise_mergeSort (le := fun a b ↦ decide (a ≤ b))
      (fun _ _ _ hab hbc ↦
        decide_eq_true (le_trans (of_decide_eq_true hab) (of_decide_eq_true hbc)))
      (fun a b ↦ by
        rcases le_total a b with h | h
        · simp [decide_eq_true h]
        · simp [decide_eq_true h])
      ps
  exact h.imp (fun hab ↦ of_decide_eq_true hab)

private theorem eq_of_perm_of_sorted {α : Type*} [LinearOrder α] :
    ∀ {l₁ l₂ : List α}, l₁.Perm l₂ → l₁.Pairwise (· ≤ ·) → l₂.Pairwise (· ≤ ·) → l₁ = l₂
  | [], l₂, hperm, _, _ => List.Perm.nil_eq hperm
  | a :: t₁, [], hperm, _, _ =>
    False.elim (List.cons_ne_nil a t₁ (List.Perm.nil_eq hperm.symm).symm)
  | a :: t₁, b :: t₂, hperm, h₁, h₂ => by
    have hab : a ≤ b := by
      rcases List.mem_cons.mp (hperm.symm.subset List.mem_cons_self) with rfl | hmem
      · exact le_rfl
      · exact (List.pairwise_cons.mp h₁).1 b hmem
    have hba : b ≤ a := by
      rcases List.mem_cons.mp (hperm.subset List.mem_cons_self) with rfl | hmem
      · exact le_rfl
      · exact (List.pairwise_cons.mp h₂).1 a hmem
    have heq : a = b := le_antisymm hab hba
    subst heq
    have htail : t₁ = t₂ := eq_of_perm_of_sorted ((List.perm_cons a).mp hperm)
      (List.pairwise_cons.mp h₁).2 (List.pairwise_cons.mp h₂).2
    rw [htail]

/-- Uniqueness across permutations (`main.tex:390`): any two permuted premise lists normalize to the
exact same canonical list. -/
theorem normalizePremises_eq_of_perm {α : Type*} [LinearOrder α] {ps₁ ps₂ : List α}
    (hperm : ps₁.Perm ps₂) :
    normalizePremises ps₁ = normalizePremises ps₂ := by
  have h1 := normalizePremises_pairwise ps₁
  have h2 := normalizePremises_pairwise ps₂
  have hp : (normalizePremises ps₁).Perm (normalizePremises ps₂) :=
    (normalizePremises_perm ps₁).trans (hperm.trans (normalizePremises_perm ps₂).symm)
  exact eq_of_perm_of_sorted hp h1 h2

/-- Idempotence of premise normalization. -/
theorem normalizePremises_idem {α : Type*} [LinearOrder α] (ps : List α) :
    normalizePremises (normalizePremises ps) = normalizePremises ps :=
  normalizePremises_eq_of_perm (normalizePremises_perm ps)

private theorem sorted_lex_min_of_perm {α : Type*} [LinearOrder α] :
    ∀ {l₁ l₂ : List α}, l₁.Pairwise (· ≤ ·) → l₁.Perm l₂ →
      l₁ = l₂ ∨ List.Lex (· < ·) l₁ l₂
  | [], l₂, _, hperm => Or.inl (List.Perm.nil_eq hperm)
  | a :: t₁, [], _, hperm =>
    False.elim (List.cons_ne_nil a t₁ (List.Perm.nil_eq hperm.symm).symm)
  | a :: t₁, b :: t₂, hsort, hperm => by
    have hmem : b ∈ a :: t₁ := hperm.symm.subset List.mem_cons_self
    have hle : a ≤ b := by
      rcases List.mem_cons.mp hmem with rfl | hbt
      · exact le_rfl
      · exact (List.pairwise_cons.mp hsort).1 b hbt
    rcases lt_or_eq_of_le hle with hlt | rfl
    · exact Or.inr (List.Lex.rel hlt)
    · have hperm' : t₁.Perm t₂ := (List.perm_cons a).mp hperm
      rcases sorted_lex_min_of_perm (List.pairwise_cons.mp hsort).2 hperm' with rfl | hlex
      · exact Or.inl rfl
      · exact Or.inr (List.Lex.cons hlex)

/-- Lexicographical minimality (`main.tex:390`): `normalizePremises ps` is lexicographically smaller
than or equal to every permutation of `ps`. -/
theorem normalizePremises_lex_min {α : Type*} [LinearOrder α] {ps qs : List α}
    (hperm : qs.Perm ps) :
    normalizePremises ps = qs ∨ List.Lex (· < ·) (normalizePremises ps) qs :=
  sorted_lex_min_of_perm (normalizePremises_pairwise ps)
    ((normalizePremises_perm ps).trans hperm.symm)

/-- Normalized regularized implication formula of a conjecture `(ps, concl)` with respect to a
canonical linear ordering `ord` on propositions (`main.tex:390`). -/
def normalizeConjecture {Atom : Type*} (ord : LinearOrder (Proposition Atom))
    (ps : List (Proposition Atom)) (concl : Proposition Atom) : Proposition Atom :=
  regularizedImp (@normalizePremises _ ord ps) concl

/-- Semantic preservation of conjecture normalization (`main.tex:390`). -/
theorem evalProp_normalizeConjecture_iff {Atom : Type*} (ord : LinearOrder (Proposition Atom))
    (v : Atom → Prop) (ps : List (Proposition Atom)) (concl : Proposition Atom) :
    evalProp v (normalizeConjecture ord ps concl) ↔ evalProp v (regularizedImp ps concl) :=
  evalProp_regularizedImp_perm v (@normalizePremises_perm _ ord ps) concl

/-- Syntactic equivalence of a regularized conjecture and its normalized form in `Cslib` natural
deduction (`main.tex:390`). -/
theorem nd_normalizeConjecture_equiv {Atom : Type*} [DecidableEq Atom]
    (ord : LinearOrder (Proposition Atom)) {T : Set (Proposition Atom)}
    (ps : List (Proposition Atom)) (concl : Proposition Atom) :
    Equiv T (normalizeConjecture ord ps concl) (regularizedImp ps concl) :=
  nd_regularizedImp_perm (@normalizePremises_perm _ ord ps) concl

/-! ### Section 3.3 item 3: Topological Acyclicity Filter -/

/-- Acyclicity of a dependency graph on Logical Entities (`main.tex:394`): no LE indirectly depends
on itself through a nonempty directed path. -/
def IsAcyclic {V : Type*} (dep : V → V → Prop) : Prop :=
  ∀ v : V, ¬ Relation.TransGen dep v v

/-- A strict topological ranking of vertices along directed dependency edges
(`dep u v → r u < r v`), enabling compilation to a loop-free directed chain of Logic Blocks
(`main.tex:394, 422`). -/
def IsTopologicalRank {V : Type*} (dep : V → V → Prop) (r : V → ℕ) : Prop :=
  ∀ u v : V, dep u v → r u < r v

/-- Projection lemma for `IsTopologicalRank`: every directed edge strictly increases rank. -/
theorem IsTopologicalRank.lt {V : Type*} {dep : V → V → Prop} {r : V → ℕ}
    (hr : IsTopologicalRank dep r) {u v : V} (h : dep u v) : r u < r v :=
  hr u v h

/-- Any dependency graph admitting a strict topological ranking is acyclic. -/
theorem isAcyclic_of_topologicalRank {V : Type*} {dep : V → V → Prop} {r : V → ℕ}
    (hr : IsTopologicalRank dep r) : IsAcyclic dep := by
  have htrans : ∀ u v : V, Relation.TransGen dep u v → r u < r v := by
    intro u v h
    induction h with
    | single huv => exact hr _ _ huv
    | tail _ hbc ih => exact lt_trans ih (hr _ _ hbc)
  intro v hvv
  exact lt_irrefl (r v) (htrans v v hvv)

/-- Topological filter characterization (`main.tex:394`): on any finite set of Logical Entities,
the absence of circular dependencies is equivalent to the existence of a strict topological
ranking. -/
theorem isAcyclic_iff_exists_topologicalRank {V : Type*} [Finite V] (dep : V → V → Prop) :
    IsAcyclic dep ↔ ∃ r : V → ℕ, IsTopologicalRank dep r := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  constructor
  · intro hacyc
    refine ⟨fun v ↦ (Finset.univ.filter (fun u : V ↦ Relation.TransGen dep u v)).card, ?_⟩
    intro u v huv
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨?_, ?_⟩
    · intro w hw
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
      exact Relation.TransGen.tail hw huv
    · intro heq
      have hu_in : u ∈ Finset.univ.filter (fun w : V ↦ Relation.TransGen dep w v) := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact Relation.TransGen.single huv
      rw [← heq] at hu_in
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu_in
      exact hacyc u hu_in
  · rintro ⟨r, hr⟩
    exact isAcyclic_of_topologicalRank hr

/-! ### Section 3.4: Counterexample (CE) Filter Soundness -/

/-- Soundness of the Counterexample (CE) filter (`main.tex:172, 399-415`): if a conjecture
`regularizedImp ps concl` combined with a ground fact table `table` derives a contradiction (`⊥`) in
classical natural deduction, then the conjecture is false under every valuation satisfying `table`.
-/
theorem ceFilter_sound_nd {Atom : Type*} [DecidableEq Atom]
    (table : Set (Proposition Atom)) (ps : List (Proposition Atom)) (concl : Proposition Atom)
    (hcontra : DerivableIn (ND (CPL Atom ∪ table)) ({regularizedImp ps concl} ⊢ ⊥))
    (v : Atom → Prop) (htable : ∀ φ ∈ table, evalProp v φ) :
    ¬ evalProp v (regularizedImp ps concl) := by
  obtain ⟨D⟩ := hcontra
  intro hconj
  have hT : ∀ ψ ∈ CPL Atom ∪ table, evalProp v ψ := by
    intro ψ hψ
    rcases hψ with hcl | ht
    · exact evalProp_cpl v hcl
    · exact htable ψ ht
  have hΓ : ∀ ψ ∈ ({regularizedImp ps concl} : Ctx Atom), evalProp v ψ := by
    intro ψ hψ
    rcases Finset.mem_singleton.mp hψ with rfl
    exact hconj
  exact nd_sound D v hT hΓ

/-- Contrapositive of CE-filter soundness (`main.tex:411-414`): no conjecture true in the intended
model of the ground fact table is ever rejected by the CE filter. -/
theorem ceFilter_preserves_valid {Atom : Type*} [DecidableEq Atom]
    (table : Set (Proposition Atom)) (ps : List (Proposition Atom)) (concl : Proposition Atom)
    (v : Atom → Prop) (htable : ∀ φ ∈ table, evalProp v φ)
    (htrue : evalProp v (regularizedImp ps concl)) :
    ¬ DerivableIn (ND (CPL Atom ∪ table)) ({regularizedImp ps concl} ⊢ ⊥) :=
  fun hcontra ↦ ceFilter_sound_nd table ps concl hcontra v htable htrue

/-! ### Non-degenerate concrete witnesses -/

/-- Concrete witness for the conjecture pipeline (`main.tex:390-415`):
(1) lexicographical normalization collapses `[2, 0, 1]` and `[1, 2, 0]` to `[0, 1, 2]`;
(2) a 3-node directed path `0 → 1 → 2` is acyclic and admits a topological rank;
(3) a ground table `{P, ¬Q}` refutes the false conjecture `P → Q` via `ceFilter_sound_nd`. -/
theorem conjecturePipeline_nonvacuity_witness :
    normalizePremises [2, 0, 1] = [0, 1, 2] ∧
    normalizePremises [1, 2, 0] = [0, 1, 2] ∧
    IsAcyclic (fun u v : Fin 3 ↦ u.val + 1 = v.val) ∧
    DerivableIn (ND (CPL ℕ ∪ {Proposition.atom 0, Proposition.neg (Proposition.atom 1)}))
      ({regularizedImp [Proposition.atom 0] (Proposition.atom 1)} ⊢ ⊥) := by
  have hsorted : normalizePremises [0, 1, 2] = [0, 1, 2] :=
    eq_of_perm_of_sorted (normalizePremises_perm [0, 1, 2])
      (normalizePremises_pairwise [0, 1, 2]) (by decide)
  have hp1 : ([2, 0, 1] : List ℕ).Perm [0, 1, 2] := by
    have h1 : ([2, 0, 1] : List ℕ).Perm [0, 2, 1] := List.Perm.swap 0 2 [1]
    have h2 : ([0, 2, 1] : List ℕ).Perm [0, 1, 2] := List.Perm.cons 0 (List.Perm.swap 1 2 [])
    exact h1.trans h2
  have hp2 : ([1, 2, 0] : List ℕ).Perm [0, 1, 2] := by
    have h1 : ([1, 2, 0] : List ℕ).Perm [1, 0, 2] := List.Perm.cons 1 (List.Perm.swap 0 2 [])
    have h2 : ([1, 0, 2] : List ℕ).Perm [0, 1, 2] := List.Perm.swap 0 1 [2]
    exact h1.trans h2
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (normalizePremises_eq_of_perm hp1).trans hsorted
  · exact (normalizePremises_eq_of_perm hp2).trans hsorted
  · exact isAcyclic_of_topologicalRank (r := Fin.val) (fun _ _ h ↦ by omega)
  · refine ⟨Derivation.impE (A := Proposition.atom 1)
      (Derivation.ax (Set.mem_union_right _ (Or.inr rfl)))
      (Derivation.impE (A := Proposition.atom 0)
        (Derivation.ass (Finset.mem_singleton_self _))
        (Derivation.ax (Set.mem_union_right _ (Or.inl rfl))))⟩

end Papers.arxiv_2508_00017

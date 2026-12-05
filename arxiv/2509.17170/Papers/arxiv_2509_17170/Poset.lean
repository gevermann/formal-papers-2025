module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Theo Koss, Nicholas Mayers, and Alex Moon, "Two combinatorial puzzles arising from the theory
of Kohnert polynomials", arXiv:2509.17170 (v1), https://arxiv.org/abs/2509.17170v1. Original paper
copyright (c) 2025 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Papers.arxiv_2509_17170.Defs
public import Papers.arxiv_2509_17170.Basic

import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Kohnert Posets, Chains, Rank, and Section 2 Worked Examples

The Kohnert poset `P(D)` on `KD(D)`, maximal chains, Kohnert chains, poset rank `rk(D)`,
Lemma 2.3 (`Papers.arxiv_2509_17170.maxKohnertMoves_eq_kohnertPosetRank`), and the Section 2
worked examples (`Papers.arxiv_2509_17170.exampleDiagram₀`–`exampleDiagram₄`, Examples 2.1–2.2).

## Main declarations

- **Kohnert poset and rank**: `Papers.arxiv_2509_17170.KohnertPoset`,
  `Papers.arxiv_2509_17170.instPartialOrderKohnertPoset`,
  `Papers.arxiv_2509_17170.isMin_kohnertPoset_iff`,
  `Papers.arxiv_2509_17170.kohnertStep_of_covBy`,
  `Papers.arxiv_2509_17170.IsMaximalChain`, `Papers.arxiv_2509_17170.IsKohnertChain`,
  `Papers.arxiv_2509_17170.kohnertPosetRank`,
  `Papers.arxiv_2509_17170.exists_isKohnertChain_of_isMaximalChain`,
  `Papers.arxiv_2509_17170.maxKohnertMoves_eq_kohnertPosetRank`.
- **Worked examples**: `Papers.arxiv_2509_17170.exampleIntroDiagramA`,
  `Papers.arxiv_2509_17170.exampleIntroDiagramB`,
  `Papers.arxiv_2509_17170.kohnertMove_exampleIntroDiagramA_three`,
  `Papers.arxiv_2509_17170.isMinimalDiagram_exampleIntroDiagramB`,
  `Papers.arxiv_2509_17170.exampleDiagram₀`–`exampleDiagram₄`,
  `Papers.arxiv_2509_17170.emptyPositions_exampleDiagram₀`,
  `Papers.arxiv_2509_17170.rowWeight_exampleDiagram₀`,
  `Papers.arxiv_2509_17170.colWeight_exampleDiagram₀`,
  `Papers.arxiv_2509_17170.maxKohnertMoves_exampleDiagram₀`,
  `Papers.arxiv_2509_17170.minKohnertMoves_exampleDiagram₀`.

## Source correspondence

- `Paper.tex` (Sections `\label{sec:prelim}` and Figure 1,
  lines 134–313):
  - Introductory Kohnert move example (Figure `\label{fig:intro}`, lines 134–167):
    `exampleIntroDiagramA`, `exampleIntroDiagramB`,
    `kohnertMove_exampleIntroDiagramA_three`, `isMinimalDiagram_exampleIntroDiagramB`.
  - First worked example (lines 185–206): `exampleDiagram₀`, `emptyPositions_exampleDiagram₀`,
    `rowWeight_exampleDiagram₀`, `colWeight_exampleDiagram₀`.
  - Second worked example (`\label{ex:KDD}`, lines 225–298): `exampleDiagram₀`–`exampleDiagram₄`,
    `maxKohnertMoves_exampleDiagram₀`, `minKohnertMoves_exampleDiagram₀`.
  - Kohnert poset, maximal chains, Kohnert chains, and rank (lines 301–306).
  - Rank-equals-maximum-moves lemma (`\label{lem:poset}`, lines 308–313):
    `maxKohnertMoves_eq_kohnertPosetRank`.
-/

public section

namespace Papers.arxiv_2509_17170

/-! ### Kohnert Poset, Chains, Kohnert Chains, and Rank -/

/-- Elements of the Kohnert poset `P(D)`: diagrams in `KD(D)` equipped with the Kohnert
reachability partial order `D₂ ⪯ D₁`. -/
@[ext]
structure KohnertPoset (D : Diagram) where
  /-- The underlying diagram. -/
  diagram : Diagram
  /-- Membership of the diagram in `KD(D)`. -/
  mem : diagram ∈ kohnertDiagrams D
  deriving DecidableEq

/-- Equivalence between `KohnertPoset D` and the subtype `{ D' : Diagram // D' ∈ KD(D) }`. -/
@[expose] def kohnertPosetEquivSubtype (D : Diagram) :
    KohnertPoset D ≃ { D' : Diagram // D' ∈ kohnertDiagrams D } where
  toFun x := ⟨x.diagram, x.mem⟩
  invFun x := ⟨x.1, x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp, grind =] theorem kohnertPosetEquivSubtype_apply {D : Diagram} (x : KohnertPoset D) :
    kohnertPosetEquivSubtype D x = ⟨x.diagram, x.mem⟩ := rfl
@[simp, grind =] theorem kohnertPosetEquivSubtype_symm_apply {D : Diagram}
    (x : { D' : Diagram // D' ∈ kohnertDiagrams D }) :
    (kohnertPosetEquivSubtype D).symm x = ⟨x.1, x.2⟩ := rfl

/-- Fintype instance on `KohnertPoset D` transferred from `kohnertDiagrams D`. -/
noncomputable instance instFintypeKohnertPoset (D : Diagram) : Fintype (KohnertPoset D) :=
  Fintype.ofEquiv _ (kohnertPosetEquivSubtype D).symm

/-- The partial order on `KohnertPoset D` where `x ≤ y` iff `x.diagram ⪯ y.diagram`. -/
instance instPartialOrderKohnertPoset (D : Diagram) : PartialOrder (KohnertPoset D) where
  le x y := KohnertLe x.diagram y.diagram
  le_refl x := kohnertLe_refl x.diagram
  le_trans _ _ _ h₁ h₂ := h₁.trans h₂
  le_antisymm _ _ h₁ h₂ := KohnertPoset.ext (h₁.antisymm h₂)

@[simp, grind =] theorem kohnertPoset_le_iff {D : Diagram} {x y : KohnertPoset D} :
    x ≤ y ↔ KohnertLe x.diagram y.diagram := Iff.rfl

theorem kohnertPoset_lt_iff {D : Diagram} {x y : KohnertPoset D} :
    x < y ↔ KohnertLe x.diagram y.diagram ∧ x.diagram ≠ y.diagram := by
  rw [lt_iff_le_and_ne, kohnertPoset_le_iff, ne_eq, KohnertPoset.ext_iff]

/-- The top element `D` of the Kohnert poset `P(D)`. -/
@[expose] def kohnertPosetTop (D : Diagram) : KohnertPoset D := ⟨D, self_mem_kohnertDiagrams D⟩
theorem kohnertPosetTop_def (D : Diagram) :
    kohnertPosetTop D = ⟨D, self_mem_kohnertDiagrams D⟩ := rfl
@[simp, grind =] theorem kohnertPosetTop_diagram (D : Diagram) :
    (kohnertPosetTop D).diagram = D := rfl
theorem kohnertPoset_le_top {D : Diagram} (x : KohnertPoset D) : x ≤ kohnertPosetTop D :=
  mem_kohnertDiagrams_iff.mp x.mem

/-- An element of `KohnertPoset D` is minimal in the poset iff its underlying diagram lies in
`Min(D)`. -/
theorem isMin_kohnertPoset_iff {D : Diagram} {x : KohnertPoset D} :
    IsMin x ↔ x.diagram ∈ minimalDiagrams D := by
  constructor
  · intro hmin
    refine mem_minimalDiagrams_iff.mpr ⟨mem_kohnertDiagrams_iff.mp x.mem, fun r ↦ ?_⟩
    let y : KohnertPoset D := ⟨kohnertMove x.diagram r, mem_kohnertDiagrams_iff.mpr
      ((kohnertLe_kohnertMove x.diagram r).trans (mem_kohnertDiagrams_iff.mp x.mem))⟩
    have hyx : y ≤ x := kohnertLe_kohnertMove x.diagram r
    exact congrArg KohnertPoset.diagram (le_antisymm hyx (hmin hyx))
  · intro hmem _ hbx
    rw [kohnertPoset_le_iff, (mem_minimalDiagrams_iff.mp hmem).2.eq_of_kohnertLe hbx]
    exact kohnertLe_refl x.diagram

/-- Every covering relation `x ⋖ y` in `KohnertPoset D` is realized by a single nontrivial
Kohnert move from `y.diagram` to `x.diagram`. -/
theorem kohnertStep_of_covBy {D : Diagram} {x y : KohnertPoset D} (h : x ⋖ y) :
    KohnertStep y.diagram x.diagram := by
  obtain ⟨hle, hne⟩ := kohnertPoset_lt_iff.mp h.lt
  rcases Relation.ReflTransGen.cases_head hle with hEq | ⟨zVal, hstep, hxz⟩
  · exact absurd hEq.symm hne
  · let z : KohnertPoset D :=
      ⟨zVal, mem_kohnertDiagrams_iff.mpr (hstep.kohnertLe.trans (mem_kohnertDiagrams_iff.mp y.mem))⟩
    have hzy : z < y := kohnertPoset_lt_iff.mpr ⟨hstep.kohnertLe, hstep.ne⟩
    rcases eq_or_lt_of_le (show x ≤ z from hxz) with hEq | hlt
    · exact (congrArg KohnertPoset.diagram hEq) ▸ hstep
    · exact absurd hzy (h.2 hlt)

/-- A finite subset `S` of `KohnertPoset D` is a maximal chain if it is a chain and no strictly
larger subset of `KohnertPoset D` is a chain. -/
@[expose] def IsMaximalChain (D : Diagram) (S : Finset (KohnertPoset D)) : Prop :=
  IsChain (· ≤ ·) (S : Set (KohnertPoset D)) ∧
    ∀ T : Finset (KohnertPoset D),
      IsChain (· ≤ ·) (T : Set (KohnertPoset D)) → S ⊆ T → S = T
theorem isMaximalChain_def (D : Diagram) (S : Finset (KohnertPoset D)) :
    IsMaximalChain D S ↔
      IsChain (· ≤ ·) (S : Set (KohnertPoset D)) ∧
        ∀ T : Finset (KohnertPoset D),
          IsChain (· ≤ ·) (T : Set (KohnertPoset D)) → S ⊆ T → S = T := Iff.rfl

private theorem isChain_insert_of_comparable {α : Type*} [PartialOrder α] [DecidableEq α]
    {S : Finset α} {a : α} (hS : IsChain (· ≤ ·) (S : Set α))
    (hcomp : ∀ x ∈ S, a ≤ x ∨ x ≤ a) : IsChain (· ≤ ·) ((insert a S : Finset α) : Set α) := by
  intro x hx y hy hxy
  rw [Finset.coe_insert, Set.mem_insert_iff] at hx hy
  rcases hx with rfl | hxS <;> rcases hy with rfl | hyS
  · exact absurd rfl hxy
  · exact hcomp y hyS
  · exact (hcomp x hxS).symm
  · exact hS hxS hyS hxy

/-- Every maximal chain in `KohnertPoset D` contains the top element `kohnertPosetTop D`. -/
theorem IsMaximalChain.top_mem {D : Diagram} {S : Finset (KohnertPoset D)}
    (hS : IsMaximalChain D S) : kohnertPosetTop D ∈ S :=
  hS.2 (insert (kohnertPosetTop D) S) (isChain_insert_of_comparable hS.1 fun x _ ↦
    Or.inr (kohnertPoset_le_top x)) (Finset.subset_insert _ S) ▸ Finset.mem_insert_self _ S

/-- Every maximal chain in `KohnertPoset D` is nonempty. -/
theorem IsMaximalChain.nonempty {D : Diagram} {S : Finset (KohnertPoset D)}
    (hS : IsMaximalChain D S) : S.Nonempty := ⟨kohnertPosetTop D, hS.top_mem⟩

/-- A Kohnert chain is a nonempty list of diagrams in which each consecutive transition is a
single nontrivial Kohnert move. -/
@[expose] def IsKohnertChain (L : List Diagram) : Prop := L ≠ [] ∧ List.IsChain KohnertStep L
theorem isKohnertChain_def (L : List Diagram) :
    IsKohnertChain L ↔ L ≠ [] ∧ List.IsChain KohnertStep L := Iff.rfl
theorem isKohnertChain_singleton (D : Diagram) : IsKohnertChain [D] :=
  ⟨List.cons_ne_nil _ _, List.isChain_singleton D⟩
theorem isKohnertChain_cons_cons {D₁ D₂ : Diagram} {L : List Diagram} :
    IsKohnertChain (D₁ :: D₂ :: L) ↔ KohnertStep D₁ D₂ ∧ IsKohnertChain (D₂ :: L) := by
  simp only [IsKohnertChain, List.isChain_cons_cons, ne_eq, reduceCtorEq, not_false_eq_true,
    true_and]

private theorem isKohnertChain_pairwise_rowSum_gt {L : List Diagram} (hL : IsKohnertChain L) :
    L.Pairwise (fun a b ↦ rowSum b < rowSum a) := by
  have : IsTrans Diagram (fun a b ↦ rowSum b < rowSum a) := ⟨fun _ _ _ h₁ h₂ ↦ lt_trans h₂ h₁⟩
  exact List.isChain_iff_pairwise.mp (hL.2.imp fun _ _ s ↦ s.rowSum_lt)

/-- Every Kohnert chain has pairwise distinct diagrams. -/
theorem IsKohnertChain.nodup {L : List Diagram} (hL : IsKohnertChain L) : L.Nodup :=
  (isKohnertChain_pairwise_rowSum_gt hL).imp fun {a b} (hlt : rowSum b < rowSum a) (hEq : a = b) ↦
    Nat.lt_irrefl _ (hEq ▸ hlt)

private theorem isKohnertChain_pairwise_kohnertLe {L : List Diagram} (hL : IsKohnertChain L) :
    L.Pairwise (fun a b ↦ KohnertLe b a) := by
  have : IsTrans Diagram (fun a b ↦ KohnertLe b a) := ⟨fun _ _ _ h₁ h₂ ↦ h₂.trans h₁⟩
  exact List.isChain_iff_pairwise.mp (hL.2.imp fun _ _ s ↦ s.kohnertLe)

/-- Every diagram appearing in a Kohnert chain is reachable from its head diagram. -/
theorem IsKohnertChain.head_kohnertLe_of_mem {L : List Diagram} (hL : IsKohnertChain L)
    {D' : Diagram} (hD' : D' ∈ L) : KohnertLe D' (L.head hL.1) := by
  cases L with
  | nil => exact absurd rfl hL.1
  | cons _ _ =>
    simp only [List.head_cons]
    exact (List.mem_cons.mp hD').elim (· ▸ kohnertLe_refl _)
      ((List.pairwise_cons.mp (isKohnertChain_pairwise_kohnertLe hL)).1 D')

/-- Every Kohnert chain yields a valid Kohnert sequence from its head to its last diagram of
length one less than the chain length. -/
theorem exists_isValidKohnertSeq_of_isKohnertChain {L : List Diagram} (hL : IsKohnertChain L) :
    ∃ seq : List ℕ+,
      IsValidKohnertSeq (L.head hL.1) (L.getLast hL.1) seq ∧ seq.length + 1 = L.length := by
  match L with
  | [] => exact absurd rfl hL.1
  | [_] => exact ⟨[], rfl, rfl⟩
  | _ :: D₂ :: rest =>
    obtain ⟨⟨r, hr, hne⟩, htail⟩ := isKohnertChain_cons_cons.mp hL
    obtain ⟨rs, hrs, hlen⟩ := exists_isValidKohnertSeq_of_isKohnertChain htail
    refine ⟨r :: rs, ?_, by simp only [List.length_cons] at hlen ⊢; omega⟩
    simp only [List.head_cons, List.getLast_cons (List.cons_ne_nil D₂ rest),
      isValidKohnertSeq_cons, hr]; exact ⟨hne, hrs⟩

/-- Every valid Kohnert sequence from `D` to `D'` traces a Kohnert chain starting at `D`,
ending at `D'`, of length `seq.length + 1`. -/
theorem exists_isKohnertChain_of_isValidKohnertSeq {D D' : Diagram} {seq : List ℕ+}
    (hseq : IsValidKohnertSeq D D' seq) :
    ∃ L : List Diagram, ∃ hL : IsKohnertChain L,
      L.head hL.1 = D ∧ L.getLast hL.1 = D' ∧ L.length = seq.length + 1 := by
  induction seq generalizing D with
  | nil =>
    rw [isValidKohnertSeq_nil] at hseq; subst hseq
    exact ⟨[D], isKohnertChain_singleton D, rfl, rfl, rfl⟩
  | cons r _ ih =>
    obtain ⟨L, hL, hhead, hlast, hlen⟩ := ih hseq.2
    have hcons : IsKohnertChain (D :: L) := by
      cases L with
      | nil => exact absurd rfl hL.1
      | cons _ _ =>
        simp only [List.head_cons] at hhead; subst hhead
        exact isKohnertChain_cons_cons.mpr ⟨⟨r, rfl, hseq.1⟩, hL⟩
    exact ⟨D :: L, hcons, rfl, by simp only [List.getLast_cons hL.1, hlast],
      by simp only [List.length_cons, hlen]⟩

private theorem exists_max_of_finite_chain {α : Type*} [PartialOrder α]
    {S : Finset α} (hS : IsChain (· ≤ ·) (S : Set α)) (hne : S.Nonempty) :
    ∃ m ∈ S, ∀ x ∈ S, x ≤ m := by
  classical
  induction S using Finset.induction_on with
  | empty => exact absurd hne Finset.not_nonempty_empty
  | insert a T ha ih =>
    by_cases hT : T.Nonempty
    · obtain ⟨m, hmT, hmMax⟩ :=
        ih (hS.mono (Finset.coe_subset.mpr (Finset.subset_insert a T))) hT
      rcases hS (Finset.mem_coe.mpr (Finset.mem_insert_self a T))
        (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hmT)) (fun hEq ↦ ha (hEq ▸ hmT)) with
        ham | hma
      · exact ⟨m, Finset.mem_insert_of_mem hmT, fun x hx ↦
          (Finset.mem_insert.mp hx).elim (· ▸ ham) (hmMax x)⟩
      · exact ⟨a, Finset.mem_insert_self a T, fun x hx ↦
          (Finset.mem_insert.mp hx).elim (· ▸ le_rfl) (fun hxT ↦ le_trans (hmMax x hxT) hma)⟩
    · rw [Finset.not_nonempty_iff_eq_empty.mp hT]
      exact ⟨a, Finset.mem_singleton_self a, fun x hx ↦ (Finset.mem_singleton.mp hx) ▸ le_rfl⟩

private theorem exists_sorted_desc_of_finite_chain {α : Type*} [PartialOrder α]
    (S : Finset α) (hS : IsChain (· ≤ ·) (S : Set α)) :
    ∃ L : List α, L.length = S.card ∧ (∀ x : α, x ∈ L ↔ x ∈ S) ∧
      List.IsChain (fun a b ↦ b < a) L := by
  classical
  suffices h : ∀ n (S : Finset α), S.card = n → IsChain (· ≤ ·) (S : Set α) →
      ∃ L : List α, L.length = S.card ∧ (∀ x : α, x ∈ L ↔ x ∈ S) ∧
        List.IsChain (fun a b ↦ b < a) L from h S.card S rfl hS
  intro n; induction n with
  | zero =>
    intro S hcard _; rw [Finset.card_eq_zero.mp hcard]
    exact ⟨[], rfl, fun _ ↦ by simp only [List.not_mem_nil, Finset.notMem_empty], List.isChain_nil⟩
  | succ k ih =>
    intro S hcard hS
    have hne : S.Nonempty := Finset.card_pos.mp (hcard ▸ k.succ_pos)
    obtain ⟨m, hmS, hmMax⟩ := exists_max_of_finite_chain hS hne
    have hTcard : (S.erase m).card = k := by have h := Finset.card_erase_add_one hmS; omega
    obtain ⟨L, hLlen, hLmem, hLchain⟩ :=
      ih (S.erase m) hTcard (hS.mono (Finset.coe_subset.mpr (Finset.erase_subset m S)))
    refine ⟨m :: L, by rw [List.length_cons, hLlen, hTcard, hcard], fun x ↦ ?_, ?_⟩
    · rw [List.mem_cons, hLmem, Finset.mem_erase]
      exact ⟨fun hx ↦ hx.elim (· ▸ hmS) And.right,
        fun hx ↦ if hxm : x = m then Or.inl hxm else Or.inr ⟨hxm, hx⟩⟩
    · rw [List.isChain_cons]
      refine ⟨fun y hy ↦ ?_, hLchain⟩
      have ⟨hyne, hyS⟩ := Finset.mem_erase.mp ((hLmem y).mp (List.mem_of_mem_head? hy))
      exact lt_of_le_of_ne (hmMax y hyS) hyne

private theorem list_isChain_gt_pairwise_gt {α : Type*} [PartialOrder α] {L : List α}
    (hL : List.IsChain (fun a b ↦ b < a) L) : L.Pairwise (fun a b ↦ b < a) := by
  have : IsTrans α (fun a b ↦ b < a) := ⟨fun _ _ _ h₁ h₂ ↦ lt_trans h₂ h₁⟩
  exact List.isChain_iff_pairwise.mp hL

private theorem list_isChain_gt_split_covBy {D : Diagram} {S : Finset (KohnertPoset D)}
    (hS : IsMaximalChain D S) {L : List (KohnertPoset D)}
    (hLmem : ∀ x : KohnertPoset D, x ∈ L ↔ x ∈ S)
    (hLchain : List.IsChain (fun a b ↦ b < a) L) : List.IsChain (fun a b ↦ b ⋖ a) L := by
  rw [List.isChain_iff_getElem]; intro i hi
  refine ⟨(List.isChain_iff_getElem.mp hLchain) i hi, fun z hz1 hz2 ↦ ?_⟩
  have hpw := List.pairwise_iff_getElem.mp (list_isChain_gt_pairwise_gt hLchain)
  have hrel : ∀ x ∈ S, z < x ∨ x < z := by
    intro x hx
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp ((hLmem x).mpr hx)
    by_cases hji : j ≤ i
    · left; exact (eq_or_lt_of_le hji).elim (· ▸ hz2)
        (fun h ↦ lt_trans hz2 (hpw j i hj (Nat.lt_of_succ_lt hi) h))
    · right; exact (eq_or_lt_of_le (show i + 1 ≤ j by omega)).elim (· ▸ hz1)
        (fun h ↦ lt_trans (hpw (i + 1) j hi hj h) hz1)
  have hIns := isChain_insert_of_comparable hS.1 fun x hx ↦ (hrel x hx).imp le_of_lt le_of_lt
  have hzS : z ∈ S := hS.2 (insert z S) hIns (Finset.subset_insert z S) ▸ Finset.mem_insert_self z S
  exact (hrel z hzS).elim (lt_irrefl z) (lt_irrefl z)

/-- Every maximal chain `S` in `KohnertPoset D` can be ordered into a Kohnert chain starting at
`D`, ending in `Min(D)`, of length `S.card`, with the exact same underlying diagrams as `S`. -/
theorem exists_isKohnertChain_of_isMaximalChain {D : Diagram}
    {S : Finset (KohnertPoset D)} (hS : IsMaximalChain D S) :
    ∃ L : List Diagram, ∃ hL : IsKohnertChain L,
      L.head hL.1 = D ∧ L.getLast hL.1 ∈ minimalDiagrams D ∧
        L.length = S.card ∧ ∀ x : KohnertPoset D, x.diagram ∈ L ↔ x ∈ S := by
  obtain ⟨P, hPlen, hPmem, hPchain⟩ := exists_sorted_desc_of_finite_chain S hS.1
  have hPne : P ≠ [] := fun hnil ↦
    Finset.Nonempty.ne_empty hS.nonempty (Finset.card_eq_zero.mp (hPlen ▸ hnil ▸ rfl))
  have hL : IsKohnertChain (P.map KohnertPoset.diagram) :=
    ⟨by simpa only [ne_eq, List.map_eq_nil_iff] using hPne,
      List.isChain_map_of_isChain KohnertPoset.diagram (fun _ _ h ↦ kohnertStep_of_covBy h)
        (list_isChain_gt_split_covBy hS hPmem hPchain)⟩
  have hpw := list_isChain_gt_pairwise_gt hPchain
  have hHeadEq : P.head hPne = kohnertPosetTop D := by
    apply le_antisymm (kohnertPoset_le_top _)
    have hTopInP : kohnertPosetTop D ∈ P := (hPmem _).mpr hS.top_mem
    cases P with
    | nil => exact absurd rfl hPne
    | cons _ _ =>
      simp only [List.head_cons]
      exact (List.mem_cons.mp hTopInP).elim le_of_eq
        (fun hr ↦ le_of_lt ((List.pairwise_cons.mp hpw).1 _ hr))
  have hLastMin : IsMin (P.getLast hPne) := by
    intro z hz; by_contra hnotle
    have hzlt : z < P.getLast hPne := lt_of_le_of_ne hz fun hEq ↦ hnotle (le_of_eq hEq.symm)
    have hleAll : ∀ x ∈ S, z < x := by
      intro x hx; obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp ((hPmem x).mpr hx)
      rw [List.getLast_eq_getElem hPne] at hzlt
      exact (eq_or_lt_of_le (Nat.le_sub_one_of_lt hj)).elim (· ▸ hzlt) (fun hlt ↦ lt_trans hzlt
        ((List.pairwise_iff_getElem.mp hpw) j (P.length - 1) hj
          (Nat.sub_lt (List.length_pos_of_ne_nil hPne) Nat.zero_lt_one) hlt))
    have hIns := isChain_insert_of_comparable hS.1 fun x hx ↦ Or.inl (le_of_lt (hleAll x hx))
    exact lt_irrefl z (hleAll z (hS.2 (insert z S) hIns
      (Finset.subset_insert z S) ▸ Finset.mem_insert_self z S))
  refine ⟨P.map KohnertPoset.diagram, hL, by rw [List.head_map, hHeadEq]; rfl,
    by rw [List.getLast_map]; exact isMin_kohnertPoset_iff.mp hLastMin,
    by rw [List.length_map, hPlen], fun x ↦ ?_⟩
  simp only [List.mem_map]
  exact ⟨fun ⟨y, hyP, hyEq⟩ ↦ (KohnertPoset.ext hyEq.symm) ▸ (hPmem y).mp hyP,
    fun hxS ↦ ⟨x, (hPmem x).mpr hxS, rfl⟩⟩

private theorem chainCards_nonempty (D : Diagram) :
    {n : ℕ | ∃ S : Finset (KohnertPoset D),
      IsChain (· ≤ ·) (S : Set (KohnertPoset D)) ∧ S.card = n}.Nonempty :=
  ⟨1, {kohnertPosetTop D}, by rw [Finset.coe_singleton]; exact IsChain.singleton,
    Finset.card_singleton _⟩

private theorem chainCards_bddAbove (D : Diagram) :
    BddAbove {n : ℕ | ∃ S : Finset (KohnertPoset D),
      IsChain (· ≤ ·) (S : Set (KohnertPoset D)) ∧ S.card = n} :=
  ⟨Fintype.card (KohnertPoset D), fun _ ⟨S, _, hEq⟩ ↦ hEq ▸ Finset.card_le_univ S⟩

/-- The rank `rk(D)` of the Kohnert poset `P(D)`, defined as one less than the maximum
cardinality of a chain in `P(D)`. -/
@[expose] noncomputable def kohnertPosetRank (D : Diagram) : ℕ :=
  sSup {n : ℕ | ∃ S : Finset (KohnertPoset D),
    IsChain (· ≤ ·) (S : Set (KohnertPoset D)) ∧ S.card = n} - 1
theorem kohnertPosetRank_def (D : Diagram) :
    kohnertPosetRank D = sSup {n : ℕ | ∃ S : Finset (KohnertPoset D),
      IsChain (· ≤ ·) (S : Set (KohnertPoset D)) ∧ S.card = n} - 1 := rfl

/-- Adding `1` to `kohnertPosetRank D` recovers the maximum cardinality of a chain in
`KohnertPoset D`. -/
theorem kohnertPosetRank_add_one (D : Diagram) :
    kohnertPosetRank D + 1 = sSup {n : ℕ | ∃ S : Finset (KohnertPoset D),
      IsChain (· ≤ ·) (S : Set (KohnertPoset D)) ∧ S.card = n} := by
  have h1 : 1 ≤ sSup {n : ℕ | ∃ S : Finset (KohnertPoset D),
      IsChain (· ≤ ·) (S : Set (KohnertPoset D)) ∧ S.card = n} :=
    le_csSup (chainCards_bddAbove D)
      ⟨{kohnertPosetTop D}, by rw [Finset.coe_singleton]; exact IsChain.singleton,
        Finset.card_singleton _⟩
  rw [kohnertPosetRank_def]; omega

/-- Every chain in `KohnertPoset D` has cardinality at most `kohnertPosetRank D + 1`. -/
theorem card_le_kohnertPosetRank_add_one {D : Diagram} {S : Finset (KohnertPoset D)}
    (hS : IsChain (· ≤ ·) (S : Set (KohnertPoset D))) : S.card ≤ kohnertPosetRank D + 1 := by
  rw [kohnertPosetRank_add_one]; exact le_csSup (chainCards_bddAbove D) ⟨S, hS, rfl⟩

/-- There exists a maximal chain in `KohnertPoset D` of cardinality `kohnertPosetRank D + 1`. -/
theorem exists_isMaximalChain_card_eq_kohnertPosetRank_add_one (D : Diagram) :
    ∃ S : Finset (KohnertPoset D), IsMaximalChain D S ∧ S.card = kohnertPosetRank D + 1 := by
  obtain ⟨S, hSchain, hScard⟩ := Nat.sSup_mem (chainCards_nonempty D) (chainCards_bddAbove D)
  rw [← kohnertPosetRank_add_one] at hScard
  exact ⟨S, ⟨hSchain, fun _ hTchain hST ↦ Finset.eq_of_subset_of_card_le hST
    (hScard.symm ▸ card_le_kohnertPosetRank_add_one hTchain)⟩, hScard⟩

/-- For every diagram `D`, the maximum number of nontrivial Kohnert moves `MC(D)` equals the
rank `rk(D)` of the Kohnert poset `P(D)`. -/
theorem maxKohnertMoves_eq_kohnertPosetRank (D : Diagram) :
    maxKohnertMoves D = kohnertPosetRank D := by
  apply le_antisymm
  · obtain ⟨_, _, seq, hseq, hlen⟩ := exists_isValidKohnertSeq_eq_maxKohnertMoves D
    obtain ⟨L, hL, hhead, _, hLlen⟩ := exists_isKohnertChain_of_isValidKohnertSeq hseq
    let lift : {x // x ∈ L} → KohnertPoset D := fun d ↦
      ⟨d.1, mem_kohnertDiagrams_iff.mpr (hhead ▸ hL.head_kohnertLe_of_mem d.2)⟩
    have hPnodup : (L.attach.map lift).Nodup :=
      (List.nodup_attach.mpr hL.nodup).map fun _ _ hab ↦
        Subtype.ext (congrArg KohnertPoset.diagram hab)
    let S : Finset (KohnertPoset D) := (L.attach.map lift).toFinset
    have hScard : S.card = maxKohnertMoves D + 1 := by
      rw [List.toFinset_card_of_nodup hPnodup, List.length_map, List.length_attach, hLlen, hlen]
    have hSchain : IsChain (· ≤ ·) (S : Set (KohnertPoset D)) := by
      have hpw := List.pairwise_iff_getElem.mp (isKohnertChain_pairwise_kohnertLe hL)
      intro x hx y hy hxy
      rw [Finset.mem_coe, List.mem_toFinset] at hx hy
      obtain ⟨⟨dx, hdx⟩, _, hxeq⟩ := List.mem_map.mp hx
      obtain ⟨⟨dy, hdy⟩, _, hyeq⟩ := List.mem_map.mp hy
      obtain ⟨i, hi, hdi⟩ := List.mem_iff_getElem.mp hdx
      obtain ⟨j, hj, hdj⟩ := List.mem_iff_getElem.mp hdy
      have hxd : x.diagram = L[i] := by rw [← hxeq, hdi]
      have hyd : y.diagram = L[j] := by rw [← hyeq, hdj]
      have hij : i ≠ j := fun hEq ↦ hxy (KohnertPoset.ext (by subst hEq; rw [hxd, hyd]))
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · exact Or.inr (show KohnertLe y.diagram x.diagram by rw [hxd, hyd]; exact hpw i j hi hj hlt)
      · exact Or.inl (show KohnertLe x.diagram y.diagram by rw [hxd, hyd]; exact hpw j i hj hi hgt)
    have hle := card_le_kohnertPosetRank_add_one hSchain; omega
  · obtain ⟨S, hSmax, hScard⟩ := exists_isMaximalChain_card_eq_kohnertPosetRank_add_one D
    obtain ⟨L, hL, hhead, hlast, hLlen, _⟩ := exists_isKohnertChain_of_isMaximalChain hSmax
    obtain ⟨seq, hseq, hseqLen⟩ := exists_isValidKohnertSeq_of_isKohnertChain hL
    rw [hhead] at hseq
    have hle := le_maxKohnertMoves_of_isValidKohnertSeq hlast hseq; omega

/-! ### Worked Examples -/

/-- The initial diagram of Figure 1(a): `{(2, 1), (2, 2), (3, 2), (1, 3)}`. -/
@[expose] def exampleIntroDiagramA : Diagram := {(2, 1), (2, 2), (3, 2), (1, 3)}

/-- The minimal diagram of Figure 1(b): `{(1, 2), (2, 1), (2, 2), (1, 3)}`. -/
@[expose] def exampleIntroDiagramB : Diagram := {(1, 2), (2, 1), (2, 2), (1, 3)}

/-- Applying a Kohnert move at row `3` to Figure 1(a) produces Figure 1(b). -/
theorem kohnertMove_exampleIntroDiagramA_three :
    kohnertMove exampleIntroDiagramA 3 = exampleIntroDiagramB := by decide

/-- The diagram of Figure 1(b) is minimal. -/
theorem isMinimalDiagram_exampleIntroDiagramB : IsMinimalDiagram exampleIntroDiagramB := by decide

/-- The diagram `D₀ = {(1, 1), (2, 1), (2, 2), (2, 3), (3, 3)}`. -/
@[expose] def exampleDiagram₀ : Diagram := {(1, 1), (2, 1), (2, 2), (2, 3), (3, 3)}
/-- The diagram `D₁ = K(D₀, 2) = {(1, 1), (2, 1), (2, 2), (1, 3), (3, 3)}`. -/
@[expose] def exampleDiagram₁ : Diagram := {(1, 1), (2, 1), (2, 2), (1, 3), (3, 3)}
/-- The minimal diagram `D₂ = K(D₀, 3) = {(1, 1), (2, 1), (2, 2), (2, 3), (1, 3)}`. -/
@[expose] def exampleDiagram₂ : Diagram := {(1, 1), (2, 1), (2, 2), (2, 3), (1, 3)}
/-- The diagram `D₃ = K(D₁, 2) = {(1, 1), (2, 1), (1, 2), (1, 3), (3, 3)}`. -/
@[expose] def exampleDiagram₃ : Diagram := {(1, 1), (2, 1), (1, 2), (1, 3), (3, 3)}
/-- The minimal diagram `D₄ = K(D₃, 3) = {(1, 1), (2, 1), (1, 2), (2, 3), (1, 3)}`. -/
@[expose] def exampleDiagram₄ : Diagram := {(1, 1), (2, 1), (1, 2), (2, 3), (1, 3)}

/-- The empty positions of `exampleDiagram₀` are `{(1, 2), (1, 3)}`. -/
theorem emptyPositions_exampleDiagram₀ :
    emptyPositions exampleDiagram₀ = {(1, 2), (1, 3)} := by decide

/-- The row weight of `exampleDiagram₀` is `[1, 3, 1]`. -/
theorem rowWeight_exampleDiagram₀ : rowWeight exampleDiagram₀ = [1, 3, 1] := by decide
/-- The column weight of `exampleDiagram₀` is `[2, 1, 2]`. -/
theorem colWeight_exampleDiagram₀ : colWeight exampleDiagram₀ = [2, 1, 2] := by decide
/-- `exampleDiagram₂` is a minimal diagram. -/
theorem isMinimalDiagram_exampleDiagram₂ : IsMinimalDiagram exampleDiagram₂ := by decide
/-- `exampleDiagram₄` is a minimal diagram. -/
theorem isMinimalDiagram_exampleDiagram₄ : IsMinimalDiagram exampleDiagram₄ := by decide
/-- `[3]` is a valid Kohnert sequence from `exampleDiagram₀` to `exampleDiagram₂`. -/
theorem isValidKohnertSeq_exampleDiagram₀_two_single :
    IsValidKohnertSeq exampleDiagram₀ exampleDiagram₂ [3] := by decide
/-- `[2, 3]` is a valid Kohnert sequence from `exampleDiagram₀` to `exampleDiagram₂`. -/
theorem isValidKohnertSeq_exampleDiagram₀_two_pair :
    IsValidKohnertSeq exampleDiagram₀ exampleDiagram₂ [2, 3] := by decide
/-- `[2, 2, 3]` is a valid Kohnert sequence from `exampleDiagram₀` to `exampleDiagram₄`. -/
theorem isValidKohnertSeq_exampleDiagram₀_four :
    IsValidKohnertSeq exampleDiagram₀ exampleDiagram₄ [2, 2, 3] := by decide

private theorem row_le_three_cases {D : Diagram} {r : ℕ+}
    (hm : maxRow D = 3) (hne : kohnertMove D r ≠ D) : r = 1 ∨ r = 2 ∨ r = 3 := by
  have hle : (r : ℕ) ≤ 3 := by
    by_contra hgt; push Not at hgt; exact hne (kohnertMove_eq_self_of_maxRow_lt (hm ▸ hgt))
  have := r.pos
  rcases (by omega : (r : ℕ) = 1 ∨ (r : ℕ) = 2 ∨ (r : ℕ) = 3) with h1 | h2 | h3
  · exact Or.inl (PNat.eq h1)
  · exact Or.inr (Or.inl (PNat.eq h2))
  · exact Or.inr (Or.inr (PNat.eq h3))

private theorem exampleDiagram₀_valid_any_seq_cases {D' : Diagram} {seq : List ℕ+}
    (hseq : IsValidKohnertSeq exampleDiagram₀ D' seq) :
    (D' = exampleDiagram₀ ∧ seq = []) ∨ (D' = exampleDiagram₁ ∧ seq = [2]) ∨
      (D' = exampleDiagram₃ ∧ seq = [2, 2]) ∨ (D' = exampleDiagram₂ ∧ (seq = [3] ∨ seq = [2, 3])) ∨
      (D' = exampleDiagram₄ ∧ seq = [2, 2, 3]) := by
  cases seq with
  | nil => rw [isValidKohnertSeq_nil] at hseq; exact Or.inl ⟨hseq.symm, rfl⟩
  | cons r₁ s₁ =>
    rcases row_le_three_cases (by decide : maxRow exampleDiagram₀ = 3) hseq.1 with rfl | rfl | rfl
    · exact absurd (by decide : kohnertMove exampleDiagram₀ 1 = exampleDiagram₀) hseq.1
    · have hs₁ : IsValidKohnertSeq exampleDiagram₁ D' s₁ :=
        (by decide : kohnertMove exampleDiagram₀ 2 = exampleDiagram₁) ▸ hseq.2
      cases s₁ with
      | nil => rw [isValidKohnertSeq_nil] at hs₁; exact Or.inr (Or.inl ⟨hs₁.symm, rfl⟩)
      | cons r₂ s₂ =>
        rcases row_le_three_cases (by decide : maxRow exampleDiagram₁ = 3) hs₁.1 with
          rfl | rfl | rfl
        · exact absurd (by decide : kohnertMove exampleDiagram₁ 1 = exampleDiagram₁) hs₁.1
        · have hs₂ : IsValidKohnertSeq exampleDiagram₃ D' s₂ :=
            (by decide : kohnertMove exampleDiagram₁ 2 = exampleDiagram₃) ▸ hs₁.2
          cases s₂ with
          | nil =>
            rw [isValidKohnertSeq_nil] at hs₂; exact Or.inr (Or.inr (Or.inl ⟨hs₂.symm, rfl⟩))
          | cons r₃ s₃ =>
            rcases row_le_three_cases (by decide : maxRow exampleDiagram₃ = 3) hs₂.1 with
              rfl | rfl | rfl
            · exact absurd (by decide : kohnertMove exampleDiagram₃ 1 = exampleDiagram₃) hs₂.1
            · exact absurd (by decide : kohnertMove exampleDiagram₃ 2 = exampleDiagram₃) hs₂.1
            · have hs₃ : IsValidKohnertSeq exampleDiagram₄ D' s₃ :=
                (by decide : kohnertMove exampleDiagram₃ 3 = exampleDiagram₄) ▸ hs₂.2
              cases s₃ with
              | nil =>
                rw [isValidKohnertSeq_nil] at hs₃
                exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hs₃.symm, rfl⟩)))
              | cons r₄ _ => exact absurd (isMinimalDiagram_exampleDiagram₄ r₄) hs₃.1
        · have hs₂ : IsValidKohnertSeq exampleDiagram₂ D' s₂ :=
            (by decide : kohnertMove exampleDiagram₁ 3 = exampleDiagram₂) ▸ hs₁.2
          cases s₂ with
          | nil =>
            rw [isValidKohnertSeq_nil] at hs₂
            exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hs₂.symm, Or.inr rfl⟩)))
          | cons r₃ _ => exact absurd (isMinimalDiagram_exampleDiagram₂ r₃) hs₂.1
    · have hs₁ : IsValidKohnertSeq exampleDiagram₂ D' s₁ :=
        (by decide : kohnertMove exampleDiagram₀ 3 = exampleDiagram₂) ▸ hseq.2
      cases s₁ with
      | nil =>
        rw [isValidKohnertSeq_nil] at hs₁
        exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hs₁.symm, Or.inl rfl⟩)))
      | cons r₂ _ => exact absurd (isMinimalDiagram_exampleDiagram₂ r₂) hs₁.1

/-- The set `KD(exampleDiagram₀)` consists precisely of `exampleDiagram₀`–`exampleDiagram₄`. -/
theorem kohnertDiagrams_exampleDiagram₀ :
    kohnertDiagrams exampleDiagram₀ =
      {exampleDiagram₀, exampleDiagram₁, exampleDiagram₂, exampleDiagram₃, exampleDiagram₄} := by
  ext D'
  simp only [mem_kohnertDiagrams_iff, Finset.mem_insert, Finset.mem_singleton]
  refine ⟨fun hle ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨_, hseq⟩ := exists_isValidKohnertSeq_of_kohnertLe hle
    rcases exampleDiagram₀_valid_any_seq_cases hseq with
      ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> tauto
  · rcases h with rfl | rfl | rfl | rfl | rfl
    · exact kohnertLe_refl _
    · exact (by decide : IsValidKohnertSeq exampleDiagram₀ exampleDiagram₁ [2]).kohnertLe
    · exact isValidKohnertSeq_exampleDiagram₀_two_single.kohnertLe
    · exact (by decide : IsValidKohnertSeq exampleDiagram₀ exampleDiagram₃ [2, 2]).kohnertLe
    · exact isValidKohnertSeq_exampleDiagram₀_four.kohnertLe

/-- The set `Min(exampleDiagram₀)` of minimal diagrams reachable from `exampleDiagram₀` is
`{exampleDiagram₂, exampleDiagram₄}`. -/
theorem minimalDiagrams_exampleDiagram₀ :
    minimalDiagrams exampleDiagram₀ = {exampleDiagram₂, exampleDiagram₄} := by
  ext D'
  simp only [mem_minimalDiagrams_iff, Finset.mem_insert, Finset.mem_singleton]
  refine ⟨fun ⟨hle, hmin⟩ ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨_, hseq⟩ := exists_isValidKohnertSeq_of_kohnertLe hle
    rcases exampleDiagram₀_valid_any_seq_cases hseq with
      ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;>
      first | exact Or.inl rfl | exact Or.inr rfl | exact absurd hmin (by decide)
  · rcases h with rfl | rfl
    · exact ⟨isValidKohnertSeq_exampleDiagram₀_two_single.kohnertLe,
        isMinimalDiagram_exampleDiagram₂⟩
    · exact ⟨isValidKohnertSeq_exampleDiagram₀_four.kohnertLe, isMinimalDiagram_exampleDiagram₄⟩

/-- `KSeq(exampleDiagram₀, exampleDiagram₂)` consists precisely of `[3]` and `[2, 3]`. -/
theorem isValidKohnertSeq_exampleDiagram₀_two_iff (seq : List ℕ+) :
    IsValidKohnertSeq exampleDiagram₀ exampleDiagram₂ seq ↔ seq = [3] ∨ seq = [2, 3] := by
  refine ⟨fun hseq ↦ ?_, fun h ↦ h.elim (fun h1 ↦ h1 ▸ isValidKohnertSeq_exampleDiagram₀_two_single)
    (fun h2 ↦ h2 ▸ isValidKohnertSeq_exampleDiagram₀_two_pair)⟩
  rcases exampleDiagram₀_valid_any_seq_cases hseq with
    ⟨hEq, _⟩ | ⟨hEq, _⟩ | ⟨hEq, _⟩ | ⟨_, h2⟩ | ⟨hEq, _⟩ <;>
    first | exact h2 | exact absurd hEq (by decide)

/-- `KSeq(exampleDiagram₀, exampleDiagram₄)` consists solely of `[2, 2, 3]`. -/
theorem isValidKohnertSeq_exampleDiagram₀_four_iff (seq : List ℕ+) :
    IsValidKohnertSeq exampleDiagram₀ exampleDiagram₄ seq ↔ seq = [2, 2, 3] := by
  refine ⟨fun hseq ↦ ?_, fun h ↦ h ▸ isValidKohnertSeq_exampleDiagram₀_four⟩
  rcases exampleDiagram₀_valid_any_seq_cases hseq with
    ⟨hEq, _⟩ | ⟨hEq, _⟩ | ⟨hEq, _⟩ | ⟨hEq, _⟩ | ⟨_, h4⟩ <;>
    first | exact h4 | exact absurd hEq (by decide)

/-- For `exampleDiagram₀`, the maximum number of nontrivial Kohnert moves is `3`. -/
theorem maxKohnertMoves_exampleDiagram₀ : maxKohnertMoves exampleDiagram₀ = 3 := by
  apply maxKohnertMoves_eq_of_le_of_exists
  · intro D' hD' seq hseq
    rw [minimalDiagrams_exampleDiagram₀, Finset.mem_insert, Finset.mem_singleton] at hD'
    rcases hD' with rfl | rfl
    · rcases (isValidKohnertSeq_exampleDiagram₀_two_iff seq).mp hseq with rfl | rfl <;> decide
    · rw [(isValidKohnertSeq_exampleDiagram₀_four_iff seq).mp hseq]; decide
  · exact ⟨exampleDiagram₄, mem_minimalDiagrams_iff.mpr
      ⟨isValidKohnertSeq_exampleDiagram₀_four.kohnertLe, isMinimalDiagram_exampleDiagram₄⟩,
      [2, 2, 3], isValidKohnertSeq_exampleDiagram₀_four, rfl⟩

/-- For `exampleDiagram₀`, the minimum number of nontrivial Kohnert moves is `1`. -/
theorem minKohnertMoves_exampleDiagram₀ : minKohnertMoves exampleDiagram₀ = 1 := by
  apply minKohnertMoves_eq_of_le_of_exists
  · intro D' hD' seq hseq
    rw [minimalDiagrams_exampleDiagram₀, Finset.mem_insert, Finset.mem_singleton] at hD'
    rcases hD' with rfl | rfl
    · rcases (isValidKohnertSeq_exampleDiagram₀_two_iff seq).mp hseq with rfl | rfl <;> decide
    · rw [(isValidKohnertSeq_exampleDiagram₀_four_iff seq).mp hseq]; decide
  · exact ⟨exampleDiagram₂, mem_minimalDiagrams_iff.mpr
      ⟨isValidKohnertSeq_exampleDiagram₀_two_single.kohnertLe, isMinimalDiagram_exampleDiagram₂⟩,
      [3], isValidKohnertSeq_exampleDiagram₀_two_single, rfl⟩

end Papers.arxiv_2509_17170

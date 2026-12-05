module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rutger Campbell, Noleen Köhler, "The role
   of counting quantifiers in laminar set systems", arXiv:2512.02617,
   https://arxiv.org/abs/2512.02617. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_02617.PartitiveTransduction
public import TauCeti.Data.Finset.Laminar
import Mathlib.Tactic

/-!
# Weakly-Bipartitive Systems of Bipartitions and MSO-Transduction (`cor:biPartitive`)

This module formalizes weakly-bipartitive systems of bipartitions (`main.tex:219-222, 563`)
reusing `Finset.Crosses` and `Finset.sideAvoiding` from `TauCeti.Data.Finset.Laminar`, their
reduction to weakly-partitive set systems by fixing a root element `r ∈ U`, and Corollary
`\label{cor:biPartitive}`: a non-deterministic `MSO`-transduction (using zero counting quantifiers)
mapping any finite weakly-bipartitive system `(U, ℬ)` modelled as a `{BIPART}`-structure to its
weakly-bipartitive tree `(T, λ, <)`.

It also provides the parametric overlay transduction `bipartitiveOverlayWithLeaderTransduction Ω`
preserving an arbitrary extra vocabulary `Ω` on `U` and exposing `(T, λ, <, repLeaf)` for downstream
split and bi-join graph-decomposition transductions.

## Main definitions

- `BipartPredSym`, `bipartVocab`: extended vocabulary `{BIPART}` with one binary set predicate.
- `WeaklyBipartitiveSystem`: finite system of nontrivial bipartitions closed under complements,
  containing all trivial singleton bipartitions, and closed under intersection (hence also union
  and relative difference) of crossing pairs (`Finset.Crosses`).
- `WeaklyBipartitiveSystem.rootedWeaklyPartitive`: the induced `WeaklyPartitiveSystem U` obtained
  by selecting all sides avoiding a fixed root `r ∈ U` together with `Finset.univ` and `{r}`.
- `bipartitiveOverlayWithLeaderTransduction`: parametric `MSO`-transduction from `bipartVocab + Ω`
  to `(bipartVocab + Ω) + partitiveTreeLeaderVocab`.
- `bipartitiveTransduction`: `MSO`-transduction from `bipartVocab` to `partitiveTreeVocab`.

## Main results

- `WeaklyBipartitiveSystem.mem_sides_iff_sideAvoiding` and
  `WeaklyBipartitiveSystem.mem_sides_iff_of_tree`: exact reconstruction of `ℬ` from `(T, λ, <)`.
- `bipartitiveOverlayWithLeader_spec`: exact correctness of the parametric overlay transduction.
- `cor_biPartitive` (`\label{cor:biPartitive}`, `main.tex:220-222`).
-/

public section

namespace Papers.arxiv_2512_02617

open WeaklyPartitiveSystem (partitiveTreeVocab partitiveTreeLeaderVocab)

universe u

/-! ### The `{BIPART}` Vocabulary and Weakly-Bipartitive Systems -/

/-- Binary set-predicate vocabulary symbol `BIPART` (`main.tex:220-222`). -/
inductive BipartPredSym : ℕ → Type
  | bipart : BipartPredSym 2

/-- Extended vocabulary `{BIPART}` consisting of one binary set predicate and no element
relations. -/
@[expose] def bipartVocab : ExtVocab where
  Rel _ := Empty
  SetPred := BipartPredSym

/-- A finite weakly-bipartitive system of bipartitions `(U, ℬ)` on a finite ground set `U` with
`|U| ≥ 2` (`main.tex:219-222`). Each bipartition `{A, Aᶜ}` is stored symmetrically via both sides
`A, Aᶜ ∈ sides`; closure under `∩` on `Finset.Crosses` pairs together with complement closure is
equivalent to closure under `∩`, `∪`, and `\`. -/
structure WeaklyBipartitiveSystem (U : Type u) [Fintype U] [DecidableEq U] where
  /-- The finite collection of all sides of bipartitions in the system. -/
  sides : Finset (Finset U)
  /-- At least two elements so nontrivial bipartitions exist. -/
  nontrivial_card : 2 ≤ Fintype.card U
  /-- Every side is nonempty. -/
  nonempty_of_mem : ∀ {A : Finset U}, A ∈ sides → A.Nonempty
  /-- Every side is a proper subset of `U`. -/
  ne_univ_of_mem : ∀ {A : Finset U}, A ∈ sides → A ≠ Finset.univ
  /-- Symmetry: if `A` is a side, then its complement `Aᶜ` is also a side. -/
  compl_mem : ∀ {A : Finset U}, A ∈ sides → Aᶜ ∈ sides
  /-- Every trivial singleton bipartition `({u}, {u}ᶜ)` belongs to the system. -/
  singleton_mem : ∀ u : U, {u} ∈ sides
  /-- Weak-bipartitivity: crossing pairs are closed under intersection. -/
  inter_mem : ∀ {A B : Finset U}, A ∈ sides → B ∈ sides → Finset.Crosses A B → A ∩ B ∈ sides

namespace WeaklyBipartitiveSystem

variable {U : Type u} [Fintype U] [DecidableEq U]

/-- A weakly-bipartitive system has a nonempty ground set. -/
theorem nonempty_univ (B : WeaklyBipartitiveSystem U) : Nonempty U :=
  Fintype.card_pos_iff.1 (by have := B.nontrivial_card; omega)

variable (B : WeaklyBipartitiveSystem U)

/-- Every co-singleton `{u}ᶜ` belongs to `B.sides`. -/
theorem compl_singleton_mem (u : U) : ({u} : Finset U)ᶜ ∈ B.sides :=
  B.compl_mem (B.singleton_mem u)

/-- Crossing pairs in a weakly-bipartitive system are closed under set difference `A \ B`. -/
theorem sdiff_mem {A C : Finset U} (hA : A ∈ B.sides) (hC : C ∈ B.sides)
    (hcr : Finset.Crosses A C) : A \ C ∈ B.sides := by
  rw [Finset.sdiff_eq_inter_compl]
  exact B.inter_mem hA (B.compl_mem hC) (Finset.crosses_compl_right.2 hcr)

/-- Crossing pairs in a weakly-bipartitive system are closed under union `A ∪ C`. -/
theorem union_mem {A C : Finset U} (hA : A ∈ B.sides) (hC : C ∈ B.sides)
    (hcr : Finset.Crosses A C) : A ∪ C ∈ B.sides := by
  have hcr' : Finset.Crosses Aᶜ Cᶜ := Finset.crosses_compl_left.2 (Finset.crosses_compl_right.2 hcr)
  have hinter : Aᶜ ∩ Cᶜ ∈ B.sides := B.inter_mem (B.compl_mem hA) (B.compl_mem hC) hcr'
  have hEq : (Aᶜ ∩ Cᶜ)ᶜ = A ∪ C := by ext x; simp
  exact hEq ▸ B.compl_mem hinter

/-- The `{BIPART}`-structure modelling a weakly-bipartitive system `(U, ℬ)` (`main.tex:221`):
`BIPART(X, Y)` holds iff `X` and `Y` are the complementary sides of a bipartition in `ℬ`. -/
@[expose] def toExtStructure : ExtStructure.{u} bipartVocab where
  Univ := U
  fintypeUniv := inferInstance
  relMap R := nomatch R
  setPredMap
    | .bipart, Xs => ∃ A ∈ B.sides, (A : Set U) = Xs 0 ∧ (Aᶜ : Set U) = Xs 1

/-! ### Reduction to a Weakly-Partitive System by Fixing a Root `r : U` -/

/-- The weakly-partitive set system on `U` obtained from `(U, ℬ)` by fixing a root `r : U` and
keeping `Finset.univ`, `{r}`, and every side `A ∈ ℬ.sides` with `r ∉ A` (`main.tex:563`). -/
def rootedWeaklyPartitive (r : U) : WeaklyPartitiveSystem U where
  family := insert Finset.univ (insert {r} (B.sides.filter fun A ↦ r ∉ A))
  univ_mem := Finset.mem_insert_self _ _
  nonempty_of_mem F hF := by
    rcases Finset.mem_insert.1 hF with rfl | hF
    · exact ⟨r, Finset.mem_univ r⟩
    · rcases Finset.mem_insert.1 hF with rfl | hF
      · exact Finset.singleton_nonempty r
      · exact B.nonempty_of_mem (Finset.mem_filter.1 hF).1
  singleton_mem u := by
    by_cases hur : u = r
    · subst hur
      exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        (Finset.mem_filter.2 ⟨B.singleton_mem u, fun h ↦ hur (Finset.mem_singleton.1 h).symm⟩))
  inter_mem F₁ F₂ hF₁ hF₂ hov := by
    have hnotU : ∀ G, Overlaps F₁ G → F₁ ≠ Finset.univ := fun G h hU ↦ by
      rcases (overlaps_iff.1 h).2.2 with ⟨x, hx⟩
      exact (Finset.mem_sdiff.1 hx).2 (hU ▸ Finset.mem_univ x)
    have hnotS : ∀ G, Overlaps F₁ G → F₁ ≠ {r} := fun G h hS ↦ by
      rcases (overlaps_iff.1 h).1 with ⟨x, hx⟩
      rcases (overlaps_iff.1 h).2.1 with ⟨y, hy⟩
      have hxr : x = r := Finset.mem_singleton.1 (hS ▸ (Finset.mem_inter.1 hx).1)
      have hyr : y = r := Finset.mem_singleton.1 (hS ▸ (Finset.mem_sdiff.1 hy).1)
      exact (Finset.mem_sdiff.1 hy).2 (hyr ▸ hxr ▸ (Finset.mem_inter.1 hx).2)
    have h1 : F₁ ∈ B.sides ∧ r ∉ F₁ := by
      rcases Finset.mem_insert.1 hF₁ with hU | hF₁
      · exact (hnotU F₂ hov hU).elim
      · rcases Finset.mem_insert.1 hF₁ with hS | hF₁
        · exact (hnotS F₂ hov hS).elim
        · exact Finset.mem_filter.1 hF₁
    have h2 : F₂ ∈ B.sides ∧ r ∉ F₂ := by
      rcases Finset.mem_insert.1 hF₂ with hU | hF₂
      · exfalso; rcases (overlaps_iff.1 hov).2.1 with ⟨x, hx⟩
        exact (Finset.mem_sdiff.1 hx).2 (hU ▸ Finset.mem_univ x)
      · rcases Finset.mem_insert.1 hF₂ with hS | hF₂
        · exfalso
          rcases (overlaps_iff.1 hov).1 with ⟨x, hx⟩
          rcases (overlaps_iff.1 hov).2.2 with ⟨y, hy⟩
          have hxr : x = r := Finset.mem_singleton.1 (hS ▸ (Finset.mem_inter.1 hx).2)
          have hyr : y = r := Finset.mem_singleton.1 (hS ▸ (Finset.mem_sdiff.1 hy).1)
          exact (Finset.mem_sdiff.1 hy).2 (hyr ▸ hxr ▸ (Finset.mem_inter.1 hx).1)
        · exact Finset.mem_filter.1 hF₂
    have hcr : Finset.Crosses F₁ F₂ := by
      by_contra hncr
      exact (overlaps_iff_not_nestedOrDisjoint.1 hov)
        ((Finset.not_crosses_iff_nestedOrDisjoint h1.2 h2.2).1 hncr)
    exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_filter.2 ⟨B.inter_mem h1.1 h2.1 hcr, fun h ↦ h1.2 (Finset.mem_inter.1 h).1⟩))
  union_mem F₁ F₂ hF₁ hF₂ hov := by
    have h1 : F₁ ∈ B.sides ∧ r ∉ F₁ := by
      rcases Finset.mem_insert.1 hF₁ with rfl | hF₁
      · exfalso; rcases (overlaps_iff.1 hov).2.2 with ⟨x, hx⟩
        exact (Finset.mem_sdiff.1 hx).2 (Finset.mem_univ x)
      · rcases Finset.mem_insert.1 hF₁ with rfl | hF₁
        · exfalso
          rcases (overlaps_iff.1 hov).1 with ⟨x, hx⟩
          rcases (overlaps_iff.1 hov).2.1 with ⟨y, hy⟩
          have hxr : x = r := Finset.mem_singleton.1 (Finset.mem_inter.1 hx).1
          have hyr : y = r := Finset.mem_singleton.1 (Finset.mem_sdiff.1 hy).1
          exact (Finset.mem_sdiff.1 hy).2 (hyr ▸ hxr ▸ (Finset.mem_inter.1 hx).2)
        · exact Finset.mem_filter.1 hF₁
    have h2 : F₂ ∈ B.sides ∧ r ∉ F₂ := by
      rcases Finset.mem_insert.1 hF₂ with rfl | hF₂
      · exfalso; rcases (overlaps_iff.1 hov).2.1 with ⟨x, hx⟩
        exact (Finset.mem_sdiff.1 hx).2 (Finset.mem_univ x)
      · rcases Finset.mem_insert.1 hF₂ with rfl | hF₂
        · exfalso
          rcases (overlaps_iff.1 hov).1 with ⟨x, hx⟩
          rcases (overlaps_iff.1 hov).2.2 with ⟨y, hy⟩
          have hxr : x = r := Finset.mem_singleton.1 (Finset.mem_inter.1 hx).2
          have hyr : y = r := Finset.mem_singleton.1 (Finset.mem_sdiff.1 hy).1
          exact (Finset.mem_sdiff.1 hy).2 (hyr ▸ hxr ▸ (Finset.mem_inter.1 hx).1)
        · exact Finset.mem_filter.1 hF₂
    have hcr : Finset.Crosses F₁ F₂ := by
      by_contra hncr
      exact (overlaps_iff_not_nestedOrDisjoint.1 hov)
        ((Finset.not_crosses_iff_nestedOrDisjoint h1.2 h2.2).1 hncr)
    exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_filter.2 ⟨B.union_mem h1.1 h2.1 hcr,
        fun h ↦ (Finset.mem_union.1 h).elim h1.2 h2.2⟩))
  sdiff_mem F₁ F₂ hF₁ hF₂ hov := by
    have h1 : F₁ ∈ B.sides ∧ r ∉ F₁ := by
      rcases Finset.mem_insert.1 hF₁ with rfl | hF₁
      · exfalso; rcases (overlaps_iff.1 hov).2.2 with ⟨x, hx⟩
        exact (Finset.mem_sdiff.1 hx).2 (Finset.mem_univ x)
      · rcases Finset.mem_insert.1 hF₁ with rfl | hF₁
        · exfalso
          rcases (overlaps_iff.1 hov).1 with ⟨x, hx⟩
          rcases (overlaps_iff.1 hov).2.1 with ⟨y, hy⟩
          have hxr : x = r := Finset.mem_singleton.1 (Finset.mem_inter.1 hx).1
          have hyr : y = r := Finset.mem_singleton.1 (Finset.mem_sdiff.1 hy).1
          exact (Finset.mem_sdiff.1 hy).2 (hyr ▸ hxr ▸ (Finset.mem_inter.1 hx).2)
        · exact Finset.mem_filter.1 hF₁
    have h2 : F₂ ∈ B.sides ∧ r ∉ F₂ := by
      rcases Finset.mem_insert.1 hF₂ with rfl | hF₂
      · exfalso; rcases (overlaps_iff.1 hov).2.1 with ⟨x, hx⟩
        exact (Finset.mem_sdiff.1 hx).2 (Finset.mem_univ x)
      · rcases Finset.mem_insert.1 hF₂ with rfl | hF₂
        · exfalso
          rcases (overlaps_iff.1 hov).1 with ⟨x, hx⟩
          rcases (overlaps_iff.1 hov).2.2 with ⟨y, hy⟩
          have hxr : x = r := Finset.mem_singleton.1 (Finset.mem_inter.1 hx).2
          have hyr : y = r := Finset.mem_singleton.1 (Finset.mem_sdiff.1 hy).1
          exact (Finset.mem_sdiff.1 hy).2 (hyr ▸ hxr ▸ (Finset.mem_inter.1 hx).1)
        · exact Finset.mem_filter.1 hF₂
    have hcr : Finset.Crosses F₁ F₂ := by
      by_contra hncr
      exact (overlaps_iff_not_nestedOrDisjoint.1 hov)
        ((Finset.not_crosses_iff_nestedOrDisjoint h1.2 h2.2).1 hncr)
    exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_filter.2 ⟨B.sdiff_mem h1.1 h2.1 hcr, fun h ↦ h1.2 (Finset.mem_sdiff.1 h).1⟩))

/-- Membership characterization for `(B.rootedWeaklyPartitive r).family`. -/
theorem mem_rootedWeaklyPartitive_iff (r : U) (F : Finset U) :
    F ∈ (B.rootedWeaklyPartitive r).family ↔
      F = Finset.univ ∨ F = {r} ∨ (F ∈ B.sides ∧ r ∉ F) := by
  change F ∈ insert Finset.univ (insert {r} (B.sides.filter fun A ↦ r ∉ A)) ↔ _
  simp only [Finset.mem_insert, Finset.mem_filter]

/-- Exact recovery of `B.sides` from `B.rootedWeaklyPartitive r` via `Finset.sideAvoiding`:
for every subset `A ⊆ U`, `A ∈ B.sides` iff `Finset.sideAvoiding r A` lies in
`(B.rootedWeaklyPartitive r).family`. -/
theorem mem_sides_iff_sideAvoiding (r : U) (A : Finset U) :
    A ∈ B.sides ↔ Finset.sideAvoiding r A ∈ (B.rootedWeaklyPartitive r).family := by
  rw [B.mem_rootedWeaklyPartitive_iff r]
  have hnotr : r ∉ Finset.sideAvoiding r A := Finset.notMem_sideAvoiding r A
  have hne_univ : Finset.sideAvoiding r A ≠ Finset.univ := fun h ↦ hnotr (h ▸ Finset.mem_univ r)
  have hne_sing : Finset.sideAvoiding r A ≠ {r} := fun h ↦ hnotr (h ▸ Finset.mem_singleton_self r)
  simp only [hne_univ, hne_sing, hnotr, not_false_eq_true, and_true, false_or]
  by_cases hr : r ∈ A
  · rw [Finset.sideAvoiding_of_mem hr]
    exact ⟨fun h ↦ B.compl_mem h, fun h ↦ by simpa using B.compl_mem h⟩
  · rw [Finset.sideAvoiding_of_notMem hr]

/-- Complete 1-to-1 reconstruction of `B.sides` from the weakly-partitive tree `(T, λ, <)` of
`B.rootedWeaklyPartitive r` for any valid sibling ordering `lt`. -/
theorem mem_sides_iff_of_tree (r : U)
    {lt : (B.rootedWeaklyPartitive r).strongLaminar.Node →
      (B.rootedWeaklyPartitive r).strongLaminar.Node → Prop}
    (hlt : (B.rootedWeaklyPartitive r).IsValidPartitiveOrder lt) (A : Finset U) :
    A ∈ B.sides ↔
      (∃ N : (B.rootedWeaklyPartitive r).strongLaminar.Node, Finset.sideAvoiding r A = N.1) ∨
      (∃ (N : (B.rootedWeaklyPartitive r).strongLaminar.Node)
         (hN : (B.rootedWeaklyPartitive r).strongLaminar.laminarTree.IsInner N),
         ((B.rootedWeaklyPartitive r).quotSystem N hN).IsComplete ∧
         ∃ I : Finset ((B.rootedWeaklyPartitive r).ChildType N), 2 ≤ I.card ∧
           Finset.sideAvoiding r A = (B.rootedWeaklyPartitive r).childUnion N I) ∨
      (∃ (N : (B.rootedWeaklyPartitive r).strongLaminar.Node)
         (hN : (B.rootedWeaklyPartitive r).strongLaminar.laminarTree.IsInner N),
         ((B.rootedWeaklyPartitive r).quotSystem N hN).IsLinear ∧
         ∃ a b : (B.rootedWeaklyPartitive r).ChildType N, lt a.1 b.1 ∧
         ∃ I : Finset ((B.rootedWeaklyPartitive r).ChildType N),
           (∀ c : (B.rootedWeaklyPartitive r).ChildType N,
             c ∈ I ↔ (c = a ∨ lt a.1 c.1) ∧ (c = b ∨ lt c.1 b.1)) ∧
           Finset.sideAvoiding r A = (B.rootedWeaklyPartitive r).childUnion N I) :=
  (B.mem_sides_iff_sideAvoiding r A).trans
    ((B.rootedWeaklyPartitive r).mem_family_iff_of_tree hlt (Finset.sideAvoiding r A))

end WeaklyBipartitiveSystem

/-! ### Parametric MSO-Transduction for Weakly-Bipartitive Systems (`cor:biPartitive`) -/

private theorem bp_realize_congr_vec {L : ExtVocab} (A : ExtStructure.{u} L) {m n : ℕ}
    (φ : MSOFormula L m n) {v₁ v₂ : Fin m → A.Univ} {V₁ V₂ : Fin n → Set A.Univ}
    (hv : v₁ = v₂) (hV : V₁ = V₂) :
    φ.Realize A v₁ V₁ ↔ φ.Realize A v₂ V₂ := by
  subst hv; subst hV; rfl

private def bp_finsetMapEmb {U V : Type u} (e : U ≃ V) : Finset U ↪ Finset V where
  toFun F := F.map e.toEmbedding
  inj' F₁ F₂ h := by ext u; have := Finset.ext_iff.1 h (e u); simpa using this

private theorem bp_finsetMapEmb_apply {U V : Type u} (e : U ≃ V) (F : Finset U) :
    bp_finsetMapEmb e F = F.map e.toEmbedding := by rfl

private theorem bp_snoc_lt {α : Type u} {n : ℕ} (f : Fin n → α) (a : α) (i : Fin (n + 1))
    (hi : i.1 < n) {b : α} (hb : f ⟨i.1, hi⟩ = b) : Fin.snoc (α := fun _ ↦ α) f a i = b := by
  conv_lhs => rw [show i = (⟨i.1, hi⟩ : Fin n).castSucc from Fin.ext rfl]
  rw [Fin.snoc_castSucc (α := fun _ ↦ α)]; exact hb

private theorem bp_snoc_last {α : Type u} {n : ℕ} (f : Fin n → α) (a : α) (i : Fin (n + 1))
    (hi : i.1 = n) : Fin.snoc (α := fun _ ↦ α) f a i = a := by
  have h : i = Fin.last n := Fin.ext hi
  rw [h, Fin.snoc_last (α := fun _ ↦ α)]

private def bp_subtypeTopEquiv {L L' : ExtVocab} (A : ExtStructure.{u} L)
    (I : MSOInterpretation L L') (hdom : I.domain = .top) :
    A.Univ ≃ (I.apply A).Univ where
  toFun a := ⟨a, by rw [hdom]; exact (MSOFormula.realize_top A ![a] Fin.elim0).2 trivial⟩
  invFun x := x.1
  left_inv _ := rfl
  right_inv _ := Subtype.ext rfl

/-- Filtering sentence over `(bipartVocab + Ω).addColors 1` asserting that colour `0` selects
a unique root element `r` of the universe. -/
def filterRootSingletonSentence (Ω : ExtVocab) :
    MSOSentence ((bipartVocab.sum Ω).addColors 1) :=
  .ex (.and (.rel (.col 0) ![0]) (.all (.imp (.rel (.col 0) ![1]) (.eq 1 0))))

/-- Formula over `(bipartVocab + Ω).addColors 1` with `1` free set variable `X` defining the
rooted weakly-partitive family `𝒮_r` (`X = univ ∨ X = {r} ∨ (X ∈ ℬ.sides ∧ r ∉ X)`,
`main.tex:563`). -/
def rootedPartitiveSetFormula (Ω : ExtVocab) :
    MSOFormula ((bipartVocab.sum Ω).addColors 1) 0 1 :=
  .or (.all (.mem 0 0))
    (.or (.all (.iff (.mem 0 0) (.rel (.col 0) ![0])))
      (.and (.all (.imp (.rel (.col 0) ![0]) (.not (.mem 0 0))))
        (.exSet (.and (.all (.iff (.mem 0 1) (.not (.mem 0 0))))
          (.setPred (Sum.inl .bipart) ![0, 1])))))

/-- `MSO`-interpretation from `(bipartVocab + Ω).addColors 1` to `setVocab + (bipartVocab + Ω)`
adding `SET := 𝒮_r` while preserving `bipartVocab + Ω`. -/
def bipartToPartitiveInterp (Ω : ExtVocab) :
    MSOInterpretation ((bipartVocab.sum Ω).addColors 1) (setVocab.sum (bipartVocab.sum Ω)) where
  domain := .top
  relFormula
    | Sum.inl R => nomatch R
    | Sum.inr (Sum.inl R) => nomatch R
    | Sum.inr (Sum.inr R) => .rel (.old (Sum.inr R)) _root_.id
  setPredFormula
    | Sum.inl .set => rootedPartitiveSetFormula Ω
    | Sum.inr (Sum.inl .bipart) => .setPred (Sum.inl .bipart) _root_.id
    | Sum.inr (Sum.inr P) => .setPred (Sum.inr P) _root_.id

/-- Parametric `MSO`-transduction from `bipartVocab + Ω` to
`(setVocab + (bipartVocab + Ω)) + partitiveTreeLeaderVocab` that nondeterministically chooses a
root `r ∈ U`, forms `𝒮_r`, and overlays the weakly-partitive tree `(T, λ, <, repLeaf)` onto
`(bipartVocab + Ω)` (`main.tex:220-222, 563-567`). -/
def bipartitiveOverlayWithLeaderTransduction (Ω : ExtVocab) :
    MSOTransduction (bipartVocab.sum Ω)
      ((setVocab.sum (bipartVocab.sum Ω)).sum partitiveTreeLeaderVocab) :=
  MSOTransduction.cons (.colouring (bipartVocab.sum Ω) 1)
    (.cons (.filtering (filterRootSingletonSentence Ω))
      (.cons (.interpretation (bipartToPartitiveInterp Ω))
        (partitiveOverlayWithLeaderTransduction (bipartVocab.sum Ω))))

private theorem models_filterRootSingleton_iff {Ω : ExtVocab}
    (A : ExtStructure.{u} (bipartVocab.sum Ω)) (C : Set A.Univ) :
    (filterRootSingletonSentence Ω).Models (A.withColors ![C]) ↔ ∃ r : A.Univ, C = {r} := by
  simp only [MSOFormula.models_iff_realize, filterRootSingletonSentence, MSOFormula.realize_ex,
    MSOFormula.realize_and, MSOFormula.realize_all, MSOFormula.realize_imp, MSOFormula.realize_eq]
  have h0 : ∀ r : A.Univ, Fin.snoc (α := fun _ ↦ A.Univ) Fin.elim0 r 0 = r :=
    fun r ↦ bp_snoc_last Fin.elim0 r 0 rfl
  have h10 : ∀ r x : A.Univ,
      Fin.snoc (α := fun _ ↦ A.Univ) (Fin.snoc (α := fun _ ↦ A.Univ) Fin.elim0 r) x 0 = r :=
    fun r x ↦ bp_snoc_lt _ x 0 (by decide) (h0 r)
  have h11 : ∀ r x : A.Univ,
      Fin.snoc (α := fun _ ↦ A.Univ) (Fin.snoc (α := fun _ ↦ A.Univ) Fin.elim0 r) x 1 = x :=
    fun r x ↦ bp_snoc_last _ x 1 rfl
  constructor
  · rintro ⟨r, hrC, hall⟩
    refine ⟨r, Set.ext fun x ↦ ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩⟩
    · have hEq := hall x ((h11 r x).symm ▸ hx)
      exact (h11 r x).symm.trans (hEq.trans (h10 r x))
    · have hxr : x = r := hx
      exact hxr ▸ (h0 r ▸ (hrC : _ ∈ C))
  · rintro ⟨r, rfl⟩
    refine ⟨r, (h0 r).symm ▸ rfl, fun x hx ↦ ?_⟩
    have hx' : x = r := h11 r x ▸ (hx : _ ∈ ({r} : Set A.Univ))
    exact (h11 r x).trans (hx'.trans (h10 r x).symm)

private theorem realize_rootedPartitiveSetFormula {Ω : ExtVocab}
    (A : ExtStructure.{u} (bipartVocab.sum Ω)) [DecidableEq A.Univ]
    (B : WeaklyBipartitiveSystem A.Univ)
    (hB : ∀ X Y : Set A.Univ, A.setPredMap (Sum.inl .bipart) ![X, Y] ↔
      ∃ F ∈ B.sides, (F : Set A.Univ) = X ∧ (Fᶜ : Set A.Univ) = Y)
    (r : A.Univ) (X : Set A.Univ) :
    (rootedPartitiveSetFormula Ω).Realize (A.withColors ![{r}]) Fin.elim0 ![X] ↔
      ∃ F ∈ (B.rootedWeaklyPartitive r).family, (F : Set A.Univ) = X := by
  classical
  simp only [rootedPartitiveSetFormula, MSOFormula.realize_or, MSOFormula.realize_all,
    MSOFormula.realize_mem, MSOFormula.realize_iff, MSOFormula.realize_and,
    MSOFormula.realize_imp, MSOFormula.realize_not, MSOFormula.realize_exSet]
  have hx0 : ∀ x : A.Univ, Fin.snoc (α := fun _ ↦ A.Univ) Fin.elim0 x 0 = x :=
    fun x ↦ bp_snoc_last Fin.elim0 x 0 rfl
  have hX0 : ∀ Y : Set A.Univ, Fin.snoc (α := fun _ ↦ Set A.Univ) ![X] Y 0 = X :=
    fun Y ↦ bp_snoc_lt ![X] Y 0 (by decide) rfl
  have hY1 : ∀ Y : Set A.Univ, Fin.snoc (α := fun _ ↦ Set A.Univ) ![X] Y 1 = Y :=
    fun Y ↦ bp_snoc_last ![X] Y 1 rfl
  have hXY : ∀ Y : Set A.Univ,
      (Fin.snoc (α := fun _ ↦ Set A.Univ) ![X] Y ∘ ![0, 1]) = ![X, Y] := fun Y ↦ by
    funext i; fin_cases i
    · exact hX0 Y
    · exact hY1 Y
  have hcol : ∀ x : A.Univ,
      (A.withColors ![{r}]).relMap (.col 0)
        (Fin.snoc (α := fun _ ↦ A.Univ) Fin.elim0 x ∘ ![0]) ↔ x = r := fun x ↦ by
    change Fin.snoc (α := fun _ ↦ A.Univ) Fin.elim0 x 0 ∈ ({r} : Set A.Univ) ↔ x = r
    rw [hx0 x]; rfl
  constructor
  · rintro (hall | hsing | ⟨hnotr, Y, hYcomp, hYbip⟩)
    · refine ⟨Finset.univ, (B.rootedWeaklyPartitive r).univ_mem, ?_⟩
      ext x; simp only [Finset.coe_univ, Set.mem_univ, true_iff]
      exact hx0 x ▸ (hall x : _ ∈ X)
    · refine ⟨{r}, (B.rootedWeaklyPartitive r).singleton_mem r, ?_⟩
      ext x; simp only [Finset.coe_singleton, Set.mem_singleton_iff]
      have hx := hsing x
      change (Fin.snoc (α := fun _ ↦ A.Univ) Fin.elim0 x 0 ∈ X ↔
        (A.withColors ![{r}]).relMap (.col 0)
          (Fin.snoc (α := fun _ ↦ A.Univ) Fin.elim0 x ∘ ![0])) at hx
      rw [hx0 x, hcol x] at hx
      exact hx.symm
    · have hYeq : Y = Xᶜ := by
        ext x
        have hx := hYcomp x
        change (Fin.snoc (α := fun _ ↦ A.Univ) Fin.elim0 x 0 ∈
          Fin.snoc (α := fun _ ↦ Set A.Univ) ![X] Y 1 ↔
          ¬ Fin.snoc (α := fun _ ↦ A.Univ) Fin.elim0 x 0 ∈
            Fin.snoc (α := fun _ ↦ Set A.Univ) ![X] Y 0) at hx
        rw [hx0 x, hY1 Y, hX0 Y] at hx
        exact hx
      have hbip' : A.setPredMap (Sum.inl .bipart) ![X, Y] := hXY Y ▸ hYbip
      rcases (hB X Y).1 hbip' with ⟨F, hFsides, rfl, _⟩
      have hrnotF : r ∉ F := by
        intro hrF
        have hnr := hnotr r ((hcol r).2 rfl)
        change ¬ Fin.snoc (α := fun _ ↦ A.Univ) Fin.elim0 r 0 ∈ (F : Set A.Univ) at hnr
        rw [hx0 r] at hnr
        exact hnr hrF
      exact ⟨F, (B.mem_rootedWeaklyPartitive_iff r F).2 (Or.inr (Or.inr ⟨hFsides, hrnotF⟩)), rfl⟩
  · rintro ⟨F, hFmem, rfl⟩
    rcases (B.mem_rootedWeaklyPartitive_iff r F).1 hFmem with rfl | rfl | ⟨hFsides, hrnotF⟩
    · left; intro x
      change Fin.snoc (α := fun _ ↦ A.Univ) Fin.elim0 x 0 ∈
        ((Finset.univ : Finset A.Univ) : Set A.Univ)
      exact Finset.mem_coe.2 (Finset.mem_univ _)
    · right; left; intro x
      change Fin.snoc (α := fun _ ↦ A.Univ) Fin.elim0 x 0 ∈ (({r} : Finset A.Univ) : Set A.Univ) ↔
        (A.withColors ![{r}]).relMap (.col 0)
          (Fin.snoc (α := fun _ ↦ A.Univ) Fin.elim0 x ∘ ![0])
      rw [hx0 x, hcol x, Finset.coe_singleton]; rfl
    · right; right
      refine ⟨fun x hx ↦ ?_, (Fᶜ : Set A.Univ), fun x ↦ ?_, ?_⟩
      · have hxr : x = r := (hcol x).1 hx
        change ¬ Fin.snoc (α := fun _ ↦ A.Univ) Fin.elim0 x 0 ∈ (F : Set A.Univ)
        rw [hx0 x, hxr]; exact hrnotF
      · change Fin.snoc (α := fun _ ↦ A.Univ) Fin.elim0 x 0 ∈
            Fin.snoc (α := fun _ ↦ Set A.Univ) ![(F : Set A.Univ)] (Fᶜ : Set A.Univ) 1 ↔
          ¬ Fin.snoc (α := fun _ ↦ A.Univ) Fin.elim0 x 0 ∈
            Fin.snoc (α := fun _ ↦ Set A.Univ) ![(F : Set A.Univ)] (Fᶜ : Set A.Univ) 0
        rw [hx0 x, hY1, hX0]; rfl
      · change A.setPredMap (Sum.inl .bipart)
          (Fin.snoc (α := fun _ ↦ Set A.Univ) ![(F : Set A.Univ)] (Fᶜ : Set A.Univ) ∘ ![0, 1])
        rw [hXY]; exact (hB _ _).2 ⟨F, hFsides, rfl, rfl⟩

/-- Exact correctness of `bipartitiveOverlayWithLeaderTransduction Ω` on any
`(bipartVocab + Ω)`-structure `A` whose left `{BIPART}`-reduct is a weakly-bipartitive system `B`:
1. At least one output structure exists.
2. Every output `C` is isomorphic to the overlay of `A` (augmented with `SET := 𝒮_r`) and the
   weakly-partitive tree `(T, λ, <, repLeaf)` of `B.rootedWeaklyPartitive r` for some root
   `r : A.Univ`, valid sibling order `lt`, and valid leader map `lead`. -/
theorem bipartitiveOverlayWithLeader_spec {Ω : ExtVocab}
    (A : ExtStructure.{u} (bipartVocab.sum Ω))
    [hdec : DecidableEq A.Univ] (B : WeaklyBipartitiveSystem A.Univ)
    (hB : ∀ X Y : Set A.Univ, A.setPredMap (Sum.inl .bipart) ![X, Y] ↔
      ∃ F ∈ B.sides, (F : Set A.Univ) = X ∧ (Fᶜ : Set A.Univ) = Y) :
    (∃ C, (bipartitiveOverlayWithLeaderTransduction Ω).Relates A C) ∧
    (∀ C, (bipartitiveOverlayWithLeaderTransduction Ω).Relates A C →
      ∃ (r : A.Univ)
        (lt : (B.rootedWeaklyPartitive r).strongLaminar.Node →
          (B.rootedWeaklyPartitive r).strongLaminar.Node → Prop)
        (lead : (B.rootedWeaklyPartitive r).strongLaminar.Node → A.Univ),
        (B.rootedWeaklyPartitive r).IsValidPartitiveOrder lt ∧
        (∀ F : (B.rootedWeaklyPartitive r).strongLaminar.Node, lead F ∈ F.1) ∧
        (∀ u : A.Univ, lead ((B.rootedWeaklyPartitive r).strongLaminar.leafEmb u) = u) ∧
        Nonempty (ExtIso
          (((B.rootedWeaklyPartitive r).toExtStructure.overlay A
              (Function.Embedding.refl _)).overlay
            ((B.rootedWeaklyPartitive r).partitiveTreeWithLeaderStruct lt lead)
            (B.rootedWeaklyPartitive r).strongLaminar.leafEmb) C)) := by
  classical
  -- Helper: given any root `r : A.Univ`, the structure `A₁ r := (bipartToPartitiveInterp Ω).apply
  -- (A.withColors ![{r}])` satisfies the precondition of `partitiveOverlayWithLeader_spec` with
  -- `(B.rootedWeaklyPartitive r).mapEquiv (e₁ r)`.
  have hStep : ∀ (r : A.Univ),
      let A₁ := (bipartToPartitiveInterp Ω).apply (A.withColors ![{r}])
      let e₁ : A.Univ ≃ A₁.Univ := bp_subtypeTopEquiv (A.withColors ![{r}])
        (bipartToPartitiveInterp Ω) rfl
      let _ : DecidableEq A₁.Univ := e₁.symm.decidableEq
      let S₁ := (B.rootedWeaklyPartitive r).mapEquiv e₁
      ∀ X : Set A₁.Univ, A₁.setPredMap (Sum.inl .set) ![X] ↔
        ∃ F ∈ S₁.family, (F : Set A₁.Univ) = X := by
    intro r A₁ e₁ _ S₁ X
    change (rootedPartitiveSetFormula Ω).Realize (A.withColors ![{r}]) Fin.elim0
      (fun i ↦ Subtype.val '' (![X] i)) ↔ _
    have hV : (fun i : Fin 1 ↦ Subtype.val '' (![X] i)) = ![Subtype.val '' X] := by
      funext i; fin_cases i; rfl
    refine (bp_realize_congr_vec (A.withColors ![{r}]) (rootedPartitiveSetFormula Ω) rfl hV).trans
      ((realize_rootedPartitiveSetFormula A B hB r (Subtype.val '' X)).trans ?_)
    constructor
    · rintro ⟨G, hG, hGX⟩
      refine ⟨G.map e₁.toEmbedding,
        ((B.rootedWeaklyPartitive r).map_mem_mapEquiv_iff e₁ G).2 hG, ?_⟩
      ext x; simp only [Finset.coe_map, Set.mem_image, Finset.mem_coe, Equiv.coe_toEmbedding]
      constructor
      · rintro ⟨u, hu, hux⟩
        rcases (hGX ▸ Finset.mem_coe.2 hu : u ∈ Subtype.val '' X) with ⟨y, hy, hyu⟩
        exact (Subtype.ext (hyu.trans (congrArg Subtype.val hux))) ▸ hy
      · intro hx
        exact ⟨x.1, Finset.mem_coe.1 (hGX.symm ▸ ⟨x, hx, rfl⟩), rfl⟩
    · rintro ⟨F, hF, rfl⟩
      rcases ((B.rootedWeaklyPartitive r).mem_mapEquiv_iff e₁ F).1 hF with ⟨G, hG, rfl⟩
      refine ⟨G, hG, ?_⟩
      ext u; simp only [Finset.mem_coe, Finset.coe_map, Equiv.coe_toEmbedding]
      exact ⟨fun hu ↦ ⟨e₁ u, ⟨u, hu, rfl⟩, rfl⟩, fun ⟨_, ⟨v, hv, rfl⟩, huv⟩ ↦ huv ▸ hv⟩
  constructor
  · obtain ⟨r⟩ := B.nonempty_univ
    let A₁ := (bipartToPartitiveInterp Ω).apply (A.withColors ![{r}])
    let e₁ : A.Univ ≃ A₁.Univ := bp_subtypeTopEquiv (A.withColors ![{r}])
      (bipartToPartitiveInterp Ω) rfl
    let _ : DecidableEq A₁.Univ := e₁.symm.decidableEq
    let S₁ := (B.rootedWeaklyPartitive r).mapEquiv e₁
    rcases (partitiveOverlayWithLeader_spec A₁ S₁ (hStep r)).1 with ⟨C, hC⟩
    refine ⟨C, ?_⟩
    simp only [bipartitiveOverlayWithLeaderTransduction, MSOTransduction.relates_cons,
      AtomicTransduction.relates_colouring, AtomicTransduction.relates_filtering,
      AtomicTransduction.relates_interpretation]
    exact ⟨A.withColors ![{r}], ⟨![{r}], rfl⟩,
      A.withColors ![{r}], ⟨(models_filterRootSingleton_iff A {r}).2 ⟨r, rfl⟩, rfl⟩,
      A₁, rfl, hC⟩
  · intro C hrel
    simp only [bipartitiveOverlayWithLeaderTransduction, MSOTransduction.relates_cons,
      AtomicTransduction.relates_colouring, AtomicTransduction.relates_filtering,
      AtomicTransduction.relates_interpretation] at hrel
    rcases hrel with ⟨_, ⟨cs, rfl⟩, _, ⟨hfilt, rfl⟩, _, rfl, hC⟩
    have hcs_eq : ![cs 0] = cs := by funext i; fin_cases i; rfl
    have hfilt' : (filterRootSingletonSentence Ω).Models (A.withColors ![cs 0]) :=
      hcs_eq.symm ▸ hfilt
    rcases (models_filterRootSingleton_iff A (cs 0)).1 hfilt' with ⟨r, hrC⟩
    have hcs_r : cs = ![{r}] := by rw [← hcs_eq, hrC]
    subst hcs_r
    let A₁ := (bipartToPartitiveInterp Ω).apply (A.withColors ![{r}])
    let e₁ : A.Univ ≃ A₁.Univ := bp_subtypeTopEquiv (A.withColors ![{r}])
      (bipartToPartitiveInterp Ω) rfl
    let _ : DecidableEq A₁.Univ := e₁.symm.decidableEq
    let S := B.rootedWeaklyPartitive r
    let S₁ := S.mapEquiv e₁
    rcases (partitiveOverlayWithLeader_spec A₁ S₁ (hStep r)).2 C hC with
      ⟨lt₁, lead₁, hlt₁_valid, hlead₁_mem, hlead₁_leaf, ⟨eIso⟩⟩
    let nodeEquiv : S.strongLaminar.Node ≃ S₁.strongLaminar.Node := S.mapEquivNode e₁
    let lt : S.strongLaminar.Node → S.strongLaminar.Node → Prop :=
      fun x y ↦ lt₁ (nodeEquiv x) (nodeEquiv y)
    let lead : S.strongLaminar.Node → A.Univ := fun F ↦ e₁.symm (lead₁ (nodeEquiv F))
    have hleaf_comm : ∀ u : A.Univ,
        nodeEquiv (S.strongLaminar.leafEmb u) = S₁.strongLaminar.leafEmb (e₁ u) :=
      S.mapEquiv_leafEmb e₁
    have hlead_mem : ∀ F : S.strongLaminar.Node, lead F ∈ F.1 := fun F ↦ by
      have hm := hlead₁_mem (nodeEquiv F)
      rw [S.mapEquivNode_val e₁ F] at hm
      rcases Finset.mem_map.1 hm with ⟨u, huF, huEq⟩
      have : lead F = u := by dsimp [lead]; rw [← huEq]; exact e₁.symm_apply_apply u
      exact this ▸ huF
    have hlead_leaf : ∀ u : A.Univ, lead (S.strongLaminar.leafEmb u) = u := fun u ↦ by
      dsimp [lead]; rw [hleaf_comm u, hlead₁_leaf (e₁ u), e₁.symm_apply_apply]
    refine ⟨r, lt, lead, S.mapEquiv_isValidPartitiveOrder e₁ hlt₁_valid,
      hlead_mem, hlead_leaf, ⟨{
      toEquiv := nodeEquiv.trans eIso.toEquiv
      map_rel := fun R xs ↦ by
        refine (eIso.map_rel R (fun i ↦ nodeEquiv (xs i))).trans ?_
        cases R with
        | inl R =>
          cases R with
          | inl R => exact nomatch R
          | inr R =>
            cases R with
            | inl R => exact nomatch R
            | inr R =>
              change (∃ ys : Fin _ → A₁.Univ,
                  S₁.strongLaminar.leafEmb ∘ ys = (fun i ↦ nodeEquiv (xs i)) ∧
                  A.relMap (Sum.inr R) (fun i ↦ (ys i).1)) ↔
                (∃ ys : Fin _ → A.Univ, S.strongLaminar.leafEmb ∘ ys = xs ∧
                  A.relMap (Sum.inr R) ys)
              constructor
              · rintro ⟨ys, hys, hA⟩
                refine ⟨fun i ↦ (ys i).1, ?_, hA⟩
                funext i; apply nodeEquiv.injective
                exact (hleaf_comm (ys i).1).trans (congr_fun hys i)
              · rintro ⟨ys, hys, hA⟩
                refine ⟨fun i ↦ e₁ (ys i), ?_, hA⟩
                funext i; change S₁.strongLaminar.leafEmb (e₁ (ys i)) = nodeEquiv (xs i)
                rw [← hleaf_comm (ys i), ← congr_fun hys i]; rfl
        | inr R =>
          cases R with
          | desc => exact S.mapEquiv_desc_iff e₁ (xs 0) (xs 1)
          | isComplete =>
            exact ⟨fun ⟨hv, hc⟩ ↦ ⟨(S.mapEquiv_isInner_iff e₁ _).1 hv,
                (S.mapEquiv_isComplete_iff e₁ _ ((S.mapEquiv_isInner_iff e₁ _).1 hv)).1 hc⟩,
              fun ⟨hv, hc⟩ ↦ ⟨(S.mapEquiv_isInner_iff e₁ _).2 hv,
                (S.mapEquiv_isComplete_iff e₁ _ hv).2 hc⟩⟩
          | isLinear =>
            exact ⟨fun ⟨hv, hl⟩ ↦ ⟨(S.mapEquiv_isInner_iff e₁ _).1 hv,
                (S.mapEquiv_isLinear_iff e₁ _ ((S.mapEquiv_isInner_iff e₁ _).1 hv)).1 hl⟩,
              fun ⟨hv, hl⟩ ↦ ⟨(S.mapEquiv_isInner_iff e₁ _).2 hv,
                (S.mapEquiv_isLinear_iff e₁ _ hv).2 hl⟩⟩
          | isPrime =>
            exact ⟨fun ⟨hv, hp⟩ ↦ ⟨(S.mapEquiv_isInner_iff e₁ _).1 hv,
                (S.mapEquiv_isPrime_iff e₁ _ ((S.mapEquiv_isInner_iff e₁ _).1 hv)).1 hp⟩,
              fun ⟨hv, hp⟩ ↦ ⟨(S.mapEquiv_isInner_iff e₁ _).2 hv,
                (S.mapEquiv_isPrime_iff e₁ _ hv).2 hp⟩⟩
          | lt => rfl
          | repLeaf =>
            change nodeEquiv (xs 0) = S₁.strongLaminar.leafEmb (lead₁ (nodeEquiv (xs 1))) ↔ _
            have hrew : S₁.strongLaminar.leafEmb (lead₁ (nodeEquiv (xs 1))) =
                nodeEquiv (S.strongLaminar.leafEmb (lead (xs 1))) := by
              rw [hleaf_comm]; dsimp [lead]; rw [e₁.apply_symm_apply]
            rw [hrew]; exact nodeEquiv.injective.eq_iff
      map_setPred := fun P Xs ↦ by
        have himg : (fun i ↦ (nodeEquiv.trans eIso.toEquiv) '' Xs i) =
            (fun i ↦ eIso.toEquiv '' (nodeEquiv '' Xs i)) := by
          funext i; exact Set.image_comp eIso.toEquiv nodeEquiv (Xs i)
        have hstep : C.setPredMap P (fun i ↦ (nodeEquiv.trans eIso.toEquiv) '' Xs i) ↔
            C.setPredMap P (fun i ↦ eIso.toEquiv '' (nodeEquiv '' Xs i)) := by rw [himg]
        refine hstep.trans ((eIso.map_setPred P (fun i ↦ nodeEquiv '' Xs i)).trans ?_)
        cases P with
        | inr P => exact nomatch P
        | inl P =>
          have hbridge : ∀ (Q : Set (Fin _ → Set A.Univ)) (Q₁ : Set (Fin _ → Set A₁.Univ)),
              (∀ Ys : Fin _ → Set A₁.Univ, Ys ∈ Q₁ ↔ (fun i ↦ Subtype.val '' Ys i) ∈ Q) →
              ((∃ Ys : Fin _ → Set A₁.Univ,
                  (∀ i, S₁.strongLaminar.leafEmb '' Ys i = nodeEquiv '' Xs i) ∧ Ys ∈ Q₁) ↔
               (∃ Ys : Fin _ → Set A.Univ,
                  (∀ i, S.strongLaminar.leafEmb '' Ys i = Xs i) ∧ Ys ∈ Q)) := fun Q Q₁ hQ ↦ by
            constructor
            · rintro ⟨Ys, hYs, hA⟩
              refine ⟨fun i ↦ Subtype.val '' Ys i, fun i ↦ ?_, (hQ Ys).1 hA⟩
              apply Set.image_injective.2 nodeEquiv.injective
              rw [← hYs i]; ext N; constructor
              · rintro ⟨_, ⟨_, ⟨x, hx, rfl⟩, rfl⟩, rfl⟩
                exact ⟨x, hx, (hleaf_comm x.1).symm⟩
              · rintro ⟨x, hx, rfl⟩
                exact ⟨S.strongLaminar.leafEmb x.1, ⟨x.1, ⟨x, hx, rfl⟩, rfl⟩, hleaf_comm x.1⟩
            · rintro ⟨Ys, hYs, hA⟩
              refine ⟨fun i ↦ e₁ '' Ys i, fun i ↦ ?_, (hQ _).2 ?_⟩
              · rw [← hYs i]; ext N; constructor
                · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
                  exact ⟨S.strongLaminar.leafEmb u, ⟨u, hu, rfl⟩, hleaf_comm u⟩
                · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
                  exact ⟨e₁ u, ⟨u, hu, rfl⟩, (hleaf_comm u).symm⟩
              · have hval : (fun i ↦ Subtype.val '' (e₁ '' Ys i)) = Ys := by
                  funext i; ext u; constructor
                  · rintro ⟨_, ⟨v, hv, rfl⟩, hvu⟩; exact hvu ▸ hv
                  · intro hu; exact ⟨e₁ u, ⟨u, hu, rfl⟩, rfl⟩
                exact hval.symm ▸ hA
          have hrefl : ∀ {k : ℕ} (Q : (Fin k → Set A.Univ) → Prop) (Ys : Fin k → Set A.Univ),
              (∃ Zs : Fin k → Set A.Univ,
                (∀ i, Function.Embedding.refl A.Univ '' Zs i = Ys i) ∧ Q Zs) ↔ Q Ys :=
            fun Q Ys ↦ by
              constructor
              · rintro ⟨Zs, hZs, hQ⟩
                have : Zs = Ys := by funext i; simpa using hZs i
                exact this ▸ hQ
              · intro hQ; exact ⟨Ys, fun i ↦ by simp, hQ⟩
          cases P with
          | inl P =>
            cases P
            refine (hbridge {Ys | S.toExtStructure.setPredMap .set Ys}
              {Ys | A₁.setPredMap (Sum.inl .set) Ys} fun Ys ↦ ?_).trans ?_
            · simp only [Set.mem_ofPred_eq]
              have hY : Ys = ![Ys 0] := by funext i; fin_cases i; rfl
              have hval :
                  (fun i : Fin 1 ↦ Subtype.val '' (![Ys 0] i)) = ![Subtype.val '' Ys 0] := by
                funext i; fin_cases i; rfl
              rw [hY, hval]
              exact (hStep r (Ys 0)).trans (by
                constructor
                · rintro ⟨F, hF, hFY⟩
                  rcases (S.mem_mapEquiv_iff e₁ F).1 hF with ⟨G, hG, rfl⟩
                  refine ⟨G, hG, ?_⟩
                  rw [← hFY]; ext u; simp only [Finset.mem_coe, Finset.coe_map,
                    Equiv.coe_toEmbedding]
                  exact ⟨fun hu ↦ ⟨e₁ u, ⟨u, hu, rfl⟩, rfl⟩,
                    fun ⟨_, ⟨v, hv, rfl⟩, huv⟩ ↦ huv ▸ hv⟩
                · rintro ⟨G, hG, hGY⟩
                  dsimp only [Matrix.cons_val_zero] at hGY
                  refine ⟨G.map e₁.toEmbedding, (S.map_mem_mapEquiv_iff e₁ G).2 hG, ?_⟩
                  ext x; simp only [Finset.coe_map, Set.mem_image, Finset.mem_coe,
                    Equiv.coe_toEmbedding]
                  constructor
                  · rintro ⟨u, hu, hux⟩
                    rcases (hGY ▸ Finset.mem_coe.2 hu : u ∈ Subtype.val '' Ys 0) with ⟨y, hy, hyu⟩
                    exact (Subtype.ext (hyu.trans (congrArg Subtype.val hux))) ▸ hy
                  · intro hx; exact ⟨x.1, Finset.mem_coe.1 (hGY.symm ▸ ⟨x, hx, rfl⟩), rfl⟩)
            · exact exists_congr fun Ys ↦ and_congr_right fun _ ↦ (hrefl _ Ys).symm
          | inr P =>
            refine hbridge {Ys | A.setPredMap P Ys}
              {Ys | A₁.setPredMap (Sum.inr P) Ys} fun Ys ↦ ?_
            cases P with
            | inl P => cases P; rfl
            | inr P => rfl }⟩⟩

/-! ### Specialization to `{BIPART}` → `partitiveTreeVocab` -/

private def addEmptyInterpBP : MSOInterpretation bipartVocab (bipartVocab.sum emptyVocab) where
  domain := .top
  relFormula
    | Sum.inl R => nomatch R
    | Sum.inr R => nomatch R
  setPredFormula
    | Sum.inl .bipart => .setPred .bipart _root_.id
    | Sum.inr P => nomatch P

private def projectToPartitiveTreeInterpBP :
    MSOInterpretation
      ((setVocab.sum (bipartVocab.sum emptyVocab)).sum partitiveTreeLeaderVocab)
      partitiveTreeVocab where
  domain := .top
  relFormula
    | .desc => .rel (Sum.inr .desc) _root_.id
    | .isComplete => .rel (Sum.inr .isComplete) _root_.id
    | .isLinear => .rel (Sum.inr .isLinear) _root_.id
    | .isPrime => .rel (Sum.inr .isPrime) _root_.id
    | .lt => .rel (Sum.inr .lt) _root_.id
  setPredFormula P := nomatch P

/-- Non-deterministic `MSO`-transduction from `{BIPART}` to
`{desc, isComplete, isLinear, isPrime, lt}` mapping any finite weakly-bipartitive system `(U, ℬ)`
to its weakly-partitive tree `(T, λ, <)` (`\label{cor:biPartitive}`, `main.tex:220-222`). -/
def bipartitiveTransduction : MSOTransduction bipartVocab partitiveTreeVocab :=
  (MSOTransduction.single (.interpretation addEmptyInterpBP)).comp
    ((bipartitiveOverlayWithLeaderTransduction emptyVocab).comp
      (.single (.interpretation projectToPartitiveTreeInterpBP)))

/-- **Corollary** (`\label{cor:biPartitive}`, `main.tex:220-222`):
there exists an `MSO`-transduction `bipartitiveTransduction` (using no counting quantifiers) such
that for every finite weakly-bipartitive system of bipartitions `(U, ℬ)`,
`bipartitiveTransduction(U, ℬ)` is nonempty and every output is isomorphic to the weakly-partitive
tree `(T, λ, <)` of `ℬ.rootedWeaklyPartitive r` for some root `r : U` and valid sibling ordering
`<` (which completely recovers `ℬ` via `WeaklyBipartitiveSystem.mem_sides_iff_of_tree`). -/
theorem cor_biPartitive {U : Type u} [Fintype U] [DecidableEq U]
    (B : WeaklyBipartitiveSystem U) :
    (∃ C, bipartitiveTransduction.Relates B.toExtStructure C) ∧
    (∀ C, bipartitiveTransduction.Relates B.toExtStructure C →
      ∃ (r : U)
        (lt : (B.rootedWeaklyPartitive r).strongLaminar.Node →
          (B.rootedWeaklyPartitive r).strongLaminar.Node → Prop),
        (B.rootedWeaklyPartitive r).IsValidPartitiveOrder lt ∧
        Nonempty (ExtIso ((B.rootedWeaklyPartitive r).partitiveTreeStruct lt) C)) := by
  classical
  let A' := addEmptyInterpBP.apply B.toExtStructure
  let eA : U ≃ A'.Univ := bp_subtypeTopEquiv B.toExtStructure addEmptyInterpBP rfl
  let _ : DecidableEq A'.Univ := eA.symm.decidableEq
  let B' : WeaklyBipartitiveSystem A'.Univ :=
    { sides := B.sides.map (bp_finsetMapEmb eA)
      nontrivial_card := (Fintype.card_congr eA).symm ▸ B.nontrivial_card
      nonempty_of_mem := fun hF ↦ by
        rcases Finset.mem_map.1 hF with ⟨G, hG, rfl⟩
        rcases B.nonempty_of_mem hG with ⟨u, hu⟩
        rw [bp_finsetMapEmb_apply]
        exact ⟨eA u, Finset.mem_map.2 ⟨u, hu, rfl⟩⟩
      ne_univ_of_mem := fun hF hU ↦ by
        rcases Finset.mem_map.1 hF with ⟨G, hG, hGU⟩
        rw [bp_finsetMapEmb_apply] at hGU
        apply B.ne_univ_of_mem hG
        ext u; simp only [Finset.mem_univ, iff_true]
        have hm : eA u ∈ G.map eA.toEmbedding := hGU.symm ▸ hU.symm ▸ Finset.mem_univ (eA u)
        simpa using hm
      compl_mem := fun hF ↦ by
        rcases Finset.mem_map.1 hF with ⟨G, hG, rfl⟩
        refine Finset.mem_map.2 ⟨Gᶜ, B.compl_mem hG, ?_⟩
        rw [bp_finsetMapEmb_apply, bp_finsetMapEmb_apply]
        ext x; simp only [Finset.mem_map, Finset.mem_compl, Equiv.coe_toEmbedding]
        exact ⟨fun ⟨u, huG, hux⟩ ⟨v, hvG, hvx⟩ ↦ huG ((eA.injective (hvx.trans hux.symm)) ▸ hvG),
          fun h ↦ ⟨eA.symm x, fun hG' ↦ h ⟨eA.symm x, hG', eA.apply_symm_apply x⟩,
            eA.apply_symm_apply x⟩⟩
      singleton_mem := fun x ↦ by
        refine Finset.mem_map.2 ⟨{eA.symm x}, B.singleton_mem _, ?_⟩
        rw [bp_finsetMapEmb_apply]
        ext y; simp only [Finset.mem_map, Finset.mem_singleton, Equiv.coe_toEmbedding,
          exists_eq_left]
        exact ⟨fun h ↦ h ▸ eA.apply_symm_apply x, fun h ↦ h.symm ▸ (eA.apply_symm_apply x).symm⟩
      inter_mem := fun hF₁ hF₂ hcr ↦ by
        rcases Finset.mem_map.1 hF₁ with ⟨G₁, hG₁, rfl⟩
        rcases Finset.mem_map.1 hF₂ with ⟨G₂, hG₂, rfl⟩
        rw [bp_finsetMapEmb_apply, bp_finsetMapEmb_apply] at hcr ⊢
        have hcrG : Finset.Crosses G₁ G₂ := by
          rw [Finset.crosses_def] at hcr ⊢
          rcases hcr with ⟨⟨x1, hx1a, hx1b⟩, ⟨x2, hx2a, hx2b⟩, ⟨x3, hx3a, hx3b⟩, ⟨x4, hx4a, hx4b⟩⟩
          exact ⟨⟨eA.symm x1, by simpa using hx1a, by simpa using hx1b⟩,
            ⟨eA.symm x2, by simpa using hx2a, fun h ↦ hx2b (by simpa using h)⟩,
            ⟨eA.symm x3, by simpa using hx3a, fun h ↦ hx3b (by simpa using h)⟩,
            ⟨eA.symm x4, fun h ↦ hx4a (by simpa using h), fun h ↦ hx4b (by simpa using h)⟩⟩
        refine Finset.mem_map.2 ⟨G₁ ∩ G₂, B.inter_mem hG₁ hG₂ hcrG, ?_⟩
        rw [bp_finsetMapEmb_apply]; ext x; simp }
  have hB' : ∀ X Y : Set A'.Univ, A'.setPredMap (Sum.inl .bipart) ![X, Y] ↔
      ∃ F ∈ B'.sides, (F : Set A'.Univ) = X ∧ (Fᶜ : Set A'.Univ) = Y := by
    intro X Y
    change (∃ G ∈ B.sides, (G : Set U) = Subtype.val '' X ∧ (Gᶜ : Set U) = Subtype.val '' Y) ↔ _
    have hcoe : ∀ (G : Finset U) (Z : Set A'.Univ),
        (G : Set U) = Subtype.val '' Z ↔
          ((G.map eA.toEmbedding : Finset A'.Univ) : Set A'.Univ) = Z := fun G Z ↦ by
      constructor
      · intro hGZ; ext x; simp only [Finset.coe_map, Set.mem_image, Finset.mem_coe,
          Equiv.coe_toEmbedding]
        constructor
        · rintro ⟨u, hu, hux⟩
          rcases (hGZ ▸ Finset.mem_coe.2 hu : u ∈ Subtype.val '' Z) with ⟨y, hy, hyu⟩
          exact (Subtype.ext (hyu.trans (congrArg Subtype.val hux))) ▸ hy
        · intro hx; exact ⟨x.1, Finset.mem_coe.1 (hGZ.symm ▸ ⟨x, hx, rfl⟩), rfl⟩
      · intro hGZ; rw [← hGZ]; ext u; simp only [Finset.mem_coe, Finset.coe_map,
          Equiv.coe_toEmbedding]
        exact ⟨fun hu ↦ ⟨eA u, ⟨u, hu, rfl⟩, rfl⟩, fun ⟨_, ⟨v, hv, rfl⟩, huv⟩ ↦ huv ▸ hv⟩
    have hcompl_eq : ∀ G : Finset U, (Gᶜ).map eA.toEmbedding = (G.map eA.toEmbedding)ᶜ := fun G ↦ by
      ext x; simp only [Finset.mem_map, Finset.mem_compl, Equiv.coe_toEmbedding]
      exact ⟨fun ⟨u, hu, hux⟩ ⟨v, hv, hvx⟩ ↦ hu ((eA.injective (hvx.trans hux.symm)) ▸ hv),
        fun h ↦ ⟨eA.symm x, fun hm ↦ h ⟨eA.symm x, hm, eA.apply_symm_apply x⟩,
          eA.apply_symm_apply x⟩⟩
    constructor
    · rintro ⟨G, hG, hGX, hGY⟩
      refine ⟨G.map eA.toEmbedding, Finset.mem_map.2 ⟨G, hG, rfl⟩, (hcoe G X).1 hGX, ?_⟩
      rw [← Finset.coe_compl, ← hcompl_eq G]
      exact (hcoe Gᶜ Y).1 (by rw [Finset.coe_compl]; exact hGY)
    · rintro ⟨F, hF, hFX, hFY⟩
      rcases Finset.mem_map.1 hF with ⟨G, hG, rfl⟩
      rw [bp_finsetMapEmb_apply] at hFX hFY
      refine ⟨G, hG, (hcoe G X).2 hFX, ?_⟩
      rw [← Finset.coe_compl]
      exact (hcoe Gᶜ Y).2 (by rw [hcompl_eq G, Finset.coe_compl]; exact hFY)
  have hspec := bipartitiveOverlayWithLeader_spec A' B' hB'
  constructor
  · rcases hspec.1 with ⟨B₁, hB₁⟩
    refine ⟨projectToPartitiveTreeInterpBP.apply B₁, ?_⟩
    rw [bipartitiveTransduction, MSOTransduction.relates_comp]
    refine ⟨A', (MSOTransduction.relates_single _ _ _).2
      ((AtomicTransduction.relates_interpretation _ _ _).2 rfl), ?_⟩
    rw [MSOTransduction.relates_comp]
    exact ⟨B₁, hB₁, (MSOTransduction.relates_single _ _ _).2
      ((AtomicTransduction.relates_interpretation _ _ _).2 rfl)⟩
  · intro C hrel
    rw [bipartitiveTransduction, MSOTransduction.relates_comp] at hrel
    rcases hrel with ⟨A₁, hA₁, hrest⟩
    simp only [MSOTransduction.relates_single, AtomicTransduction.relates_interpretation] at hA₁
    subst hA₁
    rw [MSOTransduction.relates_comp] at hrest
    rcases hrest with ⟨B₁, hB₁, hC⟩
    simp only [MSOTransduction.relates_single, AtomicTransduction.relates_interpretation] at hC
    subst hC
    rcases hspec.2 B₁ hB₁ with ⟨r', lt', lead', hlt'_valid, _, _, ⟨eIso⟩⟩
    obtain ⟨r, rfl⟩ := eA.surjective r'
    have hEqSys : B'.rootedWeaklyPartitive (eA r) = (B.rootedWeaklyPartitive r).mapEquiv eA := by
      cases h1 : B'.rootedWeaklyPartitive (eA r)
      cases h2 : (B.rootedWeaklyPartitive r).mapEquiv eA
      congr 1
      have hfam : (B'.rootedWeaklyPartitive (eA r)).family =
          ((B.rootedWeaklyPartitive r).mapEquiv eA).family := by
        ext F
        rw [B'.mem_rootedWeaklyPartitive_iff (eA r),
          (B.rootedWeaklyPartitive r).mem_mapEquiv_iff eA]
        constructor
        · rintro (rfl | rfl | ⟨hFs, hrF⟩)
          · refine ⟨Finset.univ, (B.rootedWeaklyPartitive r).univ_mem, ?_⟩
            ext x; simp only [Finset.mem_map, Finset.mem_univ, Equiv.coe_toEmbedding, true_and,
              iff_true]; exact ⟨eA.symm x, eA.apply_symm_apply x⟩
          · refine ⟨{r}, (B.rootedWeaklyPartitive r).singleton_mem r, by simp⟩
          · rcases Finset.mem_map.1 hFs with ⟨G, hG, rfl⟩
            rw [bp_finsetMapEmb_apply] at hrF ⊢
            refine ⟨G, (B.mem_rootedWeaklyPartitive_iff r G).2 (Or.inr (Or.inr ⟨hG, fun hrG ↦
              hrF (Finset.mem_map.2 ⟨r, hrG, rfl⟩)⟩)), rfl⟩
        · rintro ⟨G, hG, rfl⟩
          rcases (B.mem_rootedWeaklyPartitive_iff r G).1 hG with rfl | rfl | ⟨hGs, hrG⟩
          · left; ext x; simp only [Finset.mem_map, Finset.mem_univ, Equiv.coe_toEmbedding,
              true_and, iff_true]; exact ⟨eA.symm x, eA.apply_symm_apply x⟩
          · right; left; simp
          · right; right
            refine ⟨Finset.mem_map.2 ⟨G, hGs, rfl⟩, fun hm ↦ ?_⟩
            rcases Finset.mem_map.1 hm with ⟨u, huG, hur⟩
            exact hrG ((eA.injective hur) ▸ huG)
      simpa [h1, h2] using hfam
    let S := B.rootedWeaklyPartitive r
    let S' := S.mapEquiv eA
    generalize hSysEq : B'.rootedWeaklyPartitive (eA r) = S_cur at lt' lead' hlt'_valid eIso
    have hScur : S_cur = S' := hSysEq.symm.trans hEqSys
    subst hScur
    let nodeEquiv : S.strongLaminar.Node ≃ S'.strongLaminar.Node := S.mapEquivNode eA
    let lt : S.strongLaminar.Node → S.strongLaminar.Node → Prop :=
      fun x y ↦ lt' (nodeEquiv x) (nodeEquiv y)
    let eTop := bp_subtypeTopEquiv B₁ projectToPartitiveTreeInterpBP rfl
    refine ⟨r, lt, S.mapEquiv_isValidPartitiveOrder eA hlt'_valid, ⟨{
      toEquiv := (nodeEquiv.trans eIso.toEquiv).trans eTop
      map_rel := fun R xs ↦ by
        cases R with
        | desc =>
          exact (eIso.map_rel (Sum.inr .desc) (fun i ↦ nodeEquiv (xs i))).trans
            (S.mapEquiv_desc_iff eA (xs 0) (xs 1))
        | isComplete =>
          refine (eIso.map_rel (Sum.inr .isComplete) (fun i ↦ nodeEquiv (xs i))).trans ?_
          exact ⟨fun ⟨hv, hc⟩ ↦ ⟨(S.mapEquiv_isInner_iff eA _).1 hv,
              (S.mapEquiv_isComplete_iff eA _ ((S.mapEquiv_isInner_iff eA _).1 hv)).1 hc⟩,
            fun ⟨hv, hc⟩ ↦ ⟨(S.mapEquiv_isInner_iff eA _).2 hv,
              (S.mapEquiv_isComplete_iff eA _ hv).2 hc⟩⟩
        | isLinear =>
          refine (eIso.map_rel (Sum.inr .isLinear) (fun i ↦ nodeEquiv (xs i))).trans ?_
          exact ⟨fun ⟨hv, hl⟩ ↦ ⟨(S.mapEquiv_isInner_iff eA _).1 hv,
              (S.mapEquiv_isLinear_iff eA _ ((S.mapEquiv_isInner_iff eA _).1 hv)).1 hl⟩,
            fun ⟨hv, hl⟩ ↦ ⟨(S.mapEquiv_isInner_iff eA _).2 hv,
              (S.mapEquiv_isLinear_iff eA _ hv).2 hl⟩⟩
        | isPrime =>
          refine (eIso.map_rel (Sum.inr .isPrime) (fun i ↦ nodeEquiv (xs i))).trans ?_
          exact ⟨fun ⟨hv, hp⟩ ↦ ⟨(S.mapEquiv_isInner_iff eA _).1 hv,
              (S.mapEquiv_isPrime_iff eA _ ((S.mapEquiv_isInner_iff eA _).1 hv)).1 hp⟩,
            fun ⟨hv, hp⟩ ↦ ⟨(S.mapEquiv_isInner_iff eA _).2 hv,
              (S.mapEquiv_isPrime_iff eA _ hv).2 hp⟩⟩
        | lt => exact eIso.map_rel (Sum.inr .lt) (fun i ↦ nodeEquiv (xs i))
      map_setPred := fun P _ ↦ nomatch P }⟩⟩

end Papers.arxiv_2512_02617

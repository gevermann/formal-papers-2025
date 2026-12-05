module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiangshuai Dong, Tingzeng Wu, HongJian Lai,
   "Hook immanantal equalities for linear combination matrices of (di)graphs and their
   applications", arXiv:2508.17743v1, https://arxiv.org/abs/2508.17743v1. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.DirectedPathCycle
public import Papers.arxiv_2508_17743.GraphMatrices
public import Mathlib.GroupTheory.Perm.Cycle.Concrete

/-!
# Directed Cycles, Permutation Cycle Correspondence, and Arc-Deletion Sums

This module develops the bundled directed-cycle quotient type `DirectedCycle` on top of
`Cycle V`, its vertex-set, length, permutation, and arc APIs, its bridge with list-based
`Digraph.IsDirectedCycle`, the canonical equivalence `directedCycleEquivPerm` with cyclic
permutations via `Equiv.Perm.isoCycle`, the summation identity
`sum_digraphPermCyclesThrough_eq_sum_directedCycles`, and the arc-deletion equivalence and
sum-splitting lemma `directedCycleDeleteArcEquiv` and
`sum_allDirectedCycles_through_eq_deleteArc_add`.

## Main declarations

- **Directed cycles (`DirectedCycle`)**: `DirectedCycle`, `DirectedCycle.ext`,
  `DirectedCycle.verts`, `DirectedCycle.length`, `DirectedCycle.card_verts_eq_length`,
  `DirectedCycle.two_le_length`, `DirectedCycle.toPerm`, `DirectedCycle.hasArc`,
  `DirectedCycle.hasArc_imp_adj`, `DirectedCycle.hasArc_imp_mem_verts_left`, and
  `DirectedCycle.hasArc_imp_mem_verts_right`.
- **List bridge**: `DirectedCycle.ofList` and `DirectedCycle.exists_list`.
- **Finite enumeration & permutation correspondence**: `allDirectedCycles`,
  `mem_allDirectedCycles`, `DirectedCycle.toPerm_support`, `DirectedCycle.toPerm_support_card`,
  `directedCycleEquivPerm`, `digraphPermCyclesThrough`, and
  `sum_digraphPermCyclesThrough_eq_sum_directedCycles`.
- **Arc deletion correspondence**: `directedCycleDeleteArcEquiv` and
  `sum_allDirectedCycles_through_eq_deleteArc_add`.

## Source correspondence

Corresponds to the consistently directed cycle collections $\mathcal{C}_{\overrightarrow{G}}(v)$
and $\mathcal{C}_{\overrightarrow{G}}(\overrightarrow{e})$ and their arc-deletion split in
Section 1 and Section 3 of `arXiv:2508.17743v1` under standard Lean axioms.

## Formalization Notes

None.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2508_17743

open Digraph

section DirectedCycleCore

variable {V : Type*}

/-- A consistently directed cycle of a digraph `D`, represented as a duplicate-free nontrivial
`Cycle V` whose cyclic consecutive pairs are arcs of `D`. -/
@[expose]
def DirectedCycle (D : Digraph V) : Type _ :=
  {s : Cycle V // s.Nodup ∧ s.Nontrivial ∧ s.Chain D.Adj}

namespace DirectedCycle

/-- Extensionality for `DirectedCycle`: equality is determined by the underlying `Cycle V`. -/
@[ext]
theorem ext {D : Digraph V} {C₁ C₂ : DirectedCycle D} (h : C₁.1 = C₂.1) : C₁ = C₂ :=
  Subtype.ext h

/-- Decidable equality on `DirectedCycle D` whenever `V` has decidable equality. -/
instance instDecidableEq {D : Digraph V} [DecidableEq V] : DecidableEq (DirectedCycle D) :=
  inferInstanceAs (DecidableEq {s : Cycle V // s.Nodup ∧ s.Nontrivial ∧ s.Chain D.Adj})

/-- Finiteness of `DirectedCycle D` whenever `V` is finite. -/
instance instFinite {D : Digraph V} [Finite V] : Finite (DirectedCycle D) := by
  classical
  cases nonempty_fintype V
  exact Finite.of_injective
    (fun C : DirectedCycle D ↦ (⟨C.1, C.2.1⟩ : {s : Cycle V // s.Nodup}))
    (fun _ _ h ↦ DirectedCycle.ext
      (congrArg (Subtype.val : {s : Cycle V // s.Nodup} → Cycle V) h))

/-- The underlying `Cycle V` of a directed cycle is duplicate-free. -/
theorem nodup {D : Digraph V} (C : DirectedCycle D) : C.1.Nodup := C.2.1

/-- The underlying `Cycle V` of a directed cycle is nontrivial. -/
theorem nontrivial {D : Digraph V} (C : DirectedCycle D) : C.1.Nontrivial := C.2.2.1

/-- Cyclic consecutive vertices of `C.1` are adjacent in `D`. -/
theorem chain {D : Digraph V} (C : DirectedCycle D) : C.1.Chain D.Adj := C.2.2.2

/-- The finite set of vertices lying on a directed cycle `C`. -/
def verts {D : Digraph V} [DecidableEq V] (C : DirectedCycle D) : Finset V :=
  C.1.toFinset

/-- Definitional unfolding of `DirectedCycle.verts`. -/
theorem verts_def {D : Digraph V} [DecidableEq V] (C : DirectedCycle D) :
    C.verts = C.1.toFinset := by rfl

/-- Membership in `C.verts` coincides with membership in the underlying `Cycle V`. -/
@[simp, grind =]
theorem mem_verts_iff {D : Digraph V} [DecidableEq V] {C : DirectedCycle D} {v : V} :
    v ∈ C.verts ↔ v ∈ C.1 := by
  obtain ⟨l, hl⟩ := (Quot.inductionOn C.1 fun l ↦ ⟨l, rfl⟩ : ∃ l : List V, (l : Cycle V) = C.1)
  rw [verts_def, ← hl, Cycle.coe_toFinset, List.mem_toFinset, Cycle.mem_coe_iff]

/-- The number of vertices (length) of a directed cycle `C`. -/
def length {D : Digraph V} (C : DirectedCycle D) : ℕ :=
  C.1.length

/-- Definitional unfolding of `DirectedCycle.length`. -/
theorem length_def {D : Digraph V} (C : DirectedCycle D) : C.length = C.1.length := by rfl

/-- The cardinality of `C.verts` equals `C.length`. -/
@[simp]
theorem card_verts_eq_length {D : Digraph V} [DecidableEq V] (C : DirectedCycle D) :
    C.verts.card = C.length := by
  obtain ⟨l, hl⟩ := (Quot.inductionOn C.1 fun l ↦ ⟨l, rfl⟩ : ∃ l : List V, (l : Cycle V) = C.1)
  have hlnd : l.Nodup := Cycle.nodup_coe_iff.mp (hl ▸ C.nodup)
  rw [verts_def, length_def, ← hl, Cycle.coe_toFinset, Cycle.length_coe,
    List.toFinset_card_of_nodup hlnd]

/-- Every directed cycle has length at least `2`. -/
theorem two_le_length {D : Digraph V} (C : DirectedCycle D) : 2 ≤ C.length :=
  Cycle.length_nontrivial C.nontrivial

/-- Every list representative of `C : DirectedCycle D` is a list-based `D.IsDirectedCycle`. -/
theorem exists_list {D : Digraph V} (C : DirectedCycle D) :
    ∃ l : List V, D.IsDirectedCycle l ∧ (l : Cycle V) = C.1 := by
  obtain ⟨l, hcoe⟩ := (Quot.inductionOn C.1 fun l ↦ ⟨l, rfl⟩ : ∃ l : List V, (l : Cycle V) = C.1)
  have hlen : 2 ≤ l.length := by simpa [length_def, ← hcoe] using C.two_le_length
  have hne : l ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hlnd : l.Nodup := Cycle.nodup_coe_iff.mp (hcoe ▸ C.nodup)
  have hch : (l : Cycle V).Chain D.Adj := hcoe ▸ C.chain
  cases l with
  | nil => exact (hne rfl).elim
  | cons a m =>
    have hch_ext : ((a :: m) ++ [a]).IsChain D.Adj := by
      simpa [Cycle.chain_coe_cons] using hch
    have happ := List.isChain_append.mp hch_ext
    have hclose : D.Adj ((a :: m).getLast hne) ((a :: m).head hne) := by
      have hlast : (a :: m).getLast hne ∈ (a :: m).getLast? :=
        List.getLast?_eq_some_getLast hne
      exact happ.2.2 _ hlast a rfl
    exact ⟨a :: m, ⟨hne, hlnd, happ.1, hclose⟩, hcoe⟩

/-- The cyclic permutation on `V` associated to a directed cycle `C`. -/
def toPerm {D : Digraph V} [DecidableEq V] (C : DirectedCycle D) : Equiv.Perm V :=
  C.1.formPerm C.2.1

/-- Definitional unfolding of `DirectedCycle.toPerm`. -/
theorem toPerm_def {D : Digraph V} [DecidableEq V] (C : DirectedCycle D) :
    C.toPerm = C.1.formPerm C.2.1 := by rfl

private theorem toPerm_eq_formPerm_of_coe {D : Digraph V} [DecidableEq V] {C : DirectedCycle D}
    {l : List V} (hlnd : l.Nodup) (hlc : (l : Cycle V) = C.1) :
    C.toPerm = l.formPerm := by
  rw [toPerm_def]
  exact ((by rintro s hs rfl; rfl :
    ∀ {s : Cycle V} (hs : s.Nodup), (l : Cycle V) = s → s.formPerm hs = l.formPerm)
    C.2.1 hlc).trans (Cycle.formPerm_coe l hlnd)

/-- The permutation `C.toPerm` is a single cycle. -/
theorem toPerm_isCycle {D : Digraph V} [DecidableEq V] (C : DirectedCycle D) :
    C.toPerm.IsCycle :=
  C.1.isCycle_formPerm C.nodup C.nontrivial

/-- `C.toPerm` maps vertices outside `C.verts` to themselves. -/
theorem toPerm_apply_of_notMem_verts {D : Digraph V} [DecidableEq V] (C : DirectedCycle D)
    {u : V} (hu : u ∉ C.verts) : C.toPerm u = u := by
  rw [toPerm_def]
  exact C.1.formPerm_eq_self_of_notMem C.nodup u (fun h ↦ hu (mem_verts_iff.mpr h))

/-- `C.toPerm` preserves membership in `C.verts`. -/
theorem toPerm_mem_verts_iff {D : Digraph V} [DecidableEq V] (C : DirectedCycle D) {u : V} :
    C.toPerm u ∈ C.verts ↔ u ∈ C.verts := by
  obtain ⟨l, hl, hlc⟩ := C.exists_list
  rw [mem_verts_iff, mem_verts_iff, toPerm_eq_formPerm_of_coe hl.nodup hlc, ← hlc,
    Cycle.mem_coe_iff, Cycle.mem_coe_iff, List.formPerm_mem_iff_mem]

/-- `C.toPerm` moves precisely the vertices in `C.verts`. -/
theorem toPerm_apply_ne_self_iff {D : Digraph V} [DecidableEq V] (C : DirectedCycle D) {u : V} :
    C.toPerm u ≠ u ↔ u ∈ C.verts := by
  obtain ⟨l, hl, hlc⟩ := C.exists_list
  have hlen : 2 ≤ l.length := by simpa [length_def, ← hlc] using C.two_le_length
  rw [toPerm_eq_formPerm_of_coe hl.nodup hlc, mem_verts_iff, ← hlc, Cycle.mem_coe_iff]
  exact ⟨List.mem_of_formPerm_apply_ne, fun hu ↦
    (List.formPerm_apply_mem_ne_self_iff l hl.nodup u hu).mpr hlen⟩

/-- `C.hasArc u v` holds when `(u, v)` is a directed arc traversed by `C`. -/
def hasArc {D : Digraph V} [DecidableEq V] (C : DirectedCycle D) (u v : V) : Prop :=
  u ∈ C.verts ∧ C.toPerm u = v

/-- Definitional unfolding of `DirectedCycle.hasArc`. -/
theorem hasArc_def {D : Digraph V} [DecidableEq V] (C : DirectedCycle D) (u v : V) :
    C.hasArc u v = (u ∈ C.verts ∧ C.toPerm u = v) := by rfl

/-- Characterization of `DirectedCycle.hasArc`. -/
@[simp, grind =]
theorem hasArc_iff {D : Digraph V} [DecidableEq V] {C : DirectedCycle D} {u v : V} :
    C.hasArc u v ↔ u ∈ C.verts ∧ C.toPerm u = v := by rfl

/-- Decidability of `C.hasArc u v` under `[DecidableEq V]`. -/
instance instDecidableHasArc {D : Digraph V} [DecidableEq V] (C : DirectedCycle D) (u v : V) :
    Decidable (C.hasArc u v) :=
  decidable_of_iff' (u ∈ C.verts ∧ C.toPerm u = v) hasArc_iff

/-- The tail of an arc of `C` belongs to `C.verts`. -/
theorem hasArc_imp_mem_verts_left {D : Digraph V} [DecidableEq V] {C : DirectedCycle D}
    {u v : V} (h : C.hasArc u v) : u ∈ C.verts := h.1

/-- The head of an arc of `C` belongs to `C.verts`. -/
theorem hasArc_imp_mem_verts_right {D : Digraph V} [DecidableEq V] {C : DirectedCycle D}
    {u v : V} (h : C.hasArc u v) : v ∈ C.verts :=
  h.2 ▸ C.toPerm_mem_verts_iff.mpr h.1

/-- Every arc traversed by `C` is a directed arc of `D`. -/
theorem hasArc_imp_adj {D : Digraph V} [DecidableEq V] {C : DirectedCycle D} {u v : V}
    (h : C.hasArc u v) : D.Adj u v := by
  obtain ⟨l, hl, hlc⟩ := C.exists_list
  have hu_l : u ∈ l := by
    have := h.1
    rwa [mem_verts_iff, ← hlc, Cycle.mem_coe_iff] at this
  have hperm : l.formPerm u = v := by
    rw [← toPerm_eq_formPerm_of_coe hl.nodup hlc]
    exact h.2
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hu_l
  have hstep := List.formPerm_apply_getElem l hl.nodup i hi
  rw [hperm] at hstep
  rw [hstep]
  by_cases hlt : i + 1 < l.length
  · have hmod : (i + 1) % l.length = i + 1 := Nat.mod_eq_of_lt hlt
    simp only [hmod]
    exact List.isChain_iff_getElem.mp hl.isChain i hlt
  · have hmod : (i + 1) % l.length = 0 := by
      rw [show i + 1 = l.length by omega, Nat.mod_self]
    simp only [hmod]
    have hlast : l[i]'hi = l.getLast hl.ne_nil := by
      rw [List.getLast_eq_getElem]; congr 1; omega
    have hhead : l[0]'(Nat.zero_lt_of_lt hi) = l.head hl.ne_nil :=
      (List.head_eq_getElem_zero hl.ne_nil).symm
    rw [hlast, hhead]
    exact hl.adj_getLast_head

/-- If every arc traversed by `C` satisfies a relation `R`, then `C.1.Chain R` holds. -/
theorem chain_of_hasArc {D : Digraph V} [DecidableEq V] (C : DirectedCycle D)
    {R : V → V → Prop} (hR : ∀ u v : V, C.hasArc u v → R u v) : C.1.Chain R := by
  obtain ⟨l, hl, hlc⟩ := C.exists_list
  rw [← hlc]
  cases l with
  | nil => exact (hl.ne_nil rfl).elim
  | cons hd tl =>
    rw [Cycle.chain_coe_cons]
    have hlen_pos : 0 < (hd :: tl).length := List.length_pos_iff.mpr hl.ne_nil
    refine List.isChain_iff_getElem.mpr fun i hi ↦ ?_
    have hi' : i < (hd :: tl).length := by simpa using hi
    have hu_verts : (hd :: tl)[i] ∈ C.verts := by
      rw [mem_verts_iff, ← hlc, Cycle.mem_coe_iff]
      exact List.getElem_mem hi'
    have hperm_step : C.toPerm (hd :: tl)[i] =
        (hd :: tl)[(i + 1) % (hd :: tl).length]'(Nat.mod_lt _ hlen_pos) := by
      rw [toPerm_eq_formPerm_of_coe hl.nodup hlc, List.formPerm_apply_getElem _ hl.nodup i hi']
    have ha_eq : (hd :: (tl ++ [hd]))[i]'(by omega) = (hd :: tl)[i] :=
      List.getElem_append_left hi'
    have hb_eq :
        (hd :: (tl ++ [hd]))[i + 1]'hi =
          (hd :: tl)[(i + 1) % (hd :: tl).length]'(Nat.mod_lt _ hlen_pos) := by
      by_cases hlt : i + 1 < (hd :: tl).length
      · have hleft : (hd :: (tl ++ [hd]))[i + 1]'hi = (hd :: tl)[i + 1]'hlt :=
          List.getElem_append_left hlt
        have hmod : (hd :: tl)[(i + 1) % (hd :: tl).length]'(Nat.mod_lt _ hlen_pos) =
            (hd :: tl)[i + 1]'hlt := by
          simp only [Nat.mod_eq_of_lt hlt]
        exact hleft.trans hmod.symm
      · have hlen_eq : i + 1 = (hd :: tl).length := by
          simp only [List.length_cons, List.length_append] at hi
          omega
        have hmod : (hd :: tl)[(i + 1) % (hd :: tl).length]'(Nat.mod_lt _ hlen_pos) = hd := by
          simp only [hlen_eq, Nat.mod_self, List.getElem_cons_zero]
        have hright : (hd :: (tl ++ [hd]))[i + 1]'hi = hd := by
          change ((hd :: tl) ++ [hd])[i + 1]'hi = hd
          simp only [hlen_eq, List.getElem_append_right le_rfl, Nat.sub_self,
            List.getElem_singleton]
        exact hright.trans hmod.symm
    rw [ha_eq, hb_eq]
    exact hR _ _ ⟨hu_verts, hperm_step⟩

/-- Construct a `DirectedCycle D` from a list-based `D.IsDirectedCycle` in a loopless digraph. -/
def ofList {D : Digraph V} {l : List V} (hl : D.IsDirectedCycle l) (hloop : D.IsLoopless) :
    DirectedCycle D :=
  ⟨(l : Cycle V), Cycle.nodup_coe_iff.mpr hl.nodup,
    (Cycle.nontrivial_coe_nodup_iff hl.nodup).mpr (hl.two_le_length_of_isLoopless hloop), by
      cases l with
      | nil => exact (hl.ne_nil rfl).elim
      | cons a m =>
        rw [Cycle.chain_coe_cons]
        change ((a :: m) ++ [a]).IsChain D.Adj
        rw [List.isChain_append]
        refine ⟨hl.isChain, List.isChain_singleton a, fun x hx y hy ↦ ?_⟩
        rw [List.getLast?_eq_some_getLast hl.ne_nil, Option.mem_def, Option.some.injEq] at hx
        rw [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
        rw [← hx, ← hy]
        exact hl.adj_getLast_head⟩

/-- The underlying `Cycle V` of `DirectedCycle.ofList hl hloop` is `(l : Cycle V)`. -/
@[simp]
theorem coe_ofList {D : Digraph V} {l : List V} (hl : D.IsDirectedCycle l)
    (hloop : D.IsLoopless) :
    (ofList hl hloop).1 = (l : Cycle V) := by rfl

/-- The vertex finset of `DirectedCycle.ofList hl hloop` is `l.toFinset`. -/
@[simp]
theorem verts_ofList {D : Digraph V} [DecidableEq V] {l : List V} (hl : D.IsDirectedCycle l)
    (hloop : D.IsLoopless) :
    (ofList hl hloop).verts = l.toFinset := by rfl

/-- The length of `DirectedCycle.ofList hl hloop` is `l.length`. -/
@[simp]
theorem length_ofList {D : Digraph V} {l : List V} (hl : D.IsDirectedCycle l)
    (hloop : D.IsLoopless) :
    (ofList hl hloop).length = l.length := by rfl

/-- The permutation associated to `DirectedCycle.ofList hl hloop` is `l.formPerm`. -/
@[simp]
theorem toPerm_ofList {D : Digraph V} [DecidableEq V] {l : List V} (hl : D.IsDirectedCycle l)
    (hloop : D.IsLoopless) :
    (ofList hl hloop).toPerm = l.formPerm := by rfl

end DirectedCycle

end DirectedCycleCore

section EnumerationAndPermEquiv

variable {V : Type*}

/-- The finite set of all directed cycles of a finite digraph `D`. -/
noncomputable def allDirectedCycles (D : Digraph V) [Fintype V] : Finset (DirectedCycle D) :=
  @Finset.univ _ (Fintype.ofFinite _)

/-- Definitional unfolding of `allDirectedCycles`. -/
theorem allDirectedCycles_def (D : Digraph V) [Fintype V] :
    allDirectedCycles D = @Finset.univ _ (Fintype.ofFinite _) := by rfl

/-- Every directed cycle of `D` belongs to `allDirectedCycles D`. -/
@[simp]
theorem mem_allDirectedCycles {D : Digraph V} [Fintype V] (C : DirectedCycle D) :
    C ∈ allDirectedCycles D :=
  @Finset.mem_univ _ (Fintype.ofFinite _) C

namespace DirectedCycle

/-- The support of `C.toPerm` equals `C.verts`. -/
@[simp]
theorem toPerm_support {D : Digraph V} [Fintype V] [DecidableEq V] (C : DirectedCycle D) :
    C.toPerm.support = C.verts :=
  Cycle.support_formPerm C.1 C.nodup C.nontrivial

/-- The cardinality of the support of `C.toPerm` equals `C.length`. -/
theorem toPerm_support_card {D : Digraph V} [Fintype V] [DecidableEq V] (C : DirectedCycle D) :
    C.toPerm.support.card = C.length := by
  rw [C.toPerm_support, C.card_verts_eq_length]

/-- The map `C ↦ C.toPerm` is injective on `DirectedCycle D`. -/
theorem toPerm_injective {D : Digraph V} [DecidableEq V] :
    Function.Injective (DirectedCycle.toPerm (D := D)) := by
  intro C₁ C₂ h
  rw [DirectedCycle.toPerm_def, DirectedCycle.toPerm_def, Cycle.formPerm_eq_formPerm_iff] at h
  rcases h with h | ⟨h₁, _⟩
  · exact DirectedCycle.ext h
  · exact ((C₁.nodup.nontrivial_iff.mp C₁.nontrivial) h₁).elim

end DirectedCycle

/-- Canonical equivalence between directed cycles `DirectedCycle D` and cyclic permutations whose
support arcs belong to `D`, built via `Equiv.Perm.isoCycle`. -/
def directedCycleEquivPerm (D : Digraph V) [Fintype V] [DecidableEq V] :
    DirectedCycle D ≃ {c : Equiv.Perm V // c.IsCycle ∧ ∀ x ∈ c.support, D.Adj x (c x)} where
  toFun C := ⟨C.toPerm, C.toPerm_isCycle, fun x hx ↦
    DirectedCycle.hasArc_imp_adj ⟨C.toPerm_support ▸ hx, rfl⟩⟩
  invFun c := ⟨c.1.toCycle c.2.1, Equiv.Perm.nodup_toCycle c.1 c.2.1,
    Equiv.Perm.nontrivial_toCycle c.1 c.2.1, by
      obtain ⟨x, hx, _⟩ := id c.2.1
      have hx_sup : x ∈ c.1.support := Equiv.Perm.mem_support.mpr hx
      have hlen : 2 ≤ (c.1.toList x).length :=
        Equiv.Perm.two_le_length_toList_iff_mem_support.mpr hx_sup
      have hne : c.1.toList x ≠ [] := List.ne_nil_of_length_pos (by omega)
      rw [Equiv.Perm.toCycle_eq_toList c.1 c.2.1 x hx, Cycle.chain_ne_nil D.Adj hne,
        List.isChain_cons]
      refine ⟨fun b hb ↦ ?_, ?_⟩
      · have hmem : (c.1.toList x).getLast hne ∈ c.1.support := by
          have hlast_mem : (c.1.toList x).getLast hne ∈ c.1.toList x := List.getLast_mem hne
          rw [Equiv.Perm.mem_toList_iff] at hlast_mem
          exact hlast_mem.1.mem_support_iff.mp hx_sup
        rw [List.head?_eq_some_head hne, Option.mem_def, Option.some.injEq] at hb
        have hlast_eq : (c.1.toList x).getLast hne = (c.1 ^ ((c.1.toList x).length - 1)) x := by
          rw [List.getLast_eq_getElem, Equiv.Perm.getElem_toList]
        have hhead_eq : (c.1.toList x).head hne = x := by
          rw [List.head_eq_getElem_zero, Equiv.Perm.getElem_toList, pow_zero, Equiv.Perm.coe_one,
            id_eq]
        have hcard_eq : (c.1.toList x).length = c.1.support.card := by
          rw [Equiv.Perm.length_toList, c.2.1.cycleOf_eq hx]
        have hnext : c.1 ((c.1.toList x).getLast hne) = (c.1.toList x).head hne := by
          rw [hlast_eq, hhead_eq, ← Equiv.Perm.mul_apply, ← pow_succ',
            show (c.1.toList x).length - 1 + 1 = c.1.support.card by omega, ← c.2.1.orderOf,
            pow_orderOf_eq_one, Equiv.Perm.coe_one, id_eq]
        rw [← hb, ← hnext]
        exact c.2.2 _ hmem
      · rw [List.isChain_iff_getElem]
        intro i hi
        rw [Equiv.Perm.getElem_toList c.1 x i (by omega),
          Equiv.Perm.getElem_toList c.1 x (i + 1) hi, pow_succ', Equiv.Perm.mul_apply]
        exact c.2.2 _ (Equiv.Perm.pow_apply_mem_support.mpr hx_sup)⟩
  left_inv C := by
    apply DirectedCycle.ext
    have hiso :
        (⟨C.toPerm, C.toPerm_isCycle⟩ : {f : Equiv.Perm V // f.IsCycle}) =
          Equiv.Perm.isoCycle.symm ⟨C.1, C.nodup, C.nontrivial⟩ := rfl
    have h := congrArg (fun x ↦ (Equiv.Perm.isoCycle x).1) hiso
    rw [Equiv.apply_symm_apply] at h
    exact h
  right_inv c := by
    apply Subtype.ext
    change (c.1.toCycle c.2.1).formPerm (Equiv.Perm.nodup_toCycle c.1 c.2.1) = c.1
    exact congrArg Subtype.val (Equiv.symm_apply_apply Equiv.Perm.isoCycle ⟨c.1, c.2.1⟩)

/-- The underlying permutation of `directedCycleEquivPerm D C` is `C.toPerm`. -/
@[simp]
theorem coe_directedCycleEquivPerm (D : Digraph V) [Fintype V] [DecidableEq V]
    (C : DirectedCycle D) :
    (directedCycleEquivPerm D C).1 = C.toPerm := by rfl

/-- The underlying cycle of `(directedCycleEquivPerm D).symm c` is `c.1.toCycle c.2.1`. -/
@[simp]
theorem coe_directedCycleEquivPerm_symm (D : Digraph V) [Fintype V] [DecidableEq V]
    (c : {c : Equiv.Perm V // c.IsCycle ∧ ∀ x ∈ c.support, D.Adj x (c x)}) :
    ((directedCycleEquivPerm D).symm c).1 = c.1.toCycle c.2.1 := by rfl

/-- The finite set of cyclic permutations of `V` moving `v` whose support arcs lie in `D`. -/
noncomputable def digraphPermCyclesThrough (D : Digraph V) [Fintype V] [DecidableEq V]
    (v : V) : Finset (Equiv.Perm V) :=
  @Finset.filter _
    (fun c : Equiv.Perm V ↦ c.IsCycle ∧ v ∈ c.support ∧ ∀ x ∈ c.support, D.Adj x (c x))
    (Classical.decPred _) Finset.univ

/-- Definitional unfolding of `digraphPermCyclesThrough`. -/
theorem digraphPermCyclesThrough_def (D : Digraph V) [Fintype V] [DecidableEq V] (v : V) :
    digraphPermCyclesThrough D v =
      @Finset.filter _
        (fun c : Equiv.Perm V ↦ c.IsCycle ∧ v ∈ c.support ∧ ∀ x ∈ c.support, D.Adj x (c x))
        (Classical.decPred _) Finset.univ := by rfl

/-- Membership characterization for `digraphPermCyclesThrough`. -/
@[simp, grind =]
theorem mem_digraphPermCyclesThrough_iff {D : Digraph V} [Fintype V] [DecidableEq V] {v : V}
    {c : Equiv.Perm V} :
    c ∈ digraphPermCyclesThrough D v ↔
      c.IsCycle ∧ v ∈ c.support ∧ ∀ x ∈ c.support, D.Adj x (c x) := by
  simp [digraphPermCyclesThrough_def]

/-- Summation over cyclic permutations through `v` supported on arcs of `D` equals summation over
`DirectedCycle D` through `v`. -/
theorem sum_digraphPermCyclesThrough_eq_sum_directedCycles (D : Digraph V) [Fintype V]
    [DecidableEq V] {M : Type*} [AddCommMonoid M] (v : V) (f : Finset V → ℕ → M) :
    ∑ c ∈ digraphPermCyclesThrough D v, f c.support c.support.card =
      ∑ C ∈ (allDirectedCycles D).filter (fun C ↦ v ∈ C.verts), f C.verts C.length := by
  symm
  refine Finset.sum_bij (fun C _ ↦ C.toPerm) ?_ ?_ ?_ ?_
  · intro C hC
    rw [Finset.mem_filter] at hC
    rw [mem_digraphPermCyclesThrough_iff]
    refine ⟨C.toPerm_isCycle, C.toPerm_support ▸ hC.2, fun x hx ↦ ?_⟩
    exact DirectedCycle.hasArc_imp_adj ⟨C.toPerm_support ▸ hx, rfl⟩
  · intro C₁ _ C₂ _ h
    exact DirectedCycle.toPerm_injective h
  · intro c hc
    rw [mem_digraphPermCyclesThrough_iff] at hc
    let C : DirectedCycle D := (directedCycleEquivPerm D).symm ⟨c, hc.1, hc.2.2⟩
    have hperm : C.toPerm = c := by
      have := congrArg Subtype.val
        ((directedCycleEquivPerm D).apply_symm_apply ⟨c, hc.1, hc.2.2⟩)
      simpa only [coe_directedCycleEquivPerm] using this
    refine ⟨C, Finset.mem_filter.mpr ⟨mem_allDirectedCycles C, ?_⟩, hperm⟩
    rw [← C.toPerm_support, hperm]
    exact hc.2.1
  · intro C _
    rw [C.toPerm_support, C.card_verts_eq_length]

end EnumerationAndPermEquiv

section DeleteArc

variable {V : Type*}

/-- Equivalence between directed cycles of `D.deleteArc v u` and directed cycles of `D` not
traversing `(v, u)`. -/
def directedCycleDeleteArcEquiv (D : Digraph V) [DecidableEq V] (v u : V) :
    DirectedCycle (D.deleteArc v u) ≃ {C : DirectedCycle D // ¬ C.hasArc v u} where
  toFun C :=
    ⟨⟨C.1, C.nodup, C.nontrivial, C.chain.imp (Digraph.deleteArc_le D v u)⟩, fun h ↦ by
      have hadj : (D.deleteArc v u).Adj v u :=
        DirectedCycle.hasArc_imp_adj (C := C) ⟨h.1, h.2⟩
      exact ((Digraph.deleteArc_adj D v u v u).mp hadj).2 ⟨rfl, rfl⟩⟩
  invFun C :=
    ⟨C.1.1, C.1.nodup, C.1.nontrivial, DirectedCycle.chain_of_hasArc C.1 fun a b hab ↦
      (Digraph.deleteArc_adj D v u a b).mpr
        ⟨DirectedCycle.hasArc_imp_adj hab, fun ⟨ha, hb⟩ ↦ by
          rw [ha, hb] at hab
          exact C.2 hab⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- `directedCycleDeleteArcEquiv D v u` preserves the underlying `Cycle V`. -/
@[simp]
theorem coe_directedCycleDeleteArcEquiv (D : Digraph V) [DecidableEq V] (v u : V)
    (C : DirectedCycle (D.deleteArc v u)) :
    (directedCycleDeleteArcEquiv D v u C).1.1 = C.1 := by rfl

/-- `(directedCycleDeleteArcEquiv D v u).symm` preserves the underlying `Cycle V`. -/
@[simp]
theorem coe_directedCycleDeleteArcEquiv_symm (D : Digraph V) [DecidableEq V] (v u : V)
    (C : {C : DirectedCycle D // ¬ C.hasArc v u}) :
    ((directedCycleDeleteArcEquiv D v u).symm C).1 = C.1.1 := by rfl

/-- `directedCycleDeleteArcEquiv D v u` preserves `.verts`. -/
@[simp]
theorem verts_directedCycleDeleteArcEquiv (D : Digraph V) [DecidableEq V] (v u : V)
    (C : DirectedCycle (D.deleteArc v u)) :
    (directedCycleDeleteArcEquiv D v u C).1.verts = C.verts := by rfl

/-- `(directedCycleDeleteArcEquiv D v u).symm` preserves `.verts`. -/
@[simp]
theorem verts_directedCycleDeleteArcEquiv_symm (D : Digraph V) [DecidableEq V] (v u : V)
    (C : {C : DirectedCycle D // ¬ C.hasArc v u}) :
    ((directedCycleDeleteArcEquiv D v u).symm C).verts = C.1.verts := by rfl

/-- `directedCycleDeleteArcEquiv D v u` preserves `.length`. -/
@[simp]
theorem length_directedCycleDeleteArcEquiv (D : Digraph V) [DecidableEq V] (v u : V)
    (C : DirectedCycle (D.deleteArc v u)) :
    (directedCycleDeleteArcEquiv D v u C).1.length = C.length := by rfl

/-- `(directedCycleDeleteArcEquiv D v u).symm` preserves `.length`. -/
@[simp]
theorem length_directedCycleDeleteArcEquiv_symm (D : Digraph V) [DecidableEq V] (v u : V)
    (C : {C : DirectedCycle D // ¬ C.hasArc v u}) :
    ((directedCycleDeleteArcEquiv D v u).symm C).length = C.1.length := by rfl

/-- `directedCycleDeleteArcEquiv D v u` preserves `.toPerm`. -/
@[simp]
theorem toPerm_directedCycleDeleteArcEquiv (D : Digraph V) [DecidableEq V] (v u : V)
    (C : DirectedCycle (D.deleteArc v u)) :
    (directedCycleDeleteArcEquiv D v u C).1.toPerm = C.toPerm := by rfl

/-- `(directedCycleDeleteArcEquiv D v u).symm` preserves `.toPerm`. -/
@[simp]
theorem toPerm_directedCycleDeleteArcEquiv_symm (D : Digraph V) [DecidableEq V] (v u : V)
    (C : {C : DirectedCycle D // ¬ C.hasArc v u}) :
    ((directedCycleDeleteArcEquiv D v u).symm C).toPerm = C.1.toPerm := by rfl

/-- Splitting a sum over directed cycles of `D` through `v` into directed cycles of
`D.deleteArc v u` through `v` plus directed cycles of `D` traversing the arc `(v, u)`. -/
theorem sum_allDirectedCycles_through_eq_deleteArc_add (D : Digraph V) [Fintype V]
    [DecidableEq V] {M : Type*} [AddCommMonoid M] (v u : V) (f : Finset V → ℕ → M) :
    ∑ C ∈ (allDirectedCycles D).filter (fun C ↦ v ∈ C.verts), f C.verts C.length =
      (∑ C ∈ (allDirectedCycles (D.deleteArc v u)).filter (fun C ↦ v ∈ C.verts),
        f C.verts C.length) +
      ∑ C ∈ (allDirectedCycles D).filter (fun C ↦ C.hasArc v u), f C.verts C.length := by
  have hsplit := Finset.sum_filter_add_sum_filter_not
    ((allDirectedCycles D).filter fun C ↦ v ∈ C.verts) (fun C ↦ C.hasArc v u)
    (fun C ↦ f C.verts C.length)
  have hpos :
      ((allDirectedCycles D).filter fun C ↦ v ∈ C.verts).filter (fun C ↦ C.hasArc v u) =
        (allDirectedCycles D).filter (fun C ↦ C.hasArc v u) := by
    ext C
    simp only [Finset.mem_filter, mem_allDirectedCycles, true_and, and_iff_right_iff_imp]
    exact DirectedCycle.hasArc_imp_mem_verts_left
  have hneg :
      ∑ C ∈ ((allDirectedCycles D).filter fun C ↦ v ∈ C.verts).filter
          (fun C ↦ ¬ C.hasArc v u), f C.verts C.length =
        ∑ C ∈ (allDirectedCycles (D.deleteArc v u)).filter (fun C ↦ v ∈ C.verts),
          f C.verts C.length := by
    symm
    refine Finset.sum_bij (fun C _ ↦ (directedCycleDeleteArcEquiv D v u C).1) ?_ ?_ ?_ ?_
    · intro C hC
      rw [Finset.mem_filter] at hC
      simp only [Finset.mem_filter, mem_allDirectedCycles, true_and,
        verts_directedCycleDeleteArcEquiv]
      exact ⟨hC.2, (directedCycleDeleteArcEquiv D v u C).2⟩
    · intro C₁ _ C₂ _ h
      exact (directedCycleDeleteArcEquiv D v u).injective (Subtype.ext h)
    · intro C hC
      simp only [Finset.mem_filter, mem_allDirectedCycles, true_and] at hC
      let C' := (directedCycleDeleteArcEquiv D v u).symm ⟨C, hC.2⟩
      refine ⟨C', Finset.mem_filter.mpr ⟨mem_allDirectedCycles C', ?_⟩, ?_⟩
      · simpa only [C', verts_directedCycleDeleteArcEquiv_symm] using hC.1
      · exact congrArg Subtype.val
          ((directedCycleDeleteArcEquiv D v u).apply_symm_apply ⟨C, hC.2⟩)
    · intro C _
      simp only [verts_directedCycleDeleteArcEquiv, length_directedCycleDeleteArcEquiv]
  rw [← hsplit, hpos, hneg, add_comm]

end DeleteArc

section Witnesses

/-- Positive non-vacuity witness on `Fin 3`: `Digraph.directedCycle 3` contains a directed cycle
of length `3` with arc `(0, 1)`. -/
theorem exists_directedCycle_directedCycle_fin3 :
    ∃ C : DirectedCycle (directedCycle 3), C.length = 3 ∧ C.hasArc 0 1 := by
  have hloop : (directedCycle 3).IsLoopless := fun v h ↦ by
    rw [directedCycle_adj] at h
    omega
  let C := DirectedCycle.ofList isDirectedCycle_directedCycle_fin3 hloop
  refine ⟨C, rfl, ?_⟩
  simp only [DirectedCycle.hasArc_iff, C, DirectedCycle.verts_ofList, List.mem_toFinset,
    List.mem_cons, Fin.isValue, true_or, true_and, DirectedCycle.toPerm_ofList]
  decide

/-- Negative non-tautology witness on `Fin 3`: the empty digraph `⊥` has no directed cycles. -/
theorem isEmpty_directedCycle_bot_fin3 : IsEmpty (DirectedCycle (⊥ : Digraph (Fin 3))) :=
  ⟨fun C ↦ by
    obtain ⟨l, hl, _⟩ := C.exists_list
    exact not_isDirectedCycle_bot_fin3 ⟨l, hl⟩⟩

end Witnesses

end Papers.arxiv_2508_17743

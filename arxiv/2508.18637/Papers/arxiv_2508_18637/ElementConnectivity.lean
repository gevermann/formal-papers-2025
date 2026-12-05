module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karthekeyan Chandrasekaran, Chandra
   Chekuri, Shubhang Kulkarni, "Hypergraph Splitting-Off via Element-Connectivity Preserving
   Reductions", arXiv:2508.18637, https://arxiv.org/abs/2508.18637. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Paths
public import Mathlib.Data.Finset.Card
public import TauCeti.Combinatorics.Network.MixedCapacity

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Order.Lattice.Nat
import Mathlib.Tactic.Linarith
import TauCeti.Combinatorics.Network.Acyclic
import TauCeti.Combinatorics.Network.Decomposition

/-!
# Element-Connectivity, Biset Cuts, and Element-Disjoint Paths (Lemma 1.1)

This module formalizes element-connectivity `κ'_{(G, T)}(u, v)` for undirected simple graphs with
a terminal set `T`, its biset characterization and strict submodularity, and both parts of
Lemma 1.1 (`lem:elem-basic` in `main.tex`): equivalence with the
maximum number of pairwise element-disjoint `(u, v)`-paths and with the maximum mixed-capacity
`u`–`v` flow.

## Main definitions

- `Papers.arxiv_2508_18637.IsElemCut`: element-cut `(X, F)` with `X ⊆ V \ T` and `F ⊆ E(G)`.
- `Papers.arxiv_2508_18637.elemConn`: element-connectivity `κ'_{(G, T)}(u, v)`.
- `Papers.arxiv_2508_18637.IsElemBiset`, `Papers.arxiv_2508_18637.elemBisetVal`:
  biset formulation `(A, A⁺)` of element-cuts and its symmetric submodular cut value.
- `Papers.arxiv_2508_18637.ElemDisjointWalks`,
  `Papers.arxiv_2508_18637.HasElemDisjointPaths`: pairwise element-disjoint `(u, v)`-paths.
- `Papers.arxiv_2508_18637.SimpleDirHom`, `Papers.arxiv_2508_18637.elemVertexCap`:
  bidirected arrow family and mixed vertex capacities for Lemma 1.1.

## Main results

- `Papers.arxiv_2508_18637.exists_isElemBiset_val_eq_elemConn`:
  element-connectivity equals minimum biset value.
- `Papers.arxiv_2508_18637.elemBisetVal_union_add_inter_add_one_le`:
  strict submodularity of `elemBisetVal` across a crossing/boundary edge `pq`.
- `Papers.arxiv_2508_18637.hasElemDisjointPaths_iff_le_elemConn`:
  Lemma 1.1 (part 1): there exist `k` pairwise element-disjoint simple `(u, v)`-paths iff
  `k ≤ κ'_{(G, T)}(u, v)`.
- `Papers.arxiv_2508_18637.elemConn_eq_max_mixedFlow`:
  Lemma 1.1 (part 2): `κ'_{(G, T)}(u, v)` equals the maximum value of a `u`–`v` flow with unit
  edge capacity, unit non-terminal vertex capacity, and degree capacity on terminals other than
  `u, v`.

## References

- K. Chandrasekaran, C. Chekuri, S. Kulkarni, *Hypergraph Splitting-Off via
  Element-Connectivity Preserving Reductions*, arXiv:2508.18637 (2025), Section 1.1,
  Lemma 1.1 (`lem:elem-basic`).
-/

public section

namespace Papers.arxiv_2508_18637

open Finset TauCeti

section ElementCuts

variable {V : Type*}

/-- A pair `(X, F)` of non-terminal vertices `X` and actual edges `F` of `G` is an
*`(u, v)`-element-cut* for terminal set `T` if every walk from `u` to `v` in `G` visits a vertex
of `X` or traverses an edge of `F`. -/
@[expose] def IsElemCut (G : SimpleGraph V) (T : Finset V) (u v : V)
    (X : Finset V) (F : Finset (Sym2 V)) : Prop :=
  Disjoint X T ∧ (∀ e ∈ F, e ∈ G.edgeSet) ∧
    ∀ p : G.Walk u v, (∃ x ∈ p.support, x ∈ X) ∨ (∃ e ∈ p.edges, e ∈ F)

theorem isElemCut_symm {G : SimpleGraph V} {T : Finset V} {u v : V}
    {X : Finset V} {F : Finset (Sym2 V)} (h : IsElemCut G T u v X F) :
    IsElemCut G T v u X F := by
  refine ⟨h.1, h.2.1, fun p ↦ ?_⟩
  rcases h.2.2 p.reverse with ⟨x, hx, hxX⟩ | ⟨e, he, heF⟩
  · left; exact ⟨x, by simpa [SimpleGraph.Walk.support_reverse] using hx, hxX⟩
  · right; exact ⟨e, by simpa [SimpleGraph.Walk.edges_reverse] using he, heF⟩

theorem isElemCut_mono {G₁ G₂ : SimpleGraph V} (hle : G₁ ≤ G₂) {T : Finset V} {u v : V}
    {X : Finset V} {F : Finset (Sym2 V)} (h : IsElemCut G₂ T u v X F) :
    ∃ F' : Finset (Sym2 V), F' ⊆ F ∧ IsElemCut G₁ T u v X F' := by
  classical
  let F' := F.filter fun e ↦ e ∈ G₁.edgeSet
  refine ⟨F', Finset.filter_subset _ _, h.1, fun e he ↦ (Finset.mem_filter.1 he).2, fun p ↦ ?_⟩
  rcases h.2.2 (p.mapLe hle) with ⟨x, hx, hxX⟩ | ⟨e, he, heF⟩
  · left; exact ⟨x, by simpa using hx, hxX⟩
  · right
    have hep : e ∈ p.edges := by simpa using he
    exact ⟨e, hep, Finset.mem_filter.2 ⟨heF, p.edges_subset_edgeSet hep⟩⟩

/-- Element-connectivity `κ'_{(G, T)}(u, v)`: the minimum number `#X + #F` of elements
(non-terminals `X` and edges `F`) whose deletion disconnects `u` and `v` in `G`. -/
noncomputable def elemConn (G : SimpleGraph V) (T : Finset V) (u v : V) : ℕ :=
  sInf { k : ℕ | ∃ X F, IsElemCut G T u v X F ∧ #X + #F = k }

theorem elemConn_le_of_isElemCut {G : SimpleGraph V} {T : Finset V} {u v : V}
    {X : Finset V} {F : Finset (Sym2 V)} (h : IsElemCut G T u v X F) :
    elemConn G T u v ≤ #X + #F :=
  Nat.sInf_le ⟨X, F, h, rfl⟩

theorem exists_isElemCut_card_eq_elemConn [Finite V] (G : SimpleGraph V) (T : Finset V)
    {u v : V} (huv : u ≠ v) :
    ∃ X F, IsElemCut G T u v X F ∧ #X + #F = elemConn G T u v := by
  classical
  let _ := Fintype.ofFinite V
  have hne : { k : ℕ | ∃ X F, IsElemCut G T u v X F ∧ #X + #F = k }.Nonempty := by
    refine ⟨#G.edgeFinset, ∅, G.edgeFinset,
      ⟨Finset.disjoint_empty_left T, fun e he ↦ G.mem_edgeFinset.1 he, fun p ↦ Or.inr ?_⟩,
      by simp⟩
    cases p with
    | nil => exact (huv rfl).elim
    | cons hadj _ =>
      exact ⟨s(_, _), List.mem_cons_self, G.mem_edgeFinset.2 hadj⟩
  exact Nat.sInf_mem hne

theorem elemConn_comm (G : SimpleGraph V) (T : Finset V) (u v : V) :
    elemConn G T u v = elemConn G T v u := by
  have hset : { k : ℕ | ∃ X F, IsElemCut G T u v X F ∧ #X + #F = k } =
      { k : ℕ | ∃ X F, IsElemCut G T v u X F ∧ #X + #F = k } := by
    ext k
    exact ⟨fun ⟨X, F, h, hk⟩ ↦ ⟨X, F, isElemCut_symm h, hk⟩,
      fun ⟨X, F, h, hk⟩ ↦ ⟨X, F, isElemCut_symm h, hk⟩⟩
  simp [elemConn, hset]

theorem elemConn_mono [Finite V] {G₁ G₂ : SimpleGraph V} (hle : G₁ ≤ G₂) (T : Finset V)
    {u v : V} (huv : u ≠ v) : elemConn G₁ T u v ≤ elemConn G₂ T u v := by
  obtain ⟨X, F, hcut, hcard⟩ := exists_isElemCut_card_eq_elemConn G₂ T huv
  obtain ⟨F', hF'sub, hcut'⟩ := isElemCut_mono hle hcut
  have hle' := elemConn_le_of_isElemCut hcut'
  have hfc := Finset.card_le_card hF'sub
  omega

private lemma elemConn_le_of_iso {A B : Type*} [Finite A]
    {H₁ : SimpleGraph A} {H₂ : SimpleGraph B}
    (φ : H₁ ≃g H₂) (S : Finset A) {x y : A} (hxy : x ≠ y) :
    elemConn H₂ (S.map φ.toEquiv.toEmbedding) (φ x) (φ y) ≤ elemConn H₁ S x y := by
  classical
  obtain ⟨X, F, hcut, hcard⟩ := exists_isElemCut_card_eq_elemConn H₁ S hxy
  let X' := X.map φ.toEquiv.toEmbedding
  let F' := F.map ⟨Sym2.map φ, Sym2.map.injective φ.injective⟩
  have hcut' : IsElemCut H₂ (S.map φ.toEquiv.toEmbedding) (φ x) (φ y) X' F' := by
    refine ⟨?_, ?_, fun p ↦ ?_⟩
    · rw [Finset.disjoint_left]
      intro w hwX hwS
      obtain ⟨a, haX, rfl⟩ := Finset.mem_map.1 hwX
      obtain ⟨b, hbS, hba⟩ := Finset.mem_map.1 hwS
      exact Finset.disjoint_left.1 hcut.1 haX (φ.injective hba ▸ hbS)
    · intro ed hed
      obtain ⟨ed₀, hed₀, rfl⟩ := Finset.mem_map.1 hed
      have hmem := hcut.2.1 ed₀ hed₀
      induction ed₀ using Sym2.ind with
      | _ a b => exact φ.map_rel_iff.2 hmem
    · let q : H₁.Walk x y :=
        (p.map φ.symm.toHom).copy (φ.symm_apply_apply x) (φ.symm_apply_apply y)
      rcases hcut.2.2 q with ⟨a, ha, haX⟩ | ⟨ed₀, hed₀, hed₀F⟩
      · left
        have ha' : a ∈ (p.map φ.symm.toHom).support := by simpa [q] using ha
        rw [SimpleGraph.Walk.support_map, List.mem_map] at ha'
        obtain ⟨w, hw, rfl⟩ := ha'
        exact ⟨w, hw, Finset.mem_map.2 ⟨φ.symm w, haX, φ.apply_symm_apply w⟩⟩
      · right
        have hed' : ed₀ ∈ (p.map φ.symm.toHom).edges := by simpa [q] using hed₀
        rw [SimpleGraph.Walk.edges_map, List.mem_map] at hed'
        obtain ⟨ed, hed, rfl⟩ := hed'
        refine ⟨ed, hed, Finset.mem_map.2 ⟨Sym2.map φ.symm ed, hed₀F, ?_⟩⟩
        change Sym2.map φ (Sym2.map φ.symm ed) = ed
        rw [Sym2.map_map]; simp
  have hle := elemConn_le_of_isElemCut hcut'
  simp only [X', F', Finset.card_map] at hle
  omega

theorem elemConn_congr_iso {W : Type*} [Finite V] [Finite W]
    {G₁ : SimpleGraph V} {G₂ : SimpleGraph W} (e : G₁ ≃g G₂) (T : Finset V)
    {u v : V} (huv : u ≠ v) :
    elemConn G₂ (T.map e.toEquiv.toEmbedding) (e u) (e v) = elemConn G₁ T u v := by
  refine le_antisymm (elemConn_le_of_iso e T huv) ?_
  have hT : (T.map e.toEquiv.toEmbedding).map e.symm.toEquiv.toEmbedding = T := by
    ext x
    simp only [Finset.mem_map, Equiv.coe_toEmbedding]
    constructor
    · rintro ⟨_, ⟨a, ha, rfl⟩, h⟩
      have : e.symm.toEquiv (e.toEquiv a) = a := e.symm_apply_apply a
      rw [this] at h
      exact h ▸ ha
    · intro hx
      exact ⟨e x, ⟨x, hx, rfl⟩, e.symm_apply_apply x⟩
  have := elemConn_le_of_iso e.symm (T.map e.toEquiv.toEmbedding) (e.injective.ne huv)
  rw [hT, e.symm_apply_apply, e.symm_apply_apply] at this
  exact this

end ElementCuts

/-! ### Biset Characterization and Strict Submodularity -/

section Bisets

variable {V : Type*}

/-- A *biset* for terminal set `T` is a pair `(A, A⁺)` of vertex subsets with `A ⊆ A⁺` and
boundary `A⁺ \ A` consisting exclusively of non-terminals (`Disjoint (A⁺ \ A) T`). -/
@[expose] def IsElemBiset [DecidableEq V] (T : Finset V) (A Aplus : Finset V) : Prop :=
  A ⊆ Aplus ∧ Disjoint (Aplus \ A) T

/-- The set of edges of `G` with one endpoint in `A` and the other outside `A⁺`. -/
noncomputable def elemBisetEdges [Fintype V] (G : SimpleGraph V) (A Aplus : Finset V) :
    Finset (Sym2 V) := by
  classical
  exact G.edgeFinset.filter fun e ↦ ∃ x ∈ A, ∃ y ∉ Aplus, e = s(x, y)

/-- The element-cut value `|A⁺ \ A| + |E_G(A, V \ A⁺)|` of a biset `(A, A⁺)`. -/
noncomputable def elemBisetVal [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (A Aplus : Finset V) : ℕ :=
  #(Aplus \ A) + #(elemBisetEdges G A Aplus)

theorem elemBisetVal_eq [Fintype V] [DecidableEq V] (G : SimpleGraph V) (A Aplus : Finset V) :
    elemBisetVal G A Aplus = #(Aplus \ A) + #(elemBisetEdges G A Aplus) := by
  rfl

theorem mem_elemBisetEdges_iff [Fintype V] {G : SimpleGraph V} {A Aplus : Finset V}
    {e : Sym2 V} :
    e ∈ elemBisetEdges G A Aplus ↔ e ∈ G.edgeSet ∧ ∃ x ∈ A, ∃ y ∉ Aplus, e = s(x, y) := by
  classical
  simp [elemBisetEdges, SimpleGraph.mem_edgeFinset]

theorem mem_elemBisetEdges_mk [Fintype V] {G : SimpleGraph V} {A Aplus : Finset V}
    {a b : V} (hab : G.Adj a b) :
    s(a, b) ∈ elemBisetEdges G A Aplus ↔ (a ∈ A ∧ b ∉ Aplus) ∨ (b ∈ A ∧ a ∉ Aplus) := by
  rw [mem_elemBisetEdges_iff]
  constructor
  · rintro ⟨_, x, hx, y, hy, heq⟩
    rcases Sym2.eq_iff.1 heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨hx, hy⟩
    · exact Or.inr ⟨hx, hy⟩
  · rintro (⟨ha, hb⟩ | ⟨hb, ha⟩)
    · exact ⟨hab, a, ha, b, hb, rfl⟩
    · exact ⟨hab, b, hb, a, ha, Sym2.eq_swap⟩

theorem isElemBiset_compl [Fintype V] [DecidableEq V] {T A Aplus : Finset V}
    (h : IsElemBiset T A Aplus) : IsElemBiset T Aplusᶜ Aᶜ := by
  have hsdiff : Aᶜ \ Aplusᶜ = Aplus \ A := by
    ext v; simp [Finset.mem_sdiff]; tauto
  exact ⟨Finset.compl_subset_compl.2 h.1, hsdiff ▸ h.2⟩

theorem elemBisetVal_compl [Fintype V] [DecidableEq V] (G : SimpleGraph V) (A Aplus : Finset V) :
    elemBisetVal G Aplusᶜ Aᶜ = elemBisetVal G A Aplus := by
  have hsdiff : Aᶜ \ Aplusᶜ = Aplus \ A := by
    ext v; simp [Finset.mem_sdiff]; tauto
  have hedges : elemBisetEdges G Aplusᶜ Aᶜ = elemBisetEdges G A Aplus := by
    ext e
    simp only [mem_elemBisetEdges_iff, Finset.mem_compl, not_not]
    constructor
    · rintro ⟨he, x, hx, y, hy, rfl⟩; exact ⟨he, y, hy, x, hx, Sym2.eq_swap⟩
    · rintro ⟨he, x, hx, y, hy, rfl⟩; exact ⟨he, y, hy, x, hx, Sym2.eq_swap⟩
  rw [elemBisetVal, elemBisetVal, hsdiff, hedges]

theorem isElemCut_of_isElemBiset [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {T A Aplus : Finset V} {u v : V} (hB : IsElemBiset T A Aplus) (hu : u ∈ A) (hv : v ∉ Aplus) :
    IsElemCut G T u v (Aplus \ A) (elemBisetEdges G A Aplus) := by
  refine ⟨hB.2, fun e he ↦ (mem_elemBisetEdges_iff.1 he).1, fun p ↦ ?_⟩
  by_contra h
  push Not at h
  rcases h with ⟨hX, hF⟩
  have hstay : ∀ {x y : V} (q : G.Walk x y),
      (∀ z ∈ q.support, z ∉ Aplus \ A) → (∀ e ∈ q.edges, e ∉ elemBisetEdges G A Aplus) →
      x ∈ A → y ∈ A := by
    intro x y q
    induction q with
    | nil => intro _ _ hx; exact hx
    | cons hadj q ih =>
      intro hqX hqF hx
      rename_i a b c
      have hbA : b ∈ A := by
        by_contra hb
        by_cases hbP : b ∈ Aplus
        · exact hqX b (by simp) (Finset.mem_sdiff.2 ⟨hbP, hb⟩)
        · exact hqF s(a, b) (by simp) ((mem_elemBisetEdges_mk hadj).2 (Or.inl ⟨hx, hbP⟩))
      exact ih (fun z hz ↦ hqX z (List.mem_cons_of_mem _ hz))
        (fun e he ↦ hqF e (List.mem_cons_of_mem _ he)) hbA
  exact hv (hB.1 (hstay p hX hF hu))

theorem elemConn_le_elemBisetVal [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {T A Aplus : Finset V} {u v : V} (hB : IsElemBiset T A Aplus) (hu : u ∈ A) (hv : v ∉ Aplus) :
    elemConn G T u v ≤ elemBisetVal G A Aplus :=
  elemConn_le_of_isElemCut (isElemCut_of_isElemBiset hB hu hv)

/-- Every element-cut induces a biset separating `u` from `v` with no larger cut value. -/
theorem exists_isElemBiset_val_eq_elemConn [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (T : Finset V) {u v : V} (huT : u ∈ T) (hvT : v ∈ T) (huv : u ≠ v) :
    ∃ A Aplus : Finset V, IsElemBiset T A Aplus ∧ u ∈ A ∧ v ∉ Aplus ∧
      elemBisetVal G A Aplus = elemConn G T u v := by
  classical
  obtain ⟨X, F, hcut, hcard⟩ := exists_isElemCut_card_eq_elemConn G T huv
  -- Let `A` be the vertices reachable from `u` in `G` avoiding `X` and `F`.
  let R (w : V) : Prop :=
    ∃ p : G.Walk u w, (∀ x ∈ p.support, x ∉ X) ∧ (∀ e ∈ p.edges, e ∉ F)
  let A : Finset V := Finset.univ.filter R
  let Aplus : Finset V := A ∪ X
  have huX : u ∉ X := Finset.disjoint_right.1 hcut.1 huT
  have hvX : v ∉ X := Finset.disjoint_right.1 hcut.1 hvT
  have huA : u ∈ A := by
    simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨SimpleGraph.Walk.nil, by simp [huX], by simp⟩
  have hvA : v ∉ A := by
    simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
    rintro ⟨p, hpX, hpF⟩
    rcases hcut.2.2 p with ⟨x, hx, hxX⟩ | ⟨e, he, heF⟩
    · exact hpX x hx hxX
    · exact hpF e he heF
  have hvP : v ∉ Aplus := by simp [Aplus, hvA, hvX]
  have hAX : Disjoint A X := by
    rw [Finset.disjoint_left]
    intro x hxA hxX
    obtain ⟨p, hpX, _⟩ := (Finset.mem_filter.1 hxA).2
    exact hpX x p.end_mem_support hxX
  have hsdiff : Aplus \ A = X := by
    ext x
    simp only [Aplus, Finset.mem_sdiff, Finset.mem_union]
    exact ⟨fun ⟨h, hn⟩ ↦ h.resolve_left hn, fun hx ↦ ⟨Or.inr hx, Finset.disjoint_right.1 hAX hx⟩⟩
  have hB : IsElemBiset T A Aplus := ⟨Finset.subset_union_left, hsdiff ▸ hcut.1⟩
  have hFsub : elemBisetEdges G A Aplus ⊆ F := by
    intro e he
    obtain ⟨heG, a, haA, b, hbP, rfl⟩ := mem_elemBisetEdges_iff.1 he
    by_contra hnotF
    obtain ⟨p, hpX, hpF⟩ := (Finset.mem_filter.1 haA).2
    have hbX : b ∉ X := fun h ↦ hbP (Finset.mem_union_right A h)
    have hadj : G.Adj a b := heG
    have hbA : b ∈ A := by
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨p.concat hadj, fun z hz ↦ ?_, fun ed hed ↦ ?_⟩
      · rw [SimpleGraph.Walk.support_concat, List.mem_append, List.mem_singleton] at hz
        exact hz.elim (hpX z) (fun h ↦ h ▸ hbX)
      · rw [SimpleGraph.Walk.edges_concat, List.concat_eq_append, List.mem_append,
          List.mem_singleton] at hed
        exact hed.elim (hpF ed) (fun h ↦ h ▸ hnotF)
    exact hbP (Finset.mem_union_left X hbA)
  have hval_le : elemBisetVal G A Aplus ≤ elemConn G T u v := by
    rw [elemBisetVal, hsdiff, ← hcard]
    exact add_le_add le_rfl (Finset.card_le_card hFsub)
  exact ⟨A, Aplus, hB, huA, hvP, le_antisymm hval_le (elemConn_le_elemBisetVal hB huA hvP)⟩

private lemma elemBisetEdges_card_eq_sum [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (A Aplus : Finset V) :
    #(elemBisetEdges G A Aplus) =
      ∑ e ∈ G.edgeFinset, @ite ℕ (e ∈ elemBisetEdges G A Aplus) (Classical.dec _) 1 0 := by
  classical
  have hfilt : elemBisetEdges G A Aplus =
      G.edgeFinset.filter (fun e ↦ e ∈ elemBisetEdges G A Aplus) := by
    ext e
    simp only [Finset.mem_filter, SimpleGraph.mem_edgeFinset, iff_and_self]
    exact fun he ↦ (mem_elemBisetEdges_iff.1 he).1
  conv_lhs => rw [hfilt]
  rw [Finset.card_eq_sum_ones, Finset.sum_filter]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [Subsingleton.elim (Classical.dec _) inferInstance]

private lemma elemBiset_edge_submod [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    {A Aplus B Bplus : Finset V} (hA : A ⊆ Aplus) (hB : B ⊆ Bplus)
    {e : Sym2 V} (he : e ∈ G.edgeSet) :
    (@ite ℕ (e ∈ elemBisetEdges G (A ∪ B) (Aplus ∪ Bplus)) (Classical.dec _) 1 0) +
      (@ite ℕ (e ∈ elemBisetEdges G (A ∩ B) (Aplus ∩ Bplus)) (Classical.dec _) 1 0) ≤
    (@ite ℕ (e ∈ elemBisetEdges G A Aplus) (Classical.dec _) 1 0) +
      (@ite ℕ (e ∈ elemBisetEdges G B Bplus) (Classical.dec _) 1 0) := by
  classical
  induction e using Sym2.ind with
  | _ x y =>
    have hxy : G.Adj x y := he
    simp only [mem_elemBisetEdges_mk hxy, Finset.mem_union, Finset.mem_inter]
    have hxA : x ∈ A → x ∈ Aplus := fun h ↦ hA h
    have hyA : y ∈ A → y ∈ Aplus := fun h ↦ hA h
    have hxB : x ∈ B → x ∈ Bplus := fun h ↦ hB h
    have hyB : y ∈ B → y ∈ Bplus := fun h ↦ hB h
    by_cases h1 : x ∈ A <;> by_cases h2 : x ∈ Aplus <;>
      by_cases h3 : y ∈ A <;> by_cases h4 : y ∈ Aplus <;>
      by_cases h5 : x ∈ B <;> by_cases h6 : x ∈ Bplus <;>
      by_cases h7 : y ∈ B <;> by_cases h8 : y ∈ Bplus <;>
      simp_all

/-- **Submodularity of `elemBisetVal`**, and **strict submodularity** (deficit `≥ 1`) when there
is an edge `pq` with `p ∈ A`, `q ∉ A⁺`, and `p, q ∈ B⁺ \ B`. -/
theorem elemBisetVal_union_add_inter_add_one_le [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    {A Aplus B Bplus : Finset V} (hA : A ⊆ Aplus) (hB : B ⊆ Bplus)
    {p q : V} (hpq : G.Adj p q) (hpA : p ∈ A) (hqA : q ∉ Aplus)
    (hpB : p ∈ Bplus \ B) (hqB : q ∈ Bplus \ B) :
    elemBisetVal G (A ∪ B) (Aplus ∪ Bplus) + elemBisetVal G (A ∩ B) (Aplus ∩ Bplus) + 1 ≤
      elemBisetVal G A Aplus + elemBisetVal G B Bplus := by
  classical
  -- Vertex term is exactly modular.
  have hU : A ∪ B ⊆ Aplus ∪ Bplus := Finset.union_subset_union hA hB
  have hI : A ∩ B ⊆ Aplus ∩ Bplus := Finset.inter_subset_inter hA hB
  have hvA := Finset.card_sdiff_add_card_eq_card hA
  have hvB := Finset.card_sdiff_add_card_eq_card hB
  have hvU := Finset.card_sdiff_add_card_eq_card hU
  have hvI := Finset.card_sdiff_add_card_eq_card hI
  have hcardP := Finset.card_union_add_card_inter Aplus Bplus
  have hcardS := Finset.card_union_add_card_inter A B
  have hverts : #((Aplus ∪ Bplus) \ (A ∪ B)) + #((Aplus ∩ Bplus) \ (A ∩ B)) =
      #(Aplus \ A) + #(Bplus \ B) := by omega
  -- Edge term has strict deficit 1 at `s(p, q)`.
  let f (e : Sym2 V) : ℕ :=
    (@ite ℕ (e ∈ elemBisetEdges G (A ∪ B) (Aplus ∪ Bplus)) (Classical.dec _) 1 0) +
      (@ite ℕ (e ∈ elemBisetEdges G (A ∩ B) (Aplus ∩ Bplus)) (Classical.dec _) 1 0)
  let g (e : Sym2 V) : ℕ :=
    (@ite ℕ (e ∈ elemBisetEdges G A Aplus) (Classical.dec _) 1 0) +
      (@ite ℕ (e ∈ elemBisetEdges G B Bplus) (Classical.dec _) 1 0)
  have hmem : s(p, q) ∈ G.edgeFinset := G.mem_edgeFinset.2 hpq
  have hle_all : ∀ e ∈ G.edgeFinset, f e ≤ g e :=
    fun e he ↦ elemBiset_edge_submod G hA hB (G.mem_edgeFinset.1 he)
  have hstrict : f s(p, q) + 1 ≤ g s(p, q) := by
    rcases Finset.mem_sdiff.1 hpB with ⟨hpBp, hpBn⟩
    rcases Finset.mem_sdiff.1 hqB with ⟨hqBp, hqBn⟩
    have hpAp : p ∈ Aplus := hA hpA
    have hqAn : q ∉ A := fun h ↦ hqA (hA h)
    simp only [f, g, mem_elemBisetEdges_mk hpq, Finset.mem_union, Finset.mem_inter,
      hpA, hqA, hpAp, hqAn, hpBp, hpBn, hqBp, hqBn]
    simp
  have hedges : #(elemBisetEdges G (A ∪ B) (Aplus ∪ Bplus)) +
      #(elemBisetEdges G (A ∩ B) (Aplus ∩ Bplus)) + 1 ≤
      #(elemBisetEdges G A Aplus) + #(elemBisetEdges G B Bplus) := by
    rw [elemBisetEdges_card_eq_sum, elemBisetEdges_card_eq_sum,
      elemBisetEdges_card_eq_sum, elemBisetEdges_card_eq_sum,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    change ∑ e ∈ G.edgeFinset, f e + 1 ≤ ∑ e ∈ G.edgeFinset, g e
    rw [← Finset.add_sum_erase _ f hmem, ← Finset.add_sum_erase _ g hmem]
    have hrest : ∑ e ∈ G.edgeFinset.erase s(p, q), f e ≤
        ∑ e ∈ G.edgeFinset.erase s(p, q), g e :=
      Finset.sum_le_sum fun e he ↦ hle_all e (Finset.mem_of_mem_erase he)
    omega
  rw [elemBisetVal, elemBisetVal, elemBisetVal, elemBisetVal]
  omega

end Bisets

/-! ### Lemma 1.1: Element-Disjoint Paths and Mixed-Capacity Max-Flow -/

section ElemMenger

variable {V : Type*}

/-- Two walks `p, q` from `u` to `v` are *element-disjoint* with respect to terminal set `T` if
they share no non-terminal vertex and no edge. -/
@[expose] def ElemDisjointWalks (G : SimpleGraph V) (T : Finset V) {u v : V}
    (p q : G.Walk u v) : Prop :=
  (∀ x : V, x ∈ p.support → x ∈ q.support → x ∈ T) ∧ p.edges.Disjoint q.edges

/-- There exist `k` pairwise element-disjoint simple `(u, v)`-paths in `(G, T)`. -/
@[expose] def HasElemDisjointPaths (G : SimpleGraph V) (T : Finset V) (u v : V) (k : ℕ) : Prop :=
  ∃ P : Fin k → G.Walk u v, (∀ i, (P i).IsPath) ∧
    Pairwise fun i j ↦ ElemDisjointWalks G T (P i) (P j)

/-- Bidirected arrow family of a simple graph `G`. -/
abbrev SimpleDirHom (G : SimpleGraph V) (x y : V) : Type _ :=
  PLift (G.Adj x y)

/-- Mixed vertex capacities for element-connectivity (Lemma 1.1): unit capacity on non-terminals
and degree capacity on terminals. -/
noncomputable def elemVertexCap [Fintype V] (G : SimpleGraph V) (T : Finset V) (v : V) : ℤ := by
  classical
  exact if v ∈ T then (G.degree v : ℤ) else 1

/-- Convert a simple-graph walk to a directed `ArrowWalk` on `SimpleDirHom G`. -/
private def walkToArrowWalk {G : SimpleGraph V} :
    ∀ {u v : V}, G.Walk u v → ArrowWalk (SimpleDirHom G) u v
  | u, _, .nil => ArrowWalk.nil u
  | u, _, .cons h q => ((ArrowWalk.nil u).cons ⟨h⟩).comp (walkToArrowWalk q)

private lemma vertices_walkToArrowWalk {G : SimpleGraph V} {u v : V} (p : G.Walk u v) :
    (walkToArrowWalk p).vertices = p.support := by
  induction p with
  | nil => simp [walkToArrowWalk, ArrowWalk.vertices]
  | cons h q ih =>
    simp only [walkToArrowWalk, SimpleGraph.Walk.support_cons, ArrowWalk.vertices_comp,
      ArrowWalk.vertices, Quiver.Path.vertices_cons, Quiver.Path.vertices_nil,
      List.concat_eq_append, List.nil_append, List.cons_append] at ih ⊢
    rw [ih]
    rfl

private lemma mem_edges_of_mem_arrows_walkToArrowWalk {G : SimpleGraph V} {u v : V}
    (p : G.Walk u v) {a : Σ x y, SimpleDirHom G x y} (ha : a ∈ (walkToArrowWalk p).arrows) :
    s(a.1, a.2.1) ∈ p.edges := by
  induction p with
  | nil => simp [walkToArrowWalk] at ha
  | cons h q ih =>
    simp only [walkToArrowWalk, ArrowWalk.arrows_comp, ArrowWalk.arrows_cons,
      ArrowWalk.arrows_nil, List.nil_append, List.mem_append, List.mem_singleton] at ha
    rcases ha with rfl | hq
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih hq)

/-- Convert a directed `ArrowWalk` on `SimpleDirHom G` to a simple-graph walk. -/
private def arrowWalkToWalk {G : SimpleGraph V} {u : V} :
    ∀ {v : V}, ArrowWalk (SimpleDirHom G) u v → G.Walk u v := fun {v} p ↦
  @Quiver.Path.rec V ⟨SimpleDirHom G⟩ u (fun w _ ↦ G.Walk u w)
    SimpleGraph.Walk.nil (fun _ e ih ↦ ih.concat e.down) v p

private lemma support_arrowWalkToWalk {G : SimpleGraph V} {u v : V}
    (p : ArrowWalk (SimpleDirHom G) u v) :
    (arrowWalkToWalk p).support = p.vertices := by
  induction p with
  | nil => simp [arrowWalkToWalk, ArrowWalk.vertices]
  | cons p e ih =>
    change ((arrowWalkToWalk p).concat e.down).support = _
    rw [SimpleGraph.Walk.support_concat, ih]
    simp [ArrowWalk.vertices, List.concat_eq_append]

private lemma mem_edges_arrowWalkToWalk_iff {G : SimpleGraph V} {u v : V}
    (p : ArrowWalk (SimpleDirHom G) u v) {e : Sym2 V} :
    e ∈ (arrowWalkToWalk p).edges ↔
      ∃ a ∈ p.arrows, e = s(a.1, a.2.1) := by
  induction p with
  | nil => simp [arrowWalkToWalk]
  | cons p h ih =>
    change e ∈ ((arrowWalkToWalk p).concat h.down).edges ↔ _
    rw [SimpleGraph.Walk.edges_concat, List.concat_eq_append, List.mem_append, List.mem_singleton,
      ih, ArrowWalk.arrows_cons]
    simp only [List.mem_append, List.mem_singleton]
    constructor
    · rintro (⟨a, ha, rfl⟩ | rfl)
      · exact ⟨a, Or.inl ha, rfl⟩
      · exact ⟨⟨_, _, h⟩, Or.inr rfl, rfl⟩
    · rintro ⟨a, ha | rfl, rfl⟩
      · exact Or.inl ⟨a, ha, rfl⟩
      · exact Or.inr rfl

private lemma exists_edge_mem_of_mem_support_ne {G : SimpleGraph V} {u v x : V}
    (p : G.Walk u v) (hx : x ∈ p.support) (hxu : x ≠ u) :
    ∃ e ∈ p.edges, x ∈ e := by
  induction p with
  | nil =>
    simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hx
    exact (hxu hx).elim
  | cons hadj q ih =>
    rename_i a b c
    simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hx
    rcases hx with rfl | hxq
    · exact (hxu rfl).elim
    · by_cases hxb : x = b
      · subst hxb; exact ⟨s(a, x), List.mem_cons_self, Sym2.mem_mk_right a x⟩
      · obtain ⟨e, he, hxe⟩ := ih hxq hxb
        exact ⟨e, List.mem_cons_of_mem _ he, hxe⟩

/-- Weak duality for element-disjoint walks: `k` pairwise element-disjoint `(u, v)`-walks
satisfy `k ≤ #X + #F` for every element-cut `(X, F)`. -/
theorem card_le_of_hasElemDisjointPaths_of_isElemCut {G : SimpleGraph V} {T : Finset V}
    {u v : V} {k : ℕ} (hP : HasElemDisjointPaths G T u v k)
    {X : Finset V} {F : Finset (Sym2 V)} (hcut : IsElemCut G T u v X F) :
    k ≤ #X + #F := by
  classical
  obtain ⟨P, _, hdisj⟩ := hP
  -- Map each path `i` to an element in `X ⊕ F` that it hits.
  have hhit : ∀ i : Fin k, ∃ z : V ⊕ Sym2 V,
      (z ∈ X.map Function.Embedding.inl ∪ F.map Function.Embedding.inr) ∧
      match z with
      | Sum.inl x => x ∈ (P i).support ∧ x ∈ X
      | Sum.inr e => e ∈ (P i).edges ∧ e ∈ F := by
    intro i
    rcases hcut.2.2 (P i) with ⟨x, hx, hxX⟩ | ⟨e, he, heF⟩
    · exact ⟨Sum.inl x, Finset.mem_union_left _ (Finset.mem_map.2 ⟨x, hxX, rfl⟩), hx, hxX⟩
    · exact ⟨Sum.inr e, Finset.mem_union_right _ (Finset.mem_map.2 ⟨e, heF, rfl⟩), he, heF⟩
  choose g hgmem hghit using hhit
  have hinj : Function.Injective g := by
    intro i j hij
    by_contra hne
    have h1 := hghit i
    have h2 := hghit j
    rw [hij] at h1
    cases hgj : g j with
    | inl x =>
      rw [hgj] at h1 h2
      exact Finset.disjoint_left.1 hcut.1 h1.2 ((hdisj hne).1 x h1.1 h2.1)
    | inr e =>
      rw [hgj] at h1 h2
      exact (hdisj hne).2 h1.1 h2.1
  have hcard :
      Fintype.card (Fin k) ≤ #(X.map Function.Embedding.inl ∪ F.map Function.Embedding.inr) :=
    Finset.card_le_card_of_injOn g (fun i _ ↦ hgmem i) (fun i _ j _ h ↦ hinj h)
  have hdisjUF : Disjoint (X.map Function.Embedding.inl) (F.map Function.Embedding.inr) := by
    rw [Finset.disjoint_left]
    intro z hz1 hz2
    obtain ⟨x, _, rfl⟩ := Finset.mem_map.1 hz1
    obtain ⟨e, _, h⟩ := Finset.mem_map.1 hz2
    simp only [Function.Embedding.inl_apply, Function.Embedding.inr_apply] at h
    cases h
  rw [Fintype.card_fin, Finset.card_union_of_disjoint hdisjUF, Finset.card_map, Finset.card_map]
    at hcard
  exact hcard

theorem le_elemConn_of_hasElemDisjointPaths [Finite V] {G : SimpleGraph V} {T : Finset V}
    {u v : V} (huv : u ≠ v) {k : ℕ} (hP : HasElemDisjointPaths G T u v k) :
    k ≤ elemConn G T u v := by
  obtain ⟨X, F, hcut, hcard⟩ := exists_isElemCut_card_eq_elemConn G T huv
  rw [← hcard]
  exact card_le_of_hasElemDisjointPaths_of_isElemCut hP hcut

/-- Weak duality for mixed-capacity flows: every `u`–`v` flow respecting `elemVertexCap G T` and
unit edge capacities has value at most `elemConn G T u v`. -/
theorem flow_val_le_elemConn [Fintype V] (G : SimpleGraph V)
    [∀ x y, Fintype (SimpleDirHom G x y)] (T : Finset V)
    {u v : V} (huT : u ∈ T) (hvT : v ∈ T) (huv : u ≠ v)
    (f : Flow (1 : Assignment (SimpleDirHom G) ℤ) u v)
    (hf : f.RespectsVertexCapacity (elemVertexCap G T)) :
    f.val ≤ (elemConn G T u v : ℤ) := by
  classical
  obtain ⟨A, Aplus, hB, huA, hvP, hval⟩ := exists_isElemBiset_val_eq_elemConn G T huT hvT huv
  let X' : Finset V := Aplus \ A
  let Fdir : Finset (Σ x y, SimpleDirHom G x y) :=
    Finset.univ.filter fun a ↦ a.1 ∈ A ∧ a.2.1 ∉ Aplus
  have hsep : IsMixedSeparator X' Fdir u v := by
    refine isMixedSeparator_iff.2 ⟨fun h ↦ (Finset.mem_sdiff.1 h).2 huA,
      fun h ↦ hvP (Finset.mem_sdiff.1 h).1, fun p ↦ ?_⟩
    by_contra h
    push Not at h
    rcases h with ⟨hX, hF⟩
    have hstay : ∀ {w : V} (q : ArrowWalk (SimpleDirHom G) u w),
        (∀ z ∈ q.vertices, z ∉ X') → (∀ a ∈ q.arrows, a ∉ Fdir) → w ∈ A := by
      intro w q
      induction q with
      | nil => intro _ _; exact huA
      | cons q e ih =>
        rename_i y w
        intro hqX hqF
        have hprev : y ∈ A := ih
          (fun z hz ↦ hqX z (by simp [ArrowWalk.vertices, List.concat_eq_append, hz]))
          (fun a ha ↦ hqF a (by simp [ArrowWalk.arrows_cons, ha]))
        by_contra hnotA
        by_cases hP : w ∈ Aplus
        · exact hqX w (by simp [ArrowWalk.vertices]) (Finset.mem_sdiff.2 ⟨hP, hnotA⟩)
        · exact hqF ⟨y, w, e⟩ (by simp [ArrowWalk.arrows_cons])
            (Finset.mem_filter.2 ⟨Finset.mem_univ _, hprev, hP⟩)
    exact hvP (hB.1 (hstay p hX hF))
  have hle := hf.val_le hsep
  have hXsum : ∑ x ∈ X', elemVertexCap G T x = (#X' : ℤ) := by
    have h1 : ∀ x ∈ X', elemVertexCap G T x = 1 := fun x hx ↦ by
      have hxT : x ∉ T := Finset.disjoint_left.1 hB.2 hx
      simp [elemVertexCap, hxT]
    rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hFcard : #Fdir = #(elemBisetEdges G A Aplus) := by
    refine Finset.card_nbij (fun a ↦ s(a.1, a.2.1)) ?_ ?_ ?_
    · intro a ha
      rcases Finset.mem_filter.1 ha with ⟨_, ha1, ha2⟩
      exact (mem_elemBisetEdges_mk a.2.2.down).2 (Or.inl ⟨ha1, ha2⟩)
    · intro a ha b hb heq
      rcases Finset.mem_filter.1 ha with ⟨_, ha1, ha2⟩
      rcases Finset.mem_filter.1 hb with ⟨_, hb1, hb2⟩
      rcases Sym2.eq_iff.1 heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rcases a with ⟨x, y, h⟩
        rcases b with ⟨x', y', h'⟩
        dsimp only at h1 h2; subst h1; subst h2; cases h; cases h'; rfl
      · exfalso
        exact ha2 (hB.1 (h2 ▸ hb1))
    · intro e he
      obtain ⟨heG, x, hxA, y, hyP, rfl⟩ := mem_elemBisetEdges_iff.1 he
      exact ⟨⟨x, y, ⟨heG⟩⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hxA, hyP⟩, rfl⟩
  have hFsum : ∑ a ∈ Fdir, (1 : Assignment (SimpleDirHom G) ℤ) a.2.2 = (#Fdir : ℤ) := by
    simp
  rw [hXsum, hFsum, hFcard, ← Nat.cast_add, ← elemBisetVal, hval] at hle
  exact hle

/-- **Lemma 1.1 (`lem:elem-basic`), witness & flow form.** For any distinct terminals `u, v ∈ T`,
there exist `k = κ'_{(G, T)}(u, v)` pairwise element-disjoint simple `(u, v)`-paths in `G` and an
integral mixed-capacity `u`–`v` flow of value `κ'_{(G, T)}(u, v)`. -/
theorem exists_elemDisjointPaths_and_flow_eq_elemConn [Fintype V] (G : SimpleGraph V)
    [∀ x y, Fintype (SimpleDirHom G x y)] (T : Finset V)
    {u v : V} (huT : u ∈ T) (hvT : v ∈ T) (huv : u ≠ v) :
    HasElemDisjointPaths G T u v (elemConn G T u v) ∧
      ∃ f : Flow (1 : Assignment (SimpleDirHom G) ℤ) u v,
        f.RespectsVertexCapacity (elemVertexCap G T) ∧ f.val = (elemConn G T u v : ℤ) := by
  classical
  have hc0 : ∀ x : V, x ≠ u → x ≠ v → 0 ≤ elemVertexCap G T x := by
    intro x _ _
    simp only [elemVertexCap]
    split_ifs <;> positivity
  obtain ⟨f₀, hf₀, Xd, Fd, hsep, hfval⟩ :=
    Flow.exists_respectsVertexCapacity_val_eq (Q := SimpleDirHom G)
      (cap := (1 : Assignment (SimpleDirHom G) ℤ)) (c := elemVertexCap G T)
      huv (fun _ _ _ ↦ zero_le_one) hc0
  -- Replace `f₀` by an acyclic flow `f` of the same value and `f ≤ f₀`.
  obtain ⟨f, hfAcyc, hfEq, hfLe⟩ := f₀.exists_isAcyclic
  have hfCap : f.RespectsVertexCapacity (elemVertexCap G T) :=
    Flow.respectsVertexCapacity_iff.2 fun x hxu hxv ↦
      (arrowSum_mono hfLe univ {x}).trans (hf₀.le hxu hxv)
  -- Convert the directed mixed separator `(Xd, Fd)` into an element-cut `(Xe, Fe)` of size ≤ f.val.
  let Xe : Finset V := Xd \ T
  let Fe : Finset (Sym2 V) :=
    (Fd.image fun a ↦ s(a.1, a.2.1)) ∪ (Xd ∩ T).biUnion fun t ↦ G.incidenceFinset t
  have hcut : IsElemCut G T u v Xe Fe := by
    refine ⟨Finset.sdiff_disjoint, fun e he ↦ ?_, fun p ↦ ?_⟩
    · rcases Finset.mem_union.1 he with h1 | h2
      · obtain ⟨a, _, rfl⟩ := Finset.mem_image.1 h1
        exact a.2.2.down
      · obtain ⟨t, _, het⟩ := Finset.mem_biUnion.1 h2
        exact (SimpleGraph.mem_incidenceFinset.1 het).1
    · rcases hsep.exists_mem (walkToArrowWalk p) with ⟨x, hx, hxX⟩ | ⟨a, ha, haF⟩
      · rw [vertices_walkToArrowWalk] at hx
        by_cases hxT : x ∈ T
        · right
          have hxu : x ≠ u := fun h ↦ hsep.source_notMem (h ▸ hxX)
          obtain ⟨e, he, hxe⟩ := exists_edge_mem_of_mem_support_ne p hx hxu
          exact ⟨e, he, Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨x,
            Finset.mem_inter.2 ⟨hxX, hxT⟩,
            SimpleGraph.mem_incidenceFinset.2 ⟨p.edges_subset_edgeSet he, hxe⟩⟩)⟩
        · left
          exact ⟨x, hx, Finset.mem_sdiff.2 ⟨hxX, hxT⟩⟩
      · right
        exact ⟨s(a.1, a.2.1), mem_edges_of_mem_arrows_walkToArrowWalk p ha,
          Finset.mem_union_left _ (Finset.mem_image.2 ⟨a, haF, rfl⟩)⟩
  have hcut_le : (#Xe + #Fe : ℤ) ≤ f.val := by
    rw [hfEq, hfval]
    have h1 : #Fe ≤ #Fd + ∑ t ∈ Xd ∩ T, G.degree t := by
      calc #Fe ≤ #(Fd.image fun a ↦ s(a.1, a.2.1)) +
              #((Xd ∩ T).biUnion fun t ↦ G.incidenceFinset t) := Finset.card_union_le _ _
        _ ≤ #Fd + ∑ t ∈ Xd ∩ T, #(G.incidenceFinset t) :=
              add_le_add Finset.card_image_le Finset.card_biUnion_le
        _ = #Fd + ∑ t ∈ Xd ∩ T, G.degree t := by
              congr 1; exact Finset.sum_congr rfl fun t _ ↦ G.card_incidenceFinset_eq_degree t
    have hsplit : ∑ x ∈ Xd, elemVertexCap G T x =
        (#Xe : ℤ) + ∑ t ∈ Xd ∩ T, (G.degree t : ℤ) := by
      have hun : Xd = Xe ∪ (Xd ∩ T) := by ext x; simp [Xe]
      have hdisj : Disjoint Xe (Xd ∩ T) := by
        rw [Finset.disjoint_left]; intro x hx1 hx2
        exact (Finset.mem_sdiff.1 hx1).2 (Finset.mem_inter.1 hx2).2
      conv_lhs => rw [hun, Finset.sum_union hdisj]
      congr 1
      · have h1' : ∀ x ∈ Xe, elemVertexCap G T x = 1 := fun x hx ↦ by
          simp [elemVertexCap, (Finset.mem_sdiff.1 hx).2]
        rw [Finset.sum_congr rfl h1', Finset.sum_const, nsmul_eq_mul, mul_one]
      · refine Finset.sum_congr rfl fun x hx ↦ ?_
        simp [elemVertexCap, (Finset.mem_inter.1 hx).2]
    have hFsum : ∑ a ∈ Fd, (1 : Assignment (SimpleDirHom G) ℤ) a.2.2 = (#Fd : ℤ) := by simp
    rw [hsplit, hFsum]
    have h1z : (#Fe : ℤ) ≤ (#Fd : ℤ) + ∑ t ∈ Xd ∩ T, (G.degree t : ℤ) := by exact_mod_cast h1
    omega
  have hval_eq : f.val = (elemConn G T u v : ℤ) :=
    le_antisymm (flow_val_le_elemConn G T huT hvT huv f hfCap)
      ((Nat.cast_le.2 (elemConn_le_of_isElemCut hcut)).trans hcut_le)
  -- Decompose the acyclic unit-capacity flow `f` into `k = elemConn G T u v` paths.
  obtain ⟨k, P, hk, hPpath, hPsum, hPvert⟩ := f.exists_paths_card_eq_val_card_filter_le
  have hkeq : k = elemConn G T u v := by exact_mod_cast hk.trans hval_eq
  subst hkeq
  refine ⟨⟨fun i ↦ arrowWalkToWalk (P i), fun i ↦ ?_, fun i j hij ↦ ?_⟩, f, hfCap, hval_eq⟩
  · rw [SimpleGraph.Walk.isPath_def, support_arrowWalkToWalk]
    exact (ArrowWalk.isPath_def _).1 (hPpath i)
  · constructor
    · intro x hxi hxj
      rw [support_arrowWalkToWalk] at hxi hxj
      by_contra hxT
      have hxu : x ≠ u := fun h ↦ hxT (h ▸ huT)
      have hxv : x ≠ v := fun h ↦ hxT (h ▸ hvT)
      have hle1 : (#{l : Fin (elemConn G T u v) | x ∈ (P l).vertices} : ℤ) ≤ 1 := by
        have hv1 := (hPvert x hxu).trans (hfCap.le hxu hxv)
        simpa [elemVertexCap, hxT] using hv1
      have hgt1 : 1 < #{l : Fin (elemConn G T u v) | x ∈ (P l).vertices} :=
        Finset.one_lt_card.2 ⟨i, by simpa using hxi, j, by simpa using hxj, hij⟩
      omega
    · intro e hei hej
      obtain ⟨⟨x₁, y₁, h₁⟩, ha₁, rfl⟩ := (mem_edges_arrowWalkToWalk_iff (P i)).1 hei
      obtain ⟨⟨x₂, y₂, h₂⟩, ha₂, heq⟩ := (mem_edges_arrowWalkToWalk_iff (P j)).1 hej
      have hwa : ∀ (l : Fin (elemConn G T u v)) {x y : V} (a : SimpleDirHom G x y),
          ⟨x, y, a⟩ ∈ (P l).arrows → walkAssignment (P l) (1 : ℤ) a = 1 := fun l _ _ a ha ↦ by
        rw [walkAssignment_apply]
        refine (congrArg (· • (1 : ℤ)) ?_).trans (one_nsmul 1)
        convert List.count_eq_one_of_mem (hPpath l).nodup_arrows ha
      have hwa_nonneg : ∀ (m : Fin (elemConn G T u v)) {x y : V} (a : SimpleDirHom G x y),
          (0 : ℤ) ≤ walkAssignment (P m) (1 : ℤ) a := fun m x y a ↦
        walkAssignment_nonneg (P m) (zero_le_one : (0 : ℤ) ≤ 1) x y a
      have hpos : ∀ (l : Fin (elemConn G T u v)) {x y : V} (a : SimpleDirHom G x y),
          ⟨x, y, a⟩ ∈ (P l).arrows → 1 ≤ f.toFun a := fun l x y a ha ↦ by
        have hsum_le : walkAssignment (P l) (1 : ℤ) a ≤
            (∑ m : Fin (elemConn G T u v), walkAssignment (P m) (1 : ℤ)) a := by
          simp only [Finset.sum_apply]
          exact Finset.single_le_sum (f := fun m ↦ walkAssignment (P m) (1 : ℤ) a)
            (fun m _ ↦ hwa_nonneg m a) (Finset.mem_univ l)
        rw [hwa l a ha] at hsum_le
        exact hsum_le.trans (hPsum x y a)
      rcases Sym2.eq_iff.1 heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · have h2le : (2 : ℤ) ≤ f.toFun h₁ := by
          have hpair : walkAssignment (P i) (1 : ℤ) h₁ + walkAssignment (P j) (1 : ℤ) h₁ ≤
              (∑ m : Fin (elemConn G T u v), walkAssignment (P m) (1 : ℤ)) h₁ := by
            simp only [Finset.sum_apply]
            rw [← Finset.sum_pair (f := fun m ↦ walkAssignment (P m) (1 : ℤ) h₁) hij]
            exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
              fun m _ _ ↦ hwa_nonneg m h₁
          have h12 : h₁ = h₂ := by cases h₁; cases h₂; rfl
          rw [hwa i h₁ ha₁, hwa j h₁ (h12 ▸ ha₂)] at hpair
          exact hpair.trans (hPsum x₁ y₁ h₁)
        have hle1 : f.toFun h₁ ≤ 1 := f.le_upper h₁
        omega
      · exact hfAcyc.not_pos_and_pos h₁ h₂
          ⟨lt_of_lt_of_le zero_lt_one (hpos i h₁ ha₁),
           lt_of_lt_of_le zero_lt_one (hpos j h₂ ha₂)⟩

/-- **Lemma 1.1 (`lem:elem-basic`), part 1.** For distinct terminals `u, v ∈ T`, there exist `k`
pairwise element-disjoint simple `(u, v)`-paths in `(G, T)` iff `k ≤ κ'_{(G, T)}(u, v)`. -/
theorem hasElemDisjointPaths_iff_le_elemConn [Finite V] (G : SimpleGraph V) (T : Finset V)
    {u v : V} (huT : u ∈ T) (hvT : v ∈ T) (huv : u ≠ v) (k : ℕ) :
    HasElemDisjointPaths G T u v k ↔ k ≤ elemConn G T u v := by
  have : Fintype V := Fintype.ofFinite V
  classical
  refine ⟨le_elemConn_of_hasElemDisjointPaths huv, fun hle ↦ ?_⟩
  obtain ⟨⟨P, hP, hdisj⟩, _⟩ := exists_elemDisjointPaths_and_flow_eq_elemConn G T huT hvT huv
  exact ⟨fun i ↦ P (Fin.castLE hle i), fun i ↦ hP _,
    hdisj.comp_of_injective (Fin.castLE_injective hle)⟩

/-- **Lemma 1.1 (`lem:elem-basic`), part 2.** For distinct terminals `u, v ∈ T`, the element
connectivity `κ'_{(G, T)}(u, v)` equals the maximum value of a mixed-capacity `u`–`v` flow with
unit edge capacity, unit non-terminal vertex capacity, and degree capacity on other terminals. -/
theorem elemConn_eq_max_mixedFlow [Fintype V] (G : SimpleGraph V)
    [∀ x y, Fintype (SimpleDirHom G x y)] (T : Finset V)
    {u v : V} (huT : u ∈ T) (hvT : v ∈ T) (huv : u ≠ v) :
    (∃ f : Flow (1 : Assignment (SimpleDirHom G) ℤ) u v,
        f.RespectsVertexCapacity (elemVertexCap G T) ∧ f.val = (elemConn G T u v : ℤ)) ∧
      ∀ f : Flow (1 : Assignment (SimpleDirHom G) ℤ) u v,
        f.RespectsVertexCapacity (elemVertexCap G T) → f.val ≤ (elemConn G T u v : ℤ) :=
  ⟨(exists_elemDisjointPaths_and_flow_eq_elemConn G T huT hvT huv).2,
    fun f hf ↦ flow_val_le_elemConn G T huT hvT huv f hf⟩

end ElemMenger

end Papers.arxiv_2508_18637

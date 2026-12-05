module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guillermo Gamboa Quintero, Ida Kantor,
   "Minimum blocking sets for families of partitions", arXiv:2505.15362,
   https://arxiv.org/abs/2505.15362. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Order.Lattice.Nat
public import Mathlib.Data.Rat.Floor
public import Mathlib.Order.Partition.Finpartition
public import TauCeti.Combinatorics.Hypergraph.Basic

import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# Minimum Blocking Sets for Families of Partitions: Definitions and Basic Tools

This module formalizes the foundational definitions, hypergraph bridges, small-uniformity exact
values, link-graph characterization, and double-counting lower bound for `d`-blocking sets of
finite partitions from Guillermo Gamboa Quintero and Ida Kantor, *Minimum blocking sets for
families of partitions* (`arXiv:2505.15362`), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2505_15362.IsDPartition`: indexed `d`-partitions of a finite set `V` into `d`
  nonempty pairwise disjoint subsets whose union is `V`, together with cardinality identities and
  equivalence with `Finpartition V` of `d` parts (`isDPartition_biUnion_eq`,
  `IsDPartition.toFinpartition`, `exists_isDPartition_iff_finpartition`).
* `Papers.arxiv_2505_15362.BlocksPartition` and `Papers.arxiv_2505_15362.IsBlockingSet`:
  blocking relation and `d`-blocking families of `d`-element subsets of `V`, with tuple-image
  characterization (`blocksPartition_iff_exists_image_mem`), embedding invariance
  (`IsBlockingSet.map`), `Finpartition` bridge (`isBlockingSet_iff_finpartition`),
  arch-connectedness on `TauCeti.UniformHypergraph` (`IsArchConnected`), and spanning complete
  `d`-partite Turán complement duality (`completePartiteEdges`,
  `isBlockingSet_iff_sdiff_not_superset_completePartiteEdges`).
* `Papers.arxiv_2505_15362.minBlockingSize`: the extremal function `φ_d(n)` giving the minimum
  cardinality of a `d`-blocking set on an `n`-element set, together with existence of extremal
  witnesses (`exists_isBlockingSet_card_eq_minBlockingSize`), optimality
  (`minBlockingSize_le_card`), and exact values `minBlockingSize_eq_zero_of_lt`,
  `minBlockingSize_self`, `minBlockingSize_one`, and `minBlockingSize_two`.
* `Papers.arxiv_2505_15362.linkGraph`: the link graph `G_E(X)` on `V \ X` for an arbitrary finite
  set `X`, together with the connectivity characterizations of `3`-blocking sets
  (`isBlockingSet_three_iff_linkGraph_connected`,
  `isBlockingSet_three_iff_linkGraph_preconnected`) and the resulting `d = 3` lower bounds
  (`three_mul_minBlockingSize_three_ge`, `ceil_le_minBlockingSize_three`).

## Source correspondence

* Section 1 (`Spanning_Turan_250721.tex`, lines 55–80): `IsDPartition` (Definition 1),
  `BlocksPartition`, `IsBlockingSet`, `minBlockingSize` (Definition 2), Turán complement
  characterization (`isBlockingSet_iff_sdiff_not_superset_completePartiteEdges`, line 64),
  `2`-blocking sets as connected graphs (`isBlockingSet_two_iff_connected`, lines 77–78), and
  arch-connected `d`-uniform hypergraphs (`IsArchConnected`, line 79).
* Section 2 (`\label{sec:basictool}`, lines 106–132, plus line 259): `minBlockingSize_eq_zero_of_lt`
  (line 259), `minBlockingSize_one` (line 108), `minBlockingSize_two` (line 110), `linkGraph`
  (Definition 3, lines 114–118), `isBlockingSet_three_iff_linkGraph_connected` and
  `isBlockingSet_three_iff_linkGraph_preconnected` (`\label{thm:characterization}`, lines 120–128),
  and `three_mul_minBlockingSize_three_ge` / `ceil_le_minBlockingSize_three` (lines 130–132).

## Formalization Notes

* In `\label{thm:characterization}` (`Spanning_Turan_250721.tex`, lines 120–122), the condition
  "for each `X ⊆ V`, the graph `G_E(X)` is connected" omits `X ≠ ∅` (and, under the standard
  nonempty-vertex convention for graph connectedness, `X ≠ V` so that `V \ X` is nonempty): for
  `X = ∅` on `|V| = 3` with `E = {V}`, `G_E(∅)` is the edgeless graph on `3` vertices, which is
  disconnected even though `E` is a `3`-blocking set (witnessed by
  `characterization_counterexample_empty_set`). The proof in lines 124–128 uses `{X, Y, Z}` as a
  `3`-partition, which requires `X` to be nonempty and `V \ X` to split into two nonempty parts;
  both sharp repaired forms (`X.Nonempty` with `X ⊂ V` for `Connected`, and `X.Nonempty` for
  `Preconnected`) are proved in `isBlockingSet_three_iff_linkGraph_connected` and
  `isBlockingSet_three_iff_linkGraph_preconnected`.
-/

public section

namespace Papers.arxiv_2505_15362

/-! ### Indexed `d`-partitions -/

section IsDPartition

/-- An indexed `d`-partition of a finite set `V` is a `d`-tuple `X : Fin d → Finset α` of nonempty,
pairwise disjoint subsets whose union is `V`. -/
def IsDPartition {α : Type*} (d : ℕ) (V : Finset α) (X : Fin d → Finset α) : Prop :=
  (∀ i, (X i).Nonempty) ∧ Pairwise (fun i j ↦ Disjoint (X i) (X j)) ∧
    (∀ v, v ∈ V ↔ ∃ i, v ∈ X i)

/-- Unfolding characterization of `IsDPartition`. -/
theorem isDPartition_def {α : Type*} {d : ℕ} {V : Finset α} {X : Fin d → Finset α} :
    IsDPartition d V X ↔
      (∀ i, (X i).Nonempty) ∧ Pairwise (fun i j ↦ Disjoint (X i) (X j)) ∧
        (∀ v, v ∈ V ↔ ∃ i, v ∈ X i) :=
  Iff.rfl

/-- Every part of a `d`-partition is nonempty. -/
theorem IsDPartition.nonempty {α : Type*} {d : ℕ} {V : Finset α} {X : Fin d → Finset α}
    (h : IsDPartition d V X) (i : Fin d) : (X i).Nonempty :=
  h.1 i

/-- Distinct indices in a `d`-partition yield disjoint parts. -/
theorem IsDPartition.pairwise_disjoint {α : Type*} {d : ℕ} {V : Finset α} {X : Fin d → Finset α}
    (h : IsDPartition d V X) : Pairwise (fun i j ↦ Disjoint (X i) (X j)) :=
  h.2.1

/-- Two parts with distinct indices in a `d`-partition are disjoint. -/
theorem IsDPartition.disjoint {α : Type*} {d : ℕ} {V : Finset α} {X : Fin d → Finset α}
    (h : IsDPartition d V X) {i j : Fin d} (hij : i ≠ j) : Disjoint (X i) (X j) :=
  h.2.1 hij

/-- Membership in `V` is equivalent to membership in some part of a `d`-partition of `V`. -/
theorem IsDPartition.mem_iff {α : Type*} {d : ℕ} {V : Finset α} {X : Fin d → Finset α}
    (h : IsDPartition d V X) {v : α} : v ∈ V ↔ ∃ i, v ∈ X i :=
  h.2.2 v

/-- Every part of a `d`-partition of `V` is a subset of `V`. -/
theorem IsDPartition.subset {α : Type*} {d : ℕ} {V : Finset α} {X : Fin d → Finset α}
    (h : IsDPartition d V X) (i : Fin d) : X i ⊆ V :=
  fun _ hv ↦ h.mem_iff.2 ⟨i, hv⟩

/-- Any element belonging to two parts `X i` and `X j` of a `d`-partition forces `i = j`. -/
theorem IsDPartition.eq_of_mem {α : Type*} {d : ℕ} {V : Finset α} {X : Fin d → Finset α}
    (h : IsDPartition d V X) {i j : Fin d} {v : α} (hi : v ∈ X i) (hj : v ∈ X j) : i = j := by
  by_contra hij
  exact Finset.disjoint_left.1 (h.disjoint hij) hi hj

/-- Every element of `V` belongs to a unique part of a `d`-partition of `V`. -/
theorem IsDPartition.existsUnique_mem {α : Type*} {d : ℕ} {V : Finset α} {X : Fin d → Finset α}
    (h : IsDPartition d V X) {v : α} (hv : v ∈ V) : ∃! i, v ∈ X i := by
  obtain ⟨i, hi⟩ := h.mem_iff.1 hv
  exact ⟨i, hi, fun j hj ↦ h.eq_of_mem hj hi⟩

/-- The part-indexing map of a `d`-partition is injective because parts are nonempty and pairwise
disjoint. -/
theorem IsDPartition.injective {α : Type*} {d : ℕ} {V : Finset α} {X : Fin d → Finset α}
    (h : IsDPartition d V X) : Function.Injective X := by
  intro i j hij
  obtain ⟨v, hv⟩ := h.nonempty i
  exact h.eq_of_mem hv (hij ▸ hv)

/-- The cardinalities of the parts of a `d`-partition of `V` sum to `V.card`. -/
theorem IsDPartition.sum_card {α : Type*} {d : ℕ} {V : Finset α} {X : Fin d → Finset α}
    (h : IsDPartition d V X) : ∑ i, (X i).card = V.card := by
  classical
  have hbi : Finset.univ.biUnion X = V := by
    ext v
    simp [h.mem_iff]
  rw [← hbi, Finset.card_biUnion]
  intro i _ j _ hij
  exact h.disjoint hij

/-- If `V` admits a `d`-partition, then `d ≤ V.card`. -/
theorem IsDPartition.le_card {α : Type*} {d : ℕ} {V : Finset α} {X : Fin d → Finset α}
    (h : IsDPartition d V X) : d ≤ V.card := by
  rw [← h.sum_card]
  calc
    d = ∑ _i : Fin d, 1 := by simp
    _ ≤ ∑ i : Fin d, (X i).card := Finset.sum_le_sum fun i _ ↦ (h.nonempty i).card_pos

/-- A finite set of cardinality strictly smaller than `d` admits no `d`-partition. -/
@[simp]
theorem not_isDPartition_of_card_lt {α : Type*} {d : ℕ} {V : Finset α} {X : Fin d → Finset α}
    (h : V.card < d) : ¬ IsDPartition d V X :=
  fun hX ↦ h.not_ge hX.le_card

/-- No `d`-partition of `V` exists when `V.card < d`. -/
theorem not_exists_isDPartition_of_card_lt {α : Type*} {d : ℕ} {V : Finset α} (h : V.card < d) :
    ¬ ∃ X, IsDPartition d V X :=
  fun ⟨_, hX⟩ ↦ not_isDPartition_of_card_lt h hX

/-- A `0`-partition of `V` exists if and only if `V` is empty. -/
@[simp, grind =]
theorem isDPartition_zero_iff {α : Type*} {V : Finset α} {X : Fin 0 → Finset α} :
    IsDPartition 0 V X ↔ V = ∅ := by
  refine ⟨fun h ↦ Finset.eq_empty_iff_forall_notMem.2 fun v hv ↦ ?_, ?_⟩
  · obtain ⟨i, _⟩ := h.mem_iff.1 hv
    exact i.elim0
  · rintro rfl
    exact ⟨fun i ↦ i.elim0, fun i ↦ i.elim0,
      fun v ↦ ⟨fun hv ↦ by simp at hv, fun ⟨i, _⟩ ↦ i.elim0⟩⟩

/-- A `1`-partition of `V` exists on `X` if and only if `V` is nonempty and `X 0 = V`. -/
@[simp, grind =]
theorem isDPartition_one_iff {α : Type*} {V : Finset α} {X : Fin 1 → Finset α} :
    IsDPartition 1 V X ↔ V.Nonempty ∧ X 0 = V := by
  constructor
  · intro h
    have hX0 : X 0 = V := by ext v; simp [h.mem_iff]
    exact ⟨hX0 ▸ h.nonempty 0, hX0⟩
  · rintro ⟨hV, hX0⟩
    refine ⟨fun i ↦ ?_, fun i j hij ↦ absurd (Subsingleton.elim i j) hij, fun v ↦ by simp [hX0]⟩
    rw [Fin.eq_zero i, hX0]
    exact hV

/-- Permuting the index set of a `d`-partition yields another `d`-partition of `V`. -/
theorem IsDPartition.comp_equiv {α : Type*} {d : ℕ} {V : Finset α} {X : Fin d → Finset α}
    (h : IsDPartition d V X) (e : Fin d ≃ Fin d) : IsDPartition d V (X ∘ e) := by
  refine ⟨fun i ↦ h.nonempty (e i), fun i j hij ↦ h.disjoint (e.injective.ne hij), fun v ↦ ?_⟩
  rw [h.mem_iff]
  exact ⟨fun ⟨i, hi⟩ ↦ ⟨e.symm i, by simpa using hi⟩, fun ⟨i, hi⟩ ↦ ⟨e i, hi⟩⟩

/-- Pushing a `d`-partition forward along an injective embedding yields a `d`-partition of the
mapped ground set. -/
theorem IsDPartition.map {α β : Type*} {d : ℕ} {V : Finset α} {X : Fin d → Finset α} (f : α ↪ β)
    (h : IsDPartition d V X) : IsDPartition d (V.map f) (fun i ↦ (X i).map f) := by
  refine ⟨fun i ↦ (h.nonempty i).map,
    fun i j hij ↦ (Finset.disjoint_map f).2 (h.disjoint hij), ?_⟩
  intro y
  simp only [Finset.mem_map]
  constructor
  · rintro ⟨a, haV, rfl⟩
    obtain ⟨i, hai⟩ := h.mem_iff.1 haV
    exact ⟨i, a, hai, rfl⟩
  · rintro ⟨i, a, hai, rfl⟩
    exact ⟨a, h.subset i hai, rfl⟩

private lemma preimage_map_eq_of_subset_map {α β : Type*} (f : α ↪ β) {V : Finset α}
    {s : Finset β} (hs : s ⊆ V.map f) : (s.preimage f f.injective.injOn).map f = s := by
  ext y
  simp only [Finset.mem_map, Finset.mem_preimage]
  refine ⟨fun ⟨a, hay, ha_eq⟩ ↦ ha_eq ▸ hay, fun hy ↦ ?_⟩
  obtain ⟨a, _, ha_eq⟩ := Finset.mem_map.1 (hs hy)
  exact ⟨a, ha_eq.symm ▸ hy, ha_eq⟩

/-- Pulling a `d`-partition of `V.map f` back along `f : α ↪ β` produces a `d`-partition of `V`
whose parts map back to the original parts. -/
theorem IsDPartition.of_map {α β : Type*} {d : ℕ} {V : Finset α} {Y : Fin d → Finset β}
    (f : α ↪ β) (hY : IsDPartition d (V.map f) Y) :
    IsDPartition d V (fun i ↦ (Y i).preimage f f.injective.injOn) ∧
      ∀ i, ((Y i).preimage f f.injective.injOn).map f = Y i := by
  have hmap : ∀ i, ((Y i).preimage f f.injective.injOn).map f = Y i :=
    fun i ↦ preimage_map_eq_of_subset_map f (hY.subset i)
  refine ⟨⟨?_, fun _ _ hij ↦ Finset.disjoint_preimage (hY.disjoint hij), ?_⟩, hmap⟩
  · intro i
    obtain ⟨y, hy⟩ := hY.nonempty i
    obtain ⟨a, _, ha_eq⟩ := Finset.mem_map.1 (hY.subset i hy)
    exact ⟨a, Finset.mem_preimage.2 (ha_eq.symm ▸ hy)⟩
  · intro a
    rw [← Finset.mem_map' f, hY.mem_iff]
    simp

/-- For decidable equality on `α`, the union `Finset.univ.biUnion X` of a `d`-partition of `V`
equals `V`. -/
theorem isDPartition_biUnion_eq {α : Type*} [DecidableEq α] {d : ℕ} {V : Finset α}
    {X : Fin d → Finset α} (h : IsDPartition d V X) : Finset.univ.biUnion X = V := by
  ext v
  simp [h.mem_iff]

/-- Converts an indexed `d`-partition `X` of `V` into a `Finpartition V` whose set of parts is
`Finset.univ.image X`. -/
def IsDPartition.toFinpartition {α : Type*} [DecidableEq α] {d : ℕ} {V : Finset α}
    {X : Fin d → Finset α} (h : IsDPartition d V X) : Finpartition V where
  parts := Finset.univ.image X
  supIndep := Set.PairwiseDisjoint.supIndep fun a ha b hb hab ↦ by
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 ha
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hb
    exact h.disjoint fun hij ↦ hab (congrArg X hij)
  sup_parts := by
    rw [Finset.sup_image, Function.id_comp, Finset.sup_eq_biUnion]
    exact isDPartition_biUnion_eq h
  bot_notMem := by
    simp only [Finset.bot_eq_empty, Finset.mem_image, Finset.mem_univ, true_and, not_exists]
    exact fun i ↦ (h.nonempty i).ne_empty

@[simp, grind =]
theorem IsDPartition.toFinpartition_parts {α : Type*} [DecidableEq α] {d : ℕ} {V : Finset α}
    {X : Fin d → Finset α} (h : IsDPartition d V X) :
    h.toFinpartition.parts = Finset.univ.image X := by
  rfl

/-- The `Finpartition V` associated to a `d`-partition of `V` has `d` parts. -/
theorem IsDPartition.card_toFinpartition_parts {α : Type*} [DecidableEq α] {d : ℕ} {V : Finset α}
    {X : Fin d → Finset α} (h : IsDPartition d V X) :
    h.toFinpartition.parts.card = d := by
  rw [h.toFinpartition_parts, Finset.card_image_of_injective _ h.injective, Finset.card_fin]

/-- Every `Finpartition V` with `d` parts arises from an indexed `d`-partition of `V`. -/
theorem exists_isDPartition_of_finpartition {α : Type*} [DecidableEq α] {d : ℕ} {V : Finset α}
    (P : Finpartition V) (hP : P.parts.card = d) :
    ∃ X : Fin d → Finset α, IsDPartition d V X ∧ Finset.univ.image X = P.parts := by
  let e : Fin d ≃ ↥P.parts := (Fintype.equivFinOfCardEq (by simp [hP])).symm
  let X : Fin d → Finset α := fun i ↦ (e i).1
  refine ⟨X, ⟨fun i ↦ P.nonempty_of_mem_parts (e i).2, ?_, ?_⟩, ?_⟩
  · exact fun i j hij ↦ P.disjoint (e i).2 (e j).2 (Subtype.val_injective.ne (e.injective.ne hij))
  · intro v
    refine ⟨fun hv ↦ ?_, fun ⟨i, hvi⟩ ↦ P.subset (e i).2 hvi⟩
    obtain ⟨t, ht, hvt⟩ := P.exists_mem hv
    exact ⟨e.symm ⟨t, ht⟩, by simpa [X] using hvt⟩
  · ext p
    simp only [Finset.mem_image, Finset.mem_univ, true_and, X]
    exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ (e i).2, fun hp ↦ ⟨e.symm ⟨p, hp⟩, by simp⟩⟩

/-- An indexed `d`-partition of `V` exists if and only if there is a `Finpartition V` having `d`
parts. -/
theorem exists_isDPartition_iff_finpartition {α : Type*} [DecidableEq α] {d : ℕ} {V : Finset α} :
    (∃ X, IsDPartition d V X) ↔ ∃ P : Finpartition V, P.parts.card = d := by
  refine ⟨fun ⟨X, hX⟩ ↦ ⟨hX.toFinpartition, hX.card_toFinpartition_parts⟩, ?_⟩
  rintro ⟨P, hP⟩
  obtain ⟨X, hX, -⟩ := exists_isDPartition_of_finpartition P hP
  exact ⟨X, hX⟩

end IsDPartition

/-! ### Blocking sets, arch-connected hypergraphs, Turán duality, and `φ_d(n)` -/

section BlockingSet

/-- A family `E` of subsets blocks an indexed `d`-tuple `X : Fin d → Finset α` if some `e ∈ E`
intersects every `X i`. -/
def BlocksPartition {α : Type*} {d : ℕ} (E : Finset (Finset α)) (X : Fin d → Finset α) : Prop :=
  ∃ e ∈ E, ∀ i, ∃ x ∈ e, x ∈ X i

/-- Unfolding characterization of `BlocksPartition`. -/
theorem blocksPartition_def {α : Type*} {d : ℕ} {E : Finset (Finset α)} {X : Fin d → Finset α} :
    BlocksPartition E X ↔ ∃ e ∈ E, ∀ i, ∃ x ∈ e, x ∈ X i := by
  rfl

@[simp]
theorem not_blocksPartition_empty {α : Type*} {d : ℕ} (X : Fin d → Finset α) :
    ¬ BlocksPartition (∅ : Finset (Finset α)) X := by
  simp [blocksPartition_def]

/-- Monotonicity of `BlocksPartition` in the edge family `E`. -/
theorem BlocksPartition.mono {α : Type*} {d : ℕ} {E E' : Finset (Finset α)} {X : Fin d → Finset α}
    (h : BlocksPartition E X) (hsub : E ⊆ E') : BlocksPartition E' X := by
  obtain ⟨e, he, hall⟩ := h
  exact ⟨e, hsub he, hall⟩

/-- Equivalence between `BlocksPartition E X` and the existence of a transversal choice
`x : Fin d → α` with `x i ∈ X i` and `{x_0, ..., x_{d-1}} ∈ E` when `E ⊆ V.powersetCard d` and `X`
is a `d`-partition of `V`. -/
theorem blocksPartition_iff_exists_image_mem {α : Type*} [DecidableEq α] {d : ℕ} {V : Finset α}
    {E : Finset (Finset α)} {X : Fin d → Finset α} (hE : E ⊆ V.powersetCard d)
    (hX : IsDPartition d V X) :
    BlocksPartition E X ↔ ∃ x : Fin d → α, (∀ i, x i ∈ X i) ∧ Finset.univ.image x ∈ E := by
  constructor
  · rintro ⟨e, heE, hall⟩
    choose x hxe hxX using hall
    have hinj : Function.Injective x := fun i j hij ↦ hX.eq_of_mem (hxX i) (hij ▸ hxX j)
    have hsub : Finset.univ.image x ⊆ e := by
      intro a ha
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 ha
      exact hxe i
    have hcard_img : (Finset.univ.image x).card = d := by
      rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]
    have hcard_e : e.card = d := (Finset.mem_powersetCard.1 (hE heE)).2
    have heq : Finset.univ.image x = e :=
      Finset.eq_of_subset_of_card_le hsub (by rw [hcard_img, hcard_e])
    exact ⟨x, hxX, heq.symm ▸ heE⟩
  · rintro ⟨x, hxX, himg⟩
    exact ⟨Finset.univ.image x, himg,
      fun i ↦ ⟨x i, Finset.mem_image_of_mem x (Finset.mem_univ i), hxX i⟩⟩

/-- A `d`-blocking set on `V` is a family `E` of `d`-element subsets of `V` that blocks every
`d`-partition of `V`. -/
def IsBlockingSet {α : Type*} (d : ℕ) (V : Finset α) (E : Finset (Finset α)) : Prop :=
  E ⊆ V.powersetCard d ∧ ∀ X : Fin d → Finset α, IsDPartition d V X → BlocksPartition E X

/-- Unfolding characterization of `IsBlockingSet`. -/
theorem isBlockingSet_def {α : Type*} {d : ℕ} {V : Finset α} {E : Finset (Finset α)} :
    IsBlockingSet d V E ↔
      E ⊆ V.powersetCard d ∧ ∀ X : Fin d → Finset α, IsDPartition d V X → BlocksPartition E X := by
  rfl

/-- Every `d`-blocking set on `V` consists of `d`-element subsets of `V`. -/
theorem IsBlockingSet.subset_powersetCard {α : Type*} {d : ℕ} {V : Finset α}
    {E : Finset (Finset α)} (h : IsBlockingSet d V E) : E ⊆ V.powersetCard d :=
  h.1

/-- Every edge in a `d`-blocking set on `V` is a subset of `V`. -/
theorem IsBlockingSet.subset_ground {α : Type*} {d : ℕ} {V : Finset α} {E : Finset (Finset α)}
    (h : IsBlockingSet d V E) {e : Finset α} (he : e ∈ E) : e ⊆ V :=
  (Finset.mem_powersetCard.1 (h.1 he)).1

/-- Every edge in a `d`-blocking set has cardinality `d`. -/
theorem IsBlockingSet.card_eq {α : Type*} {d : ℕ} {V : Finset α} {E : Finset (Finset α)}
    (h : IsBlockingSet d V E) {e : Finset α} (he : e ∈ E) : e.card = d :=
  (Finset.mem_powersetCard.1 (h.1 he)).2

/-- A `d`-blocking set blocks every `d`-partition of `V`. -/
theorem IsBlockingSet.blocksPartition {α : Type*} {d : ℕ} {V : Finset α} {E : Finset (Finset α)}
    (h : IsBlockingSet d V E) {X : Fin d → Finset α} (hX : IsDPartition d V X) :
    BlocksPartition E X :=
  h.2 X hX

/-- Enlarging a `d`-blocking set within `V.powersetCard d` preserves the `d`-blocking property. -/
theorem IsBlockingSet.mono {α : Type*} {d : ℕ} {V : Finset α} {E E' : Finset (Finset α)}
    (h : IsBlockingSet d V E) (hsub : E ⊆ E') (hE' : E' ⊆ V.powersetCard d) :
    IsBlockingSet d V E' :=
  ⟨hE', fun _ hX ↦ (h.blocksPartition hX).mono hsub⟩

/-- The complete `d`-uniform family `V.powersetCard d` is a `d`-blocking set on `V` for all `d` and
all finite sets `V`. -/
theorem isBlockingSet_powersetCard {α : Type*} (d : ℕ) (V : Finset α) :
    IsBlockingSet d V (V.powersetCard d) := by
  refine ⟨Finset.Subset.refl _, fun X hX ↦ ?_⟩
  classical
  choose x hx using hX.nonempty
  have hinj : Function.Injective x := fun i j hij ↦ hX.eq_of_mem (hx i) (hij ▸ hx j)
  refine ⟨Finset.univ.image x, Finset.mem_powersetCard.2 ⟨?_, ?_⟩, fun i ↦ ?_⟩
  · intro a ha
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 ha
    exact hX.subset i (hx i)
  · rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]
  · exact ⟨x i, Finset.mem_image_of_mem x (Finset.mem_univ i), hx i⟩

/-- When `V.card < d`, there are no `d`-partitions of `V`, so `∅` is a `d`-blocking set on `V`. -/
theorem isBlockingSet_empty_of_card_lt {α : Type*} {d : ℕ} {V : Finset α} (h : V.card < d) :
    IsBlockingSet d V ∅ :=
  ⟨Finset.empty_subset _, fun _ hX ↦ absurd hX (not_isDPartition_of_card_lt h)⟩

private lemma map_powersetCard_eq {α β : Type*} (f : α ↪ β) (d : ℕ) (V : Finset α) :
    (V.powersetCard d).map ⟨Finset.map f, Finset.map_injective f⟩ = (V.map f).powersetCard d := by
  ext s
  simp only [Finset.mem_map, Function.Embedding.coeFn_mk, Finset.mem_powersetCard]
  constructor
  · rintro ⟨t, ⟨htV, htd⟩, rfl⟩
    exact ⟨Finset.map_subset_map.2 htV, (Finset.card_map f).trans htd⟩
  · rintro ⟨hsV, hsd⟩
    refine ⟨s.preimage f f.injective.injOn, ⟨?_, ?_⟩, preimage_map_eq_of_subset_map f hsV⟩
    · intro a ha
      exact (Finset.mem_map' f).1 (hsV (Finset.mem_preimage.1 ha))
    · have hmap := preimage_map_eq_of_subset_map f hsV
      simpa [← hsd] using congrArg Finset.card hmap

/-- Pushing a `d`-blocking set forward along an injective embedding `f : α ↪ β` gives a
`d`-blocking set on `V.map f`. -/
theorem IsBlockingSet.map {α β : Type*} {d : ℕ} {V : Finset α} {E : Finset (Finset α)} (f : α ↪ β)
    (h : IsBlockingSet d V E) :
    IsBlockingSet d (V.map f) (E.map ⟨Finset.map f, Finset.map_injective f⟩) := by
  refine ⟨?_, ?_⟩
  · rw [← map_powersetCard_eq f d V]
    exact Finset.map_subset_map.2 h.1
  · intro Y hY
    obtain ⟨hX, -⟩ := hY.of_map f
    obtain ⟨e, heE, hall⟩ := h.blocksPartition hX
    refine ⟨e.map f, Finset.mem_map.2 ⟨e, heE, rfl⟩, fun i ↦ ?_⟩
    obtain ⟨a, hae, haX⟩ := hall i
    exact ⟨f a, Finset.mem_map_of_mem f hae, Finset.mem_preimage.1 haX⟩

/-- Injective-embedding invariance of `IsBlockingSet`. -/
@[simp, grind =]
theorem isBlockingSet_map_iff {α β : Type*} {d : ℕ} {V : Finset α} {E : Finset (Finset α)}
    (f : α ↪ β) :
    IsBlockingSet d (V.map f) (E.map ⟨Finset.map f, Finset.map_injective f⟩) ↔
      IsBlockingSet d V E := by
  refine ⟨fun h ↦ ⟨?_, ?_⟩, IsBlockingSet.map f⟩
  · have hsub := h.1
    rw [← map_powersetCard_eq f d V, Finset.map_subset_map] at hsub
    exact hsub
  · intro X hX
    obtain ⟨e', he', hall⟩ := h.blocksPartition (hX.map f)
    obtain ⟨e, heE, he_eq⟩ := Finset.mem_map.1 he'
    subst he_eq
    refine ⟨e, heE, fun i ↦ ?_⟩
    obtain ⟨y, hye, hyX⟩ := hall i
    obtain ⟨a, hae, ha_eq⟩ := Finset.mem_map.1 hye
    exact ⟨a, hae, (Finset.mem_map' f).1 (ha_eq ▸ hyX)⟩

/-- Characterization of `IsBlockingSet d V E` in terms of Mathlib's `Finpartition V`. -/
theorem isBlockingSet_iff_finpartition {α : Type*} [DecidableEq α] {d : ℕ} {V : Finset α}
    {E : Finset (Finset α)} :
    IsBlockingSet d V E ↔ E ⊆ V.powersetCard d ∧
      ∀ P : Finpartition V, P.parts.card = d → ∃ e ∈ E, ∀ p ∈ P.parts, (e ∩ p).Nonempty := by
  refine and_congr_right fun _ ↦ ⟨fun h P hP ↦ ?_, fun h X hX ↦ ?_⟩
  · obtain ⟨X, hX, himg⟩ := exists_isDPartition_of_finpartition P hP
    obtain ⟨e, heE, hall⟩ := h X hX
    refine ⟨e, heE, fun p hp ↦ ?_⟩
    rw [← himg] at hp
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hp
    obtain ⟨x, hxe, hxX⟩ := hall i
    exact ⟨x, Finset.mem_inter.2 ⟨hxe, hxX⟩⟩
  · obtain ⟨e, heE, hall⟩ := h hX.toFinpartition hX.card_toFinpartition_parts
    refine ⟨e, heE, fun i ↦ ?_⟩
    have hmem : X i ∈ hX.toFinpartition.parts := by
      rw [hX.toFinpartition_parts]
      exact Finset.mem_image_of_mem X (Finset.mem_univ i)
    obtain ⟨x, hx⟩ := hall (X i) hmem
    exact ⟨x, (Finset.mem_inter.1 hx).1, (Finset.mem_inter.1 hx).2⟩

/-- A `d`-uniform hypergraph on a finite vertex type `W` is arch-connected if for every
`d`-partition of `W`, some hyperedge intersects all `d` classes. -/
def IsArchConnected {d : ℕ} {W : Type*} [Fintype W] (H : TauCeti.UniformHypergraph d W) : Prop :=
  IsBlockingSet d Finset.univ H.edges

/-- Unfolding characterization of `IsArchConnected`. -/
theorem isArchConnected_def {d : ℕ} {W : Type*} [Fintype W] (H : TauCeti.UniformHypergraph d W) :
    IsArchConnected H ↔ IsBlockingSet d Finset.univ H.edges := by
  rfl

/-- Because every `TauCeti.UniformHypergraph d W` already has `d`-element edges, arch-connectedness
is equivalent to blocking every `d`-partition of `Finset.univ`. -/
theorem isArchConnected_iff_blocksPartition {d : ℕ} {W : Type*} [Fintype W]
    (H : TauCeti.UniformHypergraph d W) :
    IsArchConnected H ↔
      ∀ X : Fin d → Finset W, IsDPartition d Finset.univ X → BlocksPartition H.edges X := by
  rw [isArchConnected_def, isBlockingSet_def]
  exact and_iff_right H.edges_subset_powersetCard

/-- Pushes the edge family of a `d`-uniform hypergraph on `↥V` forward to `Finset (Finset α)`. -/
def hypergraphEdgesOn {α : Type*} {d : ℕ} {V : Finset α}
    (H : TauCeti.UniformHypergraph d ↥V) : Finset (Finset α) :=
  H.edges.map ⟨Finset.map (Function.Embedding.subtype (· ∈ V)),
    Finset.map_injective (Function.Embedding.subtype (· ∈ V))⟩

@[simp, grind =]
theorem card_hypergraphEdgesOn {α : Type*} {d : ℕ} {V : Finset α}
    (H : TauCeti.UniformHypergraph d ↥V) :
    (hypergraphEdgesOn H).card = H.edges.card := by
  exact Finset.card_map _

/-- A `d`-uniform hypergraph `H` on `↥V` is arch-connected if and only if its edge set on `V` is a
`d`-blocking set. -/
theorem isArchConnected_iff_isBlockingSet_hypergraphEdgesOn {α : Type*} {d : ℕ} {V : Finset α}
    (H : TauCeti.UniformHypergraph d ↥V) :
    IsArchConnected H ↔ IsBlockingSet d V (hypergraphEdgesOn H) := by
  have hV : (Finset.univ : Finset ↥V).map (Function.Embedding.subtype (· ∈ V)) = V := by
    ext a; simp
  rw [isArchConnected_def, ← isBlockingSet_map_iff (Function.Embedding.subtype (· ∈ V)), hV]
  rfl

/-- Bundles a family `E ⊆ V.powersetCard d` as a `TauCeti.UniformHypergraph d ↥V`. -/
noncomputable def toUniformHypergraph {α : Type*} {d : ℕ} {V : Finset α} {E : Finset (Finset α)}
    (hE : E ⊆ V.powersetCard d) : TauCeti.UniformHypergraph d ↥V :=
  let emb : ↥V ↪ α := Function.Embedding.subtype (· ∈ V)
  let mapEmb : Finset ↥V ↪ Finset α := ⟨Finset.map emb, Finset.map_injective emb⟩
  { edges := E.preimage mapEmb mapEmb.injective.injOn
    edge_card := fun e he ↦ by
      have heE : e.map emb ∈ E := Finset.mem_preimage.1 he
      simpa using (Finset.mem_powersetCard.1 (hE heE)).2 }

@[simp, grind =]
theorem hypergraphEdgesOn_toUniformHypergraph {α : Type*} {d : ℕ} {V : Finset α}
    {E : Finset (Finset α)} (hE : E ⊆ V.powersetCard d) :
    hypergraphEdgesOn (toUniformHypergraph hE) = E := by
  let emb : ↥V ↪ α := Function.Embedding.subtype (· ∈ V)
  have hV : (Finset.univ : Finset ↥V).map emb = V := by ext a; simp [emb]
  have hsub : E ⊆ ((Finset.univ : Finset ↥V).powersetCard d).map
      ⟨Finset.map emb, Finset.map_injective emb⟩ := by
    rw [map_powersetCard_eq emb d Finset.univ, hV]
    exact hE
  exact preimage_map_eq_of_subset_map ⟨Finset.map emb, Finset.map_injective emb⟩ hsub

@[simp, grind =]
theorem card_edges_toUniformHypergraph {α : Type*} {d : ℕ} {V : Finset α} {E : Finset (Finset α)}
    (hE : E ⊆ V.powersetCard d) : (toUniformHypergraph hE).edges.card = E.card := by
  rw [← card_hypergraphEdgesOn (toUniformHypergraph hE), hypergraphEdgesOn_toUniformHypergraph]

/-- A family `E ⊆ V.powersetCard d` is a `d`-blocking set on `V` if and only if its associated
`d`-uniform hypergraph on `↥V` is arch-connected. -/
theorem isArchConnected_toUniformHypergraph_iff {α : Type*} {d : ℕ} {V : Finset α}
    {E : Finset (Finset α)} (hE : E ⊆ V.powersetCard d) :
    IsArchConnected (toUniformHypergraph hE) ↔ IsBlockingSet d V E := by
  rw [isArchConnected_iff_isBlockingSet_hypergraphEdgesOn, hypergraphEdgesOn_toUniformHypergraph]

/-- The edge family of the spanning complete `d`-partite `d`-uniform hypergraph on `V` with parts
`X : Fin d → Finset α`: all `d`-element subsets of `V` that intersect every `X i`. -/
def completePartiteEdges {α : Type*} [DecidableEq α] {d : ℕ} (V : Finset α)
    (X : Fin d → Finset α) : Finset (Finset α) :=
  (V.powersetCard d).filter (fun e ↦ ∀ i, (e ∩ X i).Nonempty)

@[simp, grind =]
theorem mem_completePartiteEdges {α : Type*} [DecidableEq α] {d : ℕ} {V : Finset α}
    {X : Fin d → Finset α} {e : Finset α} :
    e ∈ completePartiteEdges V X ↔ e ∈ V.powersetCard d ∧ ∀ i, ∃ x ∈ e, x ∈ X i := by
  simp [completePartiteEdges, Finset.Nonempty]

/-- For every `d`-partition `X` of `V`, the spanning complete `d`-partite hypergraph
`completePartiteEdges V X` has at least one edge. -/
theorem completePartiteEdges_nonempty {α : Type*} [DecidableEq α] {d : ℕ} {V : Finset α}
    {X : Fin d → Finset α} (hX : IsDPartition d V X) :
    (completePartiteEdges V X).Nonempty := by
  obtain ⟨e, he, hall⟩ := (isBlockingSet_powersetCard d V).blocksPartition hX
  exact ⟨e, mem_completePartiteEdges.2 ⟨he, hall⟩⟩

/-- Turán-duality characterization: `E ⊆ V.powersetCard d` is a `d`-blocking set on `V` if and only
if its hypergraph complement `V.powersetCard d \ E` contains no spanning complete `d`-partite
subhypergraph `completePartiteEdges V X` for any `d`-partition `X` of `V`. -/
theorem isBlockingSet_iff_sdiff_not_superset_completePartiteEdges {α : Type*} [DecidableEq α]
    {d : ℕ} {V : Finset α} {E : Finset (Finset α)} (hE : E ⊆ V.powersetCard d) :
    IsBlockingSet d V E ↔
      ∀ X : Fin d → Finset α, IsDPartition d V X →
        ¬ (completePartiteEdges V X ⊆ V.powersetCard d \ E) := by
  rw [isBlockingSet_def, and_iff_right hE]
  refine forall₂_congr fun X _ ↦ ?_
  rw [blocksPartition_def]
  constructor
  · rintro ⟨e, heE, hall⟩ hsub
    have hmem : e ∈ V.powersetCard d \ E :=
      hsub (mem_completePartiteEdges.2 ⟨hE heE, hall⟩)
    exact (Finset.mem_sdiff.1 hmem).2 heE
  · intro hnot
    by_contra! hall_not
    refine hnot fun e he ↦ ?_
    obtain ⟨heV, hall⟩ := mem_completePartiteEdges.1 he
    refine Finset.mem_sdiff.2 ⟨heV, fun heE ↦ ?_⟩
    obtain ⟨i, hi⟩ := hall_not e heE
    obtain ⟨x, hxe, hxX⟩ := hall i
    exact hi x hxe hxX

/-- The minimum cardinality `φ_d(n)` of a `d`-blocking set on an `n`-element set. -/
noncomputable def minBlockingSize (d n : ℕ) : ℕ :=
  sInf {k : ℕ | ∃ E : Finset (Finset (Fin n)), IsBlockingSet d Finset.univ E ∧ E.card = k}

/-- Unfolding characterization of `minBlockingSize`. -/
theorem minBlockingSize_def (d n : ℕ) :
    minBlockingSize d n =
      sInf {k : ℕ | ∃ E : Finset (Finset (Fin n)), IsBlockingSet d Finset.univ E ∧ E.card = k} := by
  rfl

private lemma blockingSizes_nonempty (d n : ℕ) :
    {k : ℕ | ∃ E : Finset (Finset (Fin n)), IsBlockingSet d Finset.univ E ∧ E.card = k}.Nonempty :=
  ⟨((Finset.univ : Finset (Fin n)).powersetCard d).card,
    (Finset.univ : Finset (Fin n)).powersetCard d,
    isBlockingSet_powersetCard d Finset.univ, rfl⟩

/-- Every finite set `V` admits a `d`-blocking set of minimum possible cardinality
`minBlockingSize d V.card`. -/
theorem exists_isBlockingSet_card_eq_minBlockingSize {α : Type*} {V : Finset α} (d : ℕ) :
    ∃ E, IsBlockingSet d V E ∧ E.card = minBlockingSize d V.card := by
  obtain ⟨E₀, hE₀, hcard₀⟩ := Nat.sInf_mem (blockingSizes_nonempty d V.card)
  rw [← minBlockingSize_def] at hcard₀
  let e : Fin V.card ≃ ↥V := (Fintype.equivFinOfCardEq (Fintype.card_coe V)).symm
  let f : Fin V.card ↪ α := e.toEmbedding.trans (Function.Embedding.subtype (· ∈ V))
  have hfV : (Finset.univ : Finset (Fin V.card)).map f = V := by
    ext a
    simp only [Finset.mem_map, Finset.mem_univ, true_and, f, Function.Embedding.trans_apply,
      Equiv.coe_toEmbedding, Function.Embedding.coe_subtype]
    exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ (e i).2, fun ha ↦ ⟨e.symm ⟨a, ha⟩, by simp⟩⟩
  refine ⟨E₀.map ⟨Finset.map f, Finset.map_injective f⟩, ?_, ?_⟩
  · simpa [hfV] using hE₀.map f
  · simpa using hcard₀

/-- Every `d`-blocking set `E` on `V` has cardinality at least `minBlockingSize d V.card`. -/
theorem minBlockingSize_le_card {α : Type*} {d : ℕ} {V : Finset α} {E : Finset (Finset α)}
    (hE : IsBlockingSet d V E) : minBlockingSize d V.card ≤ E.card := by
  let e : Fin V.card ≃ ↥V := (Fintype.equivFinOfCardEq (Fintype.card_coe V)).symm
  let f : Fin V.card ↪ α := e.toEmbedding.trans (Function.Embedding.subtype (· ∈ V))
  let mapF : Finset (Fin V.card) ↪ Finset α := ⟨Finset.map f, Finset.map_injective f⟩
  have hfV : (Finset.univ : Finset (Fin V.card)).map f = V := by
    ext a
    simp only [Finset.mem_map, Finset.mem_univ, true_and, f, Function.Embedding.trans_apply,
      Equiv.coe_toEmbedding, Function.Embedding.coe_subtype]
    exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ (e i).2, fun ha ↦ ⟨e.symm ⟨a, ha⟩, by simp⟩⟩
  have hsub : E ⊆ ((Finset.univ : Finset (Fin V.card)).powersetCard d).map mapF := by
    rw [map_powersetCard_eq f d Finset.univ, hfV]
    exact hE.1
  let E₀ : Finset (Finset (Fin V.card)) := E.preimage mapF mapF.injective.injOn
  have hmapE₀ : E₀.map mapF = E := preimage_map_eq_of_subset_map mapF hsub
  have hB₀ : IsBlockingSet d (Finset.univ : Finset (Fin V.card)) E₀ := by
    rw [← isBlockingSet_map_iff f, hfV]
    change IsBlockingSet d V (E₀.map mapF)
    rwa [hmapE₀]
  have hcard₀ : E₀.card = E.card := by
    simpa using congrArg Finset.card hmapE₀
  exact Nat.sInf_le ⟨E₀, hB₀, hcard₀⟩

/-- When `n < d`, no `d`-partitions exist and the minimum `d`-blocking set has size `0`. -/
@[simp, grind =]
theorem minBlockingSize_eq_zero_of_lt {d n : ℕ} (h : n < d) : minBlockingSize d n = 0 := by
  have h0 : IsBlockingSet d (Finset.univ : Finset (Fin n)) ∅ :=
    isBlockingSet_empty_of_card_lt (by simpa using h)
  have hle := minBlockingSize_le_card h0
  simpa using hle

/-- Trivial upper bound `φ_d(n) ≤ n.choose d` coming from `V.powersetCard d`. -/
theorem minBlockingSize_le_choose (d n : ℕ) : minBlockingSize d n ≤ n.choose d := by
  have hle := minBlockingSize_le_card (isBlockingSet_powersetCard d (Finset.univ : Finset (Fin n)))
  simpa using hle

/-- For `d > 0`, the unique `d`-element ground set requires and is blocked by a single `d`-edge, so
`φ_d(d) = 1`. -/
theorem minBlockingSize_self {d : ℕ} (hd : 0 < d) : minBlockingSize d d = 1 := by
  apply le_antisymm
  · simpa using minBlockingSize_le_choose d d
  · obtain ⟨E, hE, hcard⟩ :=
      exists_isBlockingSet_card_eq_minBlockingSize (V := (Finset.univ : Finset (Fin d))) d
    simp only [Finset.card_univ, Fintype.card_fin] at hcard
    have hX : IsDPartition d (Finset.univ : Finset (Fin d)) (fun i ↦ {i}) := by
      refine ⟨fun i ↦ Finset.singleton_nonempty i, fun i j hij ↦ Finset.disjoint_singleton.2 hij,
        fun v ↦ ⟨fun _ ↦ ⟨v, Finset.mem_singleton_self v⟩, fun _ ↦ Finset.mem_univ v⟩⟩
    obtain ⟨e, heE, hall⟩ := hE.blocksPartition hX
    obtain ⟨_, _, _⟩ := hall ⟨0, hd⟩
    rw [← hcard]
    exact Finset.card_pos.2 ⟨e, heE⟩

end BlockingSet

/-! ### Exact values for `d = 1` and `d = 2` -/

section SmallUniformity

/-- A family `E` is a `1`-blocking set on `V` if and only if `E ⊆ V.powersetCard 1` and `E` is
nonempty whenever `V` is nonempty. -/
theorem isBlockingSet_one_iff {α : Type*} {V : Finset α} {E : Finset (Finset α)} :
    IsBlockingSet 1 V E ↔ E ⊆ V.powersetCard 1 ∧ (V.Nonempty → E.Nonempty) := by
  rw [isBlockingSet_def]
  refine and_congr_right fun hE ↦ ⟨fun h hV ↦ ?_, fun h X hX ↦ ?_⟩
  · obtain ⟨e, heE, -⟩ := h (fun _ ↦ V) (isDPartition_one_iff.2 ⟨hV, rfl⟩)
    exact ⟨e, heE⟩
  · obtain ⟨hV, hX0⟩ := isDPartition_one_iff.1 hX
    obtain ⟨e, heE⟩ := h hV
    obtain ⟨heV, he1⟩ := Finset.mem_powersetCard.1 (hE heE)
    obtain ⟨x, hxe⟩ := Finset.card_pos.1 (by omega : 0 < e.card)
    refine ⟨e, heE, fun i ↦ ⟨x, hxe, ?_⟩⟩
    rw [Fin.eq_zero i, hX0]
    exact heV hxe

/-- Any singleton edge `{{v}}` for `v ∈ V` forms a `1`-blocking set on `V`. -/
theorem isBlockingSet_one_singleton {α : Type*} {V : Finset α} {v : α} (hv : v ∈ V) :
    IsBlockingSet 1 V {{v}} := by
  refine isBlockingSet_one_iff.2 ⟨?_, fun _ ↦ Finset.singleton_nonempty _⟩
  rw [Finset.singleton_subset_iff, Finset.mem_powersetCard, Finset.singleton_subset_iff]
  exact ⟨hv, Finset.card_singleton v⟩

/-- For every `n ≥ 1`, the minimum size of a `1`-blocking set on `n` elements is `1`. -/
@[simp, grind =]
theorem minBlockingSize_one {n : ℕ} (hn : 1 ≤ n) : minBlockingSize 1 n = 1 := by
  apply le_antisymm
  · have hB := isBlockingSet_one_singleton (V := (Finset.univ : Finset (Fin n)))
      (Finset.mem_univ ⟨0, hn⟩)
    simpa using minBlockingSize_le_card hB
  · obtain ⟨E, hE, hcard⟩ :=
      exists_isBlockingSet_card_eq_minBlockingSize (V := (Finset.univ : Finset (Fin n))) 1
    simp only [Finset.card_univ, Fintype.card_fin] at hcard
    have hne : E.Nonempty := (isBlockingSet_one_iff.1 hE).2 ⟨⟨0, hn⟩, Finset.mem_univ _⟩
    rw [← hcard]
    exact hne.card_pos

private lemma exists_adj_of_walk_mem_notMem {W : Type*} {G : SimpleGraph W} {S : Set W}
    {u v : W} (p : G.Walk u v) (hu : u ∈ S) (hv : v ∉ S) :
    ∃ a b : W, a ∈ S ∧ b ∉ S ∧ G.Adj a b := by
  induction p with
  | nil => exact absurd hu hv
  | @cons x y z hadj q ih =>
    by_cases hy : y ∈ S
    · exact ih hy hv
    · exact ⟨x, y, hu, hy, hadj⟩

/-- Cut characterization of `SimpleGraph.Preconnected` on the subtype `↥W` of a finite set `W`:
`G` is preconnected if and only if every splitting of `W` into two nonempty disjoint subsets `Y, Z`
is crossed by at least one edge of `G`. -/
private theorem preconnected_iff_forall_two_partition {α : Type*} {W : Finset α}
    (G : SimpleGraph ↥W) :
    G.Preconnected ↔
      ∀ Y Z : Finset α, Y.Nonempty → Z.Nonempty → Disjoint Y Z →
        (∀ w, w ∈ W ↔ w ∈ Y ∨ w ∈ Z) →
        ∃ y z : ↥W, (y : α) ∈ Y ∧ (z : α) ∈ Z ∧ G.Adj y z := by
  constructor
  · intro hG Y Z hY hZ hYZ hW
    obtain ⟨y₀, hy₀⟩ := hY
    obtain ⟨z₀, hz₀⟩ := hZ
    have hy₀W : y₀ ∈ W := (hW y₀).2 (Or.inl hy₀)
    have hz₀W : z₀ ∈ W := (hW z₀).2 (Or.inr hz₀)
    obtain ⟨p⟩ := hG ⟨y₀, hy₀W⟩ ⟨z₀, hz₀W⟩
    have hz₀_not : z₀ ∉ (Y : Set α) := Finset.disjoint_right.1 hYZ hz₀
    obtain ⟨a, b, haY, hb_not, hadj⟩ :=
      exists_adj_of_walk_mem_notMem (S := {w : ↥W | (w : α) ∈ Y}) p hy₀ hz₀_not
    have hbZ : (b : α) ∈ Z := ((hW b).1 b.2).resolve_left hb_not
    exact ⟨a, b, haY, hbZ, hadj⟩
  · intro hcut u v
    classical
    by_contra huv
    let Y : Finset α := W.filter (fun a ↦ ∃ ha : a ∈ W, G.Reachable u ⟨a, ha⟩)
    let Z : Finset α := W.filter (fun a ↦ ∃ ha : a ∈ W, ¬ G.Reachable u ⟨a, ha⟩)
    have hY : Y.Nonempty := ⟨u.1, Finset.mem_filter.2 ⟨u.2, u.2, SimpleGraph.Reachable.rfl⟩⟩
    have hZ : Z.Nonempty := ⟨v.1, Finset.mem_filter.2 ⟨v.2, v.2, huv⟩⟩
    have hYZ : Disjoint Y Z := by
      rw [Finset.disjoint_left]
      intro a haY haZ
      obtain ⟨_, _, hr⟩ := Finset.mem_filter.1 haY
      obtain ⟨_, _, hnr⟩ := Finset.mem_filter.1 haZ
      exact hnr hr
    have hW : ∀ w, w ∈ W ↔ w ∈ Y ∨ w ∈ Z := by
      intro w
      simp only [Y, Z, Finset.mem_filter]
      refine ⟨fun hw ↦ ?_, fun h ↦ h.elim (fun hw ↦ hw.1) (fun hw ↦ hw.1)⟩
      by_cases hr : G.Reachable u ⟨w, hw⟩
      · exact Or.inl ⟨hw, hw, hr⟩
      · exact Or.inr ⟨hw, hw, hr⟩
    obtain ⟨y, z, hyY, hzZ, hadj⟩ := hcut Y Z hY hZ hYZ hW
    obtain ⟨_, _, hry⟩ := Finset.mem_filter.1 hyY
    obtain ⟨_, _, hnrz⟩ := Finset.mem_filter.1 hzZ
    exact hnrz (hry.trans hadj.reachable)

/-- The simple graph on `↥V` whose edges are the pairs `{u, v} ∈ E` for distinct `u, v ∈ V`. -/
def graphOfPairs {α : Type*} [DecidableEq α] (V : Finset α) (E : Finset (Finset α)) :
    SimpleGraph ↥V where
  Adj u v := (u : α) ≠ (v : α) ∧ ({(u : α), (v : α)} : Finset α) ∈ E
  symm := ⟨fun u v h ↦ ⟨h.1.symm, Finset.pair_comm (u : α) (v : α) ▸ h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

@[simp, grind =]
theorem graphOfPairs_adj {α : Type*} [DecidableEq α] {V : Finset α} {E : Finset (Finset α)}
    {u v : ↥V} :
    (graphOfPairs V E).Adj u v ↔ (u : α) ≠ (v : α) ∧ ({(u : α), (v : α)} : Finset α) ∈ E := by
  rfl

/-- Decidability of adjacency in `graphOfPairs V E` whenever equality on `α` is decidable. -/
instance instDecidableRelGraphOfPairsAdj {α : Type*} [DecidableEq α] (V : Finset α)
    (E : Finset (Finset α)) : DecidableRel (graphOfPairs V E).Adj :=
  fun _ _ ↦ decidable_of_iff' _ graphOfPairs_adj

/-- On a nonempty finite set `V`, a family `E` is a `2`-blocking set if and only if
`E ⊆ V.powersetCard 2` and the associated graph `graphOfPairs V E` on `↥V` is connected. -/
theorem isBlockingSet_two_iff_connected {α : Type*} [DecidableEq α] {V : Finset α}
    (hV : V.Nonempty) {E : Finset (Finset α)} :
    IsBlockingSet 2 V E ↔ E ⊆ V.powersetCard 2 ∧ (graphOfPairs V E).Connected := by
  have hne : Nonempty ↥V := hV.coe_sort
  rw [isBlockingSet_def, SimpleGraph.connected_iff, and_iff_left hne,
    preconnected_iff_forall_two_partition]
  refine and_congr_right fun hE ↦ ⟨fun h Y Z hY hZ hYZ hW ↦ ?_, fun h X hX ↦ ?_⟩
  · let P : Fin 2 → Finset α := fun i ↦ if i = 0 then Y else Z
    have hP : IsDPartition 2 V P := by
      refine ⟨Fin.forall_fin_two.2 ⟨hY, hZ⟩, ?_, fun w ↦ ?_⟩
      · intro i j hij
        fin_cases i <;> fin_cases j
        · exact absurd rfl hij
        · exact hYZ
        · exact hYZ.symm
        · exact absurd rfl hij
      · simpa [Fin.exists_fin_two, P] using hW w
    obtain ⟨e, heE, hall⟩ := h P hP
    obtain ⟨y, hye, hyY⟩ := hall 0
    obtain ⟨z, hze, hzZ⟩ := hall 1
    have hyY' : y ∈ Y := by simpa [P] using hyY
    have hzZ' : z ∈ Z := by simpa [P] using hzZ
    have hyz : y ≠ z := Finset.disjoint_left.1 hYZ hyY' ∘ (· ▸ hzZ')
    have hcard_e : e.card = 2 := (Finset.mem_powersetCard.1 (hE heE)).2
    have hsub : ({y, z} : Finset α) ⊆ e :=
      Finset.insert_subset_iff.2 ⟨hye, Finset.singleton_subset_iff.2 hze⟩
    have heq : ({y, z} : Finset α) = e :=
      Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hyz, hcard_e])
    exact ⟨⟨y, (hW y).2 (Or.inl hyY')⟩, ⟨z, (hW z).2 (Or.inr hzZ')⟩,
      hyY', hzZ', hyz, heq ▸ heE⟩
  · have hW : ∀ w, w ∈ V ↔ w ∈ X 0 ∨ w ∈ X 1 := by
      intro w
      simpa [Fin.exists_fin_two] using hX.mem_iff (v := w)
    obtain ⟨y, z, hy0, hz1, _, heE⟩ :=
      h (X 0) (X 1) (hX.nonempty 0) (hX.nonempty 1) (hX.disjoint (by decide)) hW
    refine ⟨{(y : α), (z : α)}, heE, Fin.forall_fin_two.2 ⟨?_, ?_⟩⟩
    · exact ⟨y, Finset.mem_insert_self _ _, hy0⟩
    · exact ⟨z, Finset.mem_insert_of_mem (Finset.mem_singleton_self _), hz1⟩

private lemma sym2_eq_of_pair_eq {α : Type*} [DecidableEq α] {W : Finset α}
    {u₁ v₁ u₂ v₂ : ↥W} (hne : (u₁ : α) ≠ (v₁ : α))
    (hpair : ({(u₁ : α), (v₁ : α)} : Finset α) = {(u₂ : α), (v₂ : α)}) :
    s(u₁, v₁) = s(u₂, v₂) := by
  have hu₁ : (u₁ : α) ∈ ({(u₂ : α), (v₂ : α)} : Finset α) := hpair ▸ Finset.mem_insert_self _ _
  have hv₁ : (v₁ : α) ∈ ({(u₂ : α), (v₂ : α)} : Finset α) :=
    hpair ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  rw [Sym2.eq_iff]
  rcases Finset.mem_insert.1 hu₁ with hu₁_eq | hu₁_eq <;>
    rcases Finset.mem_insert.1 hv₁ with hv₁_eq | hv₁_eq
  · exact absurd (hu₁_eq.trans hv₁_eq.symm) hne
  · rw [Finset.mem_singleton] at hv₁_eq
    exact Or.inl ⟨Subtype.ext hu₁_eq, Subtype.ext hv₁_eq⟩
  · rw [Finset.mem_singleton] at hu₁_eq
    exact Or.inr ⟨Subtype.ext hu₁_eq, Subtype.ext hv₁_eq⟩
  · rw [Finset.mem_singleton] at hu₁_eq hv₁_eq
    exact absurd (hu₁_eq.trans hv₁_eq.symm) hne

/-- When `E ⊆ V.powersetCard 2`, the edge finset of `graphOfPairs V E` has the same cardinality as
`E`. -/
theorem card_edgeFinset_graphOfPairs {α : Type*} [DecidableEq α] {V : Finset α}
    {E : Finset (Finset α)} [DecidableRel (graphOfPairs V E).Adj] (hE : E ⊆ V.powersetCard 2) :
    (graphOfPairs V E).edgeFinset.card = E.card := by
  let pairOfSym2 : Sym2 ↥V → Finset α :=
    Sym2.lift ⟨fun u v ↦ {(u : α), (v : α)}, fun _ _ ↦ Finset.pair_comm _ _⟩
  refine Finset.card_bij (fun m _ ↦ pairOfSym2 m) ?_ ?_ ?_
  · refine Sym2.ind fun u v hm ↦ ?_
    exact (SimpleGraph.mem_edgeFinset.1 hm).2
  · refine Sym2.ind fun u₁ v₁ hm₁ ↦ Sym2.ind fun u₂ v₂ _ heq ↦ ?_
    exact sym2_eq_of_pair_eq (SimpleGraph.mem_edgeFinset.1 hm₁).1 heq
  · intro e heE
    obtain ⟨heV, he2⟩ := Finset.mem_powersetCard.1 (hE heE)
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.1 he2
    have ha : a ∈ V := heV (Finset.mem_insert_self _ _)
    have hb : b ∈ V := heV (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    exact ⟨s(⟨a, ha⟩, ⟨b, hb⟩), SimpleGraph.mem_edgeFinset.2 ⟨hab, heE⟩, rfl⟩

/-- For every `n ≥ 1`, the minimum size of a `2`-blocking set on `n` elements is `n - 1`. -/
theorem minBlockingSize_two {n : ℕ} (hn : 1 ≤ n) : minBlockingSize 2 n = n - 1 := by
  apply le_antisymm
  · let v₀ : Fin n := ⟨0, hn⟩
    let E : Finset (Finset (Fin n)) := (Finset.univ.erase v₀).image (fun u ↦ {v₀, u})
    have hE_sub : E ⊆ (Finset.univ : Finset (Fin n)).powersetCard 2 := by
      intro e he
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 he
      have huv : v₀ ≠ u := (Finset.mem_erase.1 hu).1.symm
      exact Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, Finset.card_pair huv⟩
    have hB : IsBlockingSet 2 (Finset.univ : Finset (Fin n)) E := by
      refine ⟨hE_sub, fun X hX ↦ ?_⟩
      obtain ⟨i, hi⟩ := hX.mem_iff.1 (Finset.mem_univ v₀)
      fin_cases i
      · obtain ⟨u, hu1⟩ := hX.nonempty 1
        have huv : u ≠ v₀ := fun h ↦ Finset.disjoint_left.1 (hX.disjoint (by decide)) hi (h ▸ hu1)
        refine ⟨{v₀, u}, Finset.mem_image_of_mem _ (Finset.mem_erase.2 ⟨huv, Finset.mem_univ u⟩),
          Fin.forall_fin_two.2 ⟨?_, ?_⟩⟩
        · exact ⟨v₀, Finset.mem_insert_self _ _, hi⟩
        · exact ⟨u, Finset.mem_insert_of_mem (Finset.mem_singleton_self _), hu1⟩
      · obtain ⟨u, hu0⟩ := hX.nonempty 0
        have huv : u ≠ v₀ := fun h ↦ Finset.disjoint_left.1 (hX.disjoint (by decide)) hu0 (h ▸ hi)
        refine ⟨{v₀, u}, Finset.mem_image_of_mem _ (Finset.mem_erase.2 ⟨huv, Finset.mem_univ u⟩),
          Fin.forall_fin_two.2 ⟨?_, ?_⟩⟩
        · exact ⟨u, Finset.mem_insert_of_mem (Finset.mem_singleton_self _), hu0⟩
        · exact ⟨v₀, Finset.mem_insert_self _ _, hi⟩
    have hinj : Set.InjOn (fun u : Fin n ↦ ({v₀, u} : Finset (Fin n))) (Finset.univ.erase v₀) := by
      intro u₁ hu₁ u₂ _ heq
      dsimp only at heq
      have hne₁ : u₁ ≠ v₀ := (Finset.mem_erase.1 hu₁).1
      have hmem : u₁ ∈ ({v₀, u₂} : Finset (Fin n)) :=
        heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      rcases Finset.mem_insert.1 hmem with rfl | hmem
      · exact absurd rfl hne₁
      · exact Finset.mem_singleton.1 hmem
    have hcard : E.card = n - 1 := by
      rw [Finset.card_image_of_injOn hinj, Finset.card_erase_of_mem (Finset.mem_univ v₀),
        Finset.card_univ, Fintype.card_fin]
    simpa [hcard] using minBlockingSize_le_card hB
  · obtain ⟨E, hE, hcard⟩ :=
      exists_isBlockingSet_card_eq_minBlockingSize (V := (Finset.univ : Finset (Fin n))) 2
    simp only [Finset.card_univ, Fintype.card_fin] at hcard
    classical
    have huniv : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
    have hconn : (graphOfPairs Finset.univ E).Connected :=
      ((isBlockingSet_two_iff_connected huniv).1 hE).2
    have hle := hconn.card_vert_le_card_edgeSet_add_one
    rw [Nat.card_eq_fintype_card, Fintype.card_coe, Finset.card_univ, Fintype.card_fin,
      Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card,
      card_edgeFinset_graphOfPairs hE.1, hcard] at hle
    omega

end SmallUniformity

/-! ### Link graph `G_E(X)`, connectivity characterization, and `d = 3` lower bound -/

section LinkGraph

/-- For a ground set `V`, a family `E` of subsets, and an arbitrary finite set `X` (not required
to satisfy `X ⊆ V`), `linkGraph V E X` is the simple graph `G_E(X)` on vertex set `V \ X` in which
distinct vertices `y, z ∈ V \ X` are adjacent whenever `{x, y, z} ∈ E` for some `x ∈ X`. -/
def linkGraph {α : Type*} [DecidableEq α] (V : Finset α) (E : Finset (Finset α))
    (X : Finset α) : SimpleGraph ↥(V \ X) where
  Adj y z := (y : α) ≠ (z : α) ∧ ∃ x ∈ X, ({x, (y : α), (z : α)} : Finset α) ∈ E
  symm := ⟨fun y z h ↦ ⟨h.1.symm, let ⟨x, hx, he⟩ := h.2;
    ⟨x, hx, congrArg (insert x) (Finset.pair_comm (y : α) (z : α)) ▸ he⟩⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

@[simp, grind =]
theorem linkGraph_adj {α : Type*} [DecidableEq α] {V : Finset α} {E : Finset (Finset α)}
    {X : Finset α} {y z : ↥(V \ X)} :
    (linkGraph V E X).Adj y z ↔
      (y : α) ≠ (z : α) ∧ ∃ x ∈ X, ({x, (y : α), (z : α)} : Finset α) ∈ E := by
  rfl

/-- Decidability of adjacency in `linkGraph V E X` whenever equality on `α` is decidable. -/
instance instDecidableRelLinkGraphAdj {α : Type*} [DecidableEq α] (V : Finset α)
    (E : Finset (Finset α)) (X : Finset α) : DecidableRel (linkGraph V E X).Adj :=
  fun _ _ ↦ decidable_of_iff' _ linkGraph_adj

/-- Monotonicity of `linkGraph V E X` in the hyperedge family `E`. -/
theorem linkGraph_mono {α : Type*} [DecidableEq α] {V : Finset α} {E E' : Finset (Finset α)}
    {X : Finset α} (h : E ⊆ E') : linkGraph V E X ≤ linkGraph V E' X :=
  fun _ _ hadj ↦ ⟨hadj.1, let ⟨x, hx, he⟩ := hadj.2; ⟨x, hx, h he⟩⟩

/-- When `X = ∅`, `linkGraph V E ∅` has no edges. -/
@[simp, grind =]
theorem linkGraph_empty_right {α : Type*} [DecidableEq α] (V : Finset α) (E : Finset (Finset α)) :
    linkGraph V E ∅ = ⊥ := by
  ext y z
  simp

/-- When `E = ∅`, `linkGraph V ∅ X` has no edges. -/
@[simp, grind =]
theorem linkGraph_empty_edges {α : Type*} [DecidableEq α] (V : Finset α) (X : Finset α) :
    linkGraph V ∅ X = ⊥ := by
  ext y z
  simp

/-- Enlarging `X` preserves adjacency between any two vertices remaining in `V \ X₂`. -/
theorem linkGraph_adj_of_subset_right {α : Type*} [DecidableEq α] {V : Finset α}
    {E : Finset (Finset α)} {X₁ X₂ : Finset α} (hX : X₁ ⊆ X₂) {y z : α}
    (hy₁ : y ∈ V \ X₁) (hz₁ : z ∈ V \ X₁) (hy₂ : y ∈ V \ X₂) (hz₂ : z ∈ V \ X₂)
    (hadj : (linkGraph V E X₁).Adj ⟨y, hy₁⟩ ⟨z, hz₁⟩) :
    (linkGraph V E X₂).Adj ⟨y, hy₂⟩ ⟨z, hz₂⟩ :=
  ⟨hadj.1, let ⟨x, hx, he⟩ := hadj.2; ⟨x, hX hx, he⟩⟩

/-- Preconnectedness link-graph characterization of `3`-blocking sets: for `E ⊆ V.powersetCard 3`,
`E` is a `3`-blocking set on `V` if and only if `linkGraph V E X` is preconnected for every
nonempty subset `X ⊆ V`. -/
theorem isBlockingSet_three_iff_linkGraph_preconnected {α : Type*} [DecidableEq α]
    {V : Finset α} {E : Finset (Finset α)} (hE : E ⊆ V.powersetCard 3) :
    IsBlockingSet 3 V E ↔ ∀ X ⊆ V, X.Nonempty → (linkGraph V E X).Preconnected := by
  rw [isBlockingSet_def, and_iff_right hE]
  constructor
  · intro hB X hXV hX
    rw [preconnected_iff_forall_two_partition]
    intro Y Z hY hZ hYZ hW
    have hYV : Y ⊆ V \ X := fun a ha ↦ (hW a).2 (Or.inl ha)
    have hZV : Z ⊆ V \ X := fun a ha ↦ (hW a).2 (Or.inr ha)
    have hXY : Disjoint X Y := Finset.disjoint_left.2 fun a haX haY ↦
      (Finset.mem_sdiff.1 (hYV haY)).2 haX
    have hXZ : Disjoint X Z := Finset.disjoint_left.2 fun a haX haZ ↦
      (Finset.mem_sdiff.1 (hZV haZ)).2 haX
    let P : Fin 3 → Finset α := fun i ↦ if i = 0 then X else if i = 1 then Y else Z
    have hP : IsDPartition 3 V P := by
      refine ⟨?_, ?_, ?_⟩
      · intro i
        fin_cases i
        · exact hX
        · exact hY
        · exact hZ
      · intro i j hij
        fin_cases i <;> fin_cases j
        · exact absurd rfl hij
        · exact hXY
        · exact hXZ
        · exact hXY.symm
        · exact absurd rfl hij
        · exact hYZ
        · exact hXZ.symm
        · exact hYZ.symm
        · exact absurd rfl hij
      · intro v
        constructor
        · intro hv
          by_cases hvX : v ∈ X
          · exact ⟨0, hvX⟩
          · rcases (hW v).1 (Finset.mem_sdiff.2 ⟨hv, hvX⟩) with hvY | hvZ
            · exact ⟨1, hvY⟩
            · exact ⟨2, hvZ⟩
        · rintro ⟨i, hvi⟩
          fin_cases i
          · exact hXV hvi
          · exact (Finset.mem_sdiff.1 (hYV hvi)).1
          · exact (Finset.mem_sdiff.1 (hZV hvi)).1
    obtain ⟨e, heE, hall⟩ := hB P hP
    obtain ⟨x, hxe, hxX⟩ := hall 0
    obtain ⟨y, hye, hyY⟩ := hall 1
    obtain ⟨z, hze, hzZ⟩ := hall 2
    have hxX' : x ∈ X := by simpa [P] using hxX
    have hyY' : y ∈ Y := by simpa [P] using hyY
    have hzZ' : z ∈ Z := by simpa [P] using hzZ
    have hxy : x ≠ y := fun h ↦ Finset.disjoint_left.1 hXY hxX' (h ▸ hyY')
    have hxz : x ≠ z := fun h ↦ Finset.disjoint_left.1 hXZ hxX' (h ▸ hzZ')
    have hyz : y ≠ z := fun h ↦ Finset.disjoint_left.1 hYZ hyY' (h ▸ hzZ')
    have hx_not_yz : x ∉ ({y, z} : Finset α) := by simp [hxy, hxz]
    have hcard_xyz : ({x, y, z} : Finset α).card = 3 := by
      rw [Finset.card_insert_of_notMem hx_not_yz, Finset.card_pair hyz]
    have hsub : ({x, y, z} : Finset α) ⊆ e :=
      Finset.insert_subset_iff.2 ⟨hxe,
        Finset.insert_subset_iff.2 ⟨hye, Finset.singleton_subset_iff.2 hze⟩⟩
    have hcard_e : e.card = 3 := (Finset.mem_powersetCard.1 (hE heE)).2
    have heq : ({x, y, z} : Finset α) = e :=
      Finset.eq_of_subset_of_card_le hsub (by rw [hcard_xyz, hcard_e])
    exact ⟨⟨y, hYV hyY'⟩, ⟨z, hZV hzZ'⟩, hyY', hzZ', hyz, x, hxX', heq ▸ heE⟩
  · intro hconn P hP
    have h0V : P 0 ⊆ V := hP.subset 0
    have hpre := (preconnected_iff_forall_two_partition (linkGraph V E (P 0))).1
      (hconn (P 0) h0V (hP.nonempty 0))
    have hW : ∀ w, w ∈ V \ P 0 ↔ w ∈ P 1 ∨ w ∈ P 2 := by
      intro w
      rw [Finset.mem_sdiff]
      constructor
      · rintro ⟨hwV, hw0⟩
        obtain ⟨i, hwi⟩ := hP.mem_iff.1 hwV
        fin_cases i
        · exact absurd hwi hw0
        · exact Or.inl hwi
        · exact Or.inr hwi
      · rintro (hw1 | hw2)
        · exact ⟨hP.subset 1 hw1, Finset.disjoint_right.1 (hP.disjoint (by decide)) hw1⟩
        · exact ⟨hP.subset 2 hw2, Finset.disjoint_right.1 (hP.disjoint (by decide)) hw2⟩
    obtain ⟨y, z, hy1, hz2, _, x, hx0, heE⟩ :=
      hpre (P 1) (P 2) (hP.nonempty 1) (hP.nonempty 2) (hP.disjoint (by decide)) hW
    refine ⟨{x, (y : α), (z : α)}, heE, ?_⟩
    intro i
    fin_cases i
    · exact ⟨x, Finset.mem_insert_self _ _, hx0⟩
    · exact ⟨y, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), hy1⟩
    · exact ⟨z, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)),
        hz2⟩

/-- Connectedness link-graph characterization of `3`-blocking sets: for `E ⊆ V.powersetCard 3`,
`E` is a `3`-blocking set on `V` if and only if `linkGraph V E X` is connected for every nonempty
proper subset `X ⊂ V`. -/
theorem isBlockingSet_three_iff_linkGraph_connected {α : Type*} [DecidableEq α]
    {V : Finset α} {E : Finset (Finset α)} (hE : E ⊆ V.powersetCard 3) :
    IsBlockingSet 3 V E ↔ ∀ X ⊆ V, X.Nonempty → X ⊂ V → (linkGraph V E X).Connected := by
  rw [isBlockingSet_three_iff_linkGraph_preconnected hE]
  refine forall₂_congr fun X hXV ↦ forall_congr' fun _ ↦ ?_
  constructor
  · intro hpre hXlt
    have hne : (V \ X).Nonempty := Finset.sdiff_nonempty.2 (fun hVsub ↦ hXlt.not_ge hVsub)
    have hcoe : Nonempty ↥(V \ X) := hne.coe_sort
    exact (SimpleGraph.connected_iff _).2 ⟨hpre, hcoe⟩
  · intro hconn
    by_cases hXeq : X = V
    · subst hXeq
      have hsub : Subsingleton ↥(X \ X) := ⟨fun a _ ↦ absurd a.2 (by simp)⟩
      exact SimpleGraph.Preconnected.of_subsingleton
    · exact (hconn (Finset.ssubset_iff_subset_ne.2 ⟨hXV, hXeq⟩)).preconnected

/-- Counterexample showing that `X.Nonempty` cannot be dropped from the link-graph characterization:
on `V = Finset.univ : Finset (Fin 3)` with `E = {Finset.univ}`, `E` is a `3`-blocking set on `V`
and `∅ ⊆ V`, yet `linkGraph V E ∅` is neither preconnected nor connected. -/
theorem characterization_counterexample_empty_set :
    let V : Finset (Fin 3) := Finset.univ
    let E : Finset (Finset (Fin 3)) := {Finset.univ}
    IsBlockingSet 3 V E ∧ ∅ ⊆ V ∧ ¬ (linkGraph V E ∅).Preconnected ∧
      ¬ (linkGraph V E ∅).Connected := by
  intro V E
  have hpow : V.powersetCard 3 = E := by
    change V.powersetCard 3 = {V}
    rw [← Finset.powersetCard_self V]
    congr 1
  have hB : IsBlockingSet 3 V E := hpow ▸ isBlockingSet_powersetCard 3 V
  have hnot_pre : ¬ (linkGraph V E ∅).Preconnected := by
    rw [linkGraph_empty_right]
    intro hpre
    let u : ↥(V \ ∅) := ⟨0, by simp [V]⟩
    let v : ↥(V \ ∅) := ⟨1, by simp [V]⟩
    have huv : u = v := SimpleGraph.reachable_bot.1 (hpre u v)
    have h01 : (0 : Fin 3) = 1 := congrArg Subtype.val huv
    omega
  exact ⟨hB, Finset.empty_subset V, hnot_pre, fun hc ↦ hnot_pre hc.preconnected⟩

/-- For any `E ⊆ V.powersetCard 3` and any vertex `x : α`, the edges of `linkGraph V E {x}` are in
bijection with the triples in `E` containing `x`. -/
theorem card_edgeFinset_linkGraph_singleton {α : Type*} [DecidableEq α] {V : Finset α}
    {E : Finset (Finset α)} (x : α) [DecidableRel (linkGraph V E {x}).Adj]
    (hE : E ⊆ V.powersetCard 3) :
    (linkGraph V E {x}).edgeFinset.card = (E.filter (x ∈ ·)).card := by
  let tripleOfSym2 : Sym2 ↥(V \ {x}) → Finset α :=
    Sym2.lift ⟨fun y z ↦ {x, (y : α), (z : α)},
      fun _ _ ↦ congrArg (insert x) (Finset.pair_comm _ _)⟩
  refine Finset.card_bij (fun m _ ↦ tripleOfSym2 m) ?_ ?_ ?_
  · refine Sym2.ind fun y z hm ↦ ?_
    obtain ⟨_, x', hx', heE⟩ := SimpleGraph.mem_edgeFinset.1 hm
    rw [Finset.mem_singleton] at hx'
    subst hx'
    exact Finset.mem_filter.2 ⟨heE, Finset.mem_insert_self _ _⟩
  · refine Sym2.ind fun y₁ z₁ hm₁ ↦ Sym2.ind fun y₂ z₂ _ heq ↦ ?_
    have hadj₁ : (linkGraph V E {x}).Adj y₁ z₁ := SimpleGraph.mem_edgeFinset.1 hm₁
    have htriple : ({x, (y₁ : α), (z₁ : α)} : Finset α) = {x, (y₂ : α), (z₂ : α)} := heq
    have hy₁x : x ≠ (y₁ : α) := fun h ↦
      (Finset.mem_sdiff.1 y₁.2).2 (Finset.mem_singleton.2 h.symm)
    have hz₁x : x ≠ (z₁ : α) := fun h ↦
      (Finset.mem_sdiff.1 z₁.2).2 (Finset.mem_singleton.2 h.symm)
    have hy₂x : x ≠ (y₂ : α) := fun h ↦
      (Finset.mem_sdiff.1 y₂.2).2 (Finset.mem_singleton.2 h.symm)
    have hz₂x : x ≠ (z₂ : α) := fun h ↦
      (Finset.mem_sdiff.1 z₂.2).2 (Finset.mem_singleton.2 h.symm)
    have hx_not₁ : x ∉ ({(y₁ : α), (z₁ : α)} : Finset α) := by simp [hy₁x, hz₁x]
    have hx_not₂ : x ∉ ({(y₂ : α), (z₂ : α)} : Finset α) := by simp [hy₂x, hz₂x]
    have hpair : ({(y₁ : α), (z₁ : α)} : Finset α) = {(y₂ : α), (z₂ : α)} := by
      have herase := congrArg (fun s : Finset α ↦ s.erase x) htriple
      simpa [Finset.erase_insert hx_not₁, Finset.erase_insert hx_not₂] using herase
    exact sym2_eq_of_pair_eq hadj₁.1 hpair
  · intro e he
    obtain ⟨heE, hxe⟩ := Finset.mem_filter.1 he
    obtain ⟨heV, he3⟩ := Finset.mem_powersetCard.1 (hE heE)
    have hcard_erase : (e.erase x).card = 2 := by
      rw [Finset.card_erase_of_mem hxe, he3]
    obtain ⟨a, b, hab, herase⟩ := Finset.card_eq_two.1 hcard_erase
    have ha_erase : a ∈ e.erase x := herase ▸ Finset.mem_insert_self _ _
    have hb_erase : b ∈ e.erase x :=
      herase ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    have haVX : a ∈ V \ {x} := Finset.mem_sdiff.2
      ⟨heV (Finset.mem_of_mem_erase ha_erase),
        Finset.mem_singleton.not.2 (Finset.ne_of_mem_erase ha_erase)⟩
    have hbVX : b ∈ V \ {x} := Finset.mem_sdiff.2
      ⟨heV (Finset.mem_of_mem_erase hb_erase),
        Finset.mem_singleton.not.2 (Finset.ne_of_mem_erase hb_erase)⟩
    have hins : ({x, a, b} : Finset α) = e := by
      simpa [herase] using Finset.insert_erase hxe
    refine ⟨s(⟨a, haVX⟩, ⟨b, hbVX⟩), SimpleGraph.mem_edgeFinset.2 ?_, hins⟩
    exact ⟨hab, x, Finset.mem_singleton_self x, hins.symm ▸ heE⟩

/-- For every `3`-blocking set `E` on a finite set `V` with `2 ≤ V.card` and every `x ∈ V`, the
singleton link graph `linkGraph V E {x}` on `V \ {x}` is connected. -/
theorem linkGraph_singleton_connected_of_isBlockingSet_three {α : Type*} [DecidableEq α]
    {V : Finset α} {E : Finset (Finset α)} (hB : IsBlockingSet 3 V E) (hV : 2 ≤ V.card)
    {x : α} (hx : x ∈ V) :
    (linkGraph V E {x}).Connected := by
  have hsub : {x} ⊆ V := Finset.singleton_subset_iff.2 hx
  have hssub : {x} ⊂ V := Finset.ssubset_iff_subset_ne.2 ⟨hsub, fun heq ↦ by
    have h1 : ({x} : Finset α).card = 1 := Finset.card_singleton x
    rw [heq] at h1
    omega⟩
  exact (isBlockingSet_three_iff_linkGraph_connected hB.1).1 hB {x} hsub
    (Finset.singleton_nonempty x) hssub

/-- In any `3`-blocking set `E` on `V`, every vertex `x ∈ V` belongs to at least `V.card - 2`
triples of `E`. -/
theorem sub_two_le_card_filter_mem_of_isBlockingSet_three {α : Type*} [DecidableEq α]
    {V : Finset α} {E : Finset (Finset α)} (hB : IsBlockingSet 3 V E) {x : α} (hx : x ∈ V) :
    V.card - 2 ≤ (E.filter (x ∈ ·)).card := by
  by_cases hV : 2 ≤ V.card
  · classical
    have hconn := linkGraph_singleton_connected_of_isBlockingSet_three hB hV hx
    have hle := hconn.card_vert_le_card_edgeSet_add_one
    rw [Nat.card_eq_fintype_card, Fintype.card_coe,
      Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.2 hx), Finset.card_singleton,
      Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card,
      card_edgeFinset_linkGraph_singleton x hB.1] at hle
    omega
  · omega

/-- Double-counting lower bound for `3`-blocking sets: any `3`-blocking set `E` on `V` satisfies
`V.card * (V.card - 2) ≤ 3 * E.card`. -/
theorem three_mul_card_ge_of_isBlockingSet_three {α : Type*} {V : Finset α}
    {E : Finset (Finset α)} (hB : IsBlockingSet 3 V E) :
    V.card * (V.card - 2) ≤ 3 * E.card := by
  classical
  have hsum_V : V.card * (V.card - 2) ≤ ∑ x ∈ V, ∑ e ∈ E, (if x ∈ e then 1 else 0) := by
    calc
      V.card * (V.card - 2) = ∑ _x ∈ V, (V.card - 2) := by simp
      _ ≤ ∑ x ∈ V, (E.filter (x ∈ ·)).card :=
        Finset.sum_le_sum fun x hx ↦ sub_two_le_card_filter_mem_of_isBlockingSet_three hB hx
      _ = ∑ x ∈ V, ∑ e ∈ E, (if x ∈ e then 1 else 0) := by
        simp_rw [Finset.card_filter]
  have hsum_E : (∑ e ∈ E, ∑ x ∈ V, (if x ∈ e then 1 else 0)) = 3 * E.card := by
    have hinner : ∀ e ∈ E, (∑ x ∈ V, (if x ∈ e then 1 else 0)) = 3 := by
      intro e heE
      rw [← Finset.card_filter, Finset.filter_mem_eq_inter,
        Finset.inter_eq_right.2 (hB.subset_ground heE)]
      exact hB.card_eq heE
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, smul_eq_mul, mul_comm]
  rw [Finset.sum_comm, hsum_E] at hsum_V
  exact hsum_V

/-- Natural-number lower bound `n * (n - 2) ≤ 3 * φ_3(n)` for all `n : ℕ`. -/
theorem three_mul_minBlockingSize_three_ge (n : ℕ) :
    n * (n - 2) ≤ 3 * minBlockingSize 3 n := by
  obtain ⟨E, hB, hcard⟩ :=
    exists_isBlockingSet_card_eq_minBlockingSize (V := (Finset.univ : Finset (Fin n))) 3
  have hle := three_mul_card_ge_of_isBlockingSet_three hB
  simpa [hcard] using hle

/-- Exact ceiling lower bound `⌈n(n - 2) / 3⌉ ≤ φ_3(n)` for all `n : ℕ`. -/
theorem ceil_le_minBlockingSize_three (n : ℕ) :
    ⌈((n : ℚ) * ((n : ℚ) - 2)) / 3⌉ ≤ (minBlockingSize 3 n : ℤ) := by
  rw [Int.ceil_le, Int.cast_natCast]
  by_cases hn : 2 ≤ n
  · rw [div_le_iff₀ (by norm_num : (0 : ℚ) < 3)]
    have hsub : (n : ℚ) - 2 = ((n - 2 : ℕ) : ℚ) := by
      simpa using (Nat.cast_sub hn).symm
    rw [hsub, mul_comm _ (3 : ℚ)]
    exact_mod_cast three_mul_minBlockingSize_three_ge n
  · have hnonneg : (0 : ℚ) ≤ (minBlockingSize 3 n : ℚ) := Nat.cast_nonneg _
    have hnonpos : ((n : ℚ) * ((n : ℚ) - 2)) / 3 ≤ 0 := by
      rcases (by omega : n = 0 ∨ n = 1) with rfl | rfl <;> norm_num
    exact hnonpos.trans hnonneg

end LinkGraph

end Papers.arxiv_2505_15362

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruixi Luo, Taikun Zhu, Kai Jin, "Sum-of-Max
   Chain Partition of a Tree", arXiv:2503.11526, https://arxiv.org/abs/2503.11526. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_11526.StructuralLemmas
public import Papers.arxiv_2503_11526.BinomialHeapDelete
public import Papers.arxiv_2503_11526.DisjointSetRep

/-!
# Sum-of-Max Chain Partition: Algorithm State, Time Breakdown, and Invariants

This module defines the shared state structures, phase-decomposed `Cslib.Algorithms.Lean.TimeM`
step accounting, rooted-tree input representation, and frame-local inductive invariants used to
verify Algorithms 1–3, Remark 3, and Propositions 1–4 of Ruixi Luo, Taikun Zhu, and Kai Jin,
*Sum-of-Max Chain Partition of a Tree* (`arXiv:2503.11526`).

## Main definitions

* `RootedTreeRepr`, `IsRootedTreeRepr`: computable child-list and parent-pointer representation of
  a rooted tree on `Fin n`.
* `TimeBreakdown`, `mkAlgRes`: exact phase-decomposed step counter whose sum equals the `TimeM ℕ`
  execution time.
* `AlgState`, `AlgState.init`: mutable algorithm state holding `heapW`, `heapS`, `heapH`,
  `heapBH`, `ds`, `dp`, and `repBH`.
* `StateSpec`, `AlgState.Matches`, `OwnerFaithful`: correspondence between concrete structures and
  abstract key/partition maps.
* `SubtreeClean`, `FramePreserved`, `SubtreePost`, `SubtreeTimeBounds`: frame-local invariants
  and additive phase/potential bounds for bottom-up tree DP verification.

## References

* Ruixi Luo, Taikun Zhu, Kai Jin, *Sum-of-Max Chain Partition of a Tree*, `arXiv:2503.11526`.
-/

public section

namespace Papers.arxiv_2503_11526

open Cslib.Algorithms.Lean
open Cslib.DataStructure.DisjointSet
open BinomialHeap DisjointSetRep

/-! ### Computable rooted-tree representation -/

/-- Explicit adjacency-list and parent-pointer representation of a rooted tree on `Fin n`, matching
the standard RAM input representation (`Children(v)` and `parent(v)`). -/
structure RootedTreeRepr (n : ℕ) where
  /-- Distinct child list `Children(v)` of each vertex `v`. -/
  children : Fin n → List (Fin n)
  /-- Parent pointer of each non-root vertex. -/
  parent : Fin n → Fin n

/-- `repr` faithfully represents the rooted tree `(T, hT, r)`. -/
structure IsRootedTreeRepr {n : ℕ} {T : SimpleGraph (Fin n)} (hT : T.IsTree) (r : Fin n)
    (repr : RootedTreeRepr n) : Prop where
  /-- Each child list has no duplicate vertices. -/
  nodup_children : ∀ v, (repr.children v).Nodup
  /-- `repr.children v` lists exactly the children of `v` in `(T, r)`. -/
  mem_children_iff : ∀ v c, c ∈ repr.children v ↔ hT.IsChild r v c
  /-- `repr.parent v` equals `hT.treeParent r v` for every non-root vertex `v`. -/
  parent_eq : ∀ v, v ≠ r → repr.parent v = hT.treeParent r v

/-- Every rooted tree `(T, hT, r)` on `Fin n` admits a faithful `RootedTreeRepr`. -/
theorem exists_rootedTreeRepr {n : ℕ} {T : SimpleGraph (Fin n)} (hT : T.IsTree) (r : Fin n) :
    ∃ repr : RootedTreeRepr n, IsRootedTreeRepr hT r repr := by
  classical
  refine ⟨⟨fun v ↦ (childrenOf hT r v).toList, fun v ↦ hT.treeParent r v⟩,
    fun v ↦ Finset.nodup_toList _, fun v c ↦ ?_, fun _ _ ↦ rfl⟩
  rw [Finset.mem_toList, mem_childrenOf]

theorem IsRootedTreeRepr.toFinset_children {n : ℕ} {T : SimpleGraph (Fin n)} {hT : T.IsTree}
    {r : Fin n} {repr : RootedTreeRepr n} (hrepr : IsRootedTreeRepr hT r repr) (v : Fin n) :
    (repr.children v).toFinset = childrenOf hT r v := by
  ext c
  rw [List.mem_toFinset, hrepr.mem_children_iff, mem_childrenOf]

theorem IsRootedTreeRepr.length_children {n : ℕ} {T : SimpleGraph (Fin n)} {hT : T.IsTree}
    {r : Fin n} {repr : RootedTreeRepr n} (hrepr : IsRootedTreeRepr hT r repr) (v : Fin n) :
    (repr.children v).length = (childrenOf hT r v).card := by
  rw [← hrepr.toFinset_children v, List.toFinset_card_of_nodup (hrepr.nodup_children v)]

/-! ### Phase-decomposed execution-time accounting -/

/-- Exact phase-decomposed step count of Algorithms 1–3, separating heap operations and
disjoint-set operations in `Over-weight`, `Update-s-maximal`, and the main recursion. -/
@[ext]
structure TimeBreakdown where
  /-- Heap & control steps inside `Over-weight`. -/
  owHeap : ℕ := 0
  /-- Disjoint-set `findRep` steps inside `Over-weight`. -/
  owDs : ℕ := 0
  /-- Heap & control steps inside `Update-s-maximal`. -/
  umHeap : ℕ := 0
  /-- Disjoint-set `unionInto` steps inside `Update-s-maximal`. -/
  umDs : ℕ := 0
  /-- Main-loop heap & control steps outside `Over-weight` and `Update-s-maximal`. -/
  main : ℕ := 0

/-- Total step count across all phases. -/
def TimeBreakdown.total (b : TimeBreakdown) : ℕ :=
  b.owHeap + b.owDs + b.umHeap + b.umDs + b.main

instance : Zero TimeBreakdown where
  zero := ⟨0, 0, 0, 0, 0⟩

instance : Add TimeBreakdown where
  add a b :=
    ⟨a.owHeap + b.owHeap, a.owDs + b.owDs, a.umHeap + b.umHeap,
      a.umDs + b.umDs, a.main + b.main⟩

@[simp] theorem TimeBreakdown.owHeap_zero : (0 : TimeBreakdown).owHeap = 0 := by rfl
@[simp] theorem TimeBreakdown.owDs_zero : (0 : TimeBreakdown).owDs = 0 := by rfl
@[simp] theorem TimeBreakdown.umHeap_zero : (0 : TimeBreakdown).umHeap = 0 := by rfl
@[simp] theorem TimeBreakdown.umDs_zero : (0 : TimeBreakdown).umDs = 0 := by rfl
@[simp] theorem TimeBreakdown.main_zero : (0 : TimeBreakdown).main = 0 := by rfl
@[simp] theorem TimeBreakdown.total_zero : (0 : TimeBreakdown).total = 0 := by rfl

@[simp] theorem TimeBreakdown.owHeap_add (a b : TimeBreakdown) :
    (a + b).owHeap = a.owHeap + b.owHeap := by rfl
@[simp] theorem TimeBreakdown.owDs_add (a b : TimeBreakdown) :
    (a + b).owDs = a.owDs + b.owDs := by rfl
@[simp] theorem TimeBreakdown.umHeap_add (a b : TimeBreakdown) :
    (a + b).umHeap = a.umHeap + b.umHeap := by rfl
@[simp] theorem TimeBreakdown.umDs_add (a b : TimeBreakdown) :
    (a + b).umDs = a.umDs + b.umDs := by rfl
@[simp] theorem TimeBreakdown.main_add (a b : TimeBreakdown) :
    (a + b).main = a.main + b.main := by rfl

theorem TimeBreakdown.total_add (a b : TimeBreakdown) :
    (a + b).total = a.total + b.total := by
  simp only [TimeBreakdown.total, owHeap_add, owDs_add, umHeap_add, umDs_add, main_add]
  omega

theorem TimeBreakdown.total_eq (b : TimeBreakdown) :
    b.total = b.owHeap + b.owDs + b.umHeap + b.umDs + b.main := by rfl

/-! ### Algorithm state -/

/-- Complete state maintained during the bottom-up traversal of Algorithm 1:
- `heapW`: max-heap forest `W^{(v)}` storing chain weights;
- `heapS`: min-heap forest `S_x^{(v)}` storing ranks of rank-maximal vertices;
- `heapH`: first-layer min-heap forest `H_x^{(v)}` storing bucket costs `cost(x, i)`;
- `heapBH`: second-layer min-heap forest `\overline{H}^{(v)}` storing bucket representatives;
- `ds`: representative-tracking disjoint-set structure (Remark 3);
- `dp`: computed DP values `F[v]`;
- `repBH`: `O(1)` lookup table mapping each active `x` to its current representative in `heapBH`. -/
structure AlgState (n : ℕ) (W C R : Type*) where
  /-- Max-heap forest `W^{(v)}`. -/
  heapW : MaxHeapForest n W
  /-- Min-heap forest `S_x^{(v)}`. -/
  heapS : HeapForest n R
  /-- First-layer min-heap forest `H_x^{(v)}`. -/
  heapH : HeapForest n C
  /-- Second-layer min-heap forest `\overline{H}^{(v)}`. -/
  heapBH : HeapForest n C
  /-- Representative-tracking union-find structure (Remark 3). -/
  ds : RepDS n
  /-- DP table storing `F[v]` once subtree `T_v` finishes. -/
  dp : Fin n → C
  /-- Exact representative vertex currently stored in `heapBH` for each active bucket `H_x`. -/
  repBH : Fin n → Option (Fin n)

/-- Initial empty state on a tree of `n > 0` vertices. -/
def AlgState.init {n : ℕ} (hn : 0 < n) (W C R : Type*)
    [AddCommGroup W] [AddCommGroup C] [AddCommGroup R] :
    AlgState n W C R :=
  { heapW := MaxHeapForest.empty hn
    heapS := HeapForest.empty hn
    heapH := HeapForest.empty hn
    heapBH := HeapForest.empty hn
    ds := RepDS.init n
    dp := fun _ ↦ 0
    repBH := fun _ ↦ none }

@[simp] theorem AlgState.ds_init {n : ℕ} (hn : 0 < n) (W C R : Type*)
    [AddCommGroup W] [AddCommGroup C] [AddCommGroup R] :
    (AlgState.init hn W C R).ds = RepDS.init n := by rfl

@[simp] theorem AlgState.repBH_init {n : ℕ} (hn : 0 < n) (W C R : Type*)
    [AddCommGroup W] [AddCommGroup C] [AddCommGroup R] (u : Fin n) :
    (AlgState.init hn W C R).repBH u = none := by rfl

/-- Package a state and phase breakdown into `TimeM ℕ`, setting `.time := bd.total`. -/
def mkAlgRes {n : ℕ} {W C R : Type*} (st : AlgState n W C R) (bd : TimeBreakdown) :
    TimeM ℕ (AlgState n W C R × TimeBreakdown) :=
  ⟨(st, bd), bd.total⟩

@[simp] theorem mkAlgRes_ret {n : ℕ} {W C R : Type*} (st : AlgState n W C R) (bd : TimeBreakdown) :
    (mkAlgRes st bd).ret = (st, bd) := by rfl

@[simp] theorem mkAlgRes_time {n : ℕ} {W C R : Type*} (st : AlgState n W C R) (bd : TimeBreakdown) :
    (mkAlgRes st bd).time = bd.total := by rfl

/-! ### Disjoint-set faithfulness and tree-geometry helpers -/

/-- The representative map `owner` is faithful to the equivalence relation `p` if two vertices
have equal representatives iff they belong to the same equivalence class. -/
structure OwnerFaithful {n : ℕ} (p : Partition n) (owner : Fin n → Fin n) : Prop where
  /-- Equivalence in `p` coincides with equality of `owner`. -/
  rel_iff : ∀ a b : Fin n, p.rel a b = true ↔ owner a = owner b

theorem ownerFaithful_discrete (n : ℕ) : OwnerFaithful (Partition.discrete n) id :=
  ⟨fun _ _ ↦ Partition.rel_discrete_eq_true⟩

theorem ownerFaithful_merge {n : ℕ} {p : Partition n} {owner : Fin n → Fin n}
    (hf : OwnerFaithful p owner) {x y : Fin n} (hy : owner y = y) :
    OwnerFaithful (p.merge x y)
      (fun z ↦ if p.rel z x = true ∨ p.rel z y = true then y else owner z) := by
  refine ⟨fun a b ↦ ?_⟩
  rw [Partition.rel_merge_eq_true]
  by_cases ha : p.rel a x = true ∨ p.rel a y = true <;>
    by_cases hb : p.rel b x = true ∨ p.rel b y = true
  · simp only [ha, hb, ↓reduceIte, iff_true]
    rcases ha with hax | hay <;> rcases hb with hbx | hby
    · exact Or.inl (p.trans hax (p.symm hbx))
    · exact Or.inr (Or.inl ⟨hax, p.symm hby⟩)
    · exact Or.inr (Or.inr ⟨hay, p.symm hbx⟩)
    · exact Or.inl (p.trans hay (p.symm hby))
  · simp only [ha, hb, ↓reduceIte]
    constructor
    · rintro (hab | ⟨_, hyb⟩ | ⟨_, hxb⟩)
      · rcases ha with hax | hay
        · exact (hb (Or.inl (p.trans (p.symm hab) hax))).elim
        · exact (hb (Or.inr (p.trans (p.symm hab) hay))).elim
      · exact (hb (Or.inr (p.symm hyb))).elim
      · exact (hb (Or.inl (p.symm hxb))).elim
    · intro hyeq
      have hby : p.rel b y = true := (hf.rel_iff b y).mpr (hyeq.symm.trans hy.symm)
      exact (hb (Or.inr hby)).elim
  · simp only [ha, hb, ↓reduceIte]
    constructor
    · rintro (hab | ⟨hax, _⟩ | ⟨hay, _⟩)
      · rcases hb with hbx | hby
        · exact (ha (Or.inl (p.trans hab hbx))).elim
        · exact (ha (Or.inr (p.trans hab hby))).elim
      · exact (ha (Or.inl hax)).elim
      · exact (ha (Or.inr hay)).elim
    · intro hyeq
      have hay : p.rel a y = true := (hf.rel_iff a y).mpr (hyeq.trans hy.symm)
      exact (ha (Or.inr hay)).elim
  · simp only [ha, hb, ↓reduceIte]
    constructor
    · rintro (hab | ⟨hax, _⟩ | ⟨hay, _⟩)
      · exact (hf.rel_iff a b).mp hab
      · exact (ha (Or.inl hax)).elim
      · exact (ha (Or.inr hay)).elim
    · intro hab
      exact Or.inl ((hf.rel_iff a b).mpr hab)

/-- Unique `H`-bucket owner of `u` inside `T_v`: `u` itself if `u` is `rk`-maximal in `T_v`, and
`next_v(u)` otherwise. -/
noncomputable def bucketOwner {n : ℕ} {T : SimpleGraph (Fin n)} (hT : T.IsTree) (r : Fin n)
    {R : Type*} [LinearOrder R] (rk : Fin n → R) (v u : Fin n) : Fin n := by
  classical
  exact if IsRankMaximal hT r rk v u then u else nextRankMax hT r rk v u

theorem bucketOwner_eq_self {n : ℕ} {T : SimpleGraph (Fin n)} {hT : T.IsTree} {r v u : Fin n}
    {R : Type*} [LinearOrder R] {rk : Fin n → R} (h : IsRankMaximal hT r rk v u) :
    bucketOwner hT r rk v u = u := by
  classical
  simp [bucketOwner, h]

theorem bucketOwner_eq_nextRankMax {n : ℕ} {T : SimpleGraph (Fin n)} {hT : T.IsTree}
    {r v u : Fin n} {R : Type*} [LinearOrder R] {rk : Fin n → R}
    (h : ¬IsRankMaximal hT r rk v u) :
    bucketOwner hT r rk v u = nextRankMax hT r rk v u := by
  classical
  simp [bucketOwner, h]

theorem inBucket_iff_bucketOwner {n : ℕ} {T : SimpleGraph (Fin n)} (hT : T.IsTree)
    {r v x u : Fin n} {W R : Type*}
    [AddCommMonoid W] [Preorder W] [LinearOrder R]
    (w : Fin n → W) (w₀ : W) (rk : Fin n → R) :
    InBucket hT r w w₀ rk v x u ↔
      x ∈ winStar hT r w w₀ rk v ∧ u ∈ window hT r w w₀ v ∧ bucketOwner hT r rk v u = x := by
  rw [inBucket_iff]
  constructor
  · rintro ⟨hx, rfl | ⟨hu_m, hnext⟩⟩
    · refine ⟨hx, (mem_winStar.mp hx).1, bucketOwner_eq_self (mem_winStar.mp hx).2⟩
    · refine ⟨hx, (mem_winMinus.mp hu_m).1, ?_⟩
      rw [bucketOwner_eq_nextRankMax (mem_winMinus.mp hu_m).2, hnext]
  · rintro ⟨hx, hu_w, hbo⟩
    by_cases hmax : IsRankMaximal hT r rk v u
    · rw [bucketOwner_eq_self hmax] at hbo
      exact ⟨hx, Or.inl hbo⟩
    · rw [bucketOwner_eq_nextRankMax hmax] at hbo
      exact ⟨hx, Or.inr ⟨mem_winMinus.mpr ⟨hu_w, hmax⟩, hbo⟩⟩

theorem bucketOwner_mem_winStar {n : ℕ} {T : SimpleGraph (Fin n)} (hT : T.IsTree) {r v u : Fin n}
    {W R : Type*} [AddCommMonoid W] [Preorder W] [IsOrderedAddMonoid W] [LinearOrder R]
    {w : Fin n → W} (hw0 : ∀ j, 0 ≤ w j) (w₀ : W) (rk : Fin n → R)
    (hu : u ∈ window hT r w w₀ v) :
    bucketOwner hT r rk v u ∈ winStar hT r w w₀ rk v := by
  by_cases hmax : IsRankMaximal hT r rk v u
  · rw [bucketOwner_eq_self hmax]
    exact mem_winStar.mpr ⟨hu, hmax⟩
  · rw [bucketOwner_eq_nextRankMax hmax]
    exact (mem_winMinus_and_nextRankMax_eq_self hT hw0 w₀ rk
      (mem_winMinus.mpr ⟨hu, hmax⟩)).1

theorem bucketOwner_isAncestor {n : ℕ} {T : SimpleGraph (Fin n)} (hT : T.IsTree) {r v u : Fin n}
    {R : Type*} [LinearOrder R] (rk : Fin n → R) (hvu : hT.IsAncestor r v u) :
    hT.IsAncestor r v (bucketOwner hT r rk v u) ∧
      hT.IsAncestor r (bucketOwner hT r rk v u) u := by
  by_cases hmax : IsRankMaximal hT r rk v u
  · rw [bucketOwner_eq_self hmax]
    exact ⟨hvu, hT.isAncestor_refl r u⟩
  · have huv : u ≠ v := fun h ↦ hmax (h ▸ isRankMaximal_self hT r rk v)
    rw [bucketOwner_eq_nextRankMax hmax]
    have hprop := nextRankMax_mem_properChain rk hvu huv
    exact ⟨(mem_properChainVertices.mp hprop).2.1, (mem_properChainVertices.mp hprop).2.2⟩

/-- Key identity connecting `RepDS` to `S`-heap owners: for every `x ∈ T_v \ {v}`,
`bucketOwner v (treeParent x) = next_v(x)`. -/
theorem bucketOwner_treeParent_eq_nextRankMax {n : ℕ} {T : SimpleGraph (Fin n)} (hT : T.IsTree)
    {r v x : Fin n} {R : Type*} [LinearOrder R] (rk : Fin n → R)
    (hvx : hT.IsAncestor r v x) (hxv : x ≠ v) :
    bucketOwner hT r rk v (hT.treeParent r x) = nextRankMax hT r rk v x := by
  have hxr : x ≠ r := by
    rintro rfl
    exact hxv (hT.isAncestor_antisymm (hT.isAncestor_root x v) hvx)
  have hvp : hT.IsAncestor r v (hT.treeParent r x) :=
    ((hT.isAncestor_iff_eq_or_isAncestor_treeParent hxr).mp hvx).resolve_left hxv.symm
  have hpx : hT.IsAncestor r (hT.treeParent r x) x := hT.treeParent_isAncestor hxr
  have hpx_ne : hT.treeParent r x ≠ x := (hT.isChild_treeParent hxr).ne
  by_cases hpmax : IsRankMaximal hT r rk v (hT.treeParent r x)
  · rw [bucketOwner_eq_self hpmax]
    symm
    refine nextRankMax_eq_of_spec
      (mem_properChainVertices.mpr ⟨hpx_ne, hvp, hpx⟩) hpmax fun q hq _ ↦ ?_
    obtain ⟨hqx_ne, _, hqx⟩ := mem_properChainVertices.mp hq
    exact ((hT.isAncestor_iff_eq_or_isAncestor_treeParent hxr).mp hqx).resolve_left hqx_ne
  · rw [bucketOwner_eq_nextRankMax hpmax]
    have hpv : hT.treeParent r x ≠ v := fun h ↦ hpmax (h ▸ isRankMaximal_self hT r rk v)
    set q₀ := nextRankMax hT r rk v (hT.treeParent r x)
    have hq_prop := nextRankMax_mem_properChain rk hvp hpv
    have hq_max := nextRankMax_isRankMaximal rk hvp hpv
    obtain ⟨hqp_ne, hvq, hqp⟩ := mem_properChainVertices.mp hq_prop
    have hqx : hT.IsAncestor r q₀ x := hT.isAncestor_trans hqp hpx
    have hqx_ne : q₀ ≠ x := fun h ↦
      hpx_ne (hT.isAncestor_antisymm hpx
        (Eq.mp (congrArg (fun a ↦ hT.IsAncestor r a (hT.treeParent r x)) h) hqp))
    symm
    refine nextRankMax_eq_of_spec
      (mem_properChainVertices.mpr ⟨hqx_ne, hvq, hqx⟩) hq_max fun q hq hqmax ↦ ?_
    obtain ⟨hqx_ne', hvq', hqx'⟩ := mem_properChainVertices.mp hq
    have hqp' : hT.IsAncestor r q (hT.treeParent r x) :=
      ((hT.isAncestor_iff_eq_or_isAncestor_treeParent hxr).mp hqx').resolve_left hqx_ne'
    have hqp_ne' : q ≠ hT.treeParent r x := fun h ↦ hpmax (h ▸ hqmax)
    exact nextRankMax_isAncestor_of_isRankMaximal rk hvp hpv
      (mem_properChainVertices.mpr ⟨hqp_ne', hvq', hqp'⟩) hqmax

theorem subtreeFinset_child_subset {n : ℕ} {T : SimpleGraph (Fin n)} {hT : T.IsTree}
    {r v c : Fin n} (hc : hT.IsChild r v c) :
    subtreeFinset hT r c ⊆ subtreeFinset hT r v := by
  intro u hu
  exact mem_subtreeFinset.mpr (hT.isAncestor_trans hc.isAncestor (mem_subtreeFinset.mp hu))

theorem notMem_subtreeFinset_child {n : ℕ} {T : SimpleGraph (Fin n)} {hT : T.IsTree}
    {r v c : Fin n} (hc : hT.IsChild r v c) :
    v ∉ subtreeFinset hT r c := by
  intro h
  exact hc.ne (hT.isAncestor_antisymm hc.isAncestor (mem_subtreeFinset.mp h))

theorem subtreeFinset_child_card_lt {n : ℕ} {T : SimpleGraph (Fin n)} {hT : T.IsTree}
    {r v c : Fin n} (hc : hT.IsChild r v c) :
    (subtreeFinset hT r c).card < (subtreeFinset hT r v).card := by
  refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
    ⟨subtreeFinset_child_subset hc, fun heq ↦ ?_⟩)
  exact notMem_subtreeFinset_child hc (heq ▸ mem_subtreeFinset.mpr (hT.isAncestor_refl r v))

theorem disjoint_subtreeFinset_of_isChild_ne {n : ℕ} {T : SimpleGraph (Fin n)} {hT : T.IsTree}
    {r v c₁ c₂ : Fin n} (hc₁ : hT.IsChild r v c₁) (hc₂ : hT.IsChild r v c₂) (hne : c₁ ≠ c₂) :
    Disjoint (subtreeFinset hT r c₁) (subtreeFinset hT r c₂) := by
  refine Finset.disjoint_left.mpr fun u hu₁ hu₂ ↦ ?_
  have h1 : hT.IsAncestor r c₁ u := mem_subtreeFinset.mp hu₁
  have h2 : hT.IsAncestor r c₂ u := mem_subtreeFinset.mp hu₂
  rcases isAncestor_total_of_isAncestor hT h1 h2 with h12 | h21
  · have hc₂r : c₂ ≠ r := by
      rintro rfl
      exact hc₂.ne (hT.isAncestor_antisymm (hT.isAncestor_root c₂ v) hc₂.isAncestor).symm
    rcases (hT.isAncestor_iff_eq_or_isAncestor_treeParent hc₂r).mp h12 with rfl | h1p
    · exact hne rfl
    · rw [hT.isAncestor_treeParent_of_isChild hc₂] at h1p
      exact hc₁.ne (hT.isAncestor_antisymm hc₁.isAncestor h1p)
  · have hc₁r : c₁ ≠ r := by
      rintro rfl
      exact hc₁.ne (hT.isAncestor_antisymm (hT.isAncestor_root c₁ v) hc₁.isAncestor).symm
    rcases (hT.isAncestor_iff_eq_or_isAncestor_treeParent hc₁r).mp h21 with rfl | h2p
    · exact hne rfl
    · rw [hT.isAncestor_treeParent_of_isChild hc₁] at h2p
      exact hc₂.ne (hT.isAncestor_antisymm hc₂.isAncestor h2p)

theorem mem_subtreeFinset_iff_eq_or_exists_child {n : ℕ} {T : SimpleGraph (Fin n)}
    (hT : T.IsTree) {r v u : Fin n} :
    u ∈ subtreeFinset hT r v ↔
      u = v ∨ ∃ c ∈ childrenOf hT r v, u ∈ subtreeFinset hT r c := by
  constructor
  · intro hu
    by_cases huv : u = v
    · exact Or.inl huv
    · refine Or.inr ?_
      have hsub := subtree_sdiff_chainVertices_eq_biUnion hT (hT.isAncestor_refl r v)
      have hu_sdiff : u ∈ subtreeFinset hT r v \ chainVertices hT r v v := by
        rw [chainVertices_self, Finset.mem_sdiff, Finset.mem_singleton]
        exact ⟨hu, huv⟩
      rw [hsub, Finset.mem_biUnion] at hu_sdiff
      obtain ⟨c, hc_b, hu_c⟩ := hu_sdiff
      refine ⟨c, ?_, hu_c⟩
      rw [mem_childrenOf]
      obtain ⟨_, hcr, hpar⟩ := mem_chainBoundary.mp hc_b
      rw [chainVertices_self, Finset.mem_singleton] at hpar
      have := hT.isChild_treeParent hcr
      rwa [hpar] at this
  · rintro (rfl | ⟨c, hc, huc⟩)
    · exact mem_subtreeFinset.mpr (hT.isAncestor_refl r u)
    · exact subtreeFinset_child_subset (mem_childrenOf.mp hc) huc

theorem chainBoundary_self_eq_childrenOf {n : ℕ} {T : SimpleGraph (Fin n)}
    (hT : T.IsTree) (r v : Fin n) :
    chainBoundary hT r v v = childrenOf hT r v := by
  ext c
  rw [mem_chainBoundary, mem_childrenOf, chainVertices_self,
    Finset.mem_singleton, Finset.mem_singleton]
  constructor
  · rintro ⟨_, hcr, hpar⟩
    have := hT.isChild_treeParent hcr
    rwa [hpar] at this
  · intro hc
    have hcr : c ≠ r := by
      rintro rfl
      exact hc.ne (hT.isAncestor_antisymm (hT.isAncestor_root c v) hc.isAncestor).symm
    exact ⟨hc.ne.symm, hcr, hT.isAncestor_treeParent_of_isChild hc⟩

theorem chainsum_self_eq_sum_children {n : ℕ} {T : SimpleGraph (Fin n)} (hT : T.IsTree)
    {r v : Fin n} {W C R : Type*} [AddCommMonoid W] [Preorder W] (w : Fin n → W) (w₀ : W)
    (hw : ∀ u, w u ≤ w₀) [AddCommMonoid C] [LinearOrder C] [LinearOrder R]
    (s : Fin n → C) (rk : Fin n → R) :
    chainsum hT r w w₀ hw s rk v v = ∑ c ∈ childrenOf hT r v, dpVal hT r w w₀ hw s rk c := by
  rw [chainsum_eq_sum, chainBoundary_self_eq_childrenOf]

theorem subtreeFinset_eq_insert_biUnion_children {n : ℕ} {T : SimpleGraph (Fin n)}
    (hT : T.IsTree) (r v : Fin n) :
    subtreeFinset hT r v =
      insert v ((childrenOf hT r v).biUnion (subtreeFinset hT r)) := by
  ext u
  rw [Finset.mem_insert, Finset.mem_biUnion, mem_subtreeFinset_iff_eq_or_exists_child]

theorem isChild_unique_of_mem_subtree {n : ℕ} {T : SimpleGraph (Fin n)} {hT : T.IsTree}
    {r v c₁ c₂ u : Fin n} (hc₁ : hT.IsChild r v c₁) (hc₂ : hT.IsChild r v c₂)
    (hu₁ : u ∈ subtreeFinset hT r c₁) (hu₂ : u ∈ subtreeFinset hT r c₂) :
    c₁ = c₂ := by
  by_contra hne
  exact Finset.disjoint_left.mp (disjoint_subtreeFinset_of_isChild_ne hc₁ hc₂ hne) hu₁ hu₂

/-- If `x ∈ win*_v \ {v}` lies in `T_c` for `c ∈ Child(v)`, then `x ∈ win*_c ∩ win_v`. -/
theorem mem_winStar_child_of_mem_winStar {n : ℕ} {T : SimpleGraph (Fin n)} (hT : T.IsTree)
    {r v c x : Fin n} {W R : Type*}
    [AddCommMonoid W] [Preorder W] [IsOrderedAddMonoid W] [LinearOrder R]
    {w : Fin n → W} (hw0 : ∀ j, 0 ≤ w j) (w₀ : W) (rk : Fin n → R)
    (hc : hT.IsChild r v c) (hcx : hT.IsAncestor r c x) (hx : x ∈ winStar hT r w w₀ rk v) :
    x ∈ winStar hT r w w₀ rk c := by
  by_contra hnot
  exact notMem_winStar_of_notMem_winStar_descendant hT hw0 w₀ rk hc.isAncestor hcx hnot hx

/-- For `c ∈ Child(v)` and `u ∈ T_c \ {c}` whose `next_c(u)` stays in `win*_v`, we have
`next_v(u) = next_c(u)`. -/
theorem nextRankMax_eq_child_of_mem_winStar {n : ℕ} {T : SimpleGraph (Fin n)} (hT : T.IsTree)
    {r v c u : Fin n} {W R : Type*}
    [AddCommMonoid W] [Preorder W] [LinearOrder R]
    (w : Fin n → W) (w₀ : W) (rk : Fin n → R)
    (hc : hT.IsChild r v c) (hcu : hT.IsAncestor r c u) (huc : u ≠ c)
    (hnext_v : nextRankMax hT r rk c u ∈ winStar hT r w w₀ rk v) :
    nextRankMax hT r rk v u = nextRankMax hT r rk c u := by
  set x := nextRankMax hT r rk c u
  have hx_prop_c := nextRankMax_mem_properChain rk hcu huc
  obtain ⟨hxu_ne, hcx, hxu⟩ := mem_properChainVertices.mp hx_prop_c
  have hx_max_v : IsRankMaximal hT r rk v x := (mem_winStar.mp hnext_v).2
  have hvx : hT.IsAncestor r v x := hx_max_v.isAncestor
  refine nextRankMax_eq_of_spec (mem_properChainVertices.mpr ⟨hxu_ne, hvx, hxu⟩) hx_max_v ?_
  intro q hq hq_max_v
  obtain ⟨hqu_ne, hvq, hqu⟩ := mem_properChainVertices.mp hq
  by_cases hqv : q = v
  · exact hqv ▸ hvx
  · have hcq : hT.IsAncestor r c q := by
      have hsub : q ∈ chainVertices hT r v u := properChainVertices_subset_chainVertices hq
      rw [chainVertices_eq_proper_union hc.isAncestor hcu,
        properChainVertices_eq_chainVertices_treeParent hT hc.isAncestor hc.ne.symm,
        hT.isAncestor_treeParent_of_isChild hc, chainVertices_self] at hsub
      rcases Finset.mem_union.mp hsub with h1 | h2
      · exact (hqv (Finset.mem_singleton.mp h1)).elim
      · exact (mem_chainVertices.mp h2).1
    have hq_max_c : IsRankMaximal hT r rk c q := by
      refine isRankMaximal_iff.mpr ⟨hcq, fun p hp ↦ ?_⟩
      obtain ⟨hpq_ne, hcp, hpq⟩ := mem_properChainVertices.mp hp
      exact hq_max_v.lt_of_mem_properChain
        (mem_properChainVertices.mpr ⟨hpq_ne, hT.isAncestor_trans hc.isAncestor hcp, hpq⟩)
    exact nextRankMax_isAncestor_of_isRankMaximal rk hcu huc
      (mem_properChainVertices.mpr ⟨hqu_ne, hcq, hqu⟩) hq_max_c

/-! ### Frame-local state specification and inductive postconditions -/

/-- Abstract mathematical maps corresponding to the mutable heaps and disjoint-set structure in
`AlgState`. -/
structure StateSpec (n : ℕ) (W C R : Type*) where
  /-- Key map of max-heap forest `W`. -/
  mW : Fin n → Fin n → Option W
  /-- Key map of min-heap forest `S`. -/
  mS : Fin n → Fin n → Option R
  /-- Key map of first-layer min-heap forest `H`. -/
  mH : Fin n → Fin n → Option C
  /-- Key map of second-layer min-heap forest `\overline{H}`. -/
  mBH : Fin n → Fin n → Option C
  /-- Partition represented by `ds`. -/
  pDS : Partition n
  /-- Representative map of `ds`. -/
  ownerDS : Fin n → Fin n

/-- `st.Matches sp` holds when every concrete heap forest and disjoint-set structure in `st`
validly represents the abstract maps in `sp` and `sp.ownerDS` is faithful to `sp.pDS`. -/
structure AlgState.Matches {n : ℕ} {W C R : Type*}
    [AddCommGroup W] [LinearOrder W]
    [AddCommGroup C] [LinearOrder C]
    [AddCommGroup R] [LinearOrder R]
    (st : AlgState n W C R) (sp : StateSpec n W C R) : Prop where
  /-- `heapW` validly represents `sp.mW`. -/
  validW : st.heapW.IsValid sp.mW
  /-- `heapS` validly represents `sp.mS`. -/
  validS : IsValidForest st.heapS sp.mS
  /-- `heapH` validly represents `sp.mH`. -/
  validH : IsValidForest st.heapH sp.mH
  /-- `heapBH` validly represents `sp.mBH`. -/
  validBH : IsValidForest st.heapBH sp.mBH
  /-- `ds` validly represents `(sp.pDS, sp.ownerDS)`. -/
  validDS : st.ds.Valid sp.pDS sp.ownerDS
  /-- `sp.ownerDS` is faithful to `sp.pDS`. -/
  faithful : OwnerFaithful sp.pDS sp.ownerDS

/-- Initial abstract state specification matching `AlgState.init`. -/
def StateSpec.init (n : ℕ) (W C R : Type*) : StateSpec n W C R :=
  { mW := fun _ _ ↦ none
    mS := fun _ _ ↦ none
    mH := fun _ _ ↦ none
    mBH := fun _ _ ↦ none
    pDS := Partition.discrete n
    ownerDS := id }

@[simp] theorem StateSpec.pDS_init (n : ℕ) (W C R : Type*) :
    (StateSpec.init n W C R).pDS = Partition.discrete n := by rfl

theorem AlgState.matches_init {n : ℕ} (hn : 0 < n) (W C R : Type*)
    [AddCommGroup W] [LinearOrder W]
    [AddCommGroup C] [LinearOrder C]
    [AddCommGroup R] [LinearOrder R] :
    (AlgState.init hn W C R).Matches (StateSpec.init n W C R) := by
  exact ⟨MaxHeapForest.isValid_empty hn, isValidForest_empty hn, isValidForest_empty hn,
    isValidForest_empty hn, RepDS.valid_init n, ownerFaithful_discrete n⟩

/-- Precondition for processing subtree `T_v`: all heaps touching `T_v` are empty, every vertex in
`T_v` is its own disjoint-set singleton, and no vertex outside `T_v` has an owner inside `T_v`. -/
structure SubtreeClean {n : ℕ} {T : SimpleGraph (Fin n)} (hT : T.IsTree) (r v : Fin n)
    {W C R : Type*} (sp : StateSpec n W C R) : Prop where
  /-- Every heap entry touching `T_v` is empty. -/
  heaps_empty : ∀ h u, (h ∈ subtreeFinset hT r v ∨ u ∈ subtreeFinset hT r v) →
    sp.mW h u = none ∧ sp.mS h u = none ∧ sp.mH h u = none ∧ sp.mBH h u = none
  /-- Every vertex in `T_v` is its own representative in `ds`. -/
  owner_self : ∀ u ∈ subtreeFinset hT r v, sp.ownerDS u = u
  /-- No vertex outside `T_v` has its representative inside `T_v`. -/
  owner_outside : ∀ u ∉ subtreeFinset hT r v, sp.ownerDS u ∉ subtreeFinset hT r v

theorem subtreeClean_init {n : ℕ} {T : SimpleGraph (Fin n)} (hT : T.IsTree) (r v : Fin n)
    (W C R : Type*) :
    SubtreeClean hT r v (StateSpec.init n W C R) := by
  exact ⟨fun _ _ _ ↦ ⟨rfl, rfl, rfl, rfl⟩, fun _ _ ↦ rfl, fun _ hu ↦ hu⟩

/-- Frame condition: processing `T_v` leaves every heap entry, disjoint-set owner, DP value, and
`repBH` entry strictly outside `T_v` untouched. -/
structure FramePreserved {n : ℕ} {T : SimpleGraph (Fin n)} (hT : T.IsTree) (r v : Fin n)
    {W C R : Type*} (st st' : AlgState n W C R) (sp sp' : StateSpec n W C R) : Prop where
  /-- All heap entries with both indices outside `T_v` are preserved. -/
  heaps_eq : ∀ h u, h ∉ subtreeFinset hT r v → u ∉ subtreeFinset hT r v →
    sp'.mW h u = sp.mW h u ∧ sp'.mS h u = sp.mS h u ∧
    sp'.mH h u = sp.mH h u ∧ sp'.mBH h u = sp.mBH h u
  /-- Disjoint-set owners, DP values, and `repBH` entries outside `T_v` are preserved. -/
  outside_eq : ∀ u ∉ subtreeFinset hT r v,
    sp'.ownerDS u = sp.ownerDS u ∧ st'.dp u = st.dp u ∧ st'.repBH u = st.repBH u

/-- Exact postcondition of `computeF(v)` on `T_v`, encapsulating **Propositions 1–4**
(`prop:cor-W`, `prop:cor-S`, `prop:cor-H`, `prop:cor-bH`), Remark 3 (`ownerDS`), and DP
correctness `dp v = F[v]`. -/
structure SubtreePost {n : ℕ} {T : SimpleGraph (Fin n)} (hT : T.IsTree) (r : Fin n)
    {W C R : Type*} [AddCommMonoid W] [Preorder W] (w : Fin n → W) (w₀ : W) (hw : ∀ u, w u ≤ w₀)
    [AddCommGroup C] [LinearOrder C] [LinearOrder R] (s : Fin n → C) (rk : Fin n → R)
    (v : Fin n) (st : AlgState n W C R) (sp : StateSpec n W C R) : Prop where
  /-- Proposition 1 (`prop:cor-W`): `W^{(v)}` stores `i ∈ win_v` with key `chainWeight v i`. -/
  mW_eq : ∀ h u, (h ∈ subtreeFinset hT r v ∨ u ∈ subtreeFinset hT r v) →
    sp.mW h u =
      @ite _ (h = v ∧ u ∈ window hT r w w₀ v) (Classical.propDecidable _)
        (some (chainWeight hT r w v u)) none
  /-- Proposition 2 (`prop:cor-S`): `S_h^{(v)}` stores `u ∈ win*_v \ {v}` with `next_v(u) = h`. -/
  mS_eq : ∀ h u, (h ∈ subtreeFinset hT r v ∨ u ∈ subtreeFinset hT r v) →
    sp.mS h u =
      @ite _ (h ∈ winStar hT r w w₀ rk v ∧ u ∈ winStar hT r w w₀ rk v ∧
          u ≠ v ∧ nextRankMax hT r rk v u = h) (Classical.propDecidable _)
        (some (rk u)) none
  /-- Proposition 3 (`prop:cor-H`): `H_h^{(v)}` stores `InBucket v h u` with key `cost(h, u)`. -/
  mH_eq : ∀ h u, (h ∈ subtreeFinset hT r v ∨ u ∈ subtreeFinset hT r v) →
    sp.mH h u =
      @ite _ (InBucket hT r w w₀ rk v h u) (Classical.propDecidable _)
        (some (dpCost hT r w w₀ hw s rk h u)) none
  /-- Each `x ∈ win*_v` has a bucket-minimizing representative `repBH x = some z`. -/
  repBH_mem : ∀ x ∈ winStar hT r w w₀ rk v, ∃ z,
    st.repBH x = some z ∧ InBucket hT r w w₀ rk v x z ∧
    ∀ i, InBucket hT r w w₀ rk v x i →
      dpCost hT r w w₀ hw s rk x z ≤ dpCost hT r w w₀ hw s rk x i
  /-- Non-maximal vertices in `T_v` have `repBH x = none`. -/
  repBH_none : ∀ x ∈ subtreeFinset hT r v, x ∉ winStar hT r w w₀ rk v → st.repBH x = none
  /-- Proposition 4 (`prop:cor-bH`): `\overline{H}^{(v)}` stores `{repBH x | x ∈ win*_v}` with
  key `cost(v, u)`. -/
  mBH_eq : ∀ h u, (h ∈ subtreeFinset hT r v ∨ u ∈ subtreeFinset hT r v) →
    sp.mBH h u =
      @ite _ (h = v ∧ ∃ x ∈ winStar hT r w w₀ rk v, st.repBH x = some u) (Classical.propDecidable _)
        (some (dpCost hT r w w₀ hw s rk v u)) none
  /-- Disjoint-set owners of vertices in `T_v` stay within `T_v`. -/
  ownerDS_mem : ∀ u ∈ subtreeFinset hT r v, sp.ownerDS u ∈ subtreeFinset hT r v
  /-- Remark 3: for every `u ∈ win_v`, `ownerDS u = bucketOwner v u`. -/
  ownerDS_win : ∀ u ∈ window hT r w w₀ v, sp.ownerDS u = bucketOwner hT r rk v u
  /-- Exact DP value at `v`. -/
  dp_eq : st.dp v = dpVal hT r w w₀ hw s rk v

/-- Exact subtree count of vertices exiting windows during `Over-weight` inside `T_v`. -/
noncomputable def subtreeOWCount {n : ℕ} {T : SimpleGraph (Fin n)} (hT : T.IsTree) (r : Fin n)
    {W : Type*} [AddCommMonoid W] [Preorder W] (w : Fin n → W) (w₀ : W) (v : Fin n) : ℕ := by
  classical
  exact ∑ u ∈ subtreeFinset hT r v,
    ∑ c ∈ childrenOf hT r u, (window hT r w w₀ c \ window hT r w w₀ u).card

/-- Exact subtree count of vertices losing rank-maximality inside `T_v` while staying in `win_u`. -/
noncomputable def subtreeUMCount {n : ℕ} {T : SimpleGraph (Fin n)} (hT : T.IsTree) (r : Fin n)
    {W R : Type*} [AddCommMonoid W] [Preorder W] [LT R]
    (w : Fin n → W) (w₀ : W) (rk : Fin n → R) (v : Fin n) : ℕ := by
  classical
  exact ∑ u ∈ subtreeFinset hT r v,
    ∑ c ∈ childrenOf hT r u,
      ((winStar hT r w w₀ rk c ∩ window hT r w w₀ u) \ winStar hT r w w₀ rk u).card

/-- Exact subtree edge count `∑_{u ∈ T_v} |Child(u)|`. -/
noncomputable def subtreeEdgeCount {n : ℕ} {T : SimpleGraph (Fin n)} (hT : T.IsTree) (r : Fin n)
    (v : Fin n) : ℕ :=
  ∑ u ∈ subtreeFinset hT r v, (childrenOf hT r u).card

private theorem sum_subtreeFinset_eq {n : ℕ} {T : SimpleGraph (Fin n)} (hT : T.IsTree)
    (r v : Fin n) (f : Fin n → ℕ) :
    ∑ u ∈ subtreeFinset hT r v, f u =
      f v + ∑ c ∈ childrenOf hT r v, ∑ u ∈ subtreeFinset hT r c, f u := by
  classical
  rw [subtreeFinset_eq_insert_biUnion_children hT r v]
  have hv_not : v ∉ (childrenOf hT r v).biUnion (subtreeFinset hT r) := by
    rw [Finset.mem_biUnion]
    rintro ⟨c, hc, hvc⟩
    exact notMem_subtreeFinset_child (mem_childrenOf.mp hc) hvc
  rw [Finset.sum_insert hv_not, Finset.sum_biUnion]
  intro c₁ hc₁ c₂ hc₂ hne
  exact disjoint_subtreeFinset_of_isChild_ne (mem_childrenOf.mp hc₁) (mem_childrenOf.mp hc₂) hne

theorem subtreeOWCount_eq {n : ℕ} {T : SimpleGraph (Fin n)} (hT : T.IsTree) (r : Fin n)
    {W : Type*} [AddCommMonoid W] [Preorder W] (w : Fin n → W) (w₀ : W) (v : Fin n) :
    subtreeOWCount hT r w w₀ v =
      (∑ c ∈ childrenOf hT r v, (window hT r w w₀ c \ window hT r w w₀ v).card) +
        ∑ c ∈ childrenOf hT r v, subtreeOWCount hT r w w₀ c := by
  classical
  exact sum_subtreeFinset_eq hT r v _

theorem subtreeUMCount_eq {n : ℕ} {T : SimpleGraph (Fin n)} (hT : T.IsTree) (r : Fin n)
    {W R : Type*} [AddCommMonoid W] [Preorder W] [LT R]
    (w : Fin n → W) (w₀ : W) (rk : Fin n → R) (v : Fin n) :
    subtreeUMCount hT r w w₀ rk v =
      (∑ c ∈ childrenOf hT r v,
        ((winStar hT r w w₀ rk c ∩ window hT r w w₀ v) \ winStar hT r w w₀ rk v).card) +
        ∑ c ∈ childrenOf hT r v, subtreeUMCount hT r w w₀ rk c := by
  classical
  exact sum_subtreeFinset_eq hT r v _

theorem subtreeEdgeCount_eq {n : ℕ} {T : SimpleGraph (Fin n)} (hT : T.IsTree) (r v : Fin n) :
    subtreeEdgeCount hT r v =
      (childrenOf hT r v).card + ∑ c ∈ childrenOf hT r v, subtreeEdgeCount hT r c :=
  sum_subtreeFinset_eq hT r v _

theorem subtreeFinset_card_eq {n : ℕ} {T : SimpleGraph (Fin n)} (hT : T.IsTree) (r v : Fin n) :
    (subtreeFinset hT r v).card =
      1 + ∑ c ∈ childrenOf hT r v, (subtreeFinset hT r c).card := by
  simpa only [Finset.sum_const, smul_eq_mul, mul_one] using sum_subtreeFinset_eq hT r v (fun _ ↦ 1)

theorem subtreeEdgeCount_le_card {n : ℕ} {T : SimpleGraph (Fin n)} (hT : T.IsTree) (r v : Fin n) :
    subtreeEdgeCount hT r v ≤ (subtreeFinset hT r v).card := by
  have haux : ∀ k (u : Fin n), (subtreeFinset hT r u).card ≤ k →
      subtreeEdgeCount hT r u + 1 = (subtreeFinset hT r u).card := by
    intro k
    induction k with
    | zero =>
      intro u hu
      have hpos : 0 < (subtreeFinset hT r u).card :=
        Finset.card_pos.mpr ⟨u, mem_subtreeFinset.mpr (hT.isAncestor_refl r u)⟩
      omega
    | succ k ih =>
      intro u hu
      rw [subtreeEdgeCount_eq, subtreeFinset_card_eq]
      have hsum : ∑ c ∈ childrenOf hT r u, (subtreeEdgeCount hT r c + 1) =
          ∑ c ∈ childrenOf hT r u, (subtreeFinset hT r c).card := by
        refine Finset.sum_congr rfl fun c hc ↦ ih c ?_
        have hlt := subtreeFinset_child_card_lt (mem_childrenOf.mp hc)
        omega
      rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one] at hsum
      omega
  have := haux (subtreeFinset hT r v).card v (le_refl _)
  omega

/-- Exact additive phase-time and Tarjan-potential bounds for running `computeF` on `T_v`. -/
structure SubtreeTimeBounds {n : ℕ} {T : SimpleGraph (Fin n)} (hT : T.IsTree) (r : Fin n)
    {W R : Type*} [AddCommMonoid W] [Preorder W] [LT R]
    (w : Fin n → W) (w₀ : W) (rk : Fin n → R) (v : Fin n)
    (ds₀ ds₁ : RepDS n) (p₀ p₁ : Partition n) (bd : TimeBreakdown) : Prop where
  /-- Heap & control time inside `Over-weight` across `T_v`. -/
  owHeap_le : bd.owHeap ≤
    80 * subtreeOWCount hT r w w₀ v * (Nat.log 2 n + 1) +
      4 * subtreeEdgeCount hT r v * (Nat.log 2 n + 1)
  /-- Disjoint-set `findRep` time inside `Over-weight` across `T_v`. -/
  owDs_le : bd.owDs ≤ 8 * subtreeOWCount hT r w w₀ v * (Nat.log 2 n + 1)
  /-- Heap & control time inside `Update-s-maximal` across `T_v`. -/
  umHeap_le : bd.umHeap ≤
    56 * subtreeUMCount hT r w w₀ rk v * (Nat.log 2 n + 1) +
      4 * (subtreeFinset hT r v).card * (Nat.log 2 n + 1)
  /-- Disjoint-set `unionInto` time inside `Update-s-maximal` across `T_v`. -/
  umDs_le : bd.umDs ≤ 4 * subtreeUMCount hT r w w₀ rk v * (Nat.log 2 n + 1)
  /-- Main-loop time outside `Over-weight` and `Update-s-maximal` across `T_v`. -/
  main_le : bd.main ≤
    28 * subtreeEdgeCount hT r v * (Nat.log 2 n + 1) +
      28 * (subtreeFinset hT r v).card * (Nat.log 2 n + 1)
  /-- Amortized Tarjan potential bound for all disjoint-set operations across `T_v` (Remark 3). -/
  ds_tarjan_le : bd.owDs + bd.umDs + ds₁.potential p₁ ≤
    ds₀.potential p₀ +
      subtreeOWCount hT r w w₀ v * (10 * Nat.inverseAckermann n + 6) +
      subtreeUMCount hT r w w₀ rk v * (5 * Nat.inverseAckermann n + 3)

end Papers.arxiv_2503_11526

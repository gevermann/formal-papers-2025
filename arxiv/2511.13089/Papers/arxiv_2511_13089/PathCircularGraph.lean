module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gerry Toft, "A new minor-closed class of
   transversal matroids", arXiv:2511.13089 (v1), https://arxiv.org/abs/2511.13089. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5 of CC BY
   4.0; see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Paths
public import Papers.arxiv_2511_13089.CotransversalMason

/-!
# Path-Circular Collections and Path-Circular Matroids

This module formalizes ordered graph paths, path-circular collections, path-circular matroids,
and bicircular and cycle-graph specializations in Lean with standard axioms, corresponding to
Section 1 (lines 157–237) and Section 2 (line 248) of Gerry Toft, *A new minor-closed class of
transversal matroids* (`arXiv:2511.13089v1`), together with the prefix/suffix convexity property
used in the contraction proofs.

## Main declarations

- `Papers.arxiv_2511_13089.GraphPath`, `GraphPath.ofIsPath`, `GraphPath.exists_isPath_of_ne_nil`:
  ordered vertex-disjoint paths in a simple graph (including the empty null path) and equivalence
  of nonempty `GraphPath`s with `SimpleGraph.Walk.IsPath`.
- `Papers.arxiv_2511_13089.IsPathCircularCollection`,
  `IsPathCircularCollection.prefix_or_suffix_mem_of_internal_mem`,
  `IsPathCircularCollection.mem_left_or_right_of_between`: path-circular collections of paths,
  degree-$2$ internal neighborhood structure, and prefix/suffix convexity along internal vertices.
- `Papers.arxiv_2511_13089.vertexPathSet`, `pathCircularMatroid`, `IsPathCircularMatroid`,
  `IsPathCircularMatroid.isTransversalMatroid`, `IsPathCircularMatroid.delete`,
  `isPathCircularCollection_of_length_le_two`, `isPathCircularCollection_cycleGraph`:
  vertex-incidence presentations $N(v)$, path-circular transversal matroids $M(\mathcal{P})$,
  deletion closure, and specializations to paths of length at most one edge (bicircular) and
  proper-subset-free path collections on cycles (multi-path).

## Source correspondence

In `transversal2.tex`:

- Ordered paths, null paths, path-circular collections, and $M(\mathcal{P})$ (Section 1,
  lines 157–165; Section 2, line 248): `GraphPath`, `IsPathCircularCollection`,
  `isPathCircularCollection_iff_degree`, `vertexPathSet`, `pathCircularMatroid`,
  `isLoop_pathCircularMatroid_iff`, `IsPathCircularMatroid`,
  `IsPathCircularMatroid.isTransversalMatroid`, `IsPathCircularMatroid.delete`.
- Bicircular and multi-path / cycle specializations (Section 1, line 166):
  `isPathCircularCollection_of_length_le_two`, `isPathCircularCollection_cycleGraph`.
- Prefix/suffix convexity helper used in Lemma 4.2 (`\label{lem: path minimal graph}`, lines
  797–799): `IsPathCircularCollection.prefix_or_suffix_mem_of_internal_mem`,
  `IsPathCircularCollection.mem_left_or_right_of_between`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2511_13089

open Set Function
open scoped Matroid

/-! ### 1. Ordered Graph Paths (`GraphPath`) -/

/-- An ordered path in a simple graph `G`, represented as a duplicate-free list of vertices whose
consecutive entries are adjacent in `G` (including `[]`, representing the null path with zero
vertices). -/
@[ext]
structure GraphPath {V : Type*} (G : SimpleGraph V) where
  /-- The ordered list of vertices visited by the path. -/
  verts : List V
  /-- Every vertex appears at most once along the path. -/
  nodup : verts.Nodup
  /-- Consecutive vertices in `verts` are adjacent in `G`. -/
  isChain : verts.IsChain G.Adj

namespace GraphPath

variable {V V' : Type*} {G : SimpleGraph V} {G' : SimpleGraph V'}

/-- The null path with zero vertices. -/
def nil : GraphPath G where
  verts := []
  nodup := by simp
  isChain := by simp

@[simp, grind =]
theorem verts_nil : (nil : GraphPath G).verts = [] := rfl

/-- A single-vertex path `[v]` of length zero edges. -/
def singleton (v : V) : GraphPath G where
  verts := [v]
  nodup := by simp
  isChain := by simp

@[simp, grind =]
theorem verts_singleton (v : V) : (singleton v : GraphPath G).verts = [v] := rfl

/-- A two-vertex single-edge path `[u, v]` from an adjacency `G.Adj u v`. -/
def pair {u v : V} (h : G.Adj u v) : GraphPath G where
  verts := [u, v]
  nodup := by simp [h.ne]
  isChain := by simp [h]

@[simp, grind =]
theorem verts_pair {u v : V} (h : G.Adj u v) : (pair h).verts = [u, v] := rfl

/-- Reversing the vertex order of a `GraphPath`. -/
def reverse (p : GraphPath G) : GraphPath G where
  verts := p.verts.reverse
  nodup := by exact List.nodup_reverse.mpr p.nodup
  isChain := by exact List.isChain_reverse.mpr (p.isChain.imp fun _ _ h ↦ h.symm)

@[simp, grind =]
theorem verts_reverse (p : GraphPath G) : p.reverse.verts = p.verts.reverse := rfl

/-- Transporting a `GraphPath` across a graph isomorphism `G ≃g G'`. -/
def mapIso (f : G ≃g G') (p : GraphPath G) : GraphPath G' where
  verts := p.verts.map f
  nodup := by exact p.nodup.map f.injective
  isChain := by exact (List.isChain_map f).mpr (p.isChain.imp fun _ _ h ↦ f.map_rel_iff.mpr h)

@[simp, grind =]
theorem verts_mapIso (f : G ≃g G') (p : GraphPath G) : (p.mapIso f).verts = p.verts.map f := rfl

/-- Taking the first `n` vertices of a `GraphPath`. -/
def take (n : ℕ) (p : GraphPath G) : GraphPath G where
  verts := p.verts.take n
  nodup := by exact p.nodup.sublist (List.take_sublist n p.verts)
  isChain := by exact p.isChain.take n

@[simp, grind =]
theorem verts_take (n : ℕ) (p : GraphPath G) : (p.take n).verts = p.verts.take n := rfl

/-- Dropping the first `n` vertices of a `GraphPath`. -/
def drop (n : ℕ) (p : GraphPath G) : GraphPath G where
  verts := p.verts.drop n
  nodup := by exact p.nodup.sublist (List.drop_sublist n p.verts)
  isChain := by exact p.isChain.drop n

@[simp, grind =]
theorem verts_drop (n : ℕ) (p : GraphPath G) : (p.drop n).verts = p.verts.drop n := rfl

/-- Viewing a Mathlib `SimpleGraph.Walk.IsPath` as a nonempty `GraphPath` via its support list. -/
def ofIsPath {u v : V} (w : G.Walk u v) (hw : w.IsPath) : GraphPath G where
  verts := w.support
  nodup := by exact hw.support_nodup
  isChain := by exact w.isChain_adj_support

@[simp, grind =]
theorem verts_ofIsPath {u v : V} (w : G.Walk u v) (hw : w.IsPath) :
    (ofIsPath w hw).verts = w.support := rfl

/-- Every nonempty `GraphPath` arises as the support of a `SimpleGraph.Walk.IsPath` between its
head and last vertices. -/
theorem exists_isPath_of_ne_nil (p : GraphPath G) (hp : p.verts ≠ []) :
    ∃ w : G.Walk (p.verts.head hp) (p.verts.getLast hp), w.IsPath ∧ w.support = p.verts := by
  let w := SimpleGraph.Walk.ofSupport p.verts hp p.isChain
  have hsup : w.support = p.verts := SimpleGraph.Walk.support_ofSupport hp p.isChain
  exact ⟨w, SimpleGraph.Walk.IsPath.mk' (hsup.symm ▸ p.nodup), hsup⟩

/-- Consecutive indexed vertices of a `GraphPath` are adjacent in `G`. -/
theorem adj_getElem (p : GraphPath G) {i : ℕ} (hi : i + 1 < p.verts.length) :
    G.Adj (p.verts[i]'(Nat.lt_of_succ_lt hi)) (p.verts[i + 1]'hi) :=
  List.isChain_iff_getElem.mp p.isChain i hi

/-- Every internal vertex `p.verts[i]` (`0 < i`, `i + 1 < p.verts.length`) has at least two
distinct neighbors `p.verts[i - 1]` and `p.verts[i + 1]` in `G`. -/
theorem pair_subset_neighborSet_getElem (p : GraphPath G) {i : ℕ} (hi_pos : 0 < i)
    (hi_lt : i + 1 < p.verts.length) :
    ({p.verts[i - 1]'(by omega), p.verts[i + 1]'hi_lt} : Set V) ⊆
      G.neighborSet (p.verts[i]'(Nat.lt_of_succ_lt hi_lt)) := by
  intro x hx
  simp only [mem_insert_iff, mem_singleton_iff] at hx
  rcases hx with rfl | rfl
  · have hadj := p.adj_getElem (i := i - 1) (by omega)
    have hidx : i - 1 + 1 = i := by omega
    simpa [SimpleGraph.mem_neighborSet, hidx] using hadj.symm
  · exact p.adj_getElem hi_lt

/-- If an internal vertex `p.verts[i]` (`0 < i`, `i + 1 < p.verts.length`) has
`(G.neighborSet p.verts[i]).ncard = 2`, its neighbor set in `G` is
`{p.verts[i - 1], p.verts[i + 1]}`. -/
theorem neighborSet_getElem_eq_pair (p : GraphPath G) {i : ℕ} (hi_pos : 0 < i)
    (hi_lt : i + 1 < p.verts.length)
    (hdeg : (G.neighborSet (p.verts[i]'(Nat.lt_of_succ_lt hi_lt))).ncard = 2) :
    G.neighborSet (p.verts[i]'(Nat.lt_of_succ_lt hi_lt)) =
      {p.verts[i - 1]'(by omega), p.verts[i + 1]'hi_lt} := by
  have hsub := p.pair_subset_neighborSet_getElem hi_pos hi_lt
  have hne : p.verts[i - 1]'(by omega) ≠ p.verts[i + 1]'hi_lt := by
    intro heq
    have := (p.nodup.getElem_inj_iff (i := i - 1) (j := i + 1)).mp heq
    omega
  have hfin : (G.neighborSet (p.verts[i]'(Nat.lt_of_succ_lt hi_lt))).Finite :=
    finite_of_ncard_pos (by omega)
  exact (eq_of_subset_of_ncard_le hsub (by rw [hdeg, ncard_pair hne]) hfin).symm

end GraphPath

/-! ### 2. Path-Circular Collections and Prefix/Suffix Convexity -/

/-- A family `P : β → GraphPath G` is a *path-circular collection* of `G` if every internal vertex
`u = (P b).verts[i]` (`0 < i`, `i + 1 < (P b).verts.length`) has exactly two neighbors in `G`, and
every path `P b'` containing `u` also contains either the first or the last vertex of `P b`. -/
def IsPathCircularCollection {V β : Type*} (G : SimpleGraph V) (P : β → GraphPath G) : Prop :=
  ∀ (b : β) (i : ℕ) (hi_pos : 0 < i) (hi_lt : i + 1 < (P b).verts.length),
    let hnil : (P b).verts ≠ [] := List.ne_nil_of_length_pos (by omega)
    let u := (P b).verts[i]'(Nat.lt_of_succ_lt hi_lt)
    (G.neighborSet u).ncard = 2 ∧
      ∀ b' : β, u ∈ (P b').verts →
        (P b).verts.head hnil ∈ (P b').verts ∨ (P b).verts.getLast hnil ∈ (P b').verts

/-- Unfolding characterization of `IsPathCircularCollection`. -/
theorem isPathCircularCollection_def {V β : Type*} (G : SimpleGraph V) (P : β → GraphPath G) :
    IsPathCircularCollection G P ↔
      ∀ (b : β) (i : ℕ) (hi_pos : 0 < i) (hi_lt : i + 1 < (P b).verts.length),
        let hnil : (P b).verts ≠ [] := List.ne_nil_of_length_pos (by omega)
        let u := (P b).verts[i]'(Nat.lt_of_succ_lt hi_lt)
        (G.neighborSet u).ncard = 2 ∧
          ∀ b' : β, u ∈ (P b').verts →
            (P b).verts.head hnil ∈ (P b').verts ∨ (P b).verts.getLast hnil ∈ (P b').verts :=
  Iff.rfl

/-- Over a finite vertex type with decidable adjacency, `(G.neighborSet u).ncard = 2` in
`IsPathCircularCollection` is equivalent to `G.degree u = 2`. -/
theorem isPathCircularCollection_iff_degree {V β : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {P : β → GraphPath G} :
    IsPathCircularCollection G P ↔
      ∀ (b : β) (i : ℕ) (hi_pos : 0 < i) (hi_lt : i + 1 < (P b).verts.length),
        let hnil : (P b).verts ≠ [] := List.ne_nil_of_length_pos (by omega)
        let u := (P b).verts[i]'(Nat.lt_of_succ_lt hi_lt)
        G.degree u = 2 ∧
          ∀ b' : β, u ∈ (P b').verts →
            (P b).verts.head hnil ∈ (P b').verts ∨ (P b).verts.getLast hnil ∈ (P b').verts := by
  simp only [isPathCircularCollection_def, SimpleGraph.ncard_neighborSet]

/-- Every internal vertex of a path in a path-circular collection has neighbor set of cardinality
`2` in `G`. -/
theorem IsPathCircularCollection.neighborSet_ncard_eq_two {V β : Type*} {G : SimpleGraph V}
    {P : β → GraphPath G} (hP : IsPathCircularCollection G P) {b : β} {i : ℕ}
    (hi_pos : 0 < i) (hi_lt : i + 1 < (P b).verts.length) :
    (G.neighborSet ((P b).verts[i]'(Nat.lt_of_succ_lt hi_lt))).ncard = 2 :=
  (hP b i hi_pos hi_lt).1

/-- Every internal vertex `(P b).verts[i]` in a path-circular collection has neighbor set
`{(P b).verts[i - 1], (P b).verts[i + 1]}` in `G`. -/
theorem IsPathCircularCollection.neighborSet_getElem_eq_pair {V β : Type*} {G : SimpleGraph V}
    {P : β → GraphPath G} (hP : IsPathCircularCollection G P) {b : β} {i : ℕ}
    (hi_pos : 0 < i) (hi_lt : i + 1 < (P b).verts.length) :
    G.neighborSet ((P b).verts[i]'(Nat.lt_of_succ_lt hi_lt)) =
      {(P b).verts[i - 1]'(by omega), (P b).verts[i + 1]'hi_lt} :=
  (P b).neighborSet_getElem_eq_pair hi_pos hi_lt (hP.neighborSet_ncard_eq_two hi_pos hi_lt)

/-- Any path `P b'` containing an internal vertex `(P b).verts[i]` of `P b` contains either the
head or the last vertex of `P b`. -/
theorem IsPathCircularCollection.head_or_getLast_mem {V β : Type*} {G : SimpleGraph V}
    {P : β → GraphPath G} (hP : IsPathCircularCollection G P) {b b' : β} {i : ℕ}
    (hi_pos : 0 < i) (hi_lt : i + 1 < (P b).verts.length)
    (hmem : (P b).verts[i]'(Nat.lt_of_succ_lt hi_lt) ∈ (P b').verts) :
    (P b).verts.head (List.ne_nil_of_length_pos (by omega)) ∈ (P b').verts ∨
      (P b).verts.getLast (List.ne_nil_of_length_pos (by omega)) ∈ (P b').verts :=
  (hP b i hi_pos hi_lt).2 b' hmem

/-- `getElem` form of `IsPathCircularCollection.head_or_getLast_mem`. -/
theorem IsPathCircularCollection.zero_or_last_mem {V β : Type*} {G : SimpleGraph V}
    {P : β → GraphPath G} (hP : IsPathCircularCollection G P) {b b' : β} {i : ℕ}
    (hi_pos : 0 < i) (hi_lt : i + 1 < (P b).verts.length)
    (hmem : (P b).verts[i]'(Nat.lt_of_succ_lt hi_lt) ∈ (P b').verts) :
    (P b).verts[0]'(by omega) ∈ (P b').verts ∨
      (P b).verts[(P b).verts.length - 1]'(by omega) ∈ (P b').verts := by
  have h := hP.head_or_getLast_mem hi_pos hi_lt hmem
  rwa [List.head_eq_getElem_zero, List.getLast_eq_getElem] at h

/-- Precomposing the index family of a path-circular collection with any map `f : β' → β`
(including equivalences and subtype inclusions) preserves `IsPathCircularCollection`. -/
theorem IsPathCircularCollection.comp {V β β' : Type*} {G : SimpleGraph V} {P : β → GraphPath G}
    (hP : IsPathCircularCollection G P) (f : β' → β) :
    IsPathCircularCollection G (P ∘ f) := fun b i hi_pos hi_lt ↦
  ⟨(hP (f b) i hi_pos hi_lt).1, fun b' hmem ↦ (hP (f b) i hi_pos hi_lt).2 (f b') hmem⟩

/-- Reindexing along `β' ≃ β` preserves `IsPathCircularCollection`. -/
theorem IsPathCircularCollection.reindex {V β β' : Type*} {G : SimpleGraph V}
    {P : β → GraphPath G} (hP : IsPathCircularCollection G P) (e : β' ≃ β) :
    IsPathCircularCollection G (P ∘ e) :=
  hP.comp e

@[simp]
theorem isPathCircularCollection_reindex_iff {V β β' : Type*} {G : SimpleGraph V}
    {P : β → GraphPath G} (e : β' ≃ β) :
    IsPathCircularCollection G (P ∘ e) ↔ IsPathCircularCollection G P :=
  ⟨fun h ↦ by
    have h' := h.comp e.symm
    have hfun : (P ∘ e) ∘ e.symm = P := by funext b; simp
    rwa [hfun] at h',
   fun h ↦ h.reindex e⟩

/-- Transporting a path-circular collection across a graph isomorphism `f : G ≃g G'`. -/
theorem IsPathCircularCollection.mapIso {V V' β : Type*} {G : SimpleGraph V} {G' : SimpleGraph V'}
    {P : β → GraphPath G} (hP : IsPathCircularCollection G P) (f : G ≃g G') :
    IsPathCircularCollection G' (fun b ↦ (P b).mapIso f) := by
  intro b i hi_pos hi_lt
  simp only [GraphPath.verts_mapIso, List.length_map] at hi_lt ⊢
  have hbij : G'.neighborSet (f ((P b).verts[i]'(Nat.lt_of_succ_lt hi_lt))) =
      f '' G.neighborSet ((P b).verts[i]'(Nat.lt_of_succ_lt hi_lt)) := by
    ext y
    simp only [SimpleGraph.mem_neighborSet, mem_image]
    exact ⟨fun hadj ↦ ⟨f.symm y,
        by simpa using (f.symm.map_rel_iff).mpr hadj, f.apply_symm_apply y⟩,
      fun ⟨x, hx, hxy⟩ ↦ hxy ▸ f.map_rel_iff.mpr hx⟩
  refine ⟨?_, fun b' hmem ↦ ?_⟩
  · rw [List.getElem_map, hbij, ncard_image_of_injective _ f.injective]
    exact (hP b i hi_pos hi_lt).1
  · rw [List.getElem_map, List.mem_map_of_injective f.injective] at hmem
    have hne : (P b).verts ≠ [] := List.ne_nil_of_length_pos (by omega)
    rcases (hP b i hi_pos hi_lt).2 b' hmem with hhead | hlast
    · left
      rw [List.head_map]
      exact List.mem_map_of_mem hhead
    · right
      rw [List.getLast_map]
      exact List.mem_map_of_mem hlast

@[simp]
theorem isPathCircularCollection_mapIso_iff {V V' β : Type*} {G : SimpleGraph V}
    {G' : SimpleGraph V'} {P : β → GraphPath G} (f : G ≃g G') :
    IsPathCircularCollection G' (fun b ↦ (P b).mapIso f) ↔ IsPathCircularCollection G P :=
  ⟨fun h ↦ by
    have h' := h.mapIso f.symm
    have hfun : (fun b ↦ ((P b).mapIso f).mapIso f.symm) = P := by
      funext b; ext1; simp [List.map_map]
    rwa [hfun] at h',
   fun h ↦ h.mapIso f⟩

/-- Discrete chain-exit helper: if a `G`-chain `l` starts inside a set `S` (`l[0] ∈ S`) and visits
some element outside `S`, there is a consecutive step `l[s] ∈ S`, `l[s + 1] ∉ S` in `l`. -/
private lemma exists_step_out_of_mem_of_not_mem {V : Type*} {S : Set V} :
    ∀ {l : List V} (hl : l ≠ []), l.head hl ∈ S → (∃ w ∈ l, w ∉ S) →
      ∃ (s : ℕ) (hs : s + 1 < l.length), l[s]'(Nat.lt_of_succ_lt hs) ∈ S ∧ l[s + 1]'hs ∉ S
  | [], hl, _, _ => (hl rfl).elim
  | [_], _, h0, ⟨_, hw, hnot⟩ => by
    simp only [List.mem_singleton] at hw
    subst hw
    exact (hnot h0).elim
  | x :: y :: rest, _, hxS, ⟨w, hw, hnot⟩ => by
    by_cases hyS : y ∈ S
    · have hex : ∃ z ∈ y :: rest, z ∉ S := by
        rcases List.mem_cons.mp hw with rfl | hw'
        · exact (hnot hxS).elim
        · exact ⟨w, hw', hnot⟩
      obtain ⟨s, hs, hsS, hsnot⟩ :=
        exists_step_out_of_mem_of_not_mem (List.cons_ne_nil y rest) hyS hex
      exact ⟨s + 1, Nat.succ_lt_succ hs, hsS, hsnot⟩
    · exact ⟨0, by simp, hxS, hyS⟩

/-- Interval-boundary exit lemma: if every vertex `p.verts[t]` strictly between `a` and `b`
(`a < t < b < p.verts.length`) has degree `2` in `G`, and a path `q` visits both `p.verts[i₂]`
(`a < i₂ < b`) and a vertex `w` outside `{p.verts[t] | a < t < b}`, then `q` visits `p.verts[a]`
or `p.verts[b]`. -/
private lemma mem_left_or_right_of_degree_two_interval {V : Type*} {G : SimpleGraph V}
    {p q : GraphPath G} {a i₂ b : ℕ} (hai₂ : a < i₂) (hi₂b : i₂ < b) (hb : b < p.verts.length)
    (hdeg : ∀ (t : ℕ) (_ : a < t) (_ : t < b),
      (G.neighborSet (p.verts[t]'(by omega))).ncard = 2)
    (hi₂_mem : p.verts[i₂]'(by omega) ∈ q.verts)
    {w : V} (hw_mem : w ∈ q.verts)
    (hw_out : ∀ (t : ℕ) (_ : a < t) (_ : t < b), p.verts[t]'(by omega) ≠ w) :
    p.verts[a]'(by omega) ∈ q.verts ∨ p.verts[b]'hb ∈ q.verts := by
  let S : Set V :=
    {v | ∃ (t : ℕ) (ht : t < p.verts.length), a < t ∧ t < b ∧ p.verts[t]'ht = v}
  obtain ⟨j₁, hj₁, hj₁_eq⟩ := List.mem_iff_getElem.mp hi₂_mem
  obtain ⟨j₂, hj₂, hj₂_eq⟩ := List.mem_iff_getElem.mp hw_mem
  have hj₁S : q.verts[j₁] ∈ S := ⟨i₂, by omega, hai₂, hi₂b, hj₁_eq.symm⟩
  have hj₂notS : q.verts[j₂] ∉ S := by
    rintro ⟨t, _, hat, htb, hteq⟩
    exact hw_out t hat htb (hteq.trans hj₂_eq)
  -- Extract a subchain of `q` (or `q.reverse`) starting at `q.verts[j₁] ∈ S` and containing `w ∉ S`
  have hex_chain : ∃ (l : List V) (hl : l ≠ []), l.IsChain G.Adj ∧ (∀ z ∈ l, z ∈ q.verts) ∧
      l.head hl ∈ S ∧ ∃ z ∈ l, z ∉ S := by
    rcases le_or_gt j₁ j₂ with hle | hgt
    · refine ⟨q.verts.drop j₁, List.ne_nil_of_length_pos (by simp; omega),
        q.isChain.drop j₁, fun z hz ↦ List.mem_of_mem_drop hz, ?_, q.verts[j₂], ?_, hj₂notS⟩
      · rw [List.head_eq_getElem_zero, List.getElem_drop]; simpa using hj₁S
      · rw [List.mem_iff_getElem]
        exact ⟨j₂ - j₁, by simp; omega, by rw [List.getElem_drop]; congr 1; omega⟩
    · let qr := q.reverse
      let k₁ := q.verts.length - 1 - j₁
      let k₂ := q.verts.length - 1 - j₂
      have hk₁ : k₁ < qr.verts.length := by simp [qr, k₁]; omega
      have hk₂ : k₂ < qr.verts.length := by simp [qr, k₂]; omega
      have hk₁_eq : qr.verts[k₁] = q.verts[j₁] := by
        simp only [qr, GraphPath.verts_reverse, List.getElem_reverse]; congr 1; omega
      have hk₂_eq : qr.verts[k₂] = q.verts[j₂] := by
        simp only [qr, GraphPath.verts_reverse, List.getElem_reverse]; congr 1; omega
      refine ⟨qr.verts.drop k₁, List.ne_nil_of_length_pos (by simp [qr, k₁]; omega),
        qr.isChain.drop k₁, fun z hz ↦ by simpa [qr] using List.mem_of_mem_drop hz,
        ?_, qr.verts[k₂], ?_, hk₂_eq ▸ hj₂notS⟩
      · rw [List.head_eq_getElem_zero, List.getElem_drop]; simpa [hk₁_eq] using hj₁S
      · rw [List.mem_iff_getElem]
        exact ⟨k₂ - k₁, by simp [qr, k₁, k₂]; omega,
          by rw [List.getElem_drop]; congr 1; omega⟩
  obtain ⟨l, hlne, hlchain, hlsub, hl0, hlout⟩ := hex_chain
  obtain ⟨s, hs, hsS, hsnotS⟩ := exists_step_out_of_mem_of_not_mem hlne hl0 hlout
  obtain ⟨t, ht, hat, htb, hteq⟩ := hsS
  have hadj : G.Adj (p.verts[t]'ht) (l[s + 1]'hs) := by
    rw [hteq]; exact List.isChain_iff_getElem.mp hlchain s hs
  have hmem_nb : l[s + 1]'hs ∈ G.neighborSet (p.verts[t]'ht) := hadj
  rw [p.neighborSet_getElem_eq_pair (by omega) (by omega) (hdeg t hat htb)] at hmem_nb
  have hl_in_q : l[s + 1]'hs ∈ q.verts := hlsub _ (List.getElem_mem hs)
  simp only [mem_insert_iff, mem_singleton_iff] at hmem_nb
  rcases hmem_nb with hprev | hnext
  · by_cases hlt : a < t - 1
    · exact (hsnotS ⟨t - 1, by omega, hlt, by omega, hprev.symm⟩).elim
    · have hta : t - 1 = a := by omega
      left; simpa [hta, hprev] using hl_in_q
  · by_cases hlt : t + 1 < b
    · exact (hsnotS ⟨t + 1, by omega, by omega, hlt, hnext.symm⟩).elim
    · have htb' : t + 1 = b := by omega
      right; simpa [htb', hnext] using hl_in_q

/-- Prefix/suffix convexity in a path-circular collection: if `P b'` contains an internal vertex
`(P b).verts[i₂]` (`0 < i₂`, `i₂ + 1 < (P b).verts.length`), then `P b'` contains either the
initial segment `(P b).verts[0], …, (P b).verts[i₂]` or the entire suffix
`(P b).verts[i₂], …, (P b).verts[(P b).verts.length - 1]`. -/
theorem IsPathCircularCollection.prefix_or_suffix_mem_of_internal_mem {V β : Type*}
    {G : SimpleGraph V} {P : β → GraphPath G} (hP : IsPathCircularCollection G P) {b b' : β}
    {i₂ : ℕ} (hi₂_pos : 0 < i₂) (hi₂_lt : i₂ + 1 < (P b).verts.length)
    (hmem : (P b).verts[i₂]'(Nat.lt_of_succ_lt hi₂_lt) ∈ (P b').verts) :
    (∀ (j : ℕ) (hj : j ≤ i₂),
      (P b).verts[j]'(Nat.lt_of_le_of_lt hj (Nat.lt_of_succ_lt hi₂_lt)) ∈ (P b').verts) ∨
    (∀ (j : ℕ), i₂ ≤ j → (hj : j < (P b).verts.length) → (P b).verts[j]'hj ∈ (P b').verts) := by
  by_contra hnot
  push Not at hnot
  obtain ⟨⟨j₁, hj₁_le, hj₁_not⟩, ⟨j₂, hj₂_ge, hj₂_lt, hj₂_not⟩⟩ := hnot
  have hj₁_lt : j₁ < i₂ := lt_of_le_of_ne hj₁_le fun h ↦ by subst h; exact hj₁_not hmem
  have hj₂_gt : i₂ < j₂ := lt_of_le_of_ne hj₂_ge fun h ↦ by subst h; exact hj₂_not hmem
  have hdeg (t : ℕ) (h1 : j₁ < t) (h2 : t < j₂) :
      (G.neighborSet ((P b).verts[t]'(by omega))).ncard = 2 :=
    hP.neighborSet_ncard_eq_two (by omega) (by omega)
  rcases hP.zero_or_last_mem hi₂_pos hi₂_lt hmem with h0 | hlast
  · have hout (t : ℕ) (h1 : j₁ < t) (h2 : t < j₂) :
        (P b).verts[t]'(by omega) ≠ (P b).verts[0]'(by omega) := by
      intro heq
      have := ((P b).nodup.getElem_inj_iff (i := t) (j := 0)).mp heq
      omega
    rcases mem_left_or_right_of_degree_two_interval hj₁_lt hj₂_gt hj₂_lt hdeg hmem h0 hout with
      hleft | hright
    · exact hj₁_not hleft
    · exact hj₂_not hright
  · have hout (t : ℕ) (h1 : j₁ < t) (h2 : t < j₂) :
        (P b).verts[t]'(by omega) ≠ (P b).verts[(P b).verts.length - 1]'(by omega) := by
      intro heq
      have := ((P b).nodup.getElem_inj_iff (i := t) (j := (P b).verts.length - 1)).mp heq
      omega
    rcases mem_left_or_right_of_degree_two_interval hj₁_lt hj₂_gt hj₂_lt hdeg hmem hlast hout with
      hleft | hright
    · exact hj₁_not hleft
    · exact hj₂_not hright

/-- Betweenness convexity for `IsPathCircularCollection`: for indices `i₁ < i₂ < i₃` along `P b`,
any path `P b'` containing `(P b).verts[i₂]` also contains `(P b).verts[i₁]` or
`(P b).verts[i₃]`. -/
theorem IsPathCircularCollection.mem_left_or_right_of_between {V β : Type*} {G : SimpleGraph V}
    {P : β → GraphPath G} (hP : IsPathCircularCollection G P) {b b' : β}
    {i₁ i₂ i₃ : Fin (P b).verts.length} (h12 : i₁ < i₂) (h23 : i₂ < i₃)
    (hmem : (P b).verts[i₂.1] ∈ (P b').verts) :
    (P b).verts[i₁.1] ∈ (P b').verts ∨ (P b).verts[i₃.1] ∈ (P b').verts := by
  have hi₂_pos : 0 < i₂.1 := by omega
  have hi₂_lt : i₂.1 + 1 < (P b).verts.length := by omega
  rcases hP.prefix_or_suffix_mem_of_internal_mem hi₂_pos hi₂_lt hmem with hpref | hsuff
  · exact Or.inl (hpref i₁.1 (le_of_lt h12))
  · exact Or.inr (hsuff i₃.1 (le_of_lt h23) i₃.2)

/-! ### 3. Path-Circular Matroids and Specializations -/

/-- The presentation set $N(v) = \{e \in E : v \in P(e)\}$ of paths in `P` passing through a vertex
`v : V`. -/
def vertexPathSet {α V : Type*} {G : SimpleGraph V} (E : Set α) (P : E → GraphPath G) (v : V) :
    Set α :=
  {e : α | ∃ he : e ∈ E, v ∈ (P ⟨e, he⟩).verts}

/-- Unfolding characterization of `vertexPathSet`. -/
theorem vertexPathSet_def {α V : Type*} {G : SimpleGraph V} (E : Set α) (P : E → GraphPath G)
    (v : V) :
    vertexPathSet E P v = {e : α | ∃ he : e ∈ E, v ∈ (P ⟨e, he⟩).verts} := rfl

@[simp, grind =]
theorem mem_vertexPathSet_iff {α V : Type*} {G : SimpleGraph V} {E : Set α} {P : E → GraphPath G}
    {v : V} {e : α} :
    e ∈ vertexPathSet E P v ↔ ∃ he : e ∈ E, v ∈ (P ⟨e, he⟩).verts := Iff.rfl

theorem vertexPathSet_subset_ground {α V : Type*} {G : SimpleGraph V} (E : Set α)
    (P : E → GraphPath G) (v : V) :
    vertexPathSet E P v ⊆ E := fun _ ⟨he, _⟩ ↦ he

/-- The transversal matroid $M(\mathcal{P})$ on ground set `E` presented by the vertex-incidence
family `vertexPathSet E P` of `P : E → GraphPath G`. -/
def pathCircularMatroid {α V : Type*} [Fintype V] (E : Set α) (G : SimpleGraph V)
    (P : E → GraphPath G) : Matroid α :=
  Matroid.transversalMatroid E (vertexPathSet E P)

/-- Unfolding characterization of `pathCircularMatroid`. -/
theorem pathCircularMatroid_def {α V : Type*} [Fintype V] (E : Set α) (G : SimpleGraph V)
    (P : E → GraphPath G) :
    pathCircularMatroid E G P = Matroid.transversalMatroid E (vertexPathSet E P) := rfl

@[simp, grind =]
theorem pathCircularMatroid_ground {α V : Type*} [Fintype V] (E : Set α) (G : SimpleGraph V)
    (P : E → GraphPath G) :
    (pathCircularMatroid E G P).E = E :=
  Matroid.transversalMatroid_ground E (vertexPathSet E P)

/-- The vertex-incidence family `vertexPathSet E P` is a presentation of
`pathCircularMatroid E G P`. -/
theorem isPresentation_vertexPathSet {α V : Type*} [Fintype V] (E : Set α) (G : SimpleGraph V)
    (P : E → GraphPath G) :
    IsPresentation (pathCircularMatroid E G P) (vertexPathSet E P) :=
  (isPresentation_def _ _).mpr
    ⟨fun v ↦ by simpa using vertexPathSet_subset_ground E P v,
     by simp [pathCircularMatroid_def]⟩

/-- An element `e ∈ E` is a loop of `pathCircularMatroid E G P` if and only if its path `P ⟨e, he⟩`
is the null path `[]`. -/
theorem isLoop_pathCircularMatroid_iff {α V : Type*} [Fintype V] {E : Set α} {G : SimpleGraph V}
    {P : E → GraphPath G} {e : α} (he : e ∈ E) :
    (pathCircularMatroid E G P).IsLoop e ↔ (P ⟨e, he⟩).verts = [] := by
  have heM : e ∈ (pathCircularMatroid E G P).E := by simpa using he
  rw [← Matroid.singleton_not_indep heM, (isPresentation_vertexPathSet E G P).indep_iff]
  simp only [pathCircularMatroid_ground, singleton_subset_iff, he, true_and,
    Matroid.isPartialTransversal_def]
  constructor
  · intro hnot
    by_contra hne
    obtain ⟨v, hv⟩ := List.exists_mem_of_ne_nil (P ⟨e, he⟩).verts hne
    refine hnot ⟨fun _ ↦ v, fun x y _ ↦ Subtype.ext (by simp [mem_singleton_iff.mp x.2,
      mem_singleton_iff.mp y.2]), fun x ↦ ?_⟩
    have hx : x.1 = e := mem_singleton_iff.mp x.2
    rw [hx]
    exact ⟨he, hv⟩
  · intro hnil ⟨g, _, hmem⟩
    obtain ⟨_, hv⟩ := hmem ⟨e, mem_singleton e⟩
    simp [hnil] at hv

/-- Transporting `G` and `P` across a graph isomorphism `G ≃g G'` leaves `pathCircularMatroid`
unchanged. -/
theorem pathCircularMatroid_mapIso {α V V' : Type*} [Fintype V] [Fintype V'] (E : Set α)
    (G : SimpleGraph V) {G' : SimpleGraph V'} (P : E → GraphPath G) (f : G ≃g G') :
    pathCircularMatroid E G' (fun e ↦ (P e).mapIso f) = pathCircularMatroid E G P := by
  have hre := (isPresentation_vertexPathSet E G P).reindex f.toEquiv.symm
  have hset : vertexPathSet E P ∘ f.toEquiv.symm =
      vertexPathSet E (fun e ↦ (P e).mapIso f) := by
    funext v'
    ext e
    simp only [comp_apply, mem_vertexPathSet_iff, GraphPath.verts_mapIso, List.mem_map]
    refine ⟨fun ⟨he, hmem⟩ ↦ ⟨he, f.symm v', hmem, f.apply_symm_apply v'⟩,
      fun ⟨he, v, hv, hfv⟩ ↦ ⟨he, ?_⟩⟩
    have hfv' : f.symm v' = v := by simp [← hfv]
    exact hfv' ▸ hv
  rw [hset] at hre
  simpa [pathCircularMatroid_def] using hre.eq_transversalMatroid.symm

/-- Deleting `D : Set α` from `pathCircularMatroid E G P` restricts the path family to `E \ D` on
the same graph `G`. -/
theorem pathCircularMatroid_delete {α V : Type*} [Fintype V] (E : Set α) (G : SimpleGraph V)
    (P : E → GraphPath G) (D : Set α) :
    pathCircularMatroid E G P ＼ D =
      pathCircularMatroid (E \ D) G (fun x ↦ P ⟨x.1, x.2.1⟩) := by
  have hdel := (isPresentation_vertexPathSet E G P).delete D
  have hfun : (fun v ↦ vertexPathSet E P v \ D) =
      vertexPathSet (E \ D) (fun x ↦ P ⟨x.1, x.2.1⟩) := by
    funext v
    ext e
    simp only [mem_sdiff, mem_vertexPathSet_iff]
    exact ⟨fun ⟨⟨he, hv⟩, heD⟩ ↦ ⟨⟨he, heD⟩, hv⟩, fun ⟨⟨he, heD⟩, hv⟩ ↦ ⟨⟨he, hv⟩, heD⟩⟩
  rw [hfun] at hdel
  simpa [pathCircularMatroid_def] using hdel.eq_transversalMatroid

/-- A matroid `M` is *path-circular* if its ground set is finite and
`M = pathCircularMatroid M.E G P` for some finite simple graph `G : SimpleGraph (Fin r)` and
path-circular collection `P : M.E → GraphPath G`. -/
def IsPathCircularMatroid {α : Type*} (M : Matroid α) : Prop :=
  M.E.Finite ∧ ∃ (r : ℕ) (G : SimpleGraph (Fin r)) (P : M.E → GraphPath G),
    IsPathCircularCollection G P ∧ M = pathCircularMatroid M.E G P

/-- Unfolding characterization of `IsPathCircularMatroid`. -/
theorem isPathCircularMatroid_def {α : Type*} (M : Matroid α) :
    IsPathCircularMatroid M ↔
      M.E.Finite ∧ ∃ (r : ℕ) (G : SimpleGraph (Fin r)) (P : M.E → GraphPath G),
        IsPathCircularCollection G P ∧ M = pathCircularMatroid M.E G P := Iff.rfl

/-- Universe-polymorphic constructor for `IsPathCircularMatroid` from a path-circular collection on
any finite vertex type `V`. -/
theorem isPathCircularMatroid_of_collection {α V : Type*} [Fintype V] {M : Matroid α}
    (hfin : M.E.Finite) (G : SimpleGraph V) (P : M.E → GraphPath G)
    (hP : IsPathCircularCollection G P) (hM : M = pathCircularMatroid M.E G P) :
    IsPathCircularMatroid M := by
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let G' : SimpleGraph (Fin (Fintype.card V)) := SimpleGraph.comap e.symm G
  let iso : G ≃g G' := { toEquiv := e, map_rel_iff' := by intro a b; simp [G'] }
  refine ⟨hfin, Fintype.card V, G', fun x ↦ (P x).mapIso iso, hP.mapIso iso, ?_⟩
  rw [pathCircularMatroid_mapIso M.E G P iso]
  exact hM

/-- Every path-circular matroid is a transversal matroid. -/
theorem IsPathCircularMatroid.isTransversalMatroid {α : Type*} {M : Matroid α}
    (h : IsPathCircularMatroid M) : IsTransversalMatroid M := by
  obtain ⟨_, r, G, P, _, hM⟩ := h
  refine (isTransversalMatroid_def M).mpr ⟨r, vertexPathSet M.E P, ?_⟩
  conv_lhs => rw [hM]
  exact isPresentation_vertexPathSet M.E G P

/-- Deleting any subset `D` from a path-circular matroid yields a path-circular matroid. -/
theorem IsPathCircularMatroid.delete {α : Type*} {M : Matroid α}
    (h : IsPathCircularMatroid M) (D : Set α) : IsPathCircularMatroid (M ＼ D) := by
  obtain ⟨hfin, r, G, P, hP, hM⟩ := h
  have hE : (M ＼ D).E = M.E \ D := Matroid.delete_ground M D
  have hxE (x : (M ＼ D).E) : x.1 ∈ M.E := ((congr_arg (fun S : Set α ↦ x.1 ∈ S) hE).mp x.2).1
  refine ⟨hfin.sdiff, r, G, P ∘ (fun x : (M ＼ D).E ↦ ⟨x.1, hxE x⟩), hP.comp _, ?_⟩
  have hdel : M ＼ D = pathCircularMatroid (M.E \ D) G (fun x ↦ P ⟨x.1, x.2.1⟩) := by
    conv_lhs => rw [hM]
    exact pathCircularMatroid_delete M.E G P D
  refine hdel.trans ?_
  refine Matroid.ext_indep (by simp) fun I _ ↦ ?_
  simp only [pathCircularMatroid_def, Matroid.transversalMatroid_indep_iff,
    Matroid.isPartialTransversal_def, mem_vertexPathSet_iff, comp_apply]
  refine and_congr (by simp) (exists_congr fun g ↦ and_congr_right fun _ ↦
    forall_congr' fun x ↦ ?_)
  exact ⟨fun ⟨hx, hv⟩ ↦ ⟨hE ▸ hx, hv⟩, fun ⟨hx, hv⟩ ↦ ⟨hE.symm ▸ hx, hv⟩⟩

/-- Bicircular specialization: if every path in `P` has at most two vertices (at most one edge),
then `P` is vacuously a path-circular collection of `G`. -/
theorem isPathCircularCollection_of_length_le_two {V β : Type*} {G : SimpleGraph V}
    {P : β → GraphPath G} (hP : ∀ b, (P b).verts.length ≤ 2) :
    IsPathCircularCollection G P := by
  intro b i hi_pos hi_lt
  have := hP b
  omega

/-- Multi-path / cycle specialization: on `SimpleGraph.cycleGraph (n + 3)`, any path family `P` in
which no nonempty path's vertex set is a proper subset of another path's vertex set is a
path-circular collection. -/
theorem isPathCircularCollection_cycleGraph {n : ℕ} {β : Type*}
    {P : β → GraphPath (SimpleGraph.cycleGraph (n + 3))}
    (hno_ssubset : ∀ b₁ b₂, (P b₂).verts ≠ [] →
      ¬ ({v | v ∈ (P b₂).verts} ⊂ {v | v ∈ (P b₁).verts})) :
    IsPathCircularCollection (SimpleGraph.cycleGraph (n + 3)) P := by
  have hdeg_all (v : Fin (n + 3)) :
      ((SimpleGraph.cycleGraph (n + 3)).neighborSet v).ncard = 2 := by
    rw [SimpleGraph.ncard_neighborSet, SimpleGraph.cycleGraph_degree_three_le]
  intro b i hi_pos hi_lt
  refine ⟨hdeg_all _, fun b' hmem ↦ ?_⟩
  by_contra hnot
  rw [List.head_eq_getElem_zero, List.getLast_eq_getElem, not_or] at hnot
  obtain ⟨hnot0, hnotlast⟩ := hnot
  by_cases hex : ∃ w ∈ (P b').verts, w ∉ (P b).verts
  · obtain ⟨w, hw_in, hw_out⟩ := hex
    have hout (t : ℕ) (_ : 0 < t) (ht : t < (P b).verts.length - 1) :
        (P b).verts[t]'(by omega) ≠ w :=
      fun heq ↦ hw_out (heq ▸ List.getElem_mem (by omega))
    rcases mem_left_or_right_of_degree_two_interval (p := P b) (q := P b')
        (a := 0) (i₂ := i) (b := (P b).verts.length - 1) hi_pos (by omega) (by omega)
        (fun t _ _ ↦ hdeg_all _) hmem hw_in hout with h0 | hlast
    · exact hnot0 h0
    · exact hnotlast hlast
  · push Not at hex
    have hne' : (P b').verts ≠ [] := List.ne_nil_of_mem hmem
    refine hno_ssubset b b' hne' (ssubset_iff_subset_not_subset.mpr ⟨hex, fun hsub ↦ ?_⟩)
    exact hnot0 (hsub (List.getElem_mem (by omega)))

end Papers.arxiv_2511_13089

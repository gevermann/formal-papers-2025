module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. Manuilov, "Paths in graphs: bounded
   geometry and property A", arXiv:2511.15855, https://arxiv.org/abs/2511.15855. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_15855.Defs
public import Papers.arxiv_2511_15855.GraphPaths
public import Papers.arxiv_2511_15855.CycleCombinatorics
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith

/-!
# Path Ordering, Subpaths, Cycle Endpoints, and Splicing (`arXiv:2511.15855`)

Section 1 foundation for the cycle extraction machinery in V. Manuilov, *Paths in graphs: bounded
geometry and property A* (`arXiv:2511.15855`), proved under standard Lean axioms:

1. **Path ordering and subpaths**: `pathPos`, `pathSubpath`, `walk_append_isPath_of_inter_eq`,
   `edges_disjoint_of_support_inter_subsingleton`.
2. **Cycle vertex finsets, endpoints, splicing, and `(s, t)` fiber bounds**:
   `cycleVertexFinset`, `cycleFirstVert`, `cycleLastVert`, `exists_splice_pair_of_cycle`,
   `symmDiff_splice_subset_union`, `exists_splice_fiber_bound`.
-/

public section

namespace Papers.arxiv_2511_15855

open scoped symmDiff

variable {V E : Type*}

/-! ## Section 1a: Path Ordering and Subpaths -/

section PathOrdering

/-- Position of a vertex `x` along a walk `p`, defined as its first index in `p.support`. -/
def pathPos [DecidableEq V] {G : Graph V E} {u w : V} (p : G.Walk u w) (x : V) : ℕ :=
  p.support.idxOf x

theorem pathPos_def [DecidableEq V] {G : Graph V E} {u w : V} (p : G.Walk u w) (x : V) :
    pathPos p x = p.support.idxOf x := by rfl

/-- Membership in `p.support` implies `pathPos p x < p.support.length`. -/
theorem pathPos_lt_length_support [DecidableEq V] {G : Graph V E} {u w : V}
    {p : G.Walk u w} {x : V} (hx : x ∈ p.support) :
    pathPos p x < p.support.length :=
  List.idxOf_lt_length_of_mem hx

/-- Membership in `p.support` implies `pathPos p x ≤ p.length`. -/
theorem pathPos_le_length [DecidableEq V] {G : Graph V E} {u w : V}
    {p : G.Walk u w} {x : V} (hx : x ∈ p.support) :
    pathPos p x ≤ p.length := by
  have h := pathPos_lt_length_support hx
  rw [p.length_support] at h
  omega

/-- Indexing `p.support` at `pathPos p x` recovers `x`. -/
theorem getElem_support_pathPos [DecidableEq V] {G : Graph V E} {u w : V}
    {p : G.Walk u w} {x : V} (hx : x ∈ p.support) :
    p.support[pathPos p x]'(pathPos_lt_length_support hx) = x :=
  List.getElem_idxOf (pathPos_lt_length_support hx)

/-- Along a simple path, `pathPos` recovers the exact list index in `p.support`. -/
theorem pathPos_getElem_support [DecidableEq V] {G : Graph V E} {u w : V}
    {p : G.Walk u w} (hp : p.IsPath) (i : ℕ) (hi : i < p.support.length) :
    pathPos p (p.support[i]'hi) = i :=
  hp.support_nodup.idxOf_getElem i hi

/-- Along a simple path, `pathPos` is injective on `p.support`. -/
theorem pathPos_injOn [DecidableEq V] {G : Graph V E} {u w : V}
    {p : G.Walk u w} (_hp : p.IsPath) :
    Set.InjOn (pathPos p) {x : V | x ∈ p.support} := by
  intro x hx y hy hxy
  have hx' := getElem_support_pathPos hx
  have hy' := getElem_support_pathPos hy
  rw [← hx', ← hy']
  congr 1

/-- Two vertices in `p.support` with the same `pathPos` are equal. -/
theorem eq_of_pathPos_eq [DecidableEq V] {G : Graph V E} {u w : V}
    {p : G.Walk u w} {x y : V} (hx : x ∈ p.support) (hy : y ∈ p.support)
    (hxy : pathPos p x = pathPos p y) : x = y := by
  have hx' := getElem_support_pathPos hx
  have hy' := getElem_support_pathPos hy
  rw [← hx', ← hy']
  congr 1

/-- The start vertex of a walk has position `0`. -/
theorem pathPos_start [DecidableEq V] {G : Graph V E} {u w : V} (p : G.Walk u w) :
    pathPos p u = 0 := by
  rw [pathPos_def, ← p.cons_tail_support, List.idxOf_cons_self]

/-- The end vertex of a simple path has position `p.length`. -/
theorem pathPos_end [DecidableEq V] {G : Graph V E} {u w : V}
    {p : G.Walk u w} (hp : p.IsPath) :
    pathPos p w = p.length := by
  have hlt : p.length < p.support.length := by rw [p.length_support]; omega
  have hget : p.support[p.length]'hlt = w := by
    have hlast := p.getLast_support
    rw [List.getLast_eq_getElem] at hlast
    convert hlast using 2
    rw [p.length_support]
    omega
  have hpos := pathPos_getElem_support hp p.length hlt
  rwa [hget] at hpos

/-- Membership in `(p.append q).support`. -/
theorem mem_support_append {G : Graph V E} {u v w : V}
    (p : G.Walk u v) (q : G.Walk v w) (x : V) :
    x ∈ (p.append q).support ↔ x ∈ p.support ∨ x ∈ q.support := by
  rw [Graph.Walk.support_append, List.mem_append, q.mem_support_iff]
  constructor
  · rintro (hp | hqt)
    · exact Or.inl hp
    · exact Or.inr (Or.inr hqt)
  · rintro (hp | rfl | hqt)
    · exact Or.inl hp
    · exact Or.inl p.end_mem_support
    · exact Or.inr hqt

/-- Concatenating two simple paths whose supports intersect only at their shared endpoint yields a
simple path. -/
theorem walk_append_isPath_of_inter_eq {G : Graph V E} {u w z : V}
    {p : G.Walk u w} {q : G.Walk w z} (hp : p.IsPath) (hq : q.IsPath)
    (hinter : ∀ x, x ∈ p.support → x ∈ q.support → x = w) :
    (p.append q).IsPath := by
  rw [Graph.Walk.isPath_def, Graph.Walk.support_append, List.nodup_append]
  refine ⟨hp.support_nodup, hq.support_nodup.tail, ?_⟩
  intro x hxp y hyq hxy
  subst hxy
  have hxq : x ∈ q.support := q.mem_support_iff.mpr (Or.inr hyq)
  have hxw : x = w := hinter x hxp hxq
  subst hxw
  have hnd : (x :: q.support.tail).Nodup := by
    rw [q.cons_tail_support]
    exact hq.support_nodup
  exact (List.nodup_cons.mp hnd).1 hyq

/-- In a loopless graph, two walks whose supports share at most one vertex are edge-disjoint. -/
theorem edges_disjoint_of_support_inter_subsingleton {G : Graph V E} [G.Loopless]
    {u₁ v₁ u₂ v₂ : V} {p : G.Walk u₁ v₁} {q : G.Walk u₂ v₂}
    (h : ({x : V | x ∈ p.support ∧ x ∈ q.support}).Subsingleton) :
    p.edges.Disjoint q.edges := by
  intro e hep heq
  obtain ⟨a, b, hab⟩ := G.exists_isLink_of_mem_edgeSet (p.edges_subset_edgeSet hep)
  have ha : a ∈ {x : V | x ∈ p.support ∧ x ∈ q.support} :=
    ⟨p.mem_support_of_isLink_of_mem_edges hab hep, q.mem_support_of_isLink_of_mem_edges hab heq⟩
  have hb : b ∈ {x : V | x ∈ p.support ∧ x ∈ q.support} :=
    ⟨p.mem_support_of_isLink_of_mem_edges hab.symm hep,
      q.mem_support_of_isLink_of_mem_edges hab.symm heq⟩
  exact hab.ne (h ha hb)

private lemma support_eq_takeUntil_append_dropUntil [DecidableEq V] {G : Graph V E} {u w : V}
    (p : G.Walk u w) {a : V} (ha : a ∈ p.support) :
    p.support = (p.takeUntil a ha).support ++ (p.dropUntil a ha).support.tail := by
  conv_lhs => rw [← p.takeUntil_append_dropUntil ha]
  exact Graph.Walk.support_append _ _

private lemma support_eq_takeUntil_dropLast_append_dropUntil [DecidableEq V] {G : Graph V E}
    {u w : V} (p : G.Walk u w) {a : V} (ha : a ∈ p.support) :
    p.support = (p.takeUntil a ha).support.dropLast ++ (p.dropUntil a ha).support := by
  conv_lhs => rw [← p.takeUntil_append_dropUntil ha]
  exact Graph.Walk.support_append_eq_support_dropLast_append _ _

private lemma length_eq_takeUntil_add_dropUntil [DecidableEq V] {G : Graph V E} {u w : V}
    (p : G.Walk u w) {a : V} (ha : a ∈ p.support) :
    p.length = (p.takeUntil a ha).length + (p.dropUntil a ha).length := by
  conv_lhs => rw [← p.takeUntil_append_dropUntil ha]
  exact Graph.Walk.length_append _ _

/-- Length of `p.takeUntil a ha` equals `pathPos p a` along a simple path `p`. -/
theorem length_takeUntil_eq_pathPos [DecidableEq V] {G : Graph V E} {u w : V}
    {p : G.Walk u w} (hp : p.IsPath) {a : V} (ha : a ∈ p.support) :
    (p.takeUntil a ha).length = pathPos p a := by
  have hsup := support_eq_takeUntil_append_dropUntil p ha
  have hlen_lt : (p.takeUntil a ha).length < (p.takeUntil a ha).support.length := by
    rw [Graph.Walk.length_support]; omega
  have hlt : (p.takeUntil a ha).length < p.support.length := by
    rw [hsup, List.length_append]; omega
  have hget : p.support[(p.takeUntil a ha).length]'hlt = a := by
    have h1 : p.support[(p.takeUntil a ha).length]'hlt =
        ((p.takeUntil a ha).support ++
          (p.dropUntil a ha).support.tail)[(p.takeUntil a ha).length]'(hsup ▸ hlt) := by
      simp [hsup]
    rw [h1, List.getElem_append_left hlen_lt]
    have hlast := (p.takeUntil a ha).getLast_support
    rw [List.getLast_eq_getElem] at hlast
    convert hlast using 2
    rw [Graph.Walk.length_support]
    omega
  have hpos := pathPos_getElem_support hp (p.takeUntil a ha).length hlt
  rw [hget] at hpos
  exact hpos.symm

/-- Length of `p.dropUntil a ha` equals `p.length - pathPos p a` along a simple path `p`. -/
theorem length_dropUntil_eq_sub_pathPos [DecidableEq V] {G : Graph V E} {u w : V}
    {p : G.Walk u w} (hp : p.IsPath) {a : V} (ha : a ∈ p.support) :
    (p.dropUntil a ha).length = p.length - pathPos p a := by
  have hlen := length_eq_takeUntil_add_dropUntil p ha
  rw [length_takeUntil_eq_pathPos hp ha] at hlen
  omega

/-- Vertices of `p.takeUntil a ha` are precisely those of `p` at position `≤ pathPos p a`. -/
theorem mem_support_takeUntil_iff [DecidableEq V] {G : Graph V E} {u w : V}
    {p : G.Walk u w} (hp : p.IsPath) {a : V} (ha : a ∈ p.support) {x : V} :
    x ∈ (p.takeUntil a ha).support ↔ x ∈ p.support ∧ pathPos p x ≤ pathPos p a := by
  have hsup := support_eq_takeUntil_append_dropUntil p ha
  have hlen : (p.takeUntil a ha).support.length = pathPos p a + 1 := by
    rw [Graph.Walk.length_support, length_takeUntil_eq_pathPos hp ha]
  constructor
  · intro hx
    have hxp : x ∈ p.support := p.support_takeUntil_subset_support ha hx
    refine ⟨hxp, ?_⟩
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    have hlt : i < p.support.length := by rw [hsup, List.length_append]; omega
    have hget : p.support[i]'hlt = (p.takeUntil a ha).support[i]'hi := by
      have h1 : p.support[i]'hlt =
          ((p.takeUntil a ha).support ++
            (p.dropUntil a ha).support.tail)[i]'(hsup ▸ hlt) := by
        simp [hsup]
      rw [h1, List.getElem_append_left hi]
    have hpos := pathPos_getElem_support hp i hlt
    rw [hget] at hpos
    omega
  · rintro ⟨hxp, hle⟩
    have hlt : pathPos p x < (p.takeUntil a ha).support.length := by omega
    have hget : (p.takeUntil a ha).support[pathPos p x]'hlt = x := by
      have h1 := getElem_support_pathPos hxp
      have hltp := pathPos_lt_length_support hxp
      have h2 : p.support[pathPos p x]'hltp =
          ((p.takeUntil a ha).support ++
            (p.dropUntil a ha).support.tail)[pathPos p x]'(hsup ▸ hltp) := by
        simp [hsup]
      rw [h2, List.getElem_append_left hlt] at h1
      exact h1
    rw [← hget]
    exact List.getElem_mem hlt

/-- Position of a vertex in `p.takeUntil a ha` coincides with its position in `p`. -/
theorem pathPos_takeUntil [DecidableEq V] {G : Graph V E} {u w : V}
    {p : G.Walk u w} (hp : p.IsPath) {a : V} (ha : a ∈ p.support)
    {x : V} (hx : x ∈ (p.takeUntil a ha).support) :
    pathPos (p.takeUntil a ha) x = pathPos p x := by
  have hsup := support_eq_takeUntil_append_dropUntil p ha
  have hlt1 : pathPos (p.takeUntil a ha) x < (p.takeUntil a ha).support.length :=
    pathPos_lt_length_support hx
  have hlt2 : pathPos (p.takeUntil a ha) x < p.support.length := by
    rw [hsup, List.length_append]; omega
  have hget : p.support[pathPos (p.takeUntil a ha) x]'hlt2 = x := by
    have h1 : p.support[pathPos (p.takeUntil a ha) x]'hlt2 =
        ((p.takeUntil a ha).support ++
          (p.dropUntil a ha).support.tail)[pathPos (p.takeUntil a ha) x]'(hsup ▸ hlt2) := by
      simp [hsup]
    rw [h1, List.getElem_append_left hlt1]
    exact getElem_support_pathPos hx
  have hpos := pathPos_getElem_support hp (pathPos (p.takeUntil a ha) x) hlt2
  rw [hget] at hpos
  exact hpos.symm

/-- Vertices of `p.dropUntil a ha` are precisely those of `p` at position `≥ pathPos p a`. -/
theorem mem_support_dropUntil_iff [DecidableEq V] {G : Graph V E} {u w : V}
    {p : G.Walk u w} (hp : p.IsPath) {a : V} (ha : a ∈ p.support) {x : V} :
    x ∈ (p.dropUntil a ha).support ↔ x ∈ p.support ∧ pathPos p a ≤ pathPos p x := by
  have hsup := support_eq_takeUntil_dropLast_append_dropUntil p ha
  have hlen_dl : (p.takeUntil a ha).support.dropLast.length = pathPos p a := by
    rw [List.length_dropLast, Graph.Walk.length_support, length_takeUntil_eq_pathPos hp ha]
    omega
  constructor
  · intro hx
    have hxp : x ∈ p.support := p.support_dropUntil_subset_support ha hx
    refine ⟨hxp, ?_⟩
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    have hlt : pathPos p a + i < p.support.length := by
      rw [hsup, List.length_append, hlen_dl]; omega
    have hget : p.support[pathPos p a + i]'hlt = (p.dropUntil a ha).support[i]'hi := by
      have h1 : p.support[pathPos p a + i]'hlt =
          ((p.takeUntil a ha).support.dropLast ++
            (p.dropUntil a ha).support)[pathPos p a + i]'(hsup ▸ hlt) := by
        simp [hsup]
      rw [h1, List.getElem_append_right (by omega)]
      congr 1
      omega
    have hpos := pathPos_getElem_support hp (pathPos p a + i) hlt
    rw [hget] at hpos
    omega
  · rintro ⟨hxp, hge⟩
    have hlt_p := pathPos_lt_length_support hxp
    have hlt_d : pathPos p x - pathPos p a < (p.dropUntil a ha).support.length := by
      rw [hsup, List.length_append, hlen_dl] at hlt_p
      omega
    have hget : (p.dropUntil a ha).support[pathPos p x - pathPos p a]'hlt_d = x := by
      have h1 := getElem_support_pathPos hxp
      have h2 : p.support[pathPos p x]'hlt_p =
          ((p.takeUntil a ha).support.dropLast ++
            (p.dropUntil a ha).support)[pathPos p x]'(hsup ▸ hlt_p) := by
        simp [hsup]
      rw [h2, List.getElem_append_right (by omega)] at h1
      simpa [hlen_dl] using h1
    rw [← hget]
    exact List.getElem_mem hlt_d

/-- Position shift along `p.dropUntil a ha`. -/
theorem pathPos_dropUntil [DecidableEq V] {G : Graph V E} {u w : V}
    {p : G.Walk u w} (hp : p.IsPath) {a : V} (ha : a ∈ p.support)
    {x : V} (hx : x ∈ (p.dropUntil a ha).support) :
    pathPos p a + pathPos (p.dropUntil a ha) x = pathPos p x := by
  have hsup := support_eq_takeUntil_dropLast_append_dropUntil p ha
  have hlen_dl : (p.takeUntil a ha).support.dropLast.length = pathPos p a := by
    rw [List.length_dropLast, Graph.Walk.length_support, length_takeUntil_eq_pathPos hp ha]
    omega
  have hlt1 : pathPos (p.dropUntil a ha) x < (p.dropUntil a ha).support.length :=
    pathPos_lt_length_support hx
  have hlt2 : pathPos p a + pathPos (p.dropUntil a ha) x < p.support.length := by
    rw [hsup, List.length_append, hlen_dl]; omega
  have hget : p.support[pathPos p a + pathPos (p.dropUntil a ha) x]'hlt2 = x := by
    let idx := pathPos p a + pathPos (p.dropUntil a ha) x
    have h1 : p.support[idx]'hlt2 =
        ((p.takeUntil a ha).support.dropLast ++ (p.dropUntil a ha).support)[idx]'(hsup ▸ hlt2) := by
      simp [hsup]
    rw [h1, List.getElem_append_right (by omega)]
    have heq : pathPos p a + pathPos (p.dropUntil a ha) x -
        (p.takeUntil a ha).support.dropLast.length = pathPos (p.dropUntil a ha) x := by
      omega
    have hget' : (p.dropUntil a ha).support[pathPos (p.dropUntil a ha) x]'hlt1 = x :=
      getElem_support_pathPos hx
    convert hget' using 2
  have hpos := pathPos_getElem_support hp (pathPos p a + pathPos (p.dropUntil a ha) x) hlt2
  rw [hget] at hpos
  exact hpos.symm

/-- Subpath of a simple path `p` from `a` to `b` when `pathPos p a ≤ pathPos p b`. -/
def pathSubpath [DecidableEq V] {G : Graph V E} {u w : V}
    (p : G.Walk u w) (hp : p.IsPath) {a b : V}
    (ha : a ∈ p.support) (hb : b ∈ p.support) (hab : pathPos p a ≤ pathPos p b) :
    G.Walk a b :=
  (p.dropUntil a ha).takeUntil b ((mem_support_dropUntil_iff hp ha).mpr ⟨hb, hab⟩)

/-- Every subpath of a simple path is a simple path. -/
theorem pathSubpath_isPath [DecidableEq V] {G : Graph V E} {u w : V}
    {p : G.Walk u w} (hp : p.IsPath) {a b : V}
    (ha : a ∈ p.support) (hb : b ∈ p.support) (hab : pathPos p a ≤ pathPos p b) :
    (pathSubpath p hp ha hb hab).IsPath :=
  (hp.dropUntil ha).takeUntil _

/-- The length of `pathSubpath p hp ha hb hab` equals `pathPos p b - pathPos p a`. -/
theorem pathSubpath_length [DecidableEq V] {G : Graph V E} {u w : V}
    {p : G.Walk u w} (hp : p.IsPath) {a b : V}
    (ha : a ∈ p.support) (hb : b ∈ p.support) (hab : pathPos p a ≤ pathPos p b) :
    (pathSubpath p hp ha hb hab).length = pathPos p b - pathPos p a := by
  dsimp [pathSubpath]
  have hb' : b ∈ (p.dropUntil a ha).support := (mem_support_dropUntil_iff hp ha).mpr ⟨hb, hab⟩
  rw [length_takeUntil_eq_pathPos (hp.dropUntil ha) hb']
  have hshift := pathPos_dropUntil hp ha hb'
  omega

/-- Membership in `(pathSubpath p hp ha hb hab).support` is exact interval membership in
`pathPos`. -/
theorem mem_support_pathSubpath_iff [DecidableEq V] {G : Graph V E} {u w : V}
    {p : G.Walk u w} (hp : p.IsPath) {a b : V}
    (ha : a ∈ p.support) (hb : b ∈ p.support) (hab : pathPos p a ≤ pathPos p b) {x : V} :
    x ∈ (pathSubpath p hp ha hb hab).support ↔
      x ∈ p.support ∧ pathPos p a ≤ pathPos p x ∧ pathPos p x ≤ pathPos p b := by
  dsimp [pathSubpath]
  have hb' : b ∈ (p.dropUntil a ha).support := (mem_support_dropUntil_iff hp ha).mpr ⟨hb, hab⟩
  rw [mem_support_takeUntil_iff (hp.dropUntil ha) hb']
  constructor
  · rintro ⟨hx', hle⟩
    obtain ⟨hxp, hge⟩ := (mem_support_dropUntil_iff hp ha).mp hx'
    have h1 := pathPos_dropUntil hp ha hx'
    have h2 := pathPos_dropUntil hp ha hb'
    exact ⟨hxp, hge, by omega⟩
  · rintro ⟨hxp, hge, hle⟩
    have hx' : x ∈ (p.dropUntil a ha).support := (mem_support_dropUntil_iff hp ha).mpr ⟨hxp, hge⟩
    have h1 := pathPos_dropUntil hp ha hx'
    have h2 := pathPos_dropUntil hp ha hb'
    exact ⟨hx', by omega⟩

/-- The edges of `pathSubpath` are a subset of the edges of `p`. -/
theorem edges_pathSubpath_subset [DecidableEq V] {G : Graph V E} {u w : V}
    {p : G.Walk u w} (hp : p.IsPath) {a b : V}
    (ha : a ∈ p.support) (hb : b ∈ p.support) (hab : pathPos p a ≤ pathPos p b) :
    (pathSubpath p hp ha hb hab).edges ⊆ p.edges := by
  intro e he
  exact p.edges_dropUntil_subset_edges ha ((p.dropUntil a ha).edges_takeUntil_subset_edges _ he)

end PathOrdering

/-! ## Section 1b: Cycle Vertex Finsets, First/Last Vertices & Splicing -/

section CycleEndpoints

private lemma endpointSimplePath_edgeFinset_eq [DecidableEq E] {G : Graph V E} {v₀ v : V}
    (γ : EndpointSimplePath G v₀ v) : γ.edgeFinset = walkEdgeFinset γ.1 := by
  ext e
  simp

private lemma exists_inc_of_mem_support_of_not_nil {G : Graph V E} {u w : V}
    {p : G.Walk u w} (hp : ¬ p.Nil) {x : V} (hx : x ∈ p.support) :
    ∃ e ∈ p.edges, G.Inc e x := by
  induction p with
  | nil => exact absurd Graph.Walk.nil_nil hp
  | @cons a b c e h r ih =>
    rw [Graph.Walk.support_cons, List.mem_cons] at hx
    rcases hx with rfl | hxr
    · exact ⟨e, by simp, h.inc_left⟩
    · cases r with
      | nil =>
        rw [Graph.Walk.support_nil, List.mem_singleton] at hxr
        subst hxr
        exact ⟨e, by simp, h.inc_right⟩
      | cons e' h' r' =>
        obtain ⟨e₀, he₀, hinc⟩ := ih Graph.Walk.not_nil_cons hxr
        exact ⟨e₀, Graph.Walk.edges_cons e h _ ▸ List.mem_cons_of_mem e he₀, hinc⟩

/-- Canonical finset of vertices of a cycle edge finset `C` in `G` (empty if `C` is not a cycle).
When `hC : IsCycleEdgeFinset G C`, this equals `{x | ∃ e ∈ C, G.Inc e x}` and `c.support.toFinset`
for every cycle walk `c` realizing `C`. -/
noncomputable def cycleVertexFinset [DecidableEq V] [DecidableEq E] (G : Graph V E)
    (C : Finset E) : Finset V := by
  classical
  exact if hC : IsCycleEdgeFinset G C then
    (Classical.choose (Classical.choose_spec (isCycleEdgeFinset_iff.mp hC)).2).support.toFinset
  else ∅

/-- For any non-nil walk `c`, its support vertices are precisely the vertices incident to its
edges. -/
theorem mem_support_iff_exists_inc_of_not_nil [DecidableEq E] {G : Graph V E} {u w : V}
    {c : G.Walk u w} (hc : ¬ c.Nil) (x : V) :
    x ∈ c.support ↔ ∃ e ∈ walkEdgeFinset c, G.Inc e x := by
  constructor
  · intro hx
    obtain ⟨e, he, hinc⟩ := exists_inc_of_mem_support_of_not_nil hc hx
    exact ⟨e, mem_walkEdgeFinset_iff.mpr he, hinc⟩
  · rintro ⟨e, he, y, hxy⟩
    exact c.mem_support_of_isLink_of_mem_edges hxy (mem_walkEdgeFinset_iff.mp he)

/-- Canonical incidence characterization of `cycleVertexFinset G C`. -/
theorem mem_cycleVertexFinset_iff_exists_inc [DecidableEq V] [DecidableEq E] {G : Graph V E}
    {C : Finset E} (hC : IsCycleEdgeFinset G C) (x : V) :
    x ∈ cycleVertexFinset G C ↔ ∃ e ∈ C, G.Inc e x := by
  classical
  unfold cycleVertexFinset
  rw [dite_eq_left hC, List.mem_toFinset]
  have hspec := Classical.choose_spec (Classical.choose_spec (isCycleEdgeFinset_iff.mp hC)).2
  rw [mem_support_iff_exists_inc_of_not_nil hspec.1.not_nil, hspec.2]

/-- `cycleVertexFinset G C` coincides with the vertex support of any cycle walk realizing `C`. -/
theorem mem_cycleVertexFinset_iff_mem_support [DecidableEq V] [DecidableEq E] {G : Graph V E}
    {C : Finset E} {u : V} {c : G.Walk u u} (hc : c.IsCycle) (hwe : walkEdgeFinset c = C)
    (x : V) :
    x ∈ cycleVertexFinset G C ↔ x ∈ c.support := by
  have hu : u ∈ G.vertexSet :=
    c.support_subset_vertexSet_of_pos (by
      cases c with
      | nil => exact absurd Graph.Walk.nil_nil hc.not_nil
      | cons _ _ _ => simp) u c.start_mem_support
  have hC : IsCycleEdgeFinset G C := isCycleEdgeFinset_iff.mpr ⟨u, hu, c, hc, hwe⟩
  rw [mem_cycleVertexFinset_iff_exists_inc hC, ← hwe,
    ← mem_support_iff_exists_inc_of_not_nil hc.not_nil]

/-- Every vertex of a cycle belongs to `G.vertexSet`. -/
theorem cycleVertexFinset_subset_vertexSet [DecidableEq V] [DecidableEq E] {G : Graph V E}
    {C : Finset E} (hC : IsCycleEdgeFinset G C) {x : V} (hx : x ∈ cycleVertexFinset G C) :
    x ∈ G.vertexSet := by
  obtain ⟨e, _, hinc⟩ := (mem_cycleVertexFinset_iff_exists_inc hC x).mp hx
  exact hinc.vertex_mem

/-- The number of vertices of a cycle equals the number of its edges. -/
theorem card_cycleVertexFinset [DecidableEq V] [DecidableEq E] {G : Graph V E}
    {C : Finset E} (hC : IsCycleEdgeFinset G C) :
    (cycleVertexFinset G C).card = C.card := by
  obtain ⟨u, _, c, hc, rfl⟩ := isCycleEdgeFinset_iff.mp hC
  have hset : cycleVertexFinset G (walkEdgeFinset c) = c.support.tail.toFinset := by
    ext x
    rw [mem_cycleVertexFinset_iff_mem_support hc rfl, List.mem_toFinset]
    constructor
    · intro hx
      rw [c.mem_support_iff] at hx
      rcases hx with rfl | hxt
      · cases c with
        | nil => exact absurd rfl hc.ne_nil
        | cons e h r =>
          simp only [Graph.Walk.support_cons, List.tail_cons]
          exact r.end_mem_support
      · exact hxt
    · intro hxt
      exact c.mem_support_iff.mpr (Or.inr hxt)
  rw [hset, List.toFinset_card_of_nodup hc.support_tail_nodup, card_walkEdgeFinset_of_isCycle hc]
  have hlen := c.length_support
  cases hsup : c.support with
  | nil => exact absurd hsup c.support_ne_nil
  | cons hd tl =>
    rw [hsup] at hlen
    simp only [List.tail_cons, List.length_cons] at hlen ⊢
    omega

/-- In a loopless graph, if a path intersects a cycle in at least one edge, their common vertices
contain at least two distinct elements. -/
theorem exists_two_mem_cycleVertexFinset_inter_support [DecidableEq V] [DecidableEq E]
    {G : Graph V E} [G.Loopless] {v₀ v : V} (γ : EndpointSimplePath G v₀ v)
    {C : Finset E} (hC : IsCycleEdgeFinset G C) (hint : PathIntersectsCycle γ.edgeFinset C) :
    ∃ a b : V, a ≠ b ∧ a ∈ cycleVertexFinset G C ∧ a ∈ γ.1.support ∧
      b ∈ cycleVertexFinset G C ∧ b ∈ γ.1.support := by
  obtain ⟨e, he⟩ := pathIntersectsCycle_iff.mp hint
  obtain ⟨heγ, heC⟩ := Finset.mem_inter.mp he
  have heγ' : e ∈ γ.1.edges := (EndpointSimplePath.mem_edgeFinset_iff γ e).mp heγ
  obtain ⟨a, b, hab⟩ := G.exists_isLink_of_mem_edgeSet (γ.1.edges_subset_edgeSet heγ')
  refine ⟨a, b, hab.ne, ?_, γ.1.mem_support_of_isLink_of_mem_edges hab heγ', ?_,
    γ.1.mem_support_of_isLink_of_mem_edges hab.symm heγ'⟩
  · exact (mem_cycleVertexFinset_iff_exists_inc hC a).mpr ⟨e, heC, hab.inc_left⟩
  · exact (mem_cycleVertexFinset_iff_exists_inc hC b).mpr ⟨e, heC, hab.inc_right⟩

private lemma cycle_inter_support_nonempty [DecidableEq V] [DecidableEq E]
    {G : Graph V E} [G.Loopless] {v₀ v : V} (γ : EndpointSimplePath G v₀ v)
    {C : Finset E} (hC : IsCycleEdgeFinset G C) (hint : PathIntersectsCycle γ.edgeFinset C) :
    (cycleVertexFinset G C ∩ γ.1.support.toFinset).Nonempty := by
  obtain ⟨a, _, _, haC, haγ, _, _⟩ := exists_two_mem_cycleVertexFinset_inter_support γ hC hint
  exact ⟨a, Finset.mem_inter.mpr ⟨haC, List.mem_toFinset.mpr haγ⟩⟩

/-- First vertex along `γ` belonging to the cycle `C` (minimizing `pathPos γ.1`). -/
noncomputable def cycleFirstVert [DecidableEq V] [DecidableEq E] {G : Graph V E} {v₀ v : V}
    (γ : EndpointSimplePath G v₀ v) (C : Finset E) : V :=
  if hne : (cycleVertexFinset G C ∩ γ.1.support.toFinset).Nonempty then
    Classical.choose
      (Finset.exists_min_image (cycleVertexFinset G C ∩ γ.1.support.toFinset) (pathPos γ.1) hne)
  else v₀

/-- Last vertex along `γ` belonging to the cycle `C` (maximizing `pathPos γ.1`). -/
noncomputable def cycleLastVert [DecidableEq V] [DecidableEq E] {G : Graph V E} {v₀ v : V}
    (γ : EndpointSimplePath G v₀ v) (C : Finset E) : V :=
  if hne : (cycleVertexFinset G C ∩ γ.1.support.toFinset).Nonempty then
    Classical.choose
      (Finset.exists_max_image (cycleVertexFinset G C ∩ γ.1.support.toFinset) (pathPos γ.1) hne)
  else v

/-- `cycleFirstVert γ C` lies in `cycleVertexFinset G C ∩ γ.1.support` and minimizes
`pathPos γ.1`. -/
theorem cycleFirstVert_spec [DecidableEq V] [DecidableEq E] {G : Graph V E} [G.Loopless]
    {v₀ v : V} (γ : EndpointSimplePath G v₀ v) {C : Finset E}
    (hC : IsCycleEdgeFinset G C) (hint : PathIntersectsCycle γ.edgeFinset C) :
    cycleFirstVert γ C ∈ cycleVertexFinset G C ∧
      cycleFirstVert γ C ∈ γ.1.support ∧
      ∀ x, x ∈ cycleVertexFinset G C → x ∈ γ.1.support →
        pathPos γ.1 (cycleFirstVert γ C) ≤ pathPos γ.1 x := by
  have hne := cycle_inter_support_nonempty γ hC hint
  unfold cycleFirstVert
  rw [dite_eq_left hne]
  have hspec := Classical.choose_spec
    (Finset.exists_min_image (cycleVertexFinset G C ∩ γ.1.support.toFinset) (pathPos γ.1) hne)
  obtain ⟨hC', hγ'⟩ := Finset.mem_inter.mp hspec.1
  exact ⟨hC', List.mem_toFinset.mp hγ',
    fun x hxC hxγ ↦ hspec.2 x (Finset.mem_inter.mpr ⟨hxC, List.mem_toFinset.mpr hxγ⟩)⟩

/-- `cycleLastVert γ C` lies in `cycleVertexFinset G C ∩ γ.1.support` and maximizes
`pathPos γ.1`. -/
theorem cycleLastVert_spec [DecidableEq V] [DecidableEq E] {G : Graph V E} [G.Loopless]
    {v₀ v : V} (γ : EndpointSimplePath G v₀ v) {C : Finset E}
    (hC : IsCycleEdgeFinset G C) (hint : PathIntersectsCycle γ.edgeFinset C) :
    cycleLastVert γ C ∈ cycleVertexFinset G C ∧
      cycleLastVert γ C ∈ γ.1.support ∧
      ∀ x, x ∈ cycleVertexFinset G C → x ∈ γ.1.support →
        pathPos γ.1 x ≤ pathPos γ.1 (cycleLastVert γ C) := by
  have hne := cycle_inter_support_nonempty γ hC hint
  unfold cycleLastVert
  rw [dite_eq_left hne]
  have hspec := Classical.choose_spec
    (Finset.exists_max_image (cycleVertexFinset G C ∩ γ.1.support.toFinset) (pathPos γ.1) hne)
  obtain ⟨hC', hγ'⟩ := Finset.mem_inter.mp hspec.1
  exact ⟨hC', List.mem_toFinset.mp hγ',
    fun x hxC hxγ ↦ hspec.2 x (Finset.mem_inter.mpr ⟨hxC, List.mem_toFinset.mpr hxγ⟩)⟩

/-- The first vertex of a cycle on `γ` strictly precedes its last vertex along `γ`. -/
theorem pathPos_cycleFirstVert_lt_cycleLastVert [DecidableEq V] [DecidableEq E]
    {G : Graph V E} [G.Loopless] {v₀ v : V} (γ : EndpointSimplePath G v₀ v)
    {C : Finset E} (hC : IsCycleEdgeFinset G C) (hint : PathIntersectsCycle γ.edgeFinset C) :
    pathPos γ.1 (cycleFirstVert γ C) < pathPos γ.1 (cycleLastVert γ C) := by
  obtain ⟨a, b, hab, haC, haγ, hbC, hbγ⟩ := exists_two_mem_cycleVertexFinset_inter_support γ hC hint
  have hs := (cycleFirstVert_spec γ hC hint).2.2
  have ht := (cycleLastVert_spec γ hC hint).2.2
  have hne_pos : pathPos γ.1 a ≠ pathPos γ.1 b := fun h ↦ hab (eq_of_pathPos_eq haγ hbγ h)
  have hsa := hs a haC haγ
  have hsb := hs b hbC hbγ
  have hta := ht a haC haγ
  have htb := ht b hbC hbγ
  omega

/-- The first and last vertices of a cycle intersecting `γ` are distinct. -/
theorem cycleFirstVert_ne_cycleLastVert [DecidableEq V] [DecidableEq E]
    {G : Graph V E} [G.Loopless] {v₀ v : V} (γ : EndpointSimplePath G v₀ v)
    {C : Finset E} (hC : IsCycleEdgeFinset G C) (hint : PathIntersectsCycle γ.edgeFinset C) :
    cycleFirstVert γ C ≠ cycleLastVert γ C := by
  intro heq
  have hlt := pathPos_cycleFirstVert_lt_cycleLastVert γ hC hint
  rw [heq] at hlt
  exact lt_irrefl _ hlt

private lemma union_symmDiff_union_of_disjoint [DecidableEq E] {B A₁ A₂ C : Finset E}
    (hdisjA : Disjoint A₁ A₂) (hunion : A₁ ∪ A₂ = C) (hB : Disjoint B C) :
    (B ∪ A₁) ∆ (B ∪ A₂) = C := by
  ext e
  rw [Finset.mem_symmDiff, Finset.mem_union, Finset.mem_union]
  constructor
  · rintro (⟨heB | he1, hnot⟩ | ⟨heB | he2, hnot⟩)
    · exact absurd (Or.inl heB) hnot
    · rw [← hunion]; exact Finset.mem_union_left _ he1
    · exact absurd (Or.inl heB) hnot
    · rw [← hunion]; exact Finset.mem_union_right _ he2
  · intro heC
    have hnotB : e ∉ B := fun heB ↦ Finset.disjoint_left.mp hB heB heC
    rw [← hunion, Finset.mem_union] at heC
    rcases heC with he1 | he2
    · refine Or.inl ⟨Or.inr he1, ?_⟩
      rintro (heB | he2)
      · exact hnotB heB
      · exact Finset.disjoint_left.mp hdisjA he1 he2
    · refine Or.inr ⟨Or.inr he2, ?_⟩
      rintro (heB | he1)
      · exact hnotB heB
      · exact Finset.disjoint_left.mp hdisjA he1 he2

/-- Splicing the two arcs of a cycle `C` into `γ` between `s = cycleFirstVert γ C` and
`t = cycleLastVert γ C` produces two endpoint simple paths whose symmetric difference is `C`,
together with explicit prefix/suffix decomposition for `(s, t)`-fiber distance bounds. -/
theorem exists_splice_pair_of_cycle [DecidableEq V] [DecidableEq E]
    {G : Graph V E} [G.Loopless] {v₀ v : V} (γ : EndpointSimplePath G v₀ v)
    {C : Finset E} (hC : IsCycleEdgeFinset G C) (hint : PathIntersectsCycle γ.edgeFinset C) :
    let s := cycleFirstVert γ C
    let t := cycleLastVert γ C
    let hs := (cycleFirstVert_spec γ hC hint).2.1
    let ht := (cycleLastVert_spec γ hC hint).2.1
    ∃ (A₁ A₂ : G.Walk s t) (δ₁ δ₂ : EndpointSimplePath G v₀ v),
      A₁.IsPath ∧ A₂.IsPath ∧ A₁.InternallyDisjoint A₂ ∧
      Disjoint (walkEdgeFinset A₁) (walkEdgeFinset A₂) ∧
      walkEdgeFinset A₁ ∪ walkEdgeFinset A₂ = C ∧
      (∀ x, x ∈ A₁.support ∨ x ∈ A₂.support ↔ x ∈ cycleVertexFinset G C) ∧
      δ₁.1 = (γ.1.takeUntil s hs).append (A₁.append (γ.1.dropUntil t ht)) ∧
      δ₂.1 = (γ.1.takeUntil s hs).append (A₂.append (γ.1.dropUntil t ht)) ∧
      δ₁.edgeFinset ∆ δ₂.edgeFinset = C := by
  intro s t hs ht
  have hs_spec := cycleFirstVert_spec γ hC hint
  have ht_spec := cycleLastVert_spec γ hC hint
  have hst_lt : pathPos γ.1 s < pathPos γ.1 t := pathPos_cycleFirstVert_lt_cycleLastVert γ hC hint
  have hst_ne : s ≠ t := cycleFirstVert_ne_cycleLastVert γ hC hint
  obtain ⟨u, _, c, hc, hwe⟩ := isCycleEdgeFinset_iff.mp hC
  have hs_c : s ∈ c.support := (mem_cycleVertexFinset_iff_mem_support hc hwe s).mp hs_spec.1
  have ht_c : t ∈ c.support := (mem_cycleVertexFinset_iff_mem_support hc hwe t).mp ht_spec.1
  obtain ⟨A₁, A₂, hA₁, hA₂, hintA, hdisjA, hunionA, hsupA⟩ :=
    cycle_split_two_paths c hc hs_c ht_c hst_ne
  rw [hwe] at hunionA
  have hsupC : ∀ x, x ∈ A₁.support ∨ x ∈ A₂.support ↔ x ∈ cycleVertexFinset G C := fun x ↦ by
    rw [hsupA x, ← mem_cycleVertexFinset_iff_mem_support hc hwe x]
  have hbuild : ∀ (A : G.Walk s t), A.IsPath → (∀ x ∈ A.support, x ∈ cycleVertexFinset G C) →
      ((γ.1.takeUntil s hs).append (A.append (γ.1.dropUntil t ht))).IsPath := by
    intro A hA hAC
    have hAt : (A.append (γ.1.dropUntil t ht)).IsPath := by
      refine walk_append_isPath_of_inter_eq hA (γ.2.dropUntil ht) fun x hxA hxt ↦ ?_
      obtain ⟨hxγ, hge⟩ := (mem_support_dropUntil_iff γ.2 ht).mp hxt
      have hle := ht_spec.2.2 x (hAC x hxA) hxγ
      exact eq_of_pathPos_eq hxγ ht (le_antisymm hle hge)
    refine walk_append_isPath_of_inter_eq (γ.2.takeUntil hs) hAt fun x hxs hxAt ↦ ?_
    obtain ⟨hxγ, hle⟩ := (mem_support_takeUntil_iff γ.2 hs).mp hxs
    rcases (mem_support_append A (γ.1.dropUntil t ht) x).mp hxAt with hxA | hxt
    · have hge := hs_spec.2.2 x (hAC x hxA) hxγ
      exact eq_of_pathPos_eq hxγ hs (le_antisymm hle hge)
    · obtain ⟨_, hge⟩ := (mem_support_dropUntil_iff γ.2 ht).mp hxt
      exact absurd (le_trans hge hle) (not_le_of_gt hst_lt)
  have hδ₁_path := hbuild A₁ hA₁ (fun x hx ↦ (hsupC x).mp (Or.inl hx))
  have hδ₂_path := hbuild A₂ hA₂ (fun x hx ↦ (hsupC x).mp (Or.inr hx))
  let δ₁ : EndpointSimplePath G v₀ v :=
    ⟨(γ.1.takeUntil s hs).append (A₁.append (γ.1.dropUntil t ht)), hδ₁_path⟩
  let δ₂ : EndpointSimplePath G v₀ v :=
    ⟨(γ.1.takeUntil s hs).append (A₂.append (γ.1.dropUntil t ht)), hδ₂_path⟩
  have hB_disj : Disjoint (walkEdgeFinset (γ.1.takeUntil s hs) ∪
      walkEdgeFinset (γ.1.dropUntil t ht)) C := by
    rw [Finset.disjoint_left]
    intro e heB heC
    obtain ⟨a, b, hab⟩ := G.exists_isLink_of_mem_edgeSet
      (by
        rcases Finset.mem_union.mp heB with h1 | h2
        · exact (γ.1.takeUntil s hs).edges_subset_edgeSet (mem_walkEdgeFinset_iff.mp h1)
        · exact (γ.1.dropUntil t ht).edges_subset_edgeSet (mem_walkEdgeFinset_iff.mp h2))
    have haC : a ∈ cycleVertexFinset G C :=
      (mem_cycleVertexFinset_iff_exists_inc hC a).mpr ⟨e, heC, hab.inc_left⟩
    have hbC : b ∈ cycleVertexFinset G C :=
      (mem_cycleVertexFinset_iff_exists_inc hC b).mpr ⟨e, heC, hab.inc_right⟩
    rcases Finset.mem_union.mp heB with h1 | h2
    · have h1' := mem_walkEdgeFinset_iff.mp h1
      have ha1 := (mem_support_takeUntil_iff γ.2 hs).mp
        ((γ.1.takeUntil s hs).mem_support_of_isLink_of_mem_edges hab h1')
      have hb1 := (mem_support_takeUntil_iff γ.2 hs).mp
        ((γ.1.takeUntil s hs).mem_support_of_isLink_of_mem_edges hab.symm h1')
      have has := hs_spec.2.2 a haC ha1.1
      have hbs := hs_spec.2.2 b hbC hb1.1
      exact hab.ne (eq_of_pathPos_eq ha1.1 hb1.1
        ((le_antisymm ha1.2 has).trans (le_antisymm hb1.2 hbs).symm))
    · have h2' := mem_walkEdgeFinset_iff.mp h2
      have ha2 := (mem_support_dropUntil_iff γ.2 ht).mp
        ((γ.1.dropUntil t ht).mem_support_of_isLink_of_mem_edges hab h2')
      have hb2 := (mem_support_dropUntil_iff γ.2 ht).mp
        ((γ.1.dropUntil t ht).mem_support_of_isLink_of_mem_edges hab.symm h2')
      have hat := ht_spec.2.2 a haC ha2.1
      have hbt := ht_spec.2.2 b hbC hb2.1
      exact hab.ne (eq_of_pathPos_eq ha2.1 hb2.1
        ((le_antisymm hat ha2.2).trans (le_antisymm hbt hb2.2).symm))
  have he₁ : δ₁.edgeFinset =
      (walkEdgeFinset (γ.1.takeUntil s hs) ∪ walkEdgeFinset (γ.1.dropUntil t ht)) ∪
        walkEdgeFinset A₁ := by
    rw [endpointSimplePath_edgeFinset_eq]
    change walkEdgeFinset ((γ.1.takeUntil s hs).append (A₁.append (γ.1.dropUntil t ht))) = _
    rw [walkEdgeFinset_append, walkEdgeFinset_append]
    ext e; simp only [Finset.mem_union]; tauto
  have he₂ : δ₂.edgeFinset =
      (walkEdgeFinset (γ.1.takeUntil s hs) ∪ walkEdgeFinset (γ.1.dropUntil t ht)) ∪
        walkEdgeFinset A₂ := by
    rw [endpointSimplePath_edgeFinset_eq]
    change walkEdgeFinset ((γ.1.takeUntil s hs).append (A₂.append (γ.1.dropUntil t ht))) = _
    rw [walkEdgeFinset_append, walkEdgeFinset_append]
    ext e; simp only [Finset.mem_union]; tauto
  have hsd : δ₁.edgeFinset ∆ δ₂.edgeFinset = C := by
    rw [he₁, he₂]
    exact union_symmDiff_union_of_disjoint hdisjA hunionA hB_disj
  exact ⟨A₁, A₂, δ₁, δ₂, hA₁, hA₂, hintA, hdisjA, hunionA, hsupC, rfl, rfl, hsd⟩

/-- Symmetric-difference bound for two splice paths sharing the same `(s, t)` endpoints on `γ`. -/
theorem symmDiff_splice_subset_union [DecidableEq V] [DecidableEq E]
    {G : Graph V E} {v₀ v s t : V} (γ : EndpointSimplePath G v₀ v)
    (hs : s ∈ γ.1.support) (ht : t ∈ γ.1.support)
    {A A' : G.Walk s t} {δ δ' : EndpointSimplePath G v₀ v}
    (hδ : δ.1 = (γ.1.takeUntil s hs).append (A.append (γ.1.dropUntil t ht)))
    (hδ' : δ'.1 = (γ.1.takeUntil s hs).append (A'.append (γ.1.dropUntil t ht))) :
    δ.edgeFinset ∆ δ'.edgeFinset ⊆ walkEdgeFinset A ∪ walkEdgeFinset A' := by
  intro e he
  have h1 : δ.edgeFinset =
      walkEdgeFinset (γ.1.takeUntil s hs) ∪ walkEdgeFinset A ∪
        walkEdgeFinset (γ.1.dropUntil t ht) := by
    rw [endpointSimplePath_edgeFinset_eq, hδ, walkEdgeFinset_append, walkEdgeFinset_append,
      Finset.union_assoc]
  have h2 : δ'.edgeFinset =
      walkEdgeFinset (γ.1.takeUntil s hs) ∪ walkEdgeFinset A' ∪
        walkEdgeFinset (γ.1.dropUntil t ht) := by
    rw [endpointSimplePath_edgeFinset_eq, hδ', walkEdgeFinset_append, walkEdgeFinset_append,
      Finset.union_assoc]
  rw [h1, h2, Finset.mem_symmDiff] at he
  simp only [Finset.mem_union] at he ⊢
  tauto

private lemma symmDiff_splice_subset_union_of_eq [DecidableEq V] [DecidableEq E]
    {G : Graph V E} {v₀ v s t s' t' : V} (γ : EndpointSimplePath G v₀ v)
    (hs : s ∈ γ.1.support) (ht : t ∈ γ.1.support)
    (hs' : s' ∈ γ.1.support) (ht' : t' ∈ γ.1.support)
    (hss : s' = s) (htt : t' = t)
    {A : G.Walk s t} {A' : G.Walk s' t'} {δ δ' : EndpointSimplePath G v₀ v}
    (hδ : δ.1 = (γ.1.takeUntil s hs).append (A.append (γ.1.dropUntil t ht)))
    (hδ' : δ'.1 = (γ.1.takeUntil s' hs').append (A'.append (γ.1.dropUntil t' ht'))) :
    δ.edgeFinset ∆ δ'.edgeFinset ⊆ walkEdgeFinset A ∪ walkEdgeFinset A' := by
  subst hss
  subst htt
  exact symmDiff_splice_subset_union γ hs ht hδ hδ'

/-- Bounded-geometry `(s, t)`-fiber helper: fixing a reference splice path `δ₀` from any cycle
`C₀` of length `≤ n` with endpoints `(s, t)`, every cycle `C` of length `≤ n` with the same
`(s, t)` admits a pair `δ₁, δ₂ ∈ P_v(G)` with `δ₁.edgeFinset ∆ δ₂.edgeFinset = C` and both within
symmetric-difference distance `2 * n` of `δ₀`. -/
theorem exists_splice_fiber_bound [DecidableEq V] [DecidableEq E]
    {G : Graph V E} [G.Loopless] {v₀ v : V} (γ : EndpointSimplePath G v₀ v) (n : ℕ)
    {C₀ : Finset E} (hC₀ : IsCycleEdgeFinset G C₀) (hC₀_le : C₀.card ≤ n)
    (hint₀ : PathIntersectsCycle γ.edgeFinset C₀) :
    ∃ δ₀ : EndpointSimplePath G v₀ v,
      ∀ C : Finset E, IsCycleEdgeFinset G C → C.card ≤ n →
        PathIntersectsCycle γ.edgeFinset C →
        cycleFirstVert γ C = cycleFirstVert γ C₀ →
        cycleLastVert γ C = cycleLastVert γ C₀ →
        ∃ δ₁ δ₂ : EndpointSimplePath G v₀ v,
          δ₁.edgeFinset ∆ δ₂.edgeFinset = C ∧
          (δ₀.edgeFinset ∆ δ₁.edgeFinset).card ≤ 2 * n ∧
          (δ₀.edgeFinset ∆ δ₂.edgeFinset).card ≤ 2 * n := by
  obtain ⟨A₀₁, A₀₂, δ₀, _, _, _, _, _, hU₀, _, hδ₀, _, _⟩ :=
    exists_splice_pair_of_cycle γ hC₀ hint₀
  have hA₀sub : walkEdgeFinset A₀₁ ⊆ C₀ := fun e he ↦ by
    have : e ∈ walkEdgeFinset A₀₁ ∪ walkEdgeFinset A₀₂ := Finset.mem_union_left _ he
    rwa [hU₀] at this
  refine ⟨δ₀, fun C hC hC_le hint hs_eq ht_eq ↦ ?_⟩
  obtain ⟨A₁, A₂, δ₁, δ₂, _, _, _, _, hU, _, hδ₁, hδ₂, hsd⟩ :=
    exists_splice_pair_of_cycle γ hC hint
  have hbound : ∀ (A : G.Walk (cycleFirstVert γ C) (cycleLastVert γ C))
      (δ : EndpointSimplePath G v₀ v),
      walkEdgeFinset A ⊆ C →
      δ.1 = (γ.1.takeUntil (cycleFirstVert γ C) (cycleFirstVert_spec γ hC hint).2.1).append
        (A.append (γ.1.dropUntil (cycleLastVert γ C) (cycleLastVert_spec γ hC hint).2.1)) →
      (δ₀.edgeFinset ∆ δ.edgeFinset).card ≤ 2 * n := by
    intro A δ hAC hδ
    have h1 := symmDiff_splice_subset_union_of_eq γ
      (cycleFirstVert_spec γ hC₀ hint₀).2.1 (cycleLastVert_spec γ hC₀ hint₀).2.1
      (cycleFirstVert_spec γ hC hint).2.1 (cycleLastVert_spec γ hC hint).2.1
      hs_eq ht_eq hδ₀ hδ
    have hsub : δ₀.edgeFinset ∆ δ.edgeFinset ⊆ C₀ ∪ C :=
      h1.trans (Finset.union_subset_union hA₀sub hAC)
    calc
      (δ₀.edgeFinset ∆ δ.edgeFinset).card ≤ (C₀ ∪ C).card := Finset.card_le_card hsub
      _ ≤ C₀.card + C.card := Finset.card_union_le C₀ C
      _ ≤ 2 * n := by omega
  have hA₁sub : walkEdgeFinset A₁ ⊆ C := fun e he ↦ by
    have : e ∈ walkEdgeFinset A₁ ∪ walkEdgeFinset A₂ := Finset.mem_union_left _ he
    rwa [hU] at this
  have hA₂sub : walkEdgeFinset A₂ ⊆ C := fun e he ↦ by
    have : e ∈ walkEdgeFinset A₁ ∪ walkEdgeFinset A₂ := Finset.mem_union_right _ he
    rwa [hU] at this
  exact ⟨δ₁, δ₂, hsd, hbound A₁ δ₁ hA₁sub hδ₁, hbound A₂ δ₂ hA₂sub hδ₂⟩

end CycleEndpoints

end Papers.arxiv_2511_15855

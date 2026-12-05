module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oleksiy Al-saadi, Joseph Natal, "Diameter
   Constraints in 2-distance Graphs", arXiv:2501.01575, https://arxiv.org/abs/2501.01575, DOI:
   https://doi.org/10.1016/j.procs.2025.10.276. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.DistanceRegular

/-!
# Two-Distance Graph Metrics, Halved Walks, and Shortest-Path Indexing

Foundational graph-metric API for the $2$-distance graph $G_2$ (`G.distGraph 2`) used in the
diameter bounds of Oleksiy Al-saadi and Joseph Natal, *"Diameter Constraints in 2-distance Graphs"*
(`arXiv:2501.01575v2`):

1. **2-distance graph adjacency and diameter lower bound**: characterizations of adjacency in
   `G.distGraph 2` via common neighbors, the triangle-inequality comparison
   $\mathrm{edist}_G(u, v) \le 2\,\mathrm{edist}_{G_2}(u, v)$, the global diameter bound
   $\mathrm{ediam}(G) \le 2\,\mathrm{ediam}(G_2)$, and the ceiling-half lower bound
   $\lceil k / 2 \rceil \le \mathrm{diam}(G_2)$ when $\mathrm{ediam}(G) = k$.
2. **Shortest-path indexing helpers**: exact distance along subwalks of a shortest walk, vertex
   injectivity, simplicity (`Walk.IsPath`), reversal preservation, and existence of shortest walks
   of any length $m$ up to a finite distance or finite extended diameter.
3. **Halved walk operator $D_2(P)$**: the predicate `Walk.HasInducedEvenSteps`, the halved walk
   `Walk.halvedWalk` mapping a walk $P$ in $G$ to a walk of length $\lfloor |P| / 2 \rfloor$ in
   `G.distGraph 2`, its length and vertex-indexing identities, and upper bounds on distances in
   `G.distGraph 2` along shortest walks in $G$.
4. **Adjacency-matrix and diameter-exceeding-2 characterizations**: the off-diagonal two-step
   adjacency equivalence for `G.distGraph 2` and the characterization of $2 < \mathrm{ediam}(G)$
   via non-adjacent distinct pairs without a common neighbor.

## Main declarations

- `Papers.arxiv_2501_01575.distGraph_two_adj_iff`,
  `Papers.arxiv_2501_01575.distGraph_two_adj_of_common_neighbor`,
  `Papers.arxiv_2501_01575.edist_le_two_mul_distGraph_two_edist`,
  `Papers.arxiv_2501_01575.ediam_le_two_mul_distGraph_two_ediam`,
  `Papers.arxiv_2501_01575.ceil_half_le_diam_distGraph_two`,
  `Papers.arxiv_2501_01575.ceil_half_le_ediam_distGraph_two`.
- `Papers.arxiv_2501_01575.Walk.edist_getVert_eq_of_length_eq_edist`,
  `Papers.arxiv_2501_01575.Walk.getVert_injective_of_length_eq_edist`,
  `Papers.arxiv_2501_01575.Walk.isPath_of_length_eq_edist`,
  `Papers.arxiv_2501_01575.Walk.length_reverse_eq_edist`,
  `Papers.arxiv_2501_01575.exists_shortest_walk_of_le_edist`,
  `Papers.arxiv_2501_01575.exists_shortest_walk_of_le_ediam`.
- `Papers.arxiv_2501_01575.Walk.HasInducedEvenSteps`,
  `Papers.arxiv_2501_01575.Walk.hasInducedEvenSteps_def`,
  `Papers.arxiv_2501_01575.Walk.hasInducedEvenSteps_iff_not_adj`,
  `Papers.arxiv_2501_01575.Walk.halvedWalk`,
  `Papers.arxiv_2501_01575.Walk.halvedWalk_nil`,
  `Papers.arxiv_2501_01575.Walk.halvedWalk_length`,
  `Papers.arxiv_2501_01575.Walk.halvedWalk_getVert`,
  `Papers.arxiv_2501_01575.Walk.hasInducedEvenSteps_of_length_eq_edist`,
  `Papers.arxiv_2501_01575.distGraph_two_edist_getVert_le_of_shortest`,
  `Papers.arxiv_2501_01575.distGraph_two_edist_le_half_of_shortest_even`,
  `Papers.arxiv_2501_01575.distGraph_two_edist_penultimate_of_shortest_odd`,
  `Papers.arxiv_2501_01575.exists_hasInducedEvenSteps_not_adj_penultimate_last`.
- `Papers.arxiv_2501_01575.distGraph_two_adj_iff_exists_two_step`,
  `Papers.arxiv_2501_01575.two_lt_ediam_iff`.

## Source correspondence

- `main.tex` (`arXiv:2501.01575v2`):
  - Abstract and Section 1 (lines 133, 145): `G.distGraph 2`,
    `Papers.arxiv_2501_01575.ediam_le_two_mul_distGraph_two_ediam`,
    `Papers.arxiv_2501_01575.ceil_half_le_diam_distGraph_two`,
    `Papers.arxiv_2501_01575.ceil_half_le_ediam_distGraph_two`.
  - Section 3, `def:D2PHalved` (lines 198--201): `Papers.arxiv_2501_01575.Walk.HasInducedEvenSteps`,
    `Papers.arxiv_2501_01575.Walk.hasInducedEvenSteps_def`,
    `Papers.arxiv_2501_01575.Walk.hasInducedEvenSteps_iff_not_adj`,
    `Papers.arxiv_2501_01575.Walk.halvedWalk`,
    `Papers.arxiv_2501_01575.Walk.halvedWalk_length`,
    `Papers.arxiv_2501_01575.Walk.halvedWalk_getVert`,
    `Papers.arxiv_2501_01575.Walk.hasInducedEvenSteps_of_length_eq_edist`,
    `Papers.arxiv_2501_01575.distGraph_two_edist_getVert_le_of_shortest`,
    `Papers.arxiv_2501_01575.distGraph_two_edist_le_half_of_shortest_even`,
    `Papers.arxiv_2501_01575.distGraph_two_edist_penultimate_of_shortest_odd`,
    `Papers.arxiv_2501_01575.exists_hasInducedEvenSteps_not_adj_penultimate_last`.
  - Section 4 (lines 952--964):
    `Papers.arxiv_2501_01575.distGraph_two_adj_iff_exists_two_step`,
    `Papers.arxiv_2501_01575.two_lt_ediam_iff`.
-/

@[expose] public section

namespace Papers.arxiv_2501_01575

open SimpleGraph

variable {V : Type*}

/-! ### 1. 2-Distance Graph Adjacency and Diameter Lower Bound -/

section DistGraphTwo

/-- Two vertices are adjacent in the $2$-distance graph `G.distGraph 2` if and only if they are
distinct, non-adjacent in `G`, and share a common neighbor in `G`. -/
theorem distGraph_two_adj_iff {G : SimpleGraph V} {u v : V} :
    (G.distGraph 2).Adj u v ↔ u ≠ v ∧ ¬ G.Adj u v ∧ (G.commonNeighbors u v).Nonempty := by
  simp only [distGraph_adj, Nat.cast_ofNat, edist_eq_two_iff, and_self_left]

/-- Distinct non-adjacent vertices `u` and `v` sharing a common neighbor `w` in `G` are adjacent
in `G.distGraph 2`. -/
theorem distGraph_two_adj_of_common_neighbor {G : SimpleGraph V} {u v w : V}
    (hne : u ≠ v) (hnot : ¬ G.Adj u v) (huw : G.Adj u w) (hwv : G.Adj w v) :
    (G.distGraph 2).Adj u v :=
  distGraph_two_adj_iff.mpr ⟨hne, hnot, w, G.mem_commonNeighbors.mpr ⟨huw, hwv.symm⟩⟩

private lemma edist_le_two_mul_length_of_distGraph_two_walk {G : SimpleGraph V} :
    ∀ {u v : V} (q : (G.distGraph 2).Walk u v), G.edist u v ≤ 2 * (q.length : ℕ∞)
  | _, _, .nil => by simp
  | u, v, .cons (v := w) h q => by
    have huw : G.edist u w = 2 := by simpa using (distGraph_adj.mp h).2
    have ih := edist_le_two_mul_length_of_distGraph_two_walk q
    calc G.edist u v
        ≤ G.edist u w + G.edist w v := G.edist_triangle
      _ ≤ 2 + 2 * (q.length : ℕ∞) := by rw [huw]; exact add_le_add_right ih 2
      _ = 2 * ((q.cons h).length : ℕ∞) := by
          simp only [Walk.length_cons, Nat.cast_add, Nat.cast_one, mul_add, mul_one, add_comm]

/-- For every pair of vertices `u, v`, the extended distance in `G` is at most twice the extended
distance in `G.distGraph 2`. -/
theorem edist_le_two_mul_distGraph_two_edist {G : SimpleGraph V} (u v : V) :
    G.edist u v ≤ 2 * (G.distGraph 2).edist u v := by
  rcases eq_or_ne ((G.distGraph 2).edist u v) ⊤ with htop | hfin
  · rw [htop, ENat.mul_top (by decide)]
    exact le_top
  · obtain ⟨q, hq⟩ := exists_walk_of_edist_ne_top hfin
    rw [← hq]
    exact edist_le_two_mul_length_of_distGraph_two_walk q

/-- The extended diameter of `G` is at most twice the extended diameter of `G.distGraph 2`. -/
theorem ediam_le_two_mul_distGraph_two_ediam (G : SimpleGraph V) :
    G.ediam ≤ 2 * (G.distGraph 2).ediam := by
  refine ediam_le_of_edist_le fun u v ↦ ?_
  calc G.edist u v
      ≤ 2 * (G.distGraph 2).edist u v := edist_le_two_mul_distGraph_two_edist u v
    _ ≤ 2 * (G.distGraph 2).ediam := mul_le_mul_right edist_le_ediam 2

/-- If `G.ediam = k` and `(G.distGraph 2).ediam ≠ ⊤`, then
$\lceil k / 2 \rceil = (k + 1) / 2 \le \mathrm{diam}(G_2)$. -/
theorem ceil_half_le_diam_distGraph_two {G : SimpleGraph V} {k : ℕ}
    (hG : G.ediam = k) (hG2 : (G.distGraph 2).ediam ≠ ⊤) :
    (k + 1) / 2 ≤ (G.distGraph 2).diam := by
  have hle : (k : ℕ∞) ≤ 2 * ((G.distGraph 2).diam : ℕ∞) := by
    rw [← hG, natCast_diam_eq_ediam_iff.mpr hG2]
    exact ediam_le_two_mul_distGraph_two_ediam G
  have hk : k ≤ 2 * (G.distGraph 2).diam := by exact_mod_cast hle
  omega

/-- If `G.ediam = k`, then $\lceil k / 2 \rceil = (k + 1) / 2 \le \mathrm{ediam}(G_2)$ (holding
trivially when `(G.distGraph 2).ediam = ⊤`). -/
theorem ceil_half_le_ediam_distGraph_two {G : SimpleGraph V} {k : ℕ}
    (hG : G.ediam = k) :
    ((k + 1) / 2 : ℕ) ≤ (G.distGraph 2).ediam := by
  by_cases hG2 : (G.distGraph 2).ediam = ⊤
  · rw [hG2]
    exact le_top
  · rw [← natCast_diam_eq_ediam_iff.mpr hG2]
    exact Nat.cast_le.mpr (ceil_half_le_diam_distGraph_two hG hG2)

end DistGraphTwo

/-! ### 2. Shortest-Path Indexing Helpers -/

section ShortestWalkHelpers

/-- Along a shortest walk `p` in `G`, the extended distance between `p.getVert i` and `p.getVert j`
for `i ≤ j ≤ p.length` is `j - i`. -/
theorem Walk.edist_getVert_eq_of_length_eq_edist {G : SimpleGraph V} {u v : V}
    {p : G.Walk u v} (hp : (p.length : ℕ∞) = G.edist u v) {i j : ℕ}
    (hij : i ≤ j) (hj : j ≤ p.length) :
    G.edist (p.getVert i) (p.getVert j) = ((j - i : ℕ) : ℕ∞) := by
  have hend : (p.drop i).getVert (j - i) = p.getVert j := by
    rw [Walk.drop_getVert, Nat.add_sub_cancel' hij]
  let q : G.Walk (p.getVert i) (p.getVert j) := ((p.drop i).take (j - i)).copy rfl hend
  have hsub : q.IsSubwalk p :=
    (((p.drop i).isSubwalk_take (j - i)).trans (p.isSubwalk_drop i)).copy rfl hend rfl rfl
  have hlen : q.length = j - i := by
    simp only [q, Walk.length_copy, Walk.take_length, Walk.drop_length]
    exact Nat.min_eq_left (by omega)
  have hdist_p : p.length = G.dist u v :=
    Nat.cast_injective (hp.trans p.reachable.coe_dist_eq_edist.symm)
  have hdist_q : q.length = G.dist (p.getVert i) (p.getVert j) :=
    length_eq_dist_of_subwalk hdist_p hsub
  rw [← q.reachable.coe_dist_eq_edist, ← hdist_q, hlen]

/-- A shortest walk visits distinct vertices at distinct indices `i, j ≤ p.length`. -/
theorem Walk.getVert_injective_of_length_eq_edist {G : SimpleGraph V} {u v : V}
    {p : G.Walk u v} (hp : (p.length : ℕ∞) = G.edist u v) {i j : ℕ}
    (hi : i ≤ p.length) (hj : j ≤ p.length) (h : p.getVert i = p.getVert j) :
    i = j := by
  wlog hij : i ≤ j generalizing i j
  · exact (this hj hi h.symm (Nat.le_of_not_ge hij)).symm
  have hed := Walk.edist_getVert_eq_of_length_eq_edist hp hij hj
  rw [h, edist_self] at hed
  have hsub : j - i = 0 := Nat.cast_injective hed.symm
  omega

/-- Every shortest walk (realizing `G.edist u v`) is a path. -/
theorem Walk.isPath_of_length_eq_edist {G : SimpleGraph V} {u v : V}
    {p : G.Walk u v} (hp : (p.length : ℕ∞) = G.edist u v) :
    p.IsPath :=
  p.isPath_of_length_eq_dist (Nat.cast_injective (hp.trans p.reachable.coe_dist_eq_edist.symm))

/-- Reversing a shortest walk from `u` to `v` yields a shortest walk from `v` to `u`. -/
theorem Walk.length_reverse_eq_edist {G : SimpleGraph V} {u v : V}
    {p : G.Walk u v} (hp : (p.length : ℕ∞) = G.edist u v) :
    (p.reverse.length : ℕ∞) = G.edist v u := by
  rw [Walk.length_reverse, edist_comm, hp]

/-- Whenever `m ≤ G.edist u v` and `G.edist u v ≠ ⊤`, there exists a shortest walk of length `m`
in `G`. -/
theorem exists_shortest_walk_of_le_edist {G : SimpleGraph V} {u v : V} {m : ℕ}
    (hm : (m : ℕ∞) ≤ G.edist u v) (hfin : G.edist u v ≠ ⊤) :
    ∃ (x y : V) (q : G.Walk x y), q.length = m ∧ (q.length : ℕ∞) = G.edist x y := by
  obtain ⟨p, hp⟩ := exists_walk_of_edist_ne_top hfin
  have hm' : m ≤ p.length := Nat.cast_le.mp (hp ▸ hm)
  refine ⟨u, p.getVert m, p.take m, ?_, ?_⟩
  · rw [Walk.take_length, Nat.min_eq_left hm']
  · rw [Walk.take_length, Nat.min_eq_left hm']
    have hed := Walk.edist_getVert_eq_of_length_eq_edist hp (Nat.zero_le m) hm'
    simpa using hed.symm

/-- On a nonempty vertex type, whenever `G.ediam ≠ ⊤` and `m ≤ G.ediam`, there exists a shortest
walk of length `m` in `G`. -/
theorem exists_shortest_walk_of_le_ediam [Nonempty V] {G : SimpleGraph V} {m : ℕ}
    (hfin : G.ediam ≠ ⊤) (hm : (m : ℕ∞) ≤ G.ediam) :
    ∃ (x y : V) (q : G.Walk x y), q.length = m ∧ (q.length : ℕ∞) = G.edist x y := by
  obtain ⟨u, v, huv⟩ := G.exists_edist_eq_ediam_of_ne_top hfin
  exact exists_shortest_walk_of_le_edist (huv.symm ▸ hm) (huv.symm ▸ hfin)

end ShortestWalkHelpers

/-! ### 3. Halved Walk Operator $D_2(P)$ -/

section HalvedWalk

/-- A walk `p` in `G` has *induced even steps* if every consecutive even-index pair
`(p.getVert (2 * t), p.getVert (2 * t + 2))` with `2 * t + 2 ≤ p.length` is adjacent in
`G.distGraph 2`. -/
def Walk.HasInducedEvenSteps {G : SimpleGraph V} {u v : V} (p : G.Walk u v) : Prop :=
  ∀ t : ℕ, 2 * t + 2 ≤ p.length →
    (G.distGraph 2).Adj (p.getVert (2 * t)) (p.getVert (2 * t + 2))

/-- Definitional expansion of `Papers.arxiv_2501_01575.Walk.HasInducedEvenSteps`. -/
theorem Walk.hasInducedEvenSteps_def {G : SimpleGraph V} {u v : V} (p : G.Walk u v) :
    Walk.HasInducedEvenSteps p ↔
      ∀ t : ℕ, 2 * t + 2 ≤ p.length →
        (G.distGraph 2).Adj (p.getVert (2 * t)) (p.getVert (2 * t + 2)) :=
  Iff.rfl

/-- Since `p.getVert (2 * t + 1)` is automatically a common neighbor of `p.getVert (2 * t)` and
`p.getVert (2 * t + 2)`, `Walk.HasInducedEvenSteps p` holds if and only if each such even-step pair
is distinct and non-adjacent in `G`. -/
theorem Walk.hasInducedEvenSteps_iff_not_adj {G : SimpleGraph V} {u v : V} (p : G.Walk u v) :
    Walk.HasInducedEvenSteps p ↔
      ∀ t : ℕ, 2 * t + 2 ≤ p.length →
        p.getVert (2 * t) ≠ p.getVert (2 * t + 2) ∧
          ¬ G.Adj (p.getVert (2 * t)) (p.getVert (2 * t + 2)) := by
  rw [Walk.hasInducedEvenSteps_def]
  refine forall₂_congr fun t ht ↦ ?_
  rw [distGraph_two_adj_iff]
  have hcn : (G.commonNeighbors (p.getVert (2 * t)) (p.getVert (2 * t + 2))).Nonempty := by
    refine ⟨p.getVert (2 * t + 1), G.mem_commonNeighbors.mpr ⟨?_, ?_⟩⟩
    · exact p.adj_getVert_succ (by omega)
    · exact (p.adj_getVert_succ (by omega)).symm
  simp only [hcn, and_true]

private lemma hasInducedEvenSteps_drop_two {G : SimpleGraph V} {u w x v : V}
    {h₁ : G.Adj u w} {h₂ : G.Adj w x} {q : G.Walk x v}
    (hp : Walk.HasInducedEvenSteps (Walk.cons h₁ (Walk.cons h₂ q))) :
    Walk.HasInducedEvenSteps q := fun t ht ↦ by
  have h := hp (t + 1) (by simp only [Walk.length_cons]; omega)
  simpa [Nat.mul_add] using h

/-- The halved walk $D_2(P)$ in `G.distGraph 2` formed from the even-indexed vertices
`p.getVert 0, p.getVert 2, ..., p.getVert (2 * (p.length / 2))` of a walk `p` with induced even
steps. -/
def Walk.halvedWalk {G : SimpleGraph V} :
    ∀ {u v : V} (p : G.Walk u v), Walk.HasInducedEvenSteps p →
      (G.distGraph 2).Walk u (p.getVert (2 * (p.length / 2)))
  | _, _, .nil, _ => .nil
  | _, _, .cons _ .nil, _ => Walk.nil.copy rfl (by simp)
  | u, _, .cons h₁ (.cons (v := x) h₂ q), hp =>
    have hstep : (G.distGraph 2).Adj u x := by
      simpa using hp 0 (by simp)
    have hq : Walk.HasInducedEvenSteps q := fun t ht ↦ by
      have h := hp (t + 1) (by simp only [Walk.length_cons]; omega)
      simpa [Nat.mul_add] using h
    have hend : q.getVert (2 * (q.length / 2)) =
        (Walk.cons h₁ (Walk.cons h₂ q)).getVert
          (2 * ((Walk.cons h₁ (Walk.cons h₂ q)).length / 2)) := by
      have hdiv : (Walk.cons h₁ (Walk.cons h₂ q)).length / 2 = q.length / 2 + 1 := by
        simp only [Walk.length_cons]; omega
      rw [hdiv, Nat.mul_add]
      simp
    (Walk.cons hstep (Walk.halvedWalk q hq)).copy rfl hend

/-- The halved walk of the trivial `nil` walk is `nil`. -/
@[simp]
theorem Walk.halvedWalk_nil {G : SimpleGraph V} {u : V}
    (hp : Walk.HasInducedEvenSteps (Walk.nil : G.Walk u u)) :
    Walk.halvedWalk (Walk.nil : G.Walk u u) hp = Walk.nil := by
  rw [Walk.halvedWalk]

/-- The length of the halved walk `Walk.halvedWalk p hp` is `p.length / 2`. -/
@[simp]
theorem Walk.halvedWalk_length {G : SimpleGraph V} :
    ∀ {u v : V} (p : G.Walk u v) (hp : Walk.HasInducedEvenSteps p),
      (Walk.halvedWalk p hp).length = p.length / 2
  | _, _, .nil, _ => by
    rw [Walk.halvedWalk]
    simp
  | _, _, .cons _ .nil, _ => by
    rw [Walk.halvedWalk, Walk.length_copy]
    simp
  | _, _, .cons _ (.cons _ q), hp => by
    rw [Walk.halvedWalk, Walk.length_copy, Walk.length_cons,
      Walk.halvedWalk_length q (hasInducedEvenSteps_drop_two hp)]
    simp only [Walk.length_cons]
    omega

/-- For `t ≤ p.length / 2`, the `t`-th vertex of `Walk.halvedWalk p hp` is `p.getVert (2 * t)`. -/
theorem Walk.halvedWalk_getVert {G : SimpleGraph V} :
    ∀ {u v : V} (p : G.Walk u v) (hp : Walk.HasInducedEvenSteps p) {t : ℕ},
      t ≤ p.length / 2 → (Walk.halvedWalk p hp).getVert t = p.getVert (2 * t)
  | _, _, .nil, _, t, ht => by
    have ht0 : t = 0 := by simpa using ht
    subst ht0
    rw [Walk.halvedWalk]
    rfl
  | _, _, .cons _ .nil, _, t, ht => by
    have ht0 : t = 0 := by simpa using ht
    subst ht0
    rw [Walk.halvedWalk, Walk.getVert_copy]
    rfl
  | _, _, .cons _ (.cons _ _), _, 0, _ => by
    rw [Walk.halvedWalk, Walk.getVert_copy]
    rfl
  | _, _, .cons _ (.cons _ q), hp, t + 1, ht => by
    have ht' : t ≤ q.length / 2 := by simp only [Walk.length_cons] at ht; omega
    rw [Walk.halvedWalk, Walk.getVert_copy, Walk.getVert_cons_succ,
      Walk.halvedWalk_getVert q (hasInducedEvenSteps_drop_two hp) ht']
    simp [Nat.mul_add]

/-- Every shortest walk in `G` has induced even steps. -/
theorem Walk.hasInducedEvenSteps_of_length_eq_edist {G : SimpleGraph V} {u v : V}
    {p : G.Walk u v} (hp : (p.length : ℕ∞) = G.edist u v) :
    Walk.HasInducedEvenSteps p := by
  intro t ht
  have hed : G.edist (p.getVert (2 * t)) (p.getVert (2 * t + 2)) = 2 := by
    have h := Walk.edist_getVert_eq_of_length_eq_edist hp (by omega : 2 * t ≤ 2 * t + 2) ht
    have hsub : 2 * t + 2 - 2 * t = 2 := by omega
    simpa [hsub] using h
  refine distGraph_adj.mpr ⟨?_, by simpa using hed⟩
  intro heq
  rw [heq, edist_self] at hed
  exact absurd hed (by decide)

/-- Along a shortest walk `p` in `G`, any two vertices at even index difference `j - i` have
distance at most `(j - i) / 2` in `G.distGraph 2`. -/
theorem distGraph_two_edist_getVert_le_of_shortest {G : SimpleGraph V} {u v : V}
    {p : G.Walk u v} (hp : (p.length : ℕ∞) = G.edist u v) {i j : ℕ}
    (hij : i ≤ j) (hj : j ≤ p.length) (heven : Even (j - i)) :
    (G.distGraph 2).edist (p.getVert i) (p.getVert j) ≤ ((j - i) / 2 : ℕ) := by
  have hend : (p.drop i).getVert (j - i) = p.getVert j := by
    rw [Walk.drop_getVert, Nat.add_sub_cancel' hij]
  let q : G.Walk (p.getVert i) (p.getVert j) := ((p.drop i).take (j - i)).copy rfl hend
  have hlen : q.length = j - i := by
    simp only [q, Walk.length_copy, Walk.take_length, Walk.drop_length]
    exact Nat.min_eq_left (by omega)
  have hq_short : (q.length : ℕ∞) = G.edist (p.getVert i) (p.getVert j) := by
    rw [hlen, Walk.edist_getVert_eq_of_length_eq_edist hp hij hj]
  have hq_ind : Walk.HasInducedEvenSteps q := Walk.hasInducedEvenSteps_of_length_eq_edist hq_short
  have hq_end : q.getVert (2 * (q.length / 2)) = p.getVert j := by
    obtain ⟨m, hm⟩ := heven
    have h2 : 2 * (q.length / 2) = q.length := by omega
    rw [h2, Walk.getVert_length]
  let r : (G.distGraph 2).Walk (p.getVert i) (p.getVert j) :=
    (Walk.halvedWalk q hq_ind).copy rfl hq_end
  calc (G.distGraph 2).edist (p.getVert i) (p.getVert j)
      ≤ (r.length : ℕ∞) := r.edist_le
    _ = ((j - i) / 2 : ℕ) := by simp [r, hlen]

/-- If `p` is a shortest walk of even length between `u` and `v` in `G`, then
`(G.distGraph 2).edist u v ≤ p.length / 2`. -/
theorem distGraph_two_edist_le_half_of_shortest_even {G : SimpleGraph V} {u v : V}
    {p : G.Walk u v} (hp : (p.length : ℕ∞) = G.edist u v) (heven : Even p.length) :
    (G.distGraph 2).edist u v ≤ (p.length / 2 : ℕ) := by
  have h := distGraph_two_edist_getVert_le_of_shortest hp (Nat.zero_le p.length) le_rfl
    (by simpa using heven)
  simpa using h

/-- If `p` is a shortest walk of odd length from `u` to `v` in `G`, then the distance in
`G.distGraph 2` from `u` to the penultimate vertex `p.getVert (p.length - 1)` is at most
`p.length / 2`. -/
theorem distGraph_two_edist_penultimate_of_shortest_odd {G : SimpleGraph V} {u v : V}
    {p : G.Walk u v} (hp : (p.length : ℕ∞) = G.edist u v) (hodd : Odd p.length) :
    (G.distGraph 2).edist u (p.getVert (p.length - 1)) ≤ (p.length / 2 : ℕ) := by
  obtain ⟨m, hm⟩ := hodd
  have heven : Even (p.length - 1 - 0) := ⟨m, by omega⟩
  have h := distGraph_two_edist_getVert_le_of_shortest hp (Nat.zero_le _) (Nat.sub_le _ _) heven
  have hdiv : (p.length - 1) / 2 = p.length / 2 := by omega
  simpa [hdiv] using h

/-- Counterexample showing that for a $k$-vertex walk with even $k$ ($k = 4$, length `3` on
`pathGraph 4`), `HasInducedEvenSteps` holds yet the penultimate odd-indexed vertex `p.getVert 2`
($v_3$) and final even-indexed vertex `p.getVert 3` ($v_4 = v_{k - (k \bmod 2)}$) are adjacent in
`G` rather than in `G.distGraph 2`. -/
theorem exists_hasInducedEvenSteps_not_adj_penultimate_last :
    ∃ (G : SimpleGraph (Fin 4)) (u v : Fin 4) (p : G.Walk u v),
      p.length = 3 ∧ Walk.HasInducedEvenSteps p ∧
      ¬ (G.distGraph 2).Adj (p.getVert 2) (p.getVert 3) := by
  refine ⟨pathGraph 4, ⟨0, by decide⟩, ⟨3, by decide⟩, ?_, ?_, ?_, ?_⟩
  · have h01 : (pathGraph 4).Adj ⟨0, by decide⟩ ⟨1, by decide⟩ := by rw [pathGraph_adj]; left; rfl
    have h12 : (pathGraph 4).Adj ⟨1, by decide⟩ ⟨2, by decide⟩ := by rw [pathGraph_adj]; left; rfl
    have h23 : (pathGraph 4).Adj ⟨2, by decide⟩ ⟨3, by decide⟩ := by rw [pathGraph_adj]; left; rfl
    exact Walk.cons h01 (Walk.cons h12 (Walk.cons h23 Walk.nil))
  · rfl
  · intro t ht
    have ht0 : t = 0 := by change 2 * t + 2 ≤ 3 at ht; omega
    subst ht0
    refine distGraph_two_adj_of_common_neighbor (w := ⟨1, by decide⟩) (by decide) ?_ ?_ ?_
    · rw [pathGraph_adj]; decide
    · rw [pathGraph_adj]; left; rfl
    · rw [pathGraph_adj]; left; rfl
  · rw [distGraph_two_adj_iff]
    rintro ⟨_, hnot, _⟩
    apply hnot
    change (pathGraph 4).Adj ⟨2, by decide⟩ ⟨3, by decide⟩
    rw [pathGraph_adj]; left; rfl

end HalvedWalk

/-! ### 4. Adjacency-Matrix and Diameter-Exceeding-2 Characterizations -/

section AdjacencyMatrixCharacterization

/-- Off-diagonal adjacency characterization of `G.distGraph 2`: for distinct vertices `u ≠ v`,
`(G.distGraph 2).Adj u v` holds if and only if there exists `w` with `G.Adj u w`, `G.Adj w v`,
and `¬ G.Adj u v`. -/
theorem distGraph_two_adj_iff_exists_two_step {G : SimpleGraph V} {u v : V} (hne : u ≠ v) :
    (G.distGraph 2).Adj u v ↔ ∃ w, G.Adj u w ∧ G.Adj w v ∧ ¬ G.Adj u v := by
  refine ⟨fun h ↦ ?_, fun ⟨w, huw, hwv, hnot⟩ ↦
    distGraph_two_adj_of_common_neighbor hne hnot huw hwv⟩
  obtain ⟨_, hnot, w, hw⟩ := distGraph_two_adj_iff.mp h
  rw [mem_commonNeighbors] at hw
  exact ⟨w, hw.1, hw.2.symm, hnot⟩

/-- A simple graph has extended diameter strictly greater than `2` if and only if there exist
distinct non-adjacent vertices `u, v` with no common neighbor `w`. -/
theorem two_lt_ediam_iff {G : SimpleGraph V} :
    2 < G.ediam ↔ ∃ u v, u ≠ v ∧ ¬ G.Adj u v ∧ ∀ w, ¬ (G.Adj u w ∧ G.Adj w v) := by
  simp only [ediam_eq_iSup_iSup_edist, lt_iSup_iff, two_lt_edist_iff,
    Set.eq_empty_iff_forall_notMem, mem_commonNeighbors]
  refine exists₂_congr fun u v ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  exact forall_congr' fun w ↦ by rw [G.adj_comm v w]

end AdjacencyMatrixCharacterization

end Papers.arxiv_2501_01575

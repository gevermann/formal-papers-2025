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

public import Papers.arxiv_2501_01575.TwoDistanceWalks

/-!
# Diameter Upper Bounds for 2-Distance Graphs

Complete proof of the upper bound $\mathrm{diam}(G_2) \le k + 2$ (when $G_2$ is connected) and the
two-sided diameter interval $\lceil k / 2 \rceil \le \mathrm{diam}(G_2) \le k + 2$ for graphs of
diameter $k \ge 3$, following Section 3 of Oleksiy Al-saadi and Joseph Natal,
*"Diameter Constraints in 2-distance Graphs"* (`arXiv:2501.01575v2`):

1. **Forced midpoint adjacencies**: along any shortest walk $P_2 = \langle a_1, \dots, a_{k+4}
   \rangle$ of length $k + 3$ in `G.distGraph 2` when $\mathrm{ediam}(G) = k \ge 3$, both
   endpoints $a_1$ and $a_{k+4}$ are adjacent in $G$ to the central vertex $a_{\ell + 1}$ (at
   $0$-based index $\lfloor (k + 5) / 2 \rfloor$).
2. **Endpoint triangle and predecessor propagation**: whenever both endpoints of $P_2$ are adjacent
   in $G$ to an interior vertex $a_i$, the set $\{a_1, a_i, a_{k+4}\}$ forms a triangle in $G$, and
   for $3 \le i \le k + 1$ ($0$-based) both endpoints are also adjacent in $G$ to $a_{i - 1}$.
3. **Induced complement of a path**: the support of $P_2$ induces a subgraph of $G$ isomorphic to
   the path complement `(pathGraph (k + 4))ᶜ`.
4. **Far-neighbor constraint on the boundary**: every vertex $w \notin V(P_2)$ adjacent in $G$ to
   $V(P_2)$ is adjacent in $G$ to at least two vertices $a_i, a_j \in V(P_2)$ at index distance
   $|i - j| > 2$.
5. **Main diameter upper bound and two-sided interval**: no graph $G$ with
   $\mathrm{ediam}(G) = k \ge 3$ admits a shortest walk of length $k + 3$ in `G.distGraph 2`;
   consequently either `G.distGraph 2` is disconnected ($\mathrm{ediam}(G_2) = \top$) or
   $\lceil k / 2 \rceil \le \mathrm{diam}(G_2) \le k + 2$.

## Main declarations

- `Papers.arxiv_2501_01575.adj_endpoints_center_of_shortest_walk_distGraph_two`: forced adjacency of
  both endpoints of a length-$(k + 3)$ shortest walk in `G.distGraph 2` to its central vertex.
- `Papers.arxiv_2501_01575.adj_endpoints_of_adj_interior_of_shortest_walk_distGraph_two`,
  `Papers.arxiv_2501_01575.isClique_endpoints_interior_of_shortest_walk_distGraph_two`: endpoint
  adjacency and triangle formation from common adjacency to a walk vertex.
- `Papers.arxiv_2501_01575.adj_endpoints_pred_of_shortest_walk_distGraph_two`: leftward propagation
  of endpoint adjacencies along $P_2$.
- `Papers.arxiv_2501_01575.adj_getVert_iff_compl_pathGraph_of_shortest_walk_distGraph_two`,
  `Papers.arxiv_2501_01575.shortestWalkInduceComplPathIso`,
  `Papers.arxiv_2501_01575.shortestWalkInduceComplPathIso_symm_apply`,
  `Papers.arxiv_2501_01575.getVert_shortestWalkInduceComplPathIso_apply`,
  `Papers.arxiv_2501_01575.induced_compl_pathGraph_of_shortest_walk_distGraph_two`: induced
  isomorphism between $G[V(P_2)]$ and `(pathGraph (k + 4))ᶜ`.
- `Papers.arxiv_2501_01575.exists_far_neighbors_of_adj_support_shortest_walk_distGraph_two`:
  existence of two neighbors in $V(P_2)$ at index distance $> 2$ for every boundary vertex of
  $V(P_2)$.
- `Papers.arxiv_2501_01575.not_exists_shortest_walk_distGraph_two_length_add_three`,
  `Papers.arxiv_2501_01575.ediam_distGraph_two_le_add_two_of_connected`,
  `Papers.arxiv_2501_01575.ediam_distGraph_two_eq_top_or_le_add_two`,
  `Papers.arxiv_2501_01575.not_connected_or_ediam_distGraph_two_le_add_two`,
  `Papers.arxiv_2501_01575.not_connected_or_diam_distGraph_two_le_add_two`,
  `Papers.arxiv_2501_01575.ediam_distGraph_two_eq_top_or_mem_Icc`,
  `Papers.arxiv_2501_01575.ediam_distGraph_two_eq_top_or_diam_mem_Icc`,
  `Papers.arxiv_2501_01575.not_connected_or_diam_distGraph_two_mem_Icc`: nonexistence of
  length-$(k + 3)$ shortest walks in `G.distGraph 2`, the $k + 2$ upper bound, and the full
  diameter interval.

## Source correspondence

- `main.tex` (`arXiv:2501.01575v2`, Section 3):
  - `lem:upperBound2Dist` (lines 248--593):
    `Papers.arxiv_2501_01575.adj_endpoints_center_of_shortest_walk_distGraph_two`.
  - `prop:centerTriangle` (lines 597--604):
    `Papers.arxiv_2501_01575.adj_endpoints_of_adj_interior_of_shortest_walk_distGraph_two`,
    `Papers.arxiv_2501_01575.isClique_endpoints_interior_of_shortest_walk_distGraph_two`.
  - `lem:nextForcedEdges` (lines 608--617):
    `Papers.arxiv_2501_01575.adj_endpoints_pred_of_shortest_walk_distGraph_two`.
  - `lem:AInducedComp` (lines 621--695):
    `Papers.arxiv_2501_01575.adj_getVert_iff_compl_pathGraph_of_shortest_walk_distGraph_two`,
    `Papers.arxiv_2501_01575.shortestWalkInduceComplPathIso`,
    `Papers.arxiv_2501_01575.induced_compl_pathGraph_of_shortest_walk_distGraph_two`.
  - `lem:compPathLowDiam` (lines 699--712):
    `Papers.arxiv_2501_01575.exists_far_neighbors_of_adj_support_shortest_walk_distGraph_two`.
  - `lem:k+2Upper` (lines 829--850):
    `Papers.arxiv_2501_01575.not_exists_shortest_walk_distGraph_two_length_add_three`,
    `Papers.arxiv_2501_01575.ediam_distGraph_two_le_add_two_of_connected`,
    `Papers.arxiv_2501_01575.ediam_distGraph_two_eq_top_or_le_add_two`,
    `Papers.arxiv_2501_01575.not_connected_or_ediam_distGraph_two_le_add_two`,
    `Papers.arxiv_2501_01575.not_connected_or_diam_distGraph_two_le_add_two`.
  - `thm:k+2Full` (lines 855--858):
    `Papers.arxiv_2501_01575.ediam_distGraph_two_eq_top_or_mem_Icc`,
    `Papers.arxiv_2501_01575.ediam_distGraph_two_eq_top_or_diam_mem_Icc`,
    `Papers.arxiv_2501_01575.not_connected_or_diam_distGraph_two_mem_Icc`.
-/

@[expose] public section

namespace Papers.arxiv_2501_01575

open SimpleGraph

variable {V : Type*}

/-! ### 1. Private Metric and Two-Step Shortcut Helpers -/

section Helpers

private lemma ediam_eq_of_diam_eq {G : SimpleGraph V} {k : ℕ} (hk : k ≠ 0) (hd : G.diam = k) :
    G.ediam = k := by
  have hfin : G.ediam ≠ ⊤ := ediam_ne_top_of_diam_ne_zero (hd ▸ hk)
  rw [← natCast_diam_eq_ediam_iff.mpr hfin, hd]

private lemma exists_shortest_walk_le_of_ediam_eq {G : SimpleGraph V} {k : ℕ}
    (hG : G.ediam = k) (x y : V) :
    ∃ p : G.Walk x y, p.length ≤ k ∧ (p.length : ℕ∞) = G.edist x y := by
  have hle : G.edist x y ≤ (k : ℕ∞) := hG ▸ edist_le_ediam
  obtain ⟨p, hp⟩ := exists_walk_of_edist_ne_top (ne_top_of_le_ne_top (ENat.natCast_ne_top k) hle)
  exact ⟨p, Nat.cast_le.mp (hp.trans_le hle), hp⟩

private lemma edist_le_one_of_adj {G : SimpleGraph V} {x y : V} (h : G.Adj x y) :
    G.edist x y ≤ 1 :=
  (edist_eq_one_iff_adj.mpr h).le

private lemma edist_le_add_of_le {G : SimpleGraph V} {x y z : V} {a b : ℕ}
    (hxy : G.edist x y ≤ (a : ℕ∞)) (hyz : G.edist y z ≤ (b : ℕ∞)) :
    G.edist x z ≤ ((a + b : ℕ) : ℕ∞) :=
  G.edist_triangle.trans ((add_le_add hxy hyz).trans_eq (Nat.cast_add a b).symm)

private lemma edist_le_two_of_common {G : SimpleGraph V} {x y z : V}
    (hxz : G.Adj x z) (hzy : G.Adj z y) :
    G.edist x y ≤ 2 :=
  edist_le_add_of_le (a := 1) (b := 1) (edist_le_one_of_adj hxz) (edist_le_one_of_adj hzy)

private lemma edist_le_add_one_of_adj {G : SimpleGraph V} {x y z : V} {m : ℕ}
    (hxy : G.edist x y ≤ (m : ℕ∞)) (hyz : G.Adj y z) :
    G.edist x z ≤ ((m + 1 : ℕ) : ℕ∞) :=
  edist_le_add_of_le hxy (edist_le_one_of_adj hyz)

private lemma edist_le_add_two_of_adj {G : SimpleGraph V} {x y z w : V} {m : ℕ}
    (hxy : G.edist x y ≤ (m : ℕ∞)) (hyz : G.Adj y z) (hzw : G.Adj z w) :
    G.edist x w ≤ ((m + 2 : ℕ) : ℕ∞) := by
  simpa [Nat.add_assoc] using edist_le_add_one_of_adj (edist_le_add_one_of_adj hxy hyz) hzw

private lemma walk_adj_getVert {G : SimpleGraph V} {x y : V} (p : G.Walk x y) {i j : ℕ}
    (hij : i + 1 = j) (hi : i < p.length) :
    G.Adj (p.getVert i) (p.getVert j) := by
  subst hij
  exact p.adj_getVert_succ hi

private lemma edist_start_getVert {G : SimpleGraph V} {u v : V} {p : G.Walk u v}
    (hp : (p.length : ℕ∞) = G.edist u v) {j : ℕ} (hj : j ≤ p.length) :
    G.edist u (p.getVert j) = (j : ℕ∞) := by
  simpa using Walk.edist_getVert_eq_of_length_eq_edist hp (Nat.zero_le j) hj

private lemma edist_getVert_end {G : SimpleGraph V} {u v : V} {p : G.Walk u v}
    (hp : (p.length : ℕ∞) = G.edist u v) {i : ℕ} (hi : i ≤ p.length) :
    G.edist (p.getVert i) v = ((p.length - i : ℕ) : ℕ∞) := by
  simpa using Walk.edist_getVert_eq_of_length_eq_edist hp hi le_rfl

private lemma adj_of_common_neighbor_of_two_le_edist_distGraph_two {G : SimpleGraph V}
    {x y z : V} (hxz : G.Adj x z) (hzy : G.Adj z y) (hed : 2 ≤ (G.distGraph 2).edist x y) :
    G.Adj x y := by
  have hne : x ≠ y := by rintro rfl; simp at hed
  by_contra hnot
  have hadj2 := distGraph_two_adj_of_common_neighbor hne hnot hxz hzy
  exact absurd (hed.trans (edist_le_one_of_adj hadj2)) (by decide)

private lemma adj_getVert_of_common_neighbor {G : SimpleGraph V} {u v : V}
    {p₂ : (G.distGraph 2).Walk u v} (hp₂_short : (p₂.length : ℕ∞) = (G.distGraph 2).edist u v)
    {i j : ℕ} (hij : i + 2 ≤ j) (hj : j ≤ p₂.length) {z : V}
    (hiz : G.Adj (p₂.getVert i) z) (hzj : G.Adj z (p₂.getVert j)) :
    G.Adj (p₂.getVert i) (p₂.getVert j) := by
  refine adj_of_common_neighbor_of_two_le_edist_distGraph_two hiz hzj ?_
  rw [Walk.edist_getVert_eq_of_length_eq_edist hp₂_short (by omega) hj]
  exact_mod_cast (by omega : 2 ≤ j - i)

private lemma eq_or_adj_or_eq_or_adj_of_three_le_edist_distGraph_two {G : SimpleGraph V}
    {x y z₁ z₂ b : V} (hxz₁ : G.Adj x z₁) (hz₁b : G.Adj z₁ b)
    (hbz₂ : G.Adj b z₂) (hz₂y : G.Adj z₂ y) (hed : 3 ≤ (G.distGraph 2).edist x y) :
    (b = x ∨ G.Adj b x) ∨ (b = y ∨ G.Adj b y) := by
  by_contra! h
  obtain ⟨⟨hbx, hnbx⟩, ⟨hby, hnby⟩⟩ := h
  have hxb2 := distGraph_two_adj_of_common_neighbor hbx.symm (fun ha ↦ hnbx ha.symm) hxz₁ hz₁b
  have hby2 := distGraph_two_adj_of_common_neighbor hby hnby hbz₂ hz₂y
  exact absurd (hed.trans (edist_le_two_of_common hxb2 hby2)) (by decide)

private lemma adj_or_adj_getVert_of_notMem_support {G : SimpleGraph V} {u v : V}
    {p₂ : (G.distGraph 2).Walk u v} (hp₂_short : (p₂.length : ℕ∞) = (G.distGraph 2).edist u v)
    {w : V} (hw : w ∉ p₂.support) {s t : ℕ} (hst : s + 3 ≤ t) (ht : t ≤ p₂.length)
    {z₁ z₂ : V} (hsz₁ : G.Adj (p₂.getVert s) z₁) (hz₁w : G.Adj z₁ w)
    (hwz₂ : G.Adj w z₂) (hz₂t : G.Adj z₂ (p₂.getVert t)) :
    G.Adj w (p₂.getVert s) ∨ G.Adj w (p₂.getVert t) := by
  have hed : 3 ≤ (G.distGraph 2).edist (p₂.getVert s) (p₂.getVert t) := by
    rw [Walk.edist_getVert_eq_of_length_eq_edist hp₂_short (by omega) ht]
    exact_mod_cast (by omega : 3 ≤ t - s)
  rcases eq_or_adj_or_eq_or_adj_of_three_le_edist_distGraph_two hsz₁ hz₁w hwz₂ hz₂t hed with
    (rfl | hws) | (rfl | hwt)
  · exact absurd (p₂.getVert_mem_support s) hw
  · exact Or.inl hws
  · exact absurd (p₂.getVert_mem_support t) hw
  · exact Or.inr hwt

private lemma exists_fin_getVert_of_mem_support {G : SimpleGraph V} {n : ℕ} {u v : V}
    {p : G.Walk u v} (hlen : p.length = n) {a : V} (ha : a ∈ p.support) :
    ∃ i : Fin (n + 1), p.getVert i.val = a := by
  obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp ha
  rw [p.length_support, hlen] at hidx
  exact ⟨⟨idx, hidx⟩, (p.support_getElem_eq_getVert _).symm⟩

end Helpers

/-! ### 2. Forced Midpoint Adjacencies Along a Shortest Walk in `G.distGraph 2` -/

section MidpointAdjacency

private lemma odd_length_of_shortest_to_center {G : SimpleGraph V} {k : ℕ} (hk : 3 ≤ k)
    {u v : V} {p₂ : (G.distGraph 2).Walk u v} (hp₂_len : p₂.length = k + 3)
    (hp₂_short : (p₂.length : ℕ∞) = (G.distGraph 2).edist u v)
    {R : G.Walk u (p₂.getVert ((k + 5) / 2))} (hR_le : R.length ≤ k)
    (hR_short : (R.length : ℕ∞) = G.edist u (p₂.getVert ((k + 5) / 2))) :
    Odd R.length ∧ R.length / 2 ≤ (k - 1) / 2 := by
  rcases Nat.mod_two_eq_zero_or_one R.length with hmod | hmod
  · exfalso
    have hed_le := distGraph_two_edist_le_half_of_shortest_even hR_short ⟨R.length / 2, by omega⟩
    rw [edist_start_getVert hp₂_short (by omega)] at hed_le
    have : (k + 5) / 2 ≤ R.length / 2 := Nat.cast_le.mp hed_le
    omega
  · exact ⟨⟨R.length / 2, by omega⟩, by omega⟩

private lemma odd_length_of_shortest_from_center {G : SimpleGraph V} {k : ℕ} (hk : 3 ≤ k)
    {u v : V} {p₂ : (G.distGraph 2).Walk u v} (hp₂_len : p₂.length = k + 3)
    (hp₂_short : (p₂.length : ℕ∞) = (G.distGraph 2).edist u v)
    {R' : G.Walk (p₂.getVert ((k + 5) / 2)) v} (hR'_le : R'.length ≤ k)
    (hR'_short : (R'.length : ℕ∞) = G.edist (p₂.getVert ((k + 5) / 2)) v) :
    Odd R'.length ∧ R'.length / 2 ≤ (k - 1) / 2 := by
  rcases Nat.mod_two_eq_zero_or_one R'.length with hmod | hmod
  · exfalso
    have hed_le := distGraph_two_edist_le_half_of_shortest_even hR'_short ⟨R'.length / 2, by omega⟩
    rw [edist_getVert_end hp₂_short (by omega), hp₂_len] at hed_le
    have : k + 3 - (k + 5) / 2 ≤ R'.length / 2 := Nat.cast_le.mp hed_le
    omega
  · exact ⟨⟨R'.length / 2, by omega⟩, by omega⟩

private lemma midpoint_case1_mem_commonNeighbors {G : SimpleGraph V} {k : ℕ} (hk : 3 ≤ k)
    {u v : V} {p₂ : (G.distGraph 2).Walk u v} (hp₂_len : p₂.length = k + 3)
    (hp₂_short : (p₂.length : ℕ∞) = (G.distGraph 2).edist u v)
    {R : G.Walk u (p₂.getVert ((k + 5) / 2))}
    (hR_short : (R.length : ℕ∞) = G.edist u (p₂.getVert ((k + 5) / 2)))
    (hR_odd : Odd R.length) (hR_half : R.length / 2 ≤ (k - 1) / 2)
    {R' : G.Walk (p₂.getVert ((k + 5) / 2)) v}
    (hR'_short : (R'.length : ℕ∞) = G.edist (p₂.getVert ((k + 5) / 2)) v)
    (hne1 : ¬ (R.length = 1 ∧ R'.length = 1))
    (hcase1 : ∀ j ≤ R'.length, R.getVert (R.length - 1) = R'.getVert j ∨
      G.Adj (R.getVert (R.length - 1)) (R'.getVert j)) :
    G.Adj (p₂.getVert ((k + 5) / 2)) v ∧ 3 ≤ R.length ∧
      G.Adj (R.getVert (R.length - 1)) v ∧
      R.getVert (R.length - 1) ∈
        G.commonNeighbors (p₂.getVert ((k + 5) / 2 - 1)) (p₂.getVert ((k + 5) / 2)) := by
  let m := (k + 5) / 2
  have hm_def : m = (k + 5) / 2 := rfl
  let c := p₂.getVert m
  let a_prev := p₂.getVert (m - 1)
  let w := R.getVert (R.length - 1)
  obtain ⟨qR, hqR⟩ := hR_odd
  have hw_c : G.Adj w c := by
    simpa [Walk.getVert_length] using walk_adj_getVert R (j := R.length) (by omega) (by omega)
  have huw_le : (G.distGraph 2).edist u w ≤ ((k - 1) / 2 : ℕ) :=
    (distGraph_two_edist_penultimate_of_shortest_odd hR_short ⟨qR, hqR⟩).trans
      (Nat.cast_le.mpr hR_half)
  have huv_ed : (G.distGraph 2).edist u v = ((k + 3 : ℕ) : ℕ∞) := by rw [← hp₂_short, hp₂_len]
  have hv_eq : p₂.getVert (k + 3) = v := hp₂_len ▸ p₂.getVert_length
  have hw_v : G.Adj w v := by
    have hv_last := hcase1 R'.length le_rfl
    rw [Walk.getVert_length] at hv_last
    rcases hv_last with heq | hwv
    · exfalso
      have heq' : w = v := heq
      rw [heq', huv_ed] at huw_le
      have : k + 3 ≤ (k - 1) / 2 := Nat.cast_le.mp huw_le
      omega
    · exact hwv
  have hc_v : G.Adj c v := by
    have h := adj_getVert_of_common_neighbor hp₂_short (i := m) (j := k + 3) (by omega)
      (by omega) hw_c.symm (hv_eq.symm ▸ hw_v)
    rwa [hv_eq] at h
  have hR'_one : R'.length = 1 :=
    Nat.cast_injective (hR'_short.trans (edist_eq_one_iff_adj.mpr hc_v))
  have hR_ge3 : 3 ≤ R.length := by omega
  have ha_prev_c2 : (G.distGraph 2).Adj a_prev c := walk_adj_getVert p₂ (by omega) (by omega)
  obtain ⟨-, hnot_ac, b₀, hb₀⟩ := distGraph_two_adj_iff.mp ha_prev_c2
  have hb_inc : ∀ b ∈ G.commonNeighbors a_prev c,
      (b = w ∨ G.Adj b w) ∨ (b = v ∨ G.Adj b v) := by
    intro b hb
    obtain ⟨_, hcb⟩ := G.mem_commonNeighbors.mp hb
    by_contra! hh
    obtain ⟨⟨hbw, hnbw⟩, ⟨hbv, hnbv⟩⟩ := hh
    have hwb2 := distGraph_two_adj_of_common_neighbor hbw.symm (fun ha ↦ hnbw ha.symm) hw_c hcb
    have hbv2 := distGraph_two_adj_of_common_neighbor hbv hnbv hcb.symm hc_v
    have hle := edist_le_add_two_of_adj huw_le hwb2 hbv2
    rw [huv_ed] at hle
    have : k + 3 ≤ (k - 1) / 2 + 2 := Nat.cast_le.mp hle
    omega
  have hex_wb : ∃ b ∈ G.commonNeighbors a_prev c, w = b ∨ G.Adj w b := by
    by_contra! hall
    rcases hb_inc b₀ hb₀ with (heq | hb₀w) | (rfl | hb₀v)
    · exact (hall b₀ hb₀).1 heq.symm
    · exact (hall b₀ hb₀).2 hb₀w.symm
    · exact (hall b₀ hb₀).2 hw_v
    · obtain ⟨hab₀, _⟩ := G.mem_commonNeighbors.mp hb₀
      have hav : G.Adj a_prev v := by
        have h := adj_getVert_of_common_neighbor hp₂_short (i := m - 1) (j := k + 3) (by omega)
          (by omega) hab₀ (hv_eq.symm ▸ hb₀v)
        rwa [hv_eq] at h
      exact (hall v (G.mem_commonNeighbors.mpr ⟨hav, hc_v⟩)).2 hw_v
  refine ⟨hc_v, hR_ge3, hw_v, ?_⟩
  by_contra hw_not_mem
  obtain ⟨b', hb'_mem, heq | hwb'⟩ := hex_wb
  · rw [← heq] at hb'_mem
    exact hw_not_mem hb'_mem
  obtain ⟨hab', _⟩ := G.mem_commonNeighbors.mp hb'_mem
  have haw : G.Adj a_prev w := by
    by_contra hnaw
    have hwa2 := distGraph_two_adj_of_common_neighbor
      (fun (heq : w = a_prev) ↦ hnot_ac (heq ▸ hw_c)) (fun ha ↦ hnaw ha.symm) hwb' hab'.symm
    have hle := edist_le_add_one_of_adj huw_le hwa2
    rw [edist_start_getVert hp₂_short (by omega)] at hle
    have : m - 1 ≤ (k - 1) / 2 + 1 := Nat.cast_le.mp hle
    omega
  exact hw_not_mem (G.mem_commonNeighbors.mpr ⟨haw, hw_c.symm⟩)

private lemma midpoint_case1_contradiction {G : SimpleGraph V} {k : ℕ} (hk : 3 ≤ k)
    {u v : V} {p₂ : (G.distGraph 2).Walk u v} (hp₂_len : p₂.length = k + 3)
    (hp₂_short : (p₂.length : ℕ∞) = (G.distGraph 2).edist u v)
    {R : G.Walk u (p₂.getVert ((k + 5) / 2))}
    (hR_short : (R.length : ℕ∞) = G.edist u (p₂.getVert ((k + 5) / 2)))
    (hR_odd : Odd R.length) (hR_half : R.length / 2 ≤ (k - 1) / 2)
    {R' : G.Walk (p₂.getVert ((k + 5) / 2)) v}
    (hR'_short : (R'.length : ℕ∞) = G.edist (p₂.getVert ((k + 5) / 2)) v)
    (hne1 : ¬ (R.length = 1 ∧ R'.length = 1))
    (hcase1 : ∀ j ≤ R'.length, R.getVert (R.length - 1) = R'.getVert j ∨
      G.Adj (R.getVert (R.length - 1)) (R'.getVert j)) :
    False := by
  obtain ⟨hc_v, hR_ge3, hw_v, hw_mem⟩ :=
    midpoint_case1_mem_commonNeighbors hk hp₂_len hp₂_short hR_short hR_odd hR_half hR'_short
      hne1 hcase1
  let m := (k + 5) / 2
  have hm_def : m = (k + 5) / 2 := rfl
  let c := p₂.getVert m
  let a_prev := p₂.getVert (m - 1)
  let w := R.getVert (R.length - 1)
  let r₂ := R.getVert (R.length - 2)
  let r₃ := R.getVert (R.length - 3)
  obtain ⟨haw, _⟩ := G.mem_commonNeighbors.mp hw_mem
  have hv_eq : p₂.getVert (k + 3) = v := hp₂_len ▸ p₂.getVert_length
  have hav : G.Adj a_prev v := by
    have h := adj_getVert_of_common_neighbor hp₂_short (i := m - 1) (j := k + 3) (by omega)
      (by omega) haw (hv_eq.symm ▸ hw_v)
    rwa [hv_eq] at h
  have hr₃_c_ed : G.edist r₃ c = 3 := by
    have h := edist_getVert_end hR_short (i := R.length - 3) (by omega)
    have hsub : R.length - (R.length - 3) = 3 := by omega
    simpa [r₃, c, hsub] using h
  have hr₂_c_ed : G.edist r₂ c = 2 := by
    have h := edist_getVert_end hR_short (i := R.length - 2) (by omega)
    have hsub : R.length - (R.length - 2) = 2 := by omega
    simpa [r₂, c, hsub] using h
  obtain ⟨qR, hqR⟩ := hR_odd
  have hur₃_le : (G.distGraph 2).edist u r₃ ≤ (((R.length - 3) / 2 : ℕ) : ℕ∞) := by
    have heven : Even (R.length - 3 - 0) := ⟨qR - 1, by omega⟩
    simpa [r₃] using distGraph_two_edist_getVert_le_of_shortest hR_short (Nat.zero_le _)
      (by omega) heven
  have hr₃_ne_v : r₃ ≠ v := by
    intro heq
    rw [heq, edist_comm, edist_eq_one_iff_adj.mpr hc_v] at hr₃_c_ed
    exact absurd hr₃_c_ed (by decide)
  have hnot_r₃_v : ¬ G.Adj r₃ v := by
    intro hadj
    have hle := edist_le_two_of_common hadj hc_v.symm
    rw [hr₃_c_ed] at hle
    exact absurd hle (by decide)
  have hr₃_r₂ : G.Adj r₃ r₂ := walk_adj_getVert R (by omega) (by omega)
  have hr₂_w : G.Adj r₂ w := walk_adj_getVert R (by omega) (by omega)
  have huv_ed : (G.distGraph 2).edist u v = ((k + 3 : ℕ) : ℕ∞) := by rw [← hp₂_short, hp₂_len]
  have hnot_r₂_v : ¬ G.Adj r₂ v := by
    intro hr₂v
    have hr₃v2 := distGraph_two_adj_of_common_neighbor hr₃_ne_v hnot_r₃_v hr₃_r₂ hr₂v
    have hle := edist_le_add_one_of_adj hur₃_le hr₃v2
    rw [huv_ed] at hle
    have : k + 3 ≤ (R.length - 3) / 2 + 1 := Nat.cast_le.mp hle
    omega
  have hr₂_a : G.Adj r₂ a_prev := by
    have hed_av : 3 ≤ (G.distGraph 2).edist a_prev v := by
      rw [edist_getVert_end hp₂_short (by omega), hp₂_len]
      exact_mod_cast (by omega : 3 ≤ k + 3 - (m - 1))
    rcases eq_or_adj_or_eq_or_adj_of_three_le_edist_distGraph_two haw hr₂_w.symm hr₂_w hw_v
      hed_av with (heq | hr₂a) | (heq | hr₂v)
    · exact False.elim (hnot_r₂_v (heq ▸ hav))
    · exact hr₂a
    · rw [heq, edist_comm, edist_eq_one_iff_adj.mpr hc_v] at hr₂_c_ed
      exact absurd hr₂_c_ed (by decide)
    · exact False.elim (hnot_r₂_v hr₂v)
  have hr₃_a : G.Adj r₃ a_prev := by
    by_contra hnot_r₃a
    have hr₃a2 := distGraph_two_adj_of_common_neighbor
      (fun (heq : r₃ = a_prev) ↦ hnot_r₃_v (heq ▸ hav)) hnot_r₃a hr₃_r₂ hr₂_a
    have hle := edist_le_add_one_of_adj hur₃_le hr₃a2
    rw [edist_start_getVert hp₂_short (by omega)] at hle
    have : m - 1 ≤ (R.length - 3) / 2 + 1 := Nat.cast_le.mp hle
    omega
  have hr₃v2 := distGraph_two_adj_of_common_neighbor hr₃_ne_v hnot_r₃_v hr₃_a hav
  have hle := edist_le_add_one_of_adj hur₃_le hr₃v2
  rw [huv_ed] at hle
  have : k + 3 ≤ (R.length - 3) / 2 + 1 := Nat.cast_le.mp hle
  omega

private lemma midpoint_case2_contradiction {G : SimpleGraph V} {k : ℕ} (hk : 3 ≤ k)
    {u v : V} {p₂ : (G.distGraph 2).Walk u v} (hp₂_len : p₂.length = k + 3)
    (hp₂_short : (p₂.length : ℕ∞) = (G.distGraph 2).edist u v)
    {R : G.Walk u (p₂.getVert ((k + 5) / 2))}
    (hR_short : (R.length : ℕ∞) = G.edist u (p₂.getVert ((k + 5) / 2)))
    (hR_odd : Odd R.length) (hR_half : R.length / 2 ≤ (k - 1) / 2)
    {R' : G.Walk (p₂.getVert ((k + 5) / 2)) v}
    (hR'_short : (R'.length : ℕ∞) = G.edist (p₂.getVert ((k + 5) / 2)) v)
    (hR'_odd : Odd R'.length) (hR'_half : R'.length / 2 ≤ (k - 1) / 2)
    (hcase2 : ∃ j, j ≤ R'.length ∧ ¬ (R.getVert (R.length - 1) = R'.getVert j ∨
      G.Adj (R.getVert (R.length - 1)) (R'.getVert j))) :
    False := by
  classical
  let m := (k + 5) / 2
  have hm_def : m = (k + 5) / 2 := rfl
  let c := p₂.getVert m
  let w := R.getVert (R.length - 1)
  obtain ⟨qR, hqR⟩ := hR_odd
  obtain ⟨qR', hqR'⟩ := hR'_odd
  have hw_c : G.Adj w c := by
    simpa [Walk.getVert_length] using walk_adj_getVert R (j := R.length) (by omega) (by omega)
  have huw_le : (G.distGraph 2).edist u w ≤ ((k - 1) / 2 : ℕ) :=
    (distGraph_two_edist_penultimate_of_shortest_odd hR_short ⟨qR, hqR⟩).trans
      (Nat.cast_le.mpr hR_half)
  have huv_ed : (G.distGraph 2).edist u v = ((k + 3 : ℕ) : ℕ∞) := by rw [← hp₂_short, hp₂_len]
  let f₀ : ℕ := Nat.find hcase2
  have hf₀_def : f₀ = Nat.find hcase2 := rfl
  obtain ⟨hf₀_le, hf₀_not⟩ := Nat.find_spec hcase2
  rw [← hf₀_def] at hf₀_le hf₀_not
  have hf₀_pos : 1 ≤ f₀ := by
    by_contra h0
    have hf0 : f₀ = 0 := by omega
    exact hf₀_not (Or.inr (by rw [hf0, Walk.getVert_zero]; exact hw_c))
  have hf₀_prev : w = R'.getVert (f₀ - 1) ∨ G.Adj w (R'.getVert (f₀ - 1)) := by
    by_contra hnot
    exact Nat.find_min hcase2 (m := f₀ - 1) (by omega) ⟨by omega, hnot⟩
  have hw_adj_prev : G.Adj w (R'.getVert (f₀ - 1)) := by
    rcases hf₀_prev with heq | hadj
    · exfalso
      rcases lt_trichotomy (f₀ - 1) 1 with hlt1 | heq1 | hgt1
      · have hf1 : f₀ - 1 = 0 := by omega
        rw [hf1, Walk.getVert_zero] at heq
        exact hw_c.ne heq
      · have hwv_le := distGraph_two_edist_getVert_le_of_shortest hR'_short
          (by omega : 1 ≤ R'.length) le_rfl ⟨qR', by omega⟩
        have hwv_eq : R'.getVert 1 = w := by rw [← heq1, ← heq]
        rw [Walk.getVert_length, hwv_eq] at hwv_le
        have hle := edist_le_add_of_le huw_le hwv_le
        rw [huv_ed] at hle
        have : k + 3 ≤ (k - 1) / 2 + (R'.length - 1) / 2 := Nat.cast_le.mp hle
        omega
      · have hed := edist_start_getVert hR'_short (j := f₀ - 1) (by omega)
        rw [← heq, edist_comm, edist_eq_one_iff_adj.mpr hw_c] at hed
        have : 1 = f₀ - 1 := Nat.cast_injective hed
        omega
    · exact hadj
  have hprev_cur : G.Adj (R'.getVert (f₀ - 1)) (R'.getVert f₀) :=
    walk_adj_getVert R' (by omega) (by omega)
  have hw_f₀2 : (G.distGraph 2).Adj w (R'.getVert f₀) :=
    distGraph_two_adj_of_common_neighbor (fun h ↦ hf₀_not (Or.inl h))
      (fun h ↦ hf₀_not (Or.inr h)) hw_adj_prev hprev_cur
  rcases Nat.mod_two_eq_zero_or_one f₀ with hf₀_mod | hf₀_mod
  · rcases eq_or_ne f₀ 2 with hf2 | hne2
    · rw [hf2] at hw_f₀2 hf₀_le
      have hc_r2_ed := edist_start_getVert hR'_short hf₀_le
      have hc_r2 : (G.distGraph 2).Adj (R'.getVert 2) c := by
        refine (distGraph_adj.mpr ⟨?_, by simpa using hc_r2_ed⟩).symm
        intro heq
        rw [← heq, edist_self] at hc_r2_ed
        exact absurd hc_r2_ed (by decide)
      have hle := edist_le_add_two_of_adj huw_le hw_f₀2 hc_r2
      rw [edist_start_getVert hp₂_short (by omega)] at hle
      have : m ≤ (k - 1) / 2 + 2 := Nat.cast_le.mp hle
      omega
    · have hle := edist_le_two_of_common hw_c.symm hw_adj_prev
      rw [edist_start_getVert hR'_short (by omega)] at hle
      have : f₀ - 1 ≤ 2 := Nat.cast_le.mp hle
      omega
  · have hf₀_v_le := distGraph_two_edist_getVert_le_of_shortest hR'_short hf₀_le le_rfl
      ⟨qR' - f₀ / 2, by omega⟩
    rw [Walk.getVert_length] at hf₀_v_le
    have hle := edist_le_add_of_le (edist_le_add_one_of_adj huw_le hw_f₀2) hf₀_v_le
    rw [huv_ed] at hle
    have : k + 3 ≤ (k - 1) / 2 + 1 + (R'.length - f₀) / 2 := Nat.cast_le.mp hle
    omega

/-- If `G` has extended diameter `k ≥ 3` and `p₂` is a shortest walk of length `k + 3` between `u`
and `v` in `G.distGraph 2`, then both `u` and `v` are adjacent in `G` to the central vertex
`p₂.getVert ((k + 5) / 2)`. -/
theorem adj_endpoints_center_of_shortest_walk_distGraph_two {G : SimpleGraph V} {k : ℕ}
    (hk : 3 ≤ k) (hG : G.ediam = k) {u v : V} {p₂ : (G.distGraph 2).Walk u v}
    (hp₂_len : p₂.length = k + 3) (hp₂_short : (p₂.length : ℕ∞) = (G.distGraph 2).edist u v) :
    G.Adj u (p₂.getVert ((k + 5) / 2)) ∧ G.Adj v (p₂.getVert ((k + 5) / 2)) := by
  let c := p₂.getVert ((k + 5) / 2)
  obtain ⟨R, hR_le, hR_short⟩ := exists_shortest_walk_le_of_ediam_eq hG u c
  obtain ⟨R', hR'_le, hR'_short⟩ := exists_shortest_walk_le_of_ediam_eq hG c v
  obtain ⟨hR_odd, hR_half⟩ :=
    odd_length_of_shortest_to_center hk hp₂_len hp₂_short hR_le hR_short
  obtain ⟨hR'_odd, hR'_half⟩ :=
    odd_length_of_shortest_from_center hk hp₂_len hp₂_short hR'_le hR'_short
  by_cases h11 : R.length = 1 ∧ R'.length = 1
  · exact ⟨edist_eq_one_iff_adj.mp (by rw [← hR_short, h11.1, Nat.cast_one]),
      (edist_eq_one_iff_adj.mp (by rw [← hR'_short, h11.2, Nat.cast_one])).symm⟩
  · exfalso
    by_cases hcase1 : ∀ j ≤ R'.length, R.getVert (R.length - 1) = R'.getVert j ∨
        G.Adj (R.getVert (R.length - 1)) (R'.getVert j)
    · exact midpoint_case1_contradiction hk hp₂_len hp₂_short hR_short hR_odd hR_half
        hR'_short h11 hcase1
    · rw [not_forall] at hcase1
      obtain ⟨j, hj⟩ := hcase1
      rw [not_imp] at hj
      exact midpoint_case2_contradiction hk hp₂_len hp₂_short hR_short hR_odd hR_half
        hR'_short hR'_odd hR'_half ⟨j, hj.1, hj.2⟩

end MidpointAdjacency

/-! ### 3. Endpoint Triangle and Leftward Propagation -/

section TriangleAndPropagation

/-- If `p₂` is a shortest walk of length `k + 3` between `u` and `v` in `G.distGraph 2` and both
`u` and `v` are adjacent in `G` to `p₂.getVert i`, then `u` and `v` are adjacent in `G`. -/
theorem adj_endpoints_of_adj_interior_of_shortest_walk_distGraph_two {G : SimpleGraph V}
    {k : ℕ} {u v : V} {p₂ : (G.distGraph 2).Walk u v} (hp₂_len : p₂.length = k + 3)
    (hp₂_short : (p₂.length : ℕ∞) = (G.distGraph 2).edist u v) {i : ℕ}
    (hu : G.Adj u (p₂.getVert i)) (hv : G.Adj v (p₂.getVert i)) :
    G.Adj u v := by
  refine adj_of_common_neighbor_of_two_le_edist_distGraph_two hu hv.symm ?_
  rw [← hp₂_short, hp₂_len]
  exact_mod_cast (by omega : 2 ≤ k + 3)

/-- Under the hypotheses of `adj_endpoints_of_adj_interior_of_shortest_walk_distGraph_two`, the
three-vertex set `{u, p₂.getVert i, v}` is a clique (triangle) in `G`. -/
theorem isClique_endpoints_interior_of_shortest_walk_distGraph_two {G : SimpleGraph V}
    {k : ℕ} {u v : V} {p₂ : (G.distGraph 2).Walk u v} (hp₂_len : p₂.length = k + 3)
    (hp₂_short : (p₂.length : ℕ∞) = (G.distGraph 2).edist u v) {i : ℕ}
    (hu : G.Adj u (p₂.getVert i)) (hv : G.Adj v (p₂.getVert i)) :
    G.IsClique {u, p₂.getVert i, v} := by
  have huv := adj_endpoints_of_adj_interior_of_shortest_walk_distGraph_two hp₂_len hp₂_short hu hv
  rintro x (rfl | rfl | rfl) y (rfl | rfl | rfl) hne
  · exact absurd rfl hne
  · exact hu
  · exact huv
  · exact hu.symm
  · exact absurd rfl hne
  · exact hv.symm
  · exact huv.symm
  · exact hv
  · exact absurd rfl hne

/-- If `p₂` is a shortest walk of length `k + 3` between `u` and `v` in `G.distGraph 2` and both
`u` and `v` are adjacent in `G` to `p₂.getVert i` for some `i` with `3 ≤ i ≤ k + 1`, then both `u`
and `v` are also adjacent in `G` to `p₂.getVert (i - 1)`. -/
theorem adj_endpoints_pred_of_shortest_walk_distGraph_two {G : SimpleGraph V} {k : ℕ}
    {u v : V} {p₂ : (G.distGraph 2).Walk u v} (hp₂_len : p₂.length = k + 3)
    (hp₂_short : (p₂.length : ℕ∞) = (G.distGraph 2).edist u v) {i : ℕ}
    (hi_lo : 3 ≤ i) (hi_hi : i ≤ k + 1)
    (hu : G.Adj u (p₂.getVert i)) (hv : G.Adj v (p₂.getVert i)) :
    G.Adj u (p₂.getVert (i - 1)) ∧ G.Adj v (p₂.getVert (i - 1)) := by
  have huv := adj_endpoints_of_adj_interior_of_shortest_walk_distGraph_two hp₂_len hp₂_short hu hv
  have hadj2 : (G.distGraph 2).Adj (p₂.getVert (i - 1)) (p₂.getVert i) :=
    walk_adj_getVert p₂ (by omega) (by omega)
  obtain ⟨-, -, b, hb⟩ := distGraph_two_adj_iff.mp hadj2
  obtain ⟨hprev_b, hi_b⟩ := G.mem_commonNeighbors.mp hb
  have hed_uv : 3 ≤ (G.distGraph 2).edist u v := by
    rw [← hp₂_short, hp₂_len]
    exact_mod_cast (by omega : 3 ≤ k + 3)
  have hub_or_vb : G.Adj u b ∨ G.Adj v b := by
    rcases eq_or_adj_or_eq_or_adj_of_three_le_edist_distGraph_two hu hi_b hi_b.symm hv.symm
      hed_uv with (rfl | hbu) | (rfl | hbv)
    · exact Or.inr huv.symm
    · exact Or.inl hbu.symm
    · exact Or.inl huv
    · exact Or.inr hbv.symm
  have hu_eq : p₂.getVert 0 = u := Walk.getVert_zero p₂
  have hv_eq : p₂.getVert (k + 3) = v := hp₂_len ▸ p₂.getVert_length
  rcases hub_or_vb with hub | hvb
  · have hu_prev : G.Adj u (p₂.getVert (i - 1)) := by
      have h := adj_getVert_of_common_neighbor hp₂_short (i := 0) (j := i - 1) (by omega)
        (by omega) (hu_eq.symm ▸ hub) hprev_b.symm
      rwa [hu_eq] at h
    have hv_prev : G.Adj v (p₂.getVert (i - 1)) := by
      have h := adj_getVert_of_common_neighbor hp₂_short (i := i - 1) (j := k + 3) (by omega)
        (by omega) hu_prev.symm (hv_eq.symm ▸ huv)
      rw [hv_eq] at h
      exact h.symm
    exact ⟨hu_prev, hv_prev⟩
  · have hv_prev : G.Adj v (p₂.getVert (i - 1)) := by
      have h := adj_getVert_of_common_neighbor hp₂_short (i := i - 1) (j := k + 3) (by omega)
        (by omega) hprev_b (hv_eq.symm ▸ hvb.symm)
      rw [hv_eq] at h
      exact h.symm
    have hu_prev : G.Adj u (p₂.getVert (i - 1)) := by
      have h := adj_getVert_of_common_neighbor hp₂_short (i := 0) (j := i - 1) (by omega)
        (by omega) (hu_eq.symm ▸ huv) hv_prev
      rwa [hu_eq] at h
    exact ⟨hu_prev, hv_prev⟩

end TriangleAndPropagation

/-! ### 4. Induced Complement of a Path on $V(P_2)$ -/

section InducedComplPath

private lemma adj_endpoints_left_half {G : SimpleGraph V} {k : ℕ} (hk : 3 ≤ k)
    (hG : G.ediam = k) {u v : V} {p₂ : (G.distGraph 2).Walk u v} (hp₂_len : p₂.length = k + 3)
    (hp₂_short : (p₂.length : ℕ∞) = (G.distGraph 2).edist u v) :
    ∀ j, 2 ≤ j → j ≤ (k + 5) / 2 → G.Adj u (p₂.getVert j) ∧ G.Adj v (p₂.getVert j) := by
  have hind : ∀ d j, (k + 5) / 2 - d = j → 2 ≤ j →
      G.Adj u (p₂.getVert j) ∧ G.Adj v (p₂.getVert j) := by
    intro d
    induction d with
    | zero =>
      rintro j rfl _
      simpa using adj_endpoints_center_of_shortest_walk_distGraph_two hk hG hp₂_len hp₂_short
    | succ d ih =>
      intro j hd hj2
      obtain ⟨hu_next, hv_next⟩ := ih (j + 1) (by omega) (by omega)
      simpa using adj_endpoints_pred_of_shortest_walk_distGraph_two hp₂_len hp₂_short
        (i := j + 1) (by omega) (by omega) hu_next hv_next
  intro j hj_lo hj_hi
  exact hind ((k + 5) / 2 - j) j (by omega) hj_lo

private lemma adj_endpoints_interior_range {G : SimpleGraph V} {k : ℕ} (hk : 3 ≤ k)
    (hG : G.ediam = k) {u v : V} {p₂ : (G.distGraph 2).Walk u v} (hp₂_len : p₂.length = k + 3)
    (hp₂_short : (p₂.length : ℕ∞) = (G.distGraph 2).edist u v) {j : ℕ}
    (hj_lo : 2 ≤ j) (hj_hi : j ≤ k + 1) :
    G.Adj u (p₂.getVert j) ∧ G.Adj v (p₂.getVert j) := by
  by_cases hle : j ≤ (k + 5) / 2
  · exact adj_endpoints_left_half hk hG hp₂_len hp₂_short j hj_lo hle
  · have hrev_len : p₂.reverse.length = k + 3 := by rw [Walk.length_reverse, hp₂_len]
    obtain ⟨hv_rev, hu_rev⟩ := adj_endpoints_left_half hk hG hrev_len
      (Walk.length_reverse_eq_edist hp₂_short) (k + 3 - j) (by omega) (by omega)
    rw [Walk.getVert_reverse, hp₂_len, show k + 3 - (k + 3 - j) = j by omega] at hv_rev hu_rev
    exact ⟨hu_rev, hv_rev⟩

private lemma adj_second_last_endpoint {G : SimpleGraph V} {k : ℕ} (hk : 3 ≤ k)
    (hG : G.ediam = k) {u v : V} {p₂ : (G.distGraph 2).Walk u v} (hp₂_len : p₂.length = k + 3)
    (hp₂_short : (p₂.length : ℕ∞) = (G.distGraph 2).edist u v) :
    G.Adj (p₂.getVert 1) v := by
  let idx := (k + 5) / 2 - 1
  have hidx_def : idx = (k + 5) / 2 - 1 := rfl
  obtain ⟨hu_c, hv_c⟩ := adj_endpoints_center_of_shortest_walk_distGraph_two hk hG hp₂_len hp₂_short
  have huv := adj_endpoints_of_adj_interior_of_shortest_walk_distGraph_two hp₂_len hp₂_short
    hu_c hv_c
  obtain ⟨hu_idx, hv_idx⟩ := adj_endpoints_interior_range hk hG hp₂_len hp₂_short
    (j := idx) (by omega) (by omega)
  have hadj01 : (G.distGraph 2).Adj u (p₂.getVert 1) := by
    simpa using p₂.adj_getVert_succ (i := 0) (by omega)
  obtain ⟨-, -, b₁, hb₁⟩ := distGraph_two_adj_iff.mp hadj01
  obtain ⟨hu_b₁, h1_b₁⟩ := G.mem_commonNeighbors.mp hb₁
  have hv_eq : p₂.getVert (k + 3) = v := hp₂_len ▸ p₂.getVert_length
  have hed_idx_v : 3 ≤ (G.distGraph 2).edist (p₂.getVert idx) v := by
    rw [edist_getVert_end hp₂_short (by omega), hp₂_len]
    exact_mod_cast (by omega : 3 ≤ k + 3 - idx)
  have hb₁_or : G.Adj b₁ (p₂.getVert idx) ∨ G.Adj b₁ v := by
    rcases eq_or_adj_or_eq_or_adj_of_three_le_edist_distGraph_two hu_idx.symm hu_b₁
      hu_b₁.symm huv hed_idx_v with (rfl | hb_idx) | (rfl | hbv)
    · exact Or.inr hv_idx.symm
    · exact Or.inl hb_idx
    · exact Or.inl hv_idx
    · exact Or.inr hbv
  rcases hb₁_or with hb_idx | hbv
  · have h1_idx := adj_getVert_of_common_neighbor hp₂_short (by omega) (by omega) h1_b₁ hb_idx
    have h := adj_getVert_of_common_neighbor hp₂_short (i := 1) (j := k + 3) (by omega)
      (by omega) h1_idx (hv_eq.symm ▸ hv_idx.symm)
    rwa [hv_eq] at h
  · have h := adj_getVert_of_common_neighbor hp₂_short (i := 1) (j := k + 3) (by omega)
      (by omega) h1_b₁ (hv_eq.symm ▸ hbv)
    rwa [hv_eq] at h

private lemma adj_getVert_of_two_le_diff {G : SimpleGraph V} {k : ℕ} (hk : 3 ≤ k)
    (hG : G.ediam = k) {u v : V} {p₂ : (G.distGraph 2).Walk u v} (hp₂_len : p₂.length = k + 3)
    (hp₂_short : (p₂.length : ℕ∞) = (G.distGraph 2).edist u v) {i j : ℕ}
    (hij : i + 2 ≤ j) (hj : j ≤ k + 3) :
    G.Adj (p₂.getVert i) (p₂.getVert j) := by
  obtain ⟨hu_c, hv_c⟩ := adj_endpoints_center_of_shortest_walk_distGraph_two hk hG hp₂_len hp₂_short
  have huv := adj_endpoints_of_adj_interior_of_shortest_walk_distGraph_two hp₂_len hp₂_short
    hu_c hv_c
  have h1_v := adj_second_last_endpoint hk hG hp₂_len hp₂_short
  have hu_k2 : G.Adj u (p₂.getVert (k + 2)) := by
    have hrev_len : p₂.reverse.length = k + 3 := by rw [Walk.length_reverse, hp₂_len]
    have hrev := adj_second_last_endpoint hk hG hrev_len (Walk.length_reverse_eq_edist hp₂_short)
    rw [Walk.getVert_reverse, hp₂_len, show k + 3 - 1 = k + 2 by omega] at hrev
    exact hrev.symm
  have hu_eq : p₂.getVert 0 = u := Walk.getVert_zero p₂
  have hv_eq : p₂.getVert (k + 3) = v := hp₂_len ▸ p₂.getVert_length
  rcases eq_or_ne i 0 with rfl | hi0
  · rw [hu_eq]
    rcases eq_or_ne j (k + 3) with rfl | hjk3
    · rwa [hv_eq]
    · rcases eq_or_ne j (k + 2) with rfl | hjk2
      · exact hu_k2
      · exact (adj_endpoints_interior_range hk hG hp₂_len hp₂_short (by omega) (by omega)).1
  · rcases eq_or_ne i 1 with rfl | hi1
    · rcases eq_or_ne j (k + 3) with rfl | hjk3
      · rwa [hv_eq]
      · rcases eq_or_ne j (k + 2) with rfl | hjk2
        · obtain ⟨hu_3, hv_3⟩ := adj_endpoints_interior_range hk hG hp₂_len hp₂_short
            (j := 3) (by omega) (by omega)
          have h1_3 := adj_getVert_of_common_neighbor hp₂_short (by omega) (by omega) h1_v hv_3
          have h3_k2 := adj_getVert_of_common_neighbor hp₂_short (by omega) (by omega) hu_3.symm
            hu_k2
          exact adj_getVert_of_common_neighbor hp₂_short (by omega) (by omega) h1_3 h3_k2
        · have hv_j :=
            (adj_endpoints_interior_range hk hG hp₂_len hp₂_short (j := j) (by omega) (by omega)).2
          exact adj_getVert_of_common_neighbor hp₂_short (by omega) (by omega) h1_v hv_j
    · obtain ⟨hu_i, hv_i⟩ := adj_endpoints_interior_range hk hG hp₂_len hp₂_short
        (j := i) (by omega) (by omega)
      rcases eq_or_ne j (k + 3) with rfl | hjk3
      · rw [hv_eq]
        exact hv_i.symm
      · rcases eq_or_ne j (k + 2) with rfl | hjk2
        · exact adj_getVert_of_common_neighbor hp₂_short (by omega) (by omega) hu_i.symm hu_k2
        · have hu_j :=
            (adj_endpoints_interior_range hk hG hp₂_len hp₂_short (j := j) (by omega) (by omega)).1
          exact adj_getVert_of_common_neighbor hp₂_short (by omega) (by omega) hu_i.symm hu_j

private lemma adj_getVert_of_two_le_abs_diff {G : SimpleGraph V} {k : ℕ} (hk : 3 ≤ k)
    (hG : G.ediam = k) {u v : V} {p₂ : (G.distGraph 2).Walk u v} (hp₂_len : p₂.length = k + 3)
    (hp₂_short : (p₂.length : ℕ∞) = (G.distGraph 2).edist u v) {i j : ℕ}
    (hij : i + 2 ≤ j ∨ j + 2 ≤ i) (hi : i ≤ k + 3) (hj : j ≤ k + 3) :
    G.Adj (p₂.getVert i) (p₂.getVert j) := by
  rcases hij with h1 | h2
  · exact adj_getVert_of_two_le_diff hk hG hp₂_len hp₂_short h1 hj
  · exact (adj_getVert_of_two_le_diff hk hG hp₂_len hp₂_short h2 hi).symm

/-- Along a shortest walk `p₂` of length `k + 3` in `G.distGraph 2` when `G.ediam = k ≥ 3`, two
vertices `p₂.getVert i` and `p₂.getVert j` (`i, j : Fin (k + 4)`) are adjacent in `G` if and only
if `i` and `j` are adjacent in `(pathGraph (k + 4))ᶜ` (i.e., `|i - j| ≥ 2`). -/
theorem adj_getVert_iff_compl_pathGraph_of_shortest_walk_distGraph_two {G : SimpleGraph V}
    {k : ℕ} (hk : 3 ≤ k) (hG : G.ediam = k) {u v : V} {p₂ : (G.distGraph 2).Walk u v}
    (hp₂_len : p₂.length = k + 3) (hp₂_short : (p₂.length : ℕ∞) = (G.distGraph 2).edist u v)
    (i j : Fin (k + 4)) :
    G.Adj (p₂.getVert i.val) (p₂.getVert j.val) ↔ (pathGraph (k + 4))ᶜ.Adj i j := by
  rw [compl_adj, pathGraph_adj]
  constructor
  · intro hadj
    refine ⟨fun h ↦ hadj.ne (by rw [h]), ?_⟩
    rintro (hsucc | hpred)
    · exact (distGraph_two_adj_iff.mp (walk_adj_getVert p₂ hsucc (by omega))).2.1 hadj
    · exact (distGraph_two_adj_iff.mp (walk_adj_getVert p₂ hpred (by omega))).2.1 hadj.symm
  · rintro ⟨hne, hnot_consec⟩
    have hne_val : i.val ≠ j.val := fun h ↦ hne (Fin.ext h)
    exact adj_getVert_of_two_le_abs_diff hk hG hp₂_len hp₂_short (by omega) (by omega) (by omega)

/-- Graph isomorphism between the induced subgraph `G.comap Subtype.val` on `{x // x ∈ p₂.support}`
(`G.induce {x : V | x ∈ p₂.support}`) of a shortest walk `p₂` of length `k + 3` in
`G.distGraph 2` (when `G.ediam = k ≥ 3`) and the path complement `(pathGraph (k + 4))ᶜ`. -/
noncomputable def shortestWalkInduceComplPathIso {G : SimpleGraph V} {k : ℕ} (hk : 3 ≤ k)
    (hG : G.ediam = k) {u v : V} {p₂ : (G.distGraph 2).Walk u v} (hp₂_len : p₂.length = k + 3)
    (hp₂_short : (p₂.length : ℕ∞) = (G.distGraph 2).edist u v) :
    G.comap (Subtype.val : {x : V // x ∈ p₂.support} → V) ≃g (pathGraph (k + 4))ᶜ := by
  let f : Fin (k + 4) → {x : V // x ∈ p₂.support} :=
    fun i ↦ ⟨p₂.getVert i.val, p₂.getVert_mem_support i.val⟩
  have hf_bij : Function.Bijective f := by
    refine ⟨fun i j hij ↦ ?_, fun ⟨a, ha⟩ ↦ ?_⟩
    · exact Fin.ext (Walk.getVert_injective_of_length_eq_edist hp₂_short
        (by omega) (by omega) (congrArg Subtype.val hij))
    · obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp ha
      rw [p₂.length_support, hp₂_len] at hidx
      exact ⟨⟨idx, hidx⟩, Subtype.ext (p₂.support_getElem_eq_getVert _).symm⟩
  let e : {x : V // x ∈ p₂.support} ≃ Fin (k + 4) := (Equiv.ofBijective f hf_bij).symm
  refine { e with map_rel_iff' := ?_ }
  intro a b
  obtain ⟨i, rfl⟩ : ∃ i, e.symm i = a := ⟨e a, e.symm_apply_apply a⟩
  obtain ⟨j, rfl⟩ : ∃ j, e.symm j = b := ⟨e b, e.symm_apply_apply b⟩
  simp only [Equiv.apply_symm_apply, comap_adj]
  exact (adj_getVert_iff_compl_pathGraph_of_shortest_walk_distGraph_two
    hk hG hp₂_len hp₂_short i j).symm

@[simp]
theorem shortestWalkInduceComplPathIso_symm_apply {G : SimpleGraph V} {k : ℕ} (hk : 3 ≤ k)
    (hG : G.ediam = k) {u v : V} {p₂ : (G.distGraph 2).Walk u v} (hp₂_len : p₂.length = k + 3)
    (hp₂_short : (p₂.length : ℕ∞) = (G.distGraph 2).edist u v) (i : Fin (k + 4)) :
    (shortestWalkInduceComplPathIso hk hG hp₂_len hp₂_short).symm i =
      ⟨p₂.getVert i.val, p₂.getVert_mem_support i.val⟩ :=
  rfl

@[simp]
theorem getVert_shortestWalkInduceComplPathIso_apply {G : SimpleGraph V} {k : ℕ} (hk : 3 ≤ k)
    (hG : G.ediam = k) {u v : V} {p₂ : (G.distGraph 2).Walk u v} (hp₂_len : p₂.length = k + 3)
    (hp₂_short : (p₂.length : ℕ∞) = (G.distGraph 2).edist u v)
    (a : {x : V // x ∈ p₂.support}) :
    p₂.getVert (shortestWalkInduceComplPathIso hk hG hp₂_len hp₂_short a).val = a.val :=
  congrArg Subtype.val ((shortestWalkInduceComplPathIso hk hG hp₂_len hp₂_short).symm_apply_apply a)

/-- If `G` has extended diameter `k ≥ 3` and `p₂` is a shortest walk of length `k + 3` in
`G.distGraph 2`, then the support of `p₂` induces a subgraph of `G` isomorphic to
`(pathGraph (k + 4))ᶜ`. -/
theorem induced_compl_pathGraph_of_shortest_walk_distGraph_two {G : SimpleGraph V} {k : ℕ}
    (hk : 3 ≤ k) (hG : G.ediam = k) {u v : V} {p₂ : (G.distGraph 2).Walk u v}
    (hp₂_len : p₂.length = k + 3) (hp₂_short : (p₂.length : ℕ∞) = (G.distGraph 2).edist u v) :
    Nonempty (G.induce {x : V | x ∈ p₂.support} ≃g (pathGraph (k + 4))ᶜ) :=
  ⟨shortestWalkInduceComplPathIso hk hG hp₂_len hp₂_short⟩

end InducedComplPath

/-! ### 5. Far-Neighbor Constraint on Boundary Vertices of $V(P_2)$ -/

section BoundaryFarNeighbors

private lemma exists_second_neighbor_at_dist_two_or_more {G : SimpleGraph V} {k : ℕ}
    (hk : 3 ≤ k) (hG : G.ediam = k) {u v : V} {p₂ : (G.distGraph 2).Walk u v}
    (hp₂_len : p₂.length = k + 3) (hp₂_short : (p₂.length : ℕ∞) = (G.distGraph 2).edist u v)
    {w : V} (hw_not : w ∉ p₂.support) (h : Fin (k + 4)) (hwh : G.Adj w (p₂.getVert h.val)) :
    ∃ a b : ℕ, a + 2 ≤ b ∧ b ≤ k + 3 ∧ G.Adj w (p₂.getVert a) ∧ G.Adj w (p₂.getVert b) := by
  have hex_st : ∃ s t : ℕ, s + 3 ≤ t ∧ t ≤ k + 3 ∧
      (s + 2 ≤ h.val ∨ h.val + 2 ≤ s) ∧ (t + 2 ≤ h.val ∨ h.val + 2 ≤ t) := by
    rcases eq_or_ne h.val 0 with hh0 | hh0
    · exact ⟨2, k + 3, by omega, le_rfl, Or.inr (by omega), Or.inr (by omega)⟩
    · rcases eq_or_ne h.val 1 with hh1 | hh1
      · exact ⟨3, k + 3, by omega, le_rfl, Or.inr (by omega), Or.inr (by omega)⟩
      · rcases eq_or_ne h.val (k + 3) with hhk3 | hhk3
        · exact ⟨0, k + 1, by omega, by omega, Or.inl (by omega), Or.inl (by omega)⟩
        · rcases eq_or_ne h.val (k + 2) with hhk2 | hhk2
          · exact ⟨0, k, by omega, by omega, Or.inl (by omega), Or.inl (by omega)⟩
          · exact ⟨0, k + 3, by omega, le_rfl, Or.inl (by omega), Or.inr (by omega)⟩
  obtain ⟨s, t, hst, ht_le, hsh, hth⟩ := hex_st
  have hadj_sh := adj_getVert_of_two_le_abs_diff hk hG hp₂_len hp₂_short hsh (by omega) (by omega)
  have hadj_ht := adj_getVert_of_two_le_abs_diff hk hG hp₂_len hp₂_short hth.symm (by omega) ht_le
  rcases adj_or_adj_getVert_of_notMem_support hp₂_short hw_not hst (hp₂_len ▸ ht_le)
    hadj_sh hwh.symm hwh hadj_ht with hws | hwt
  · rcases hsh with h1 | h2
    · exact ⟨s, h.val, h1, by omega, hws, hwh⟩
    · exact ⟨h.val, s, h2, by omega, hwh, hws⟩
  · rcases hth with h1 | h2
    · exact ⟨t, h.val, h1, by omega, hwt, hwh⟩
    · exact ⟨h.val, t, h2, ht_le, hwh, hwt⟩

/-- If `G` has extended diameter `k ≥ 3`, `p₂` is a shortest walk of length `k + 3` in
`G.distGraph 2`, and `w ∉ p₂.support` is adjacent in `G` to at least one vertex of `p₂.support`,
then `w` is adjacent in `G` to two vertices `p₂.getVert i` and `p₂.getVert j` with
`i.val + 2 < j.val`. -/
theorem exists_far_neighbors_of_adj_support_shortest_walk_distGraph_two {G : SimpleGraph V}
    {k : ℕ} (hk : 3 ≤ k) (hG : G.ediam = k) {u v : V} {p₂ : (G.distGraph 2).Walk u v}
    (hp₂_len : p₂.length = k + 3) (hp₂_short : (p₂.length : ℕ∞) = (G.distGraph 2).edist u v)
    {w : V} (hw_not : w ∉ p₂.support) (hw_adj : ∃ x ∈ p₂.support, G.Adj w x) :
    ∃ i j : Fin (k + 4),
      i.val + 2 < j.val ∧ G.Adj w (p₂.getVert i.val) ∧ G.Adj w (p₂.getVert j.val) := by
  obtain ⟨x, hx_mem, hwx⟩ := hw_adj
  obtain ⟨h, rfl⟩ := exists_fin_getVert_of_mem_support hp₂_len hx_mem
  obtain ⟨a, b, hab, hb_le, hwa, hwb⟩ :=
    exists_second_neighbor_at_dist_two_or_more hk hG hp₂_len hp₂_short hw_not h hwx
  rcases lt_or_eq_of_le hab with hlt | rfl
  · exact ⟨⟨a, by omega⟩, ⟨b, by omega⟩, by dsimp only; omega, hwa, hwb⟩
  · rcases eq_or_ne a 0 with rfl | ha0
    · have h3_0 := (adj_getVert_of_two_le_diff hk hG hp₂_len hp₂_short
        (i := 0) (j := 3) (by omega) (by omega)).symm
      have h2_6 := adj_getVert_of_two_le_diff hk hG hp₂_len hp₂_short
        (i := 2) (j := 6) (by omega) (by omega)
      rcases adj_or_adj_getVert_of_notMem_support hp₂_short hw_not (s := 3) (t := 6)
        (by omega) (by omega) h3_0 hwa.symm hwb h2_6 with hw3 | hw6
      · exact ⟨⟨0, by omega⟩, ⟨3, by omega⟩, by dsimp only; omega, hwa, hw3⟩
      · exact ⟨⟨0, by omega⟩, ⟨6, by omega⟩, by dsimp only; omega, hwa, hw6⟩
    · rcases eq_or_ne a (k + 1) with rfl | hak1
      · have hk3_k1 := adj_getVert_of_two_le_diff hk hG hp₂_len hp₂_short
          (i := k - 3) (j := k + 1) (by omega) (by omega)
        have hk3_k := (adj_getVert_of_two_le_diff hk hG hp₂_len hp₂_short
          (i := k) (j := k + 1 + 2) (by omega) (by omega)).symm
        rcases adj_or_adj_getVert_of_notMem_support hp₂_short hw_not (s := k - 3) (t := k)
          (by omega) (by omega) hk3_k1 hwa.symm hwb hk3_k with hwk3 | hwk
        · exact ⟨⟨k - 3, by omega⟩, ⟨k + 1 + 2, by omega⟩, by dsimp only; omega, hwk3, hwb⟩
        · exact ⟨⟨k, by omega⟩, ⟨k + 1 + 2, by omega⟩, by dsimp only; omega, hwk, hwb⟩
      · have hpred_b := adj_getVert_of_two_le_diff hk hG hp₂_len hp₂_short
          (i := a - 1) (j := a + 2) (by omega) (by omega)
        have ha_succ := adj_getVert_of_two_le_diff hk hG hp₂_len hp₂_short
          (i := a) (j := a + 3) (by omega) (by omega)
        rcases adj_or_adj_getVert_of_notMem_support hp₂_short hw_not (s := a - 1) (t := a + 3)
          (by omega) (by omega) hpred_b hwb.symm hwa ha_succ with hw_pred | hw_succ
        · exact ⟨⟨a - 1, by omega⟩, ⟨a + 2, by omega⟩, by dsimp only; omega, hw_pred, hwb⟩
        · exact ⟨⟨a, by omega⟩, ⟨a + 3, by omega⟩, by dsimp only; omega, hwa, hw_succ⟩

end BoundaryFarNeighbors

/-! ### 6. Main Diameter Upper Bound (`k + 2`) and Two-Sided Interval -/

section MainDiameterBound

private lemma edist_le_two_of_mem_support {G : SimpleGraph V} {k : ℕ} (hk : 3 ≤ k)
    (hG : G.ediam = k) {u v : V} {p₂ : (G.distGraph 2).Walk u v} (hp₂_len : p₂.length = k + 3)
    (hp₂_short : (p₂.length : ℕ∞) = (G.distGraph 2).edist u v) {a₁ a₂ : V}
    (ha₁ : a₁ ∈ p₂.support) (ha₂ : a₂ ∈ p₂.support) :
    G.edist a₁ a₂ ≤ 2 := by
  obtain ⟨i, rfl⟩ := exists_fin_getVert_of_mem_support hp₂_len ha₁
  obtain ⟨j, rfl⟩ := exists_fin_getVert_of_mem_support hp₂_len ha₂
  rcases eq_or_ne i j with rfl | hne
  · simp
  · by_cases hconsec : i.val + 1 = j.val ∨ j.val + 1 = i.val
    · have hex_m : ∃ m : Fin (k + 4),
          (i.val + 2 ≤ m.val ∨ m.val + 2 ≤ i.val) ∧
          (m.val + 2 ≤ j.val ∨ j.val + 2 ≤ m.val) := by
        by_cases hhi : i.val + 2 ≤ k + 3 ∧ j.val + 2 ≤ k + 3
        · exact ⟨⟨k + 3, by omega⟩, Or.inl (by dsimp only; omega), Or.inr (by dsimp only; omega)⟩
        · exact ⟨⟨0, by omega⟩, Or.inr (by dsimp only; omega), Or.inl (by dsimp only; omega)⟩
      obtain ⟨m, hmi, hmj⟩ := hex_m
      exact edist_le_two_of_common
        (adj_getVert_of_two_le_abs_diff hk hG hp₂_len hp₂_short hmi (by omega) (by omega))
        (adj_getVert_of_two_le_abs_diff hk hG hp₂_len hp₂_short hmj (by omega) (by omega))
    · have hcadj : (pathGraph (k + 4))ᶜ.Adj i j := by
        rw [compl_adj, pathGraph_adj]
        exact ⟨hne, hconsec⟩
      have hadj := (adj_getVert_iff_compl_pathGraph_of_shortest_walk_distGraph_two
        hk hG hp₂_len hp₂_short i j).mpr hcadj
      exact (edist_le_one_of_adj hadj).trans one_le_two

private lemma edist_le_two_of_boundary_mem_support {G : SimpleGraph V} {k : ℕ} (hk : 3 ≤ k)
    (hG : G.ediam = k) {u v : V} {p₂ : (G.distGraph 2).Walk u v} (hp₂_len : p₂.length = k + 3)
    (hp₂_short : (p₂.length : ℕ∞) = (G.distGraph 2).edist u v)
    {w a : V} (hw_not : w ∉ p₂.support) (hw_adj : ∃ x ∈ p₂.support, G.Adj w x)
    (ha : a ∈ p₂.support) :
    G.edist w a ≤ 2 := by
  obtain ⟨i, j, hij, hwi, hwj⟩ :=
    exists_far_neighbors_of_adj_support_shortest_walk_distGraph_two
      hk hG hp₂_len hp₂_short hw_not hw_adj
  obtain ⟨r, rfl⟩ := exists_fin_getVert_of_mem_support hp₂_len ha
  by_cases hir : i.val + 2 ≤ r.val ∨ r.val + 2 ≤ i.val
  · exact edist_le_two_of_common hwi
      (adj_getVert_of_two_le_abs_diff hk hG hp₂_len hp₂_short hir (by omega) (by omega))
  · rcases eq_or_ne r.val i.val with hri | hri
    · rw [hri]
      exact (edist_le_one_of_adj hwi).trans one_le_two
    · exact edist_le_two_of_common hwj
        (adj_getVert_of_two_le_abs_diff hk hG hp₂_len hp₂_short
          (Or.inr (by omega)) (by omega) (by omega))

private lemma mem_support_or_boundary_of_shortest_walk {G : SimpleGraph V} {k : ℕ}
    (hk : 3 ≤ k) (hG : G.ediam = k) {u v : V} {p₂ : (G.distGraph 2).Walk u v}
    (hp₂_len : p₂.length = k + 3) (hp₂_short : (p₂.length : ℕ∞) = (G.distGraph 2).edist u v)
    (z : V) :
    z ∈ p₂.support ∨ (z ∉ p₂.support ∧ ∃ a ∈ p₂.support, G.Adj z a) := by
  have hstep : ∀ {x y : V}, G.Adj x y →
      (x ∈ p₂.support ∨ (x ∉ p₂.support ∧ ∃ a ∈ p₂.support, G.Adj x a)) →
      (y ∈ p₂.support ∨ (y ∉ p₂.support ∧ ∃ a ∈ p₂.support, G.Adj y a)) := by
    intro x y hxy hx
    by_cases hy : y ∈ p₂.support
    · exact Or.inl hy
    · refine Or.inr ⟨hy, ?_⟩
      rcases hx with hx_in | ⟨hx_not, hx_adj⟩
      · exact ⟨x, hx_in, hxy.symm⟩
      · obtain ⟨i, j, hij, hxi, hxj⟩ :=
          exists_far_neighbors_of_adj_support_shortest_walk_distGraph_two
            hk hG hp₂_len hp₂_short hx_not hx_adj
        rcases adj_or_adj_getVert_of_notMem_support hp₂_short hy
          (by omega : i.val + 3 ≤ j.val) (by omega) hxi.symm hxy hxy.symm hxj with hyi | hyj
        · exact ⟨p₂.getVert i.val, p₂.getVert_mem_support _, hyi⟩
        · exact ⟨p₂.getVert j.val, p₂.getVert_mem_support _, hyj⟩
  obtain ⟨q, -, -⟩ := exists_shortest_walk_le_of_ediam_eq hG u z
  have hwalk : ∀ {x y : V} (w : G.Walk x y),
      (x ∈ p₂.support ∨ (x ∉ p₂.support ∧ ∃ a ∈ p₂.support, G.Adj x a)) →
      (y ∈ p₂.support ∨ (y ∉ p₂.support ∧ ∃ a ∈ p₂.support, G.Adj y a)) := by
    intro x y w hx
    induction w with
    | nil => exact hx
    | cons hadj _ ih => exact ih (hstep hadj hx)
  exact hwalk q (Or.inl p₂.start_mem_support)

private lemma edist_le_two_of_boundary_pair {G : SimpleGraph V} {k : ℕ} (hk : 3 ≤ k)
    (hG : G.ediam = k) {u v : V} {p₂ : (G.distGraph 2).Walk u v} (hp₂_len : p₂.length = k + 3)
    (hp₂_short : (p₂.length : ℕ∞) = (G.distGraph 2).edist u v)
    {u₁ u₂ : V} (hu₁_not : u₁ ∉ p₂.support) (hu₁_adj : ∃ x ∈ p₂.support, G.Adj u₁ x)
    (hu₂_not : u₂ ∉ p₂.support) (hu₂_adj : ∃ x ∈ p₂.support, G.Adj u₂ x) :
    G.edist u₁ u₂ ≤ 2 := by
  by_contra hgt
  have hno_common : ∀ z, ¬ (G.Adj u₁ z ∧ G.Adj u₂ z) :=
    fun z ⟨h₁z, h₂z⟩ ↦ hgt (edist_le_two_of_common h₁z h₂z.symm)
  obtain ⟨b, d, hbd, hu₁b, hu₁d⟩ :=
    exists_far_neighbors_of_adj_support_shortest_walk_distGraph_two
      hk hG hp₂_len hp₂_short hu₁_not hu₁_adj
  obtain ⟨p, q, hpq, hu₂p, hu₂q⟩ :=
    exists_far_neighbors_of_adj_support_shortest_walk_distGraph_two
      hk hG hp₂_len hp₂_short hu₂_not hu₂_adj
  have haux : ∀ {w₁ w₂ : V} (hw₂_not : w₂ ∉ p₂.support)
      (hnc : ∀ z, ¬ (G.Adj w₁ z ∧ G.Adj w₂ z)) {b' d' p' q' : Fin (k + 4)}
      (hbd' : b'.val + 2 < d'.val) (hpq' : p'.val + 2 < q'.val) (hbp' : b'.val < p'.val)
      (hw₁b : G.Adj w₁ (p₂.getVert b'.val)) (hw₁d : G.Adj w₁ (p₂.getVert d'.val))
      (hw₂p : G.Adj w₂ (p₂.getVert p'.val)) (hw₂q : G.Adj w₂ (p₂.getVert q'.val)), False := by
    intro w₁ w₂ hw₂_not hnc b' d' p' q' hbd' hpq' hbp' hw₁b hw₁d hw₂p hw₂q
    by_cases hcase1 : p'.val + 2 ≤ d'.val
    · have hbq := adj_getVert_of_two_le_diff hk hG hp₂_len hp₂_short
        (i := b'.val) (j := q'.val) (by omega) (by omega)
      have hpd := adj_getVert_of_two_le_diff hk hG hp₂_len hp₂_short hcase1 (by omega)
      rcases adj_or_adj_getVert_of_notMem_support hp₂_short hw₂_not
        (by omega : b'.val + 3 ≤ d'.val) (by omega) hbq hw₂q.symm hw₂p hpd with h | h
      · exact hnc _ ⟨hw₁b, h⟩
      · exact hnc _ ⟨hw₁d, h⟩
    · have hbp_adj := adj_getVert_of_two_le_diff hk hG hp₂_len hp₂_short
        (i := b'.val) (j := p'.val) (by omega) (by omega)
      have hqd_adj := (adj_getVert_of_two_le_diff hk hG hp₂_len hp₂_short
        (i := d'.val) (j := q'.val) (by omega) (by omega)).symm
      rcases adj_or_adj_getVert_of_notMem_support hp₂_short hw₂_not
        (by omega : b'.val + 3 ≤ d'.val) (by omega) hbp_adj hw₂p.symm hw₂q hqd_adj with h | h
      · exact hnc _ ⟨hw₁b, h⟩
      · exact hnc _ ⟨hw₁d, h⟩
  rcases lt_trichotomy b.val p.val with hbp | heq | hpb
  · exact haux hu₂_not hno_common hbd hpq hbp hu₁b hu₁d hu₂p hu₂q
  · exact hno_common (p₂.getVert b.val) ⟨hu₁b, heq ▸ hu₂p⟩
  · exact haux hu₁_not (fun z ⟨h₂, h₁⟩ ↦ hno_common z ⟨h₁, h₂⟩) hpq hbd hpb hu₂p hu₂q hu₁b hu₁d

/-- No graph `G` with extended diameter `k ≥ 3` admits a shortest walk of length `k + 3` in
`G.distGraph 2`. -/
theorem not_exists_shortest_walk_distGraph_two_length_add_three {G : SimpleGraph V} {k : ℕ}
    (hk : 3 ≤ k) (hG : G.ediam = k) :
    ¬ ∃ (u v : V) (p₂ : (G.distGraph 2).Walk u v),
      p₂.length = k + 3 ∧ (p₂.length : ℕ∞) = (G.distGraph 2).edist u v := by
  rintro ⟨u, v, p₂, hp₂_len, hp₂_short⟩
  have hdiam_le : G.ediam ≤ 2 := by
    refine ediam_le_of_edist_le fun x y ↦ ?_
    rcases mem_support_or_boundary_of_shortest_walk hk hG hp₂_len hp₂_short x with
      hx_in | ⟨hx_not, hx_adj⟩
    · rcases mem_support_or_boundary_of_shortest_walk hk hG hp₂_len hp₂_short y with
        hy_in | ⟨hy_not, hy_adj⟩
      · exact edist_le_two_of_mem_support hk hG hp₂_len hp₂_short hx_in hy_in
      · rw [edist_comm]
        exact edist_le_two_of_boundary_mem_support hk hG hp₂_len hp₂_short hy_not hy_adj hx_in
    · rcases mem_support_or_boundary_of_shortest_walk hk hG hp₂_len hp₂_short y with
        hy_in | ⟨hy_not, hy_adj⟩
      · exact edist_le_two_of_boundary_mem_support hk hG hp₂_len hp₂_short hx_not hx_adj hy_in
      · exact edist_le_two_of_boundary_pair hk hG hp₂_len hp₂_short hx_not hx_adj hy_not hy_adj
  rw [hG] at hdiam_le
  have : k ≤ 2 := Nat.cast_le.mp hdiam_le
  omega

/-- If `G` has extended diameter `k ≥ 3` and `G.distGraph 2` is connected, then
`(G.distGraph 2).ediam ≤ k + 2`. -/
theorem ediam_distGraph_two_le_add_two_of_connected {G : SimpleGraph V} {k : ℕ}
    (hk : 3 ≤ k) (hG : G.ediam = k) (hconn : (G.distGraph 2).Connected) :
    (G.distGraph 2).ediam ≤ (k + 2 : ℕ) := by
  refine ediam_le_of_edist_le fun u v ↦ ?_
  have hfin : (G.distGraph 2).edist u v ≠ ⊤ := edist_ne_top_iff_reachable.mpr (hconn u v)
  by_contra! hgt
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp hfin
  have hge : ((k + 3 : ℕ) : ℕ∞) ≤ (G.distGraph 2).edist u v := by
    rw [← hn] at hgt ⊢
    have hlt : k + 2 < n := Nat.cast_lt.mp hgt
    exact Nat.cast_le.mpr (by omega)
  obtain ⟨x, y, q, hq_len, hq_short⟩ := exists_shortest_walk_of_le_edist hge hfin
  exact not_exists_shortest_walk_distGraph_two_length_add_three hk hG ⟨x, y, q, hq_len, hq_short⟩

/-- If `G` has extended diameter `k ≥ 3`, then either `(G.distGraph 2).ediam = ⊤` or
`(G.distGraph 2).ediam ≤ k + 2`. -/
theorem ediam_distGraph_two_eq_top_or_le_add_two {G : SimpleGraph V} {k : ℕ}
    (hk : 3 ≤ k) (hG : G.ediam = k) :
    (G.distGraph 2).ediam = ⊤ ∨ (G.distGraph 2).ediam ≤ (k + 2 : ℕ) := by
  have hnt : Nontrivial V := nontrivial_of_ediam_ne_zero (by rw [hG]; exact_mod_cast (by omega))
  by_cases hconn : (G.distGraph 2).Connected
  · exact Or.inr (ediam_distGraph_two_le_add_two_of_connected hk hG hconn)
  · exact Or.inl (ediam_eq_top_of_not_connected hconn)

/-- If `G` has extended diameter `k ≥ 3`, then either `G.distGraph 2` is disconnected or
`(G.distGraph 2).ediam ≤ k + 2`. -/
theorem not_connected_or_ediam_distGraph_two_le_add_two {G : SimpleGraph V} {k : ℕ}
    (hk : 3 ≤ k) (hG : G.ediam = k) :
    ¬ (G.distGraph 2).Connected ∨ (G.distGraph 2).ediam ≤ (k + 2 : ℕ) := by
  by_cases hconn : (G.distGraph 2).Connected
  · exact Or.inr (ediam_distGraph_two_le_add_two_of_connected hk hG hconn)
  · exact Or.inl hconn

/-- Full extended-diameter constraint for `G.distGraph 2`: if `G.ediam = k ≥ 3`, then either
`(G.distGraph 2).ediam = ⊤` or `(k + 1) / 2 ≤ (G.distGraph 2).ediam ≤ k + 2`. -/
theorem ediam_distGraph_two_eq_top_or_mem_Icc {G : SimpleGraph V} {k : ℕ}
    (hk : 3 ≤ k) (hG : G.ediam = k) :
    (G.distGraph 2).ediam = ⊤ ∨
      (((k + 1) / 2 : ℕ) ≤ (G.distGraph 2).ediam ∧ (G.distGraph 2).ediam ≤ (k + 2 : ℕ)) := by
  rcases ediam_distGraph_two_eq_top_or_le_add_two hk hG with htop | hle
  · exact Or.inl htop
  · exact Or.inr ⟨ceil_half_le_ediam_distGraph_two hG, hle⟩

/-- Full finite-diameter constraint for `G.distGraph 2`: if `G.diam = k ≥ 3`, then either
`(G.distGraph 2).ediam = ⊤` or `(k + 1) / 2 ≤ (G.distGraph 2).diam ≤ k + 2`. -/
theorem ediam_distGraph_two_eq_top_or_diam_mem_Icc {G : SimpleGraph V} {k : ℕ}
    (hk : 3 ≤ k) (hG : G.diam = k) :
    (G.distGraph 2).ediam = ⊤ ∨
      ((k + 1) / 2 ≤ (G.distGraph 2).diam ∧ (G.distGraph 2).diam ≤ k + 2) := by
  have hedG : G.ediam = k := ediam_eq_of_diam_eq (by omega) hG
  rcases ediam_distGraph_two_eq_top_or_le_add_two hk hedG with htop | hle
  · exact Or.inl htop
  · right
    have hfin : (G.distGraph 2).ediam ≠ ⊤ :=
      ne_top_of_le_ne_top (ENat.natCast_ne_top (k + 2)) hle
    refine ⟨ceil_half_le_diam_distGraph_two hedG hfin, ?_⟩
    rw [← natCast_diam_eq_ediam_iff.mpr hfin] at hle
    exact Nat.cast_le.mp hle

/-- Connectivity-dichotomy form of the two-sided diameter interval: if `G.diam = k ≥ 3`, then
either `G.distGraph 2` is disconnected or `(k + 1) / 2 ≤ (G.distGraph 2).diam ≤ k + 2`. -/
theorem not_connected_or_diam_distGraph_two_mem_Icc {G : SimpleGraph V} {k : ℕ}
    (hk : 3 ≤ k) (hG : G.diam = k) :
    ¬ (G.distGraph 2).Connected ∨
      ((k + 1) / 2 ≤ (G.distGraph 2).diam ∧ (G.distGraph 2).diam ≤ k + 2) := by
  have hedG : G.ediam = k := ediam_eq_of_diam_eq (by omega) hG
  by_cases hconn : (G.distGraph 2).Connected
  · right
    have hle := ediam_distGraph_two_le_add_two_of_connected hk hedG hconn
    have hfin : (G.distGraph 2).ediam ≠ ⊤ :=
      ne_top_of_le_ne_top (ENat.natCast_ne_top (k + 2)) hle
    refine ⟨ceil_half_le_diam_distGraph_two hedG hfin, ?_⟩
    rw [← natCast_diam_eq_ediam_iff.mpr hfin] at hle
    exact Nat.cast_le.mp hle
  · exact Or.inl hconn

/-- If `G` has diameter `k ≥ 3`, then either `G.distGraph 2` is disconnected or
`(G.distGraph 2).diam ≤ k + 2`. -/
theorem not_connected_or_diam_distGraph_two_le_add_two {G : SimpleGraph V} {k : ℕ}
    (hk : 3 ≤ k) (hG : G.diam = k) :
    ¬ (G.distGraph 2).Connected ∨ (G.distGraph 2).diam ≤ k + 2 :=
  (not_connected_or_diam_distGraph_two_mem_Icc hk hG).imp_right And.right

end MainDiameterBound

end Papers.arxiv_2501_01575

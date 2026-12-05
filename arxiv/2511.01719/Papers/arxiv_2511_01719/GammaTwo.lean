module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Garrison Koch and Darren Narayan,
"Maximal bipartite graphs with a unique minimum dominating set", arXiv:2511.01719 (v1),
https://arxiv.org/abs/2511.01719v1. Original paper copyright (c) 2025 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Papers.arxiv_2511_01719.Bound
public import PaperLib.Combinatorics.Domination.Unique
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# Exact Bipartite Unique-Domination Edge Bound When $\gamma(G) = 2$

Minimum edge lower bound for finite graphs without isolated vertices or $P_2$ connected
components, the bipartite complement operation and its edge-complementarity identity, and the
complete three-case proof of the sharp upper bound $m(n, 2)$ on the number of edges of a finite
bipartite uniquely dominatable graph with domination number $\gamma(G) = 2$ and order $n \ge 6$
for Garrison Koch and Darren Narayan, *Maximal bipartite graphs with a unique minimum dominating
set* (`arXiv:2511.01719v1`, `PaperDraft.tex`).

## Main declarations

All declarations reside in `namespace Papers.arxiv_2511_01719`:

- **Minimum edges without isolated vertices or $P_2$ components**:
  `exists_adj_ne_of_no_isolated_of_card_supp_ne_two`,
  `card_supp_ne_two_of_forall_adj_exists_ne`,
  `no_P2_component_iff_forall_adj_exists_ne`,
  `three_le_card_supp_of_no_isolated_of_no_P2`,
  `two_mul_card_le_three_mul_edgeSet_ncard_of_no_isolated_of_no_P2`,
  `ceil_two_mul_card_div_three_le_edgeSet_ncard_of_no_isolated_of_no_P2`,
  `two_mul_div_three_add_mod_three_le_edgeSet_ncard_of_no_isolated_of_no_P2`,
  `two_mul_card_le_three_mul_edgeSet_ncard_of_no_isolated_of_adj_ext`,
  `nat_ceil_two_mul_div_three_eq`,
  `nat_ceil_two_mul_card_div_three_le_edgeSet_ncard_of_no_isolated_of_no_P2`,
  `exists_no_isolated_no_P2_edgeSet_ncard_eq_ceil_two_mul_div_three`.
- **Bipartite complement**: `bipartiteComplement`, `bipartiteComplement_def`,
  `bipartiteComplement_adj`, `bipartiteComplementColoring`, `bipartiteComplement_isBipartite`,
  `edgeSet_ncard_add_bipartiteComplement_edgeSet_ncard`.
- **Three-case analysis for $\gamma(G) = 2$**:
  `edgeSet_ncard_le_of_same_color`, `two_mul_sub_two_sub_four_le_bipartiteDomBound_two`,
  `partTwo_condition_one`, `partTwo_condition_two`, `edgeSet_ncard_le_of_adj_opposite_color`,
  `partThree_condition_one`, `edgeSet_ncard_le_of_nonadj_opposite_color`.
- **Main theorem for $\gamma(G) = 2$**:
  `edgeSet_ncard_le_bipartiteDomBound_two`,
  `edgeSet_ncard_le_closed_form_of_dominationNumber_eq_two`.

## Source correspondence

Corresponds to `PaperDraft.tex`, Section 2.2 (`\label{sect:g=2}`,
`ll. 519–677`):
- Lemma 8 (`\label{lma:MinEdgesForest}`, `ll. 521–528`) ->
  `two_mul_card_le_three_mul_edgeSet_ncard_of_no_isolated_of_no_P2`,
  `ceil_two_mul_card_div_three_le_edgeSet_ncard_of_no_isolated_of_no_P2`,
  `nat_ceil_two_mul_card_div_three_le_edgeSet_ncard_of_no_isolated_of_no_P2`,
  `two_mul_div_three_add_mod_three_le_edgeSet_ncard_of_no_isolated_of_no_P2`, tightness
  `exists_no_isolated_no_P2_edgeSet_ncard_eq_ceil_two_mul_div_three`, and the component-vs-vertex
  characterization `no_P2_component_iff_forall_adj_exists_ne`.
- Definition 9 (`\label{def:NonEdges}`, `ll. 530–532`) ->
  `bipartiteComplement`, `bipartiteComplement_adj`, `bipartiteComplement_isBipartite`, and
  `edgeSet_ncard_add_bipartiteComplement_edgeSet_ncard`.
- Main theorem of Section 2.2 (`ll. 582–677`) ->
  Part 1 (`ll. 592–605`): `edgeSet_ncard_le_of_same_color`,
  `two_mul_sub_two_sub_four_le_bipartiteDomBound_two`;
  Part 2 (`ll. 606–646`): `partTwo_condition_one`, `partTwo_condition_two`,
  `edgeSet_ncard_le_of_adj_opposite_color`;
  Part 3 (`ll. 647–676`): `partThree_condition_one`, `edgeSet_ncard_le_of_nonadj_opposite_color`;
  combined in `edgeSet_ncard_le_bipartiteDomBound_two` and
  `edgeSet_ncard_le_closed_form_of_dominationNumber_eq_two`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2511_01719

open SimpleGraph

/-! ### 1. Minimum Edges in Graphs Without Isolated Vertices or $P_2$ Components -/

section MinEdgesNoP2

private lemma two_le_card_supp_of_no_isolated {V : Type*} [Finite V] {G : SimpleGraph V}
    (hnoiso : ∀ v, ∃ u, G.Adj v u) (c : G.ConnectedComponent) : 2 ≤ Nat.card c.supp := by
  let _ : Fintype c.supp := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card]
  obtain ⟨v, hv⟩ := c.nonempty_supp
  obtain ⟨u, hvu⟩ := hnoiso v
  have hu : u ∈ c.supp := c.mem_supp_of_adj_mem_supp hv hvu
  have hne : (⟨v, hv⟩ : c.supp) ≠ ⟨u, hu⟩ := fun h ↦ G.ne_of_adj hvu (congrArg Subtype.val h)
  exact Fintype.one_lt_card_iff.mpr ⟨⟨v, hv⟩, ⟨u, hu⟩, hne⟩

/-- Every connected component of a finite graph without isolated vertices and without $P_2$
components has at least `3` vertices. -/
theorem three_le_card_supp_of_no_isolated_of_no_P2 {V : Type*} [Finite V] {G : SimpleGraph V}
    (hnoiso : ∀ v, ∃ u, G.Adj v u)
    (hnoP2 : ∀ c : G.ConnectedComponent, Nat.card c.supp ≠ 2)
    (c : G.ConnectedComponent) : 3 ≤ Nat.card c.supp := by
  have h2 := two_le_card_supp_of_no_isolated hnoiso c
  have hne2 := hnoP2 c
  omega

/-- If a finite graph has no isolated vertices and no connected component of size `2`, then every
edge extends at one of its endpoints to a third vertex. -/
theorem exists_adj_ne_of_no_isolated_of_card_supp_ne_two {V : Type*} [Finite V]
    {G : SimpleGraph V} (hnoiso : ∀ v, ∃ u, G.Adj v u)
    (hnoP2 : ∀ c : G.ConnectedComponent, Nat.card c.supp ≠ 2)
    {u v : V} (huv : G.Adj u v) :
    ∃ w, (w ≠ v ∧ G.Adj u w) ∨ (w ≠ u ∧ G.Adj v w) := by
  classical
  let _ : Fintype (G.connectedComponentMk u).supp := Fintype.ofFinite _
  let c : G.ConnectedComponent := G.connectedComponentMk u
  have hu : u ∈ c.supp := rfl
  have hv : v ∈ c.supp := c.mem_supp_of_adj_mem_supp hu huv
  have h3 : 3 ≤ Fintype.card c.supp := by
    rw [← Nat.card_eq_fintype_card]
    exact three_le_card_supp_of_no_isolated_of_no_P2 hnoiso hnoP2 c
  have huv_ne : (⟨u, hu⟩ : c.supp) ≠ ⟨v, hv⟩ := fun h ↦ G.ne_of_adj huv (congrArg Subtype.val h)
  have hlt : ({⟨u, hu⟩, ⟨v, hv⟩} : Finset c.supp).card < (Finset.univ : Finset c.supp).card := by
    rw [Finset.card_pair huv_ne, Finset.card_univ]
    omega
  obtain ⟨⟨z, hz⟩, hz_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  simp only [Finset.mem_insert, Finset.mem_singleton, Subtype.mk.injEq, not_or] at hz_not
  obtain ⟨p, hp⟩ := (c.reachable_of_mem_supp hu hz).exists_isPath
  cases p with
  | nil => exact False.elim (hz_not.2.1 rfl)
  | @cons _ x _ hux q =>
    by_cases hxv : x = v
    · subst hxv
      cases q with
      | nil => exact False.elim (hz_not.2.2 rfl)
      | @cons _ y _ hxy r =>
        refine ⟨y, Or.inr ⟨fun hyu ↦ ?_, hxy⟩⟩
        subst hyu
        have hnodup := hp.support_nodup
        simp only [Walk.support_cons, List.nodup_cons, List.mem_cons] at hnodup
        exact hnodup.1 (Or.inr r.start_mem_support)
    · exact ⟨x, Or.inl ⟨hxv, hux⟩⟩

/-- If every edge of a finite graph extends at one of its endpoints to a third vertex, then no
connected component has cardinality `2`. -/
theorem card_supp_ne_two_of_forall_adj_exists_ne {V : Type*} [Finite V] {G : SimpleGraph V}
    (h : ∀ u v, G.Adj u v → ∃ w, (w ≠ v ∧ G.Adj u w) ∨ (w ≠ u ∧ G.Adj v w))
    (c : G.ConnectedComponent) : Nat.card c.supp ≠ 2 := by
  classical
  let _ : Fintype c.supp := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card]
  intro hcard
  have huniv2 : (Finset.univ : Finset c.supp).card = 2 := by
    rw [Finset.card_univ]
    exact hcard
  obtain ⟨a, b, hab_ne, hab_univ⟩ := Finset.card_eq_two.mp huniv2
  have hab_all : ∀ z : c.supp, z = a ∨ z = b := fun z ↦ by
    have hz : z ∈ ({a, b} : Finset c.supp) := hab_univ ▸ Finset.mem_univ z
    simpa [Finset.mem_insert, Finset.mem_singleton] using hz
  have hreach : G.Reachable a.1 b.1 := c.reachable_of_mem_supp a.2 b.2
  obtain ⟨p⟩ := hreach
  generalize ha1 : a.1 = u₀, hb1 : b.1 = v₀ at p
  have hadj_ab : G.Adj a.1 b.1 := by
    cases p with
    | nil => exact False.elim (hab_ne (Subtype.ext (ha1.trans hb1.symm)))
    | @cons _ x _ hax _ =>
      rw [← ha1] at hax
      have hx_mem : x ∈ c.supp := c.mem_supp_of_adj_mem_supp a.2 hax
      rcases hab_all ⟨x, hx_mem⟩ with hxa | hxb
      · exact False.elim (G.ne_of_adj hax (congrArg Subtype.val hxa).symm)
      · have hxb' : x = b.1 := congrArg Subtype.val hxb
        exact hxb' ▸ hax
  obtain ⟨w, hw⟩ := h a.1 b.1 hadj_ab
  rcases hw with ⟨hwv, huw⟩ | ⟨hwu, hvw⟩
  · have hw_mem : w ∈ c.supp := c.mem_supp_of_adj_mem_supp a.2 huw
    rcases hab_all ⟨w, hw_mem⟩ with hwa | hwb
    · exact G.ne_of_adj huw (congrArg Subtype.val hwa).symm
    · exact hwv (congrArg Subtype.val hwb)
  · have hw_mem : w ∈ c.supp := c.mem_supp_of_adj_mem_supp b.2 hvw
    rcases hab_all ⟨w, hw_mem⟩ with hwa | hwb
    · exact hwu (congrArg Subtype.val hwa)
    · exact G.ne_of_adj hvw (congrArg Subtype.val hwb).symm

/-- Equivalence between having no $P_2$ connected components and every edge extending to a third
vertex in a finite graph without isolated vertices. -/
theorem no_P2_component_iff_forall_adj_exists_ne {V : Type*} [Finite V] (G : SimpleGraph V)
    (hnoiso : ∀ v, ∃ u, G.Adj v u) :
    (∀ c : G.ConnectedComponent, Nat.card c.supp ≠ 2) ↔
      (∀ u v, G.Adj u v → ∃ w, (w ≠ v ∧ G.Adj u w) ∨ (w ≠ u ∧ G.Adj v w)) :=
  ⟨fun hnoP2 _ _ huv ↦ exists_adj_ne_of_no_isolated_of_card_supp_ne_two hnoiso hnoP2 huv,
    card_supp_ne_two_of_forall_adj_exists_ne⟩

/-- In a finite graph without isolated vertices or $P_2$ connected components, `2 * |V| ≤ 3 * |E|`.
-/
theorem two_mul_card_le_three_mul_edgeSet_ncard_of_no_isolated_of_no_P2 {V : Type*} [Fintype V]
    {G : SimpleGraph V}
    (hnoiso : ∀ v, ∃ u, G.Adj v u)
    (hnoP2 : ∀ c : G.ConnectedComponent, Nat.card c.supp ≠ 2) :
    2 * Fintype.card V ≤ 3 * G.edgeSet.ncard := by
  let _ : Fintype G.ConnectedComponent := Fintype.ofFinite _
  have hcomp : ∀ c : G.ConnectedComponent,
      2 * c.supp.ncard ≤ 3 * c.toSimpleGraph.edgeSet.ncard := fun c ↦ by
    have hconn := c.connected_toSimpleGraph.card_vert_le_card_edgeSet_add_one
    rw [Nat.card_coe_set_eq] at hconn
    have h3 : 3 ≤ Nat.card c.supp :=
      three_le_card_supp_of_no_isolated_of_no_P2 hnoiso hnoP2 c
    rw [c.ncard_supp]
    have hconn' : Nat.card c.supp ≤ c.toSimpleGraph.edgeSet.ncard + 1 := hconn
    omega
  have hsum_v : ∑ c : G.ConnectedComponent, c.supp.ncard = Fintype.card V := by
    rw [G.sum_connectedComponent_ncard_supp, Nat.card_eq_fintype_card]
  have hsum_e : ∑ c : G.ConnectedComponent, c.toSimpleGraph.edgeSet.ncard = G.edgeSet.ncard :=
    G.sum_connectedComponent_ncard_edgeSet
  calc 2 * Fintype.card V
      = 2 * ∑ c : G.ConnectedComponent, c.supp.ncard := by rw [hsum_v]
    _ = ∑ c : G.ConnectedComponent, 2 * c.supp.ncard := Finset.mul_sum _ _ _
    _ ≤ ∑ c : G.ConnectedComponent, 3 * c.toSimpleGraph.edgeSet.ncard :=
        Finset.sum_le_sum fun c _ ↦ hcomp c
    _ = 3 * ∑ c : G.ConnectedComponent, c.toSimpleGraph.edgeSet.ncard :=
        (Finset.mul_sum _ _ _).symm
    _ = 3 * G.edgeSet.ncard := by rw [hsum_e]

/-- Ceiling form `(2 * n + 2) / 3 ≤ |E|` for a finite graph without isolated vertices or $P_2$
connected components. -/
theorem ceil_two_mul_card_div_three_le_edgeSet_ncard_of_no_isolated_of_no_P2
    {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hnoiso : ∀ v, ∃ u, G.Adj v u)
    (hnoP2 : ∀ c : G.ConnectedComponent, Nat.card c.supp ≠ 2) :
    (2 * Fintype.card V + 2) / 3 ≤ G.edgeSet.ncard := by
  have h := two_mul_card_le_three_mul_edgeSet_ncard_of_no_isolated_of_no_P2 hnoiso hnoP2
  omega

/-- Floor-and-remainder form $2\lfloor n / 3 \rfloor + (n \bmod 3) \le |E|$ for a finite graph
without isolated vertices or $P_2$ connected components. -/
theorem two_mul_div_three_add_mod_three_le_edgeSet_ncard_of_no_isolated_of_no_P2
    {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hnoiso : ∀ v, ∃ u, G.Adj v u)
    (hnoP2 : ∀ c : G.ConnectedComponent, Nat.card c.supp ≠ 2) :
    2 * (Fintype.card V / 3) + Fintype.card V % 3 ≤ G.edgeSet.ncard := by
  have h := two_mul_card_le_three_mul_edgeSet_ncard_of_no_isolated_of_no_P2 hnoiso hnoP2
  omega

/-- Vertex-level corollary: if a finite graph has no isolated vertices and every edge extends at
an endpoint to a third vertex, then `2 * |V| ≤ 3 * |E|`. -/
theorem two_mul_card_le_three_mul_edgeSet_ncard_of_no_isolated_of_adj_ext
    {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hnoiso : ∀ v, ∃ u, G.Adj v u)
    (hadj_ext : ∀ u v, G.Adj u v → ∃ w, (w ≠ v ∧ G.Adj u w) ∨ (w ≠ u ∧ G.Adj v w)) :
    2 * Fintype.card V ≤ 3 * G.edgeSet.ncard :=
  two_mul_card_le_three_mul_edgeSet_ncard_of_no_isolated_of_no_P2 hnoiso
    (card_supp_ne_two_of_forall_adj_exists_ne hadj_ext)

/-- Rational ceiling identity $\lceil 2n / 3 \rceil = \lfloor (2n + 2) / 3 \rfloor$. -/
theorem nat_ceil_two_mul_div_three_eq (n : ℕ) :
    ⌈(2 * (n : ℚ)) / 3⌉₊ = (2 * n + 2) / 3 := by
  apply le_antisymm
  · rw [Nat.ceil_le, div_le_iff₀ (by norm_num)]
    exact_mod_cast (by omega : 2 * n ≤ ((2 * n + 2) / 3) * 3)
  · by_contra h
    have hlt : ⌈(2 * (n : ℚ)) / 3⌉₊ + 1 ≤ (2 * n + 2) / 3 := by omega
    have hceil : (2 * (n : ℚ)) / 3 ≤ (⌈(2 * (n : ℚ)) / 3⌉₊ : ℚ) := Nat.le_ceil _
    rw [div_le_iff₀ (by norm_num)] at hceil
    have hnat : 2 * n ≤ ⌈(2 * (n : ℚ)) / 3⌉₊ * 3 := by exact_mod_cast hceil
    omega

/-- Rational ceiling form $\lceil 2|V| / 3 \rceil \le |E|$ for a finite graph without isolated
vertices or $P_2$ connected components. -/
theorem nat_ceil_two_mul_card_div_three_le_edgeSet_ncard_of_no_isolated_of_no_P2
    {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hnoiso : ∀ v, ∃ u, G.Adj v u)
    (hnoP2 : ∀ c : G.ConnectedComponent, Nat.card c.supp ≠ 2) :
    ⌈(2 * (Fintype.card V : ℚ)) / 3⌉₊ ≤ G.edgeSet.ncard := by
  rw [nat_ceil_two_mul_div_three_eq]
  exact ceil_two_mul_card_div_three_le_edgeSet_ncard_of_no_isolated_of_no_P2 hnoiso hnoP2

private def starForestComp (n : ℕ) (i : Fin n) : ℕ :=
  min (i.val / 3) (n / 3 - 1)

private lemma starForestComp_le_sub_one (n : ℕ) (i : Fin n) :
    starForestComp n i ≤ n / 3 - 1 :=
  Nat.min_le_right _ _

private lemma starForestComp_three_mul_add {n k j : ℕ} (hk : k ≤ n / 3 - 1) (hj : j ≤ 2)
    (h : 3 * k + j < n) :
    starForestComp n ⟨3 * k + j, h⟩ = k := by
  unfold starForestComp
  dsimp
  omega

private def starForestGraph (n : ℕ) : SimpleGraph (Fin n) where
  Adj u v := starForestComp n u = starForestComp n v ∧ u ≠ v ∧
    (u.val = 3 * starForestComp n u ∨ v.val = 3 * starForestComp n v)
  symm.symm _ _ h := ⟨h.1.symm, h.2.1.symm, h.2.2.symm⟩
  loopless.irrefl _ h := h.2.1 rfl

/-- Sharpness of Lemma 8: for every `n ≥ 3`, there exists a graph on `n` vertices without isolated
vertices or $P_2$ connected components having exactly $\lceil 2n / 3 \rceil$ edges. -/
theorem exists_no_isolated_no_P2_edgeSet_ncard_eq_ceil_two_mul_div_three
    {n : ℕ} (hn : 3 ≤ n) :
    ∃ G : SimpleGraph (Fin n),
      (∀ v, ∃ u, G.Adj v u) ∧
      (∀ c : G.ConnectedComponent, Nat.card c.supp ≠ 2) ∧
      G.edgeSet.ncard = ⌈(2 * (n : ℚ)) / 3⌉₊ := by
  classical
  let G := starForestGraph n
  have hcomp_bound : ∀ i : Fin n, 3 * starForestComp n i + 2 < n := by
    intro i
    have := starForestComp_le_sub_one n i
    omega
  refine ⟨G, ?_, ?_, ?_⟩
  · intro v
    by_cases hv : v.val = 3 * starForestComp n v
    · have h1 := hcomp_bound v
      let u : Fin n := ⟨3 * starForestComp n v + 1, by omega⟩
      have hu_comp : starForestComp n u = starForestComp n v :=
        starForestComp_three_mul_add (starForestComp_le_sub_one n v) (by omega) (by omega)
      refine ⟨u, hu_comp.symm, ?_, Or.inl hv⟩
      intro hvu
      have hval := congrArg Fin.val hvu
      dsimp [u] at hval
      omega
    · have h0 := hcomp_bound v
      let u : Fin n := ⟨3 * starForestComp n v + 0, by omega⟩
      have hu_comp : starForestComp n u = starForestComp n v :=
        starForestComp_three_mul_add (starForestComp_le_sub_one n v) (by omega) (by omega)
      refine ⟨u, hu_comp.symm, ?_, Or.inr ?_⟩
      · intro hvu
        have hval := congrArg Fin.val hvu
        dsimp [u] at hval
        omega
      · rw [hu_comp]
        rfl
  · intro c
    let _ : Fintype c.supp := Fintype.ofFinite _
    rw [Nat.card_eq_fintype_card]
    obtain ⟨v, hv⟩ := c.nonempty_supp
    have h0 := hcomp_bound v
    have hk_le : starForestComp n v ≤ n / 3 - 1 := starForestComp_le_sub_one n v
    let k := starForestComp n v
    let x₀ : Fin n := ⟨3 * k + 0, by omega⟩
    let x₁ : Fin n := ⟨3 * k + 1, by omega⟩
    let x₂ : Fin n := ⟨3 * k + 2, by omega⟩
    have hx₀_comp : starForestComp n x₀ = k :=
      starForestComp_three_mul_add hk_le (by omega) (by omega)
    have hx₁_comp : starForestComp n x₁ = k :=
      starForestComp_three_mul_add hk_le (by omega) (by omega)
    have hx₂_comp : starForestComp n x₂ = k :=
      starForestComp_three_mul_add hk_le (by omega) (by omega)
    have h01_ne : x₀ ≠ x₁ := by intro h; have := congrArg Fin.val h; dsimp [x₀, x₁] at this; omega
    have h02_ne : x₀ ≠ x₂ := by intro h; have := congrArg Fin.val h; dsimp [x₀, x₂] at this; omega
    have h12_ne : x₁ ≠ x₂ := by intro h; have := congrArg Fin.val h; dsimp [x₁, x₂] at this; omega
    have hx₀_val : x₀.val = 3 * starForestComp n x₀ := by
      rw [hx₀_comp]
      rfl
    have hadj01 : G.Adj x₀ x₁ := ⟨hx₀_comp.trans hx₁_comp.symm, h01_ne, Or.inl hx₀_val⟩
    have hadj02 : G.Adj x₀ x₂ := ⟨hx₀_comp.trans hx₂_comp.symm, h02_ne, Or.inl hx₀_val⟩
    have hx₀_mem : x₀ ∈ c.supp := by
      by_cases hv0 : v = x₀
      · exact hv0 ▸ hv
      · have hadj_v0 : G.Adj v x₀ := ⟨hx₀_comp.symm, hv0, Or.inr hx₀_val⟩
        exact c.mem_supp_of_adj_mem_supp hv hadj_v0
    have hx₁_mem : x₁ ∈ c.supp := c.mem_supp_of_adj_mem_supp hx₀_mem hadj01
    have hx₂_mem : x₂ ∈ c.supp := c.mem_supp_of_adj_mem_supp hx₀_mem hadj02
    let s : Finset c.supp := {⟨x₀, hx₀_mem⟩, ⟨x₁, hx₁_mem⟩, ⟨x₂, hx₂_mem⟩}
    have hs_card : s.card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [h12_ne]
      · simp [h01_ne, h02_ne]
    have hle : 3 ≤ Fintype.card c.supp := by
      rw [← hs_card]
      exact Finset.card_le_univ s
    omega
  · let centers : Finset (Fin n) :=
      Finset.univ.filter fun v : Fin n ↦ v.val = 3 * starForestComp n v
    let noncenters : Finset (Fin n) :=
      Finset.univ.filter fun v : Fin n ↦ v.val ≠ 3 * starForestComp n v
    have hbip : G.IsBipartiteWith (noncenters : Set (Fin n)) (centers : Set (Fin n)) := by
      refine ⟨?_, ?_⟩
      · rw [Set.disjoint_left]
        intro v hv1 hv2
        simp only [noncenters, centers, Finset.coe_filter, Finset.mem_univ, true_and,
          Set.mem_ofPred_eq] at hv1 hv2
        exact hv1 hv2
      · intro u v huv
        simp only [noncenters, centers, Finset.coe_filter, Finset.mem_univ, true_and,
          Set.mem_ofPred_eq]
        rcases huv.2.2 with hu | hv
        · refine Or.inr ⟨hu, fun hv ↦ huv.2.1 (Fin.ext ?_)⟩
          rw [hu, hv, huv.1]
        · refine Or.inl ⟨fun hu ↦ huv.2.1 (Fin.ext ?_), hv⟩
          rw [hu, hv, huv.1]
    have hdeg_one : ∀ v ∈ noncenters, G.degree v = 1 := by
      intro v hv
      have hv_ne : v.val ≠ 3 * starForestComp n v := (Finset.mem_filter.mp hv).2
      have h0 := hcomp_bound v
      let u₀ : Fin n := ⟨3 * starForestComp n v + 0, by omega⟩
      have hu₀_comp : starForestComp n u₀ = starForestComp n v :=
        starForestComp_three_mul_add (starForestComp_le_sub_one n v) (by omega) (by omega)
      rw [← card_neighborFinset_eq_degree]
      have hnb : G.neighborFinset v = {u₀} := by
        ext u
        simp only [mem_neighborFinset, Finset.mem_singleton]
        refine ⟨fun hvu ↦ ?_, fun hu ↦ ?_⟩
        · rcases hvu.2.2 with hvc | huc
          · exact False.elim (hv_ne hvc)
          · apply Fin.ext
            dsimp [u₀]
            rw [huc, hvu.1]
        · subst hu
          refine ⟨hu₀_comp.symm, fun hvu₀ ↦ hv_ne ?_, Or.inr ?_⟩
          · have hval := congrArg Fin.val hvu₀
            dsimp [u₀] at hval
            omega
          · rw [hu₀_comp]
            rfl
      rw [hnb, Finset.card_singleton]
    have hcenters_card : centers.card = n / 3 := by
      rw [← Finset.card_range (n / 3)]
      refine Finset.card_bij (fun (v : Fin n) (_ : v ∈ centers) ↦ starForestComp n v) ?_ ?_ ?_
      · intro v _
        have := starForestComp_le_sub_one n v
        exact Finset.mem_range.mpr (by omega)
      · intro v₁ hv₁ v₂ hv₂ hcomp_eq
        simp only [centers, Finset.mem_filter, Finset.mem_univ, true_and] at hv₁ hv₂
        exact Fin.ext (hv₁.trans ((congrArg (3 * ·) hcomp_eq).trans hv₂.symm))
      · intro k hk
        rw [Finset.mem_range] at hk
        let v : Fin n := ⟨3 * k + 0, by omega⟩
        have hv_comp : starForestComp n v = k :=
          starForestComp_three_mul_add (by omega) (by omega) (by omega)
        refine ⟨v, ?_, hv_comp⟩
        simp only [centers, Finset.mem_filter, Finset.mem_univ, true_and]
        rw [hv_comp]
        rfl
    have hpart : centers.card + noncenters.card = n := by
      have hunion : centers ∪ noncenters = Finset.univ := by
        ext v
        simp only [centers, noncenters, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
          true_and, iff_true]
        exact em _
      have hdisj : Disjoint centers noncenters :=
        Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
    have hedges : G.edgeSet.ncard = (2 * n + 2) / 3 := by
      rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card, ← edgeFinset_card,
        ← isBipartiteWith_sum_degrees_eq_card_edges hbip, Finset.sum_congr rfl hdeg_one,
        Finset.sum_const, smul_eq_mul, mul_one]
      omega
    rw [hedges, nat_ceil_two_mul_div_three_eq]

end MinEdgesNoP2

/-! ### 2. Bipartite Complement -/

section BipartiteComplement

/-- The **bipartite complement** $\mathbf{BC}(G)$ of a graph `G` with respect to a 2-coloring
`c : G.Coloring (Fin 2)`: two vertices are adjacent iff they receive distinct colors under `c` and
are non-adjacent in `G`. -/
def bipartiteComplement {V : Type*} (G : SimpleGraph V) (c : G.Coloring (Fin 2)) :
    SimpleGraph V where
  Adj u v := c u ≠ c v ∧ ¬ G.Adj u v
  symm.symm _ _ h := ⟨h.1.symm, fun hadj ↦ h.2 hadj.symm⟩
  loopless.irrefl _ h := h.1 rfl

lemma bipartiteComplement_def {V : Type*} (G : SimpleGraph V) (c : G.Coloring (Fin 2)) :
    bipartiteComplement G c =
      { Adj := fun u v ↦ c u ≠ c v ∧ ¬ G.Adj u v
        symm.symm := fun _ _ h ↦ ⟨h.1.symm, fun hadj ↦ h.2 hadj.symm⟩
        loopless.irrefl := fun _ h ↦ h.1 rfl } := rfl

@[simp, grind =]
lemma bipartiteComplement_adj {V : Type*} (G : SimpleGraph V) (c : G.Coloring (Fin 2))
    (u v : V) : (bipartiteComplement G c).Adj u v ↔ c u ≠ c v ∧ ¬ G.Adj u v := Iff.rfl

/-- The 2-coloring `c` remains a proper 2-coloring of `bipartiteComplement G c`. -/
def bipartiteComplementColoring {V : Type*} (G : SimpleGraph V) (c : G.Coloring (Fin 2)) :
    (bipartiteComplement G c).Coloring (Fin 2) :=
  Coloring.mk c fun hadj ↦ hadj.1

/-- The bipartite complement of any 2-colored graph is bipartite. -/
theorem bipartiteComplement_isBipartite {V : Type*} (G : SimpleGraph V)
    (c : G.Coloring (Fin 2)) : (bipartiteComplement G c).IsBipartite :=
  ⟨bipartiteComplementColoring G c⟩

private lemma finTwo_eq_zero_or_one (a : Fin 2) : a = 0 ∨ a = 1 := by
  fin_cases a <;> simp

private lemma isBipartiteWith_color_classes {V : Type*} [Fintype V] (G : SimpleGraph V)
    (c : G.Coloring (Fin 2)) :
    G.IsBipartiteWith
      ((Finset.univ.filter fun v : V ↦ c v = 0 : Finset V) : Set V)
      ((Finset.univ.filter fun v : V ↦ c v = 1 : Finset V) : Set V) where
  disjoint := by
    rw [Set.disjoint_left]
    intro v hv0 hv1
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hv0 hv1
    omega
  mem_of_adj v w hvw := by
    have hne := c.valid hvw
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
    rcases finTwo_eq_zero_or_one (c v) with hcv | hcv <;>
      rcases finTwo_eq_zero_or_one (c w) with hcw | hcw <;> simp_all

/-- Edge-complementarity identity: the numbers of edges of `G` and `bipartiteComplement G c` sum
to the product of the sizes of the two color classes. -/
theorem edgeSet_ncard_add_bipartiteComplement_edgeSet_ncard {V : Type*} [Fintype V]
    (G : SimpleGraph V) (c : G.Coloring (Fin 2)) :
    G.edgeSet.ncard + (bipartiteComplement G c).edgeSet.ncard =
      Fintype.card {v : V // c v = 0} * Fintype.card {v : V // c v = 1} := by
  classical
  let s : Finset V := Finset.univ.filter fun v : V ↦ c v = 0
  let t : Finset V := Finset.univ.filter fun v : V ↦ c v = 1
  have hG_bip : G.IsBipartiteWith (s : Set V) (t : Set V) := isBipartiteWith_color_classes G c
  have hBC_bip : (bipartiteComplement G c).IsBipartiteWith (s : Set V) (t : Set V) :=
    isBipartiteWith_color_classes (bipartiteComplement G c) (bipartiteComplementColoring G c)
  have hG_edges : G.edgeSet.ncard = ∑ v ∈ s, G.degree v := by
    rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card, ← edgeFinset_card,
      ← isBipartiteWith_sum_degrees_eq_card_edges hG_bip]
  have hBC_edges :
      (bipartiteComplement G c).edgeSet.ncard = ∑ v ∈ s, (bipartiteComplement G c).degree v := by
    rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card, ← edgeFinset_card,
      ← isBipartiteWith_sum_degrees_eq_card_edges hBC_bip]
  have hdeg_sum : ∀ v ∈ s, G.degree v + (bipartiteComplement G c).degree v = t.card := by
    intro v hv
    have hv0 : c v = 0 := (Finset.mem_filter.mp hv).2
    rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree,
      isBipartiteWith_neighborFinset hG_bip hv, isBipartiteWith_neighborFinset hBC_bip hv]
    have hfilter : t.filter (fun w ↦ (bipartiteComplement G c).Adj v w) =
        t \ t.filter (fun w ↦ G.Adj v w) := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_sdiff, bipartiteComplement_adj, hv0, t]
      refine ⟨fun ⟨hw, _, hnot⟩ ↦ ⟨hw, fun ⟨_, hadj⟩ ↦ hnot hadj⟩,
        fun ⟨hw, hnot⟩ ↦ ⟨hw, ?_, fun hadj ↦ hnot ⟨hw, hadj⟩⟩⟩
      have hw1 : c w = 1 := hw.2
      omega
    rw [hfilter, add_comm]
    exact Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ t)
  have hs_card : s.card = Fintype.card {v : V // c v = 0} := (Fintype.card_subtype _).symm
  have ht_card : t.card = Fintype.card {v : V // c v = 1} := (Fintype.card_subtype _).symm
  rw [hG_edges, hBC_edges, ← Finset.sum_add_distrib, Finset.sum_congr rfl hdeg_sum,
    Finset.sum_const, smul_eq_mul, hs_card, ht_card]

end BipartiteComplement

/-! ### 3. Three-Case Structural Analysis for $\gamma(G) = 2$ -/

section GammaTwoCases

private lemma finset_eq_pair_of_card_two {V : Type*} [DecidableEq V] {D : Finset V}
    (hcard : D.card = 2) {x y : V} (hx : x ∈ D) (hy : y ∈ D) (hxy : x ≠ y) :
    D = {x, y} := by
  refine (Finset.eq_of_subset_of_card_le (fun z hz ↦ ?_) (by rw [Finset.card_pair hxy, hcard])).symm
  simp only [Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz with rfl | rfl
  · exact hx
  · exact hy

private lemma bipartite_edgeSet_ncard_eq_sum_color_zero {V : Type*} [Fintype V]
    (G : SimpleGraph V) (c : G.Coloring (Fin 2)) [DecidableRel G.Adj] :
    G.edgeSet.ncard = ∑ v ∈ Finset.univ.filter (fun v : V ↦ c v = 0), G.degree v := by
  have hbip := isBipartiteWith_color_classes G c
  rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card, ← edgeFinset_card,
    ← isBipartiteWith_sum_degrees_eq_card_edges hbip]

private lemma bipartite_edgeSet_ncard_eq_sum_color_one {V : Type*} [Fintype V]
    (G : SimpleGraph V) (c : G.Coloring (Fin 2)) [DecidableRel G.Adj] :
    G.edgeSet.ncard = ∑ v ∈ Finset.univ.filter (fun v : V ↦ c v = 1), G.degree v := by
  have hbip := isBipartiteWith_color_classes G c
  rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card, ← edgeFinset_card,
    ← isBipartiteWith_sum_degrees_eq_card_edges' hbip]

private lemma color_class_zero_add_one {V : Type*} [Fintype V] {G : SimpleGraph V}
    (c : G.Coloring (Fin 2)) :
    (Finset.univ.filter (fun v : V ↦ c v = 0)).card +
      (Finset.univ.filter (fun v : V ↦ c v = 1)).card = Fintype.card V := by
  classical
  have hcompl : (Finset.univ.filter (fun v : V ↦ c v = 1)) =
      Finset.univ \ (Finset.univ.filter (fun v : V ↦ c v = 0)) := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and]
    rcases finTwo_eq_zero_or_one (c v) with hcv | hcv <;> simp [hcv]
  rw [hcompl, add_comm]
  exact Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)

/-! #### Part 1: Dominators `x` and `y` in the same partite set -/

/-- **Part 1 bound**: if `D` is a 2-element unique minimum dominating set of a finite 2-colored
graph `G` without isolated vertices and its two vertices `x, y ∈ D` receive the same color, then
`G.edgeSet.ncard ≤ 2 * (Fintype.card V - 2) - 4`. -/
theorem edgeSet_ncard_le_of_same_color {V : Type*} [Fintype V] {G : SimpleGraph V}
    (c : G.Coloring (Fin 2)) (hnoiso : ∀ v, ∃ u, G.Adj v u)
    {D : Finset V} (hD : G.IsUniqueMinDominatingSet D) (hDcard : D.card = 2)
    {x y : V} (hx : x ∈ D) (hy : y ∈ D) (hxy : x ≠ y) (hcol : c x = c y) :
    G.edgeSet.ncard ≤ 2 * (Fintype.card V - 2) - 4 := by
  classical
  have hDeq : D = {x, y} := finset_eq_pair_of_card_two hDcard hx hy hxy
  subst hDeq
  let A : Finset V := Finset.univ.filter fun v : V ↦ c v = c x
  let B : Finset V := Finset.univ.filter fun v : V ↦ c v ≠ c x
  have hAB_bip : G.IsBipartiteWith (A : Set V) (B : Set V) := by
    refine ⟨?_, fun v w hvw ↦ ?_⟩
    · rw [Set.disjoint_left]
      intro v hvA hvB
      simp only [A, B, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hvA hvB
      exact hvB hvA
    · have hne := c.valid hvw
      simp only [A, B, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
      by_cases hcv : c v = c x
      · exact Or.inl ⟨hcv, fun hcw ↦ hne (hcv.trans hcw.symm)⟩
      · have hcw : c w = c x := by
          rcases finTwo_eq_zero_or_one (c v) with h1 | h1 <;>
            rcases finTwo_eq_zero_or_one (c w) with h2 | h2 <;>
            rcases finTwo_eq_zero_or_one (c x) with h3 | h3 <;> simp_all
        exact Or.inr ⟨hcv, hcw⟩
  have hA_eq : A = {x, y} := by
    ext v
    simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    refine ⟨fun hv ↦ ?_, fun hv ↦ hv.elim (fun h ↦ h ▸ rfl) (fun h ↦ h ▸ hcol.symm)⟩
    by_contra hnot
    push Not at hnot
    have hv_not_D : v ∉ (({x, y} : Finset V) : Set V) := by simp [hnot.1, hnot.2]
    obtain ⟨w, hwD, hvw⟩ := hD.isMinDominatingSet.isDominatingSet v hv_not_D
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hwD
    have hne := c.valid hvw
    rcases hwD with rfl | rfl
    · exact hne hv
    · exact hne (hv.trans hcol)
  have hB_eq : B = Finset.univ \ A := by ext v; simp [A, B]
  have hAB_sum : A.card + B.card = Fintype.card V := by
    rw [hB_eq, add_comm]
    exact Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)
  have hA_card : A.card = 2 := by rw [hA_eq, Finset.card_pair hxy]
  have hB_card : B.card = Fintype.card V - 2 := by omega
  have hG_edges : G.edgeSet.ncard = G.degree x + G.degree y := by
    rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card, ← edgeFinset_card,
      ← isBipartiteWith_sum_degrees_eq_card_edges hAB_bip, hA_eq, Finset.sum_pair hxy]
  have hxA : x ∈ A := by simp [A]
  have hyA : y ∈ A := by simp [A, hcol]
  have hx_bound : G.degree x + 2 ≤ B.card := by
    have hsub_nx : G.neighborFinset x ⊆ B := isBipartiteWith_neighborFinset_subset hAB_bip hxA
    have hsub_epn : G.extPrivateNeighborFinset y {x, y} ⊆ B := by
      intro u hu
      have hu_spec := (G.mem_extPrivateNeighborFinset y {x, y} u).mp hu
      simp only [B, Finset.mem_filter, Finset.mem_univ, true_and]
      intro hcu
      exact c.valid hu_spec.2.1.symm (hcu.trans hcol)
    have hdisj : Disjoint (G.neighborFinset x) (G.extPrivateNeighborFinset y {x, y}) := by
      rw [Finset.disjoint_left]
      intro u hux huy
      have hu_spec := (G.mem_extPrivateNeighborFinset y {x, y} u).mp huy
      have hux' : G.Adj x u := (mem_neighborFinset G x u).mp hux
      exact hu_spec.2.2 x (Finset.mem_insert_self x {y}) hxy hux'
    have hunion : G.neighborFinset x ∪ G.extPrivateNeighborFinset y {x, y} ⊆ B :=
      Finset.union_subset hsub_nx hsub_epn
    have hcard_le := Finset.card_le_card hunion
    rw [Finset.card_union_of_disjoint hdisj, card_neighborFinset_eq_degree] at hcard_le
    have hepn2 := two_le_card_extPrivateNeighborFinset_of_isUniqueMinDominatingSet hnoiso hD
      (Finset.mem_insert_of_mem (Finset.mem_singleton_self y))
    omega
  have hy_bound : G.degree y + 2 ≤ B.card := by
    have hsub_ny : G.neighborFinset y ⊆ B := isBipartiteWith_neighborFinset_subset hAB_bip hyA
    have hsub_epn : G.extPrivateNeighborFinset x {x, y} ⊆ B := by
      intro u hu
      have hu_spec := (G.mem_extPrivateNeighborFinset x {x, y} u).mp hu
      simp only [B, Finset.mem_filter, Finset.mem_univ, true_and]
      intro hcu
      exact c.valid hu_spec.2.1.symm hcu
    have hdisj : Disjoint (G.neighborFinset y) (G.extPrivateNeighborFinset x {x, y}) := by
      rw [Finset.disjoint_left]
      intro u huy hux
      have hu_spec := (G.mem_extPrivateNeighborFinset x {x, y} u).mp hux
      have huy' : G.Adj y u := (mem_neighborFinset G y u).mp huy
      exact hu_spec.2.2 y (Finset.mem_insert_of_mem (Finset.mem_singleton_self y)) hxy.symm huy'
    have hunion : G.neighborFinset y ∪ G.extPrivateNeighborFinset x {x, y} ⊆ B :=
      Finset.union_subset hsub_ny hsub_epn
    have hcard_le := Finset.card_le_card hunion
    rw [Finset.card_union_of_disjoint hdisj, card_neighborFinset_eq_degree] at hcard_le
    have hepn2 := two_le_card_extPrivateNeighborFinset_of_isUniqueMinDominatingSet hnoiso hD
      (Finset.mem_insert_self x {y})
    omega
  omega

/-- Arithmetic inequality `2 * (n - 2) - 4 ≤ bipartiteDomBound n 2` for `6 ≤ n` (completing the
square `(n - 5)^2 + 7 ≥ 0` for even `n` and `(n - 5)^2 + 8 ≥ 0` for odd `n`). -/
theorem two_mul_sub_two_sub_four_le_bipartiteDomBound_two {n : ℕ} (hn : 6 ≤ n) :
    2 * (n - 2) - 4 ≤ bipartiteDomBound n 2 := by
  rw [bipartiteDomBound_two_eq hn]
  split_ifs with he
  · have hdvd := four_dvd_mul_sub_two_of_even he
    rcases he with ⟨k, rfl⟩
    have hk : 3 ≤ k := by omega
    have hsub1 : k + k - 2 = 2 * k - 2 := by omega
    have hsub2 : 2 * (2 * k - 2) - 4 = 4 * k - 8 := by omega
    rw [hsub1] at hdvd
    rw [hsub1, hsub2]
    have hquad : 4 * (4 * k - 8) ≤ (k + k) * (2 * k - 2) := by
      zify [show 8 ≤ 4 * k by omega, show 2 ≤ 2 * k by omega]
      nlinarith
    omega
  · have hodd := Nat.not_even_iff_odd.mp he
    have hdvd := four_dvd_sub_one_sq_of_odd hodd
    rcases hodd with ⟨k, rfl⟩
    have hk : 3 ≤ k := by omega
    have hsub1 : 2 * (2 * k + 1 - 2) - 4 = 4 * k - 6 := by omega
    have hsub2 : 2 * k + 1 - 1 = 2 * k := by omega
    rw [hsub2] at hdvd
    rw [hsub1, hsub2]
    have hquad : 4 * (4 * k - 6) ≤ (2 * k) ^ 2 := by
      zify [show 6 ≤ 4 * k by omega]
      nlinarith
    omega

/-! #### Part 2: Dominators `x` and `y` adjacent in opposite partite sets -/

private lemma adj_x_of_mem_color_one_ne {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (c : G.Coloring (Fin 2)) {x y : V} (hcx : c x = 0) (hcy : c y = 1)
    (hD : G.IsUniqueMinDominatingSet {x, y}) {b : V} (hcb : c b = 1) (hby : b ≠ y) :
    G.Adj x b := by
  have hb_not_D : b ∉ (({x, y} : Finset V) : Set V) := by
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff, not_or]
    exact ⟨fun hbx ↦ by rw [hbx, hcx] at hcb; omega, hby⟩
  obtain ⟨w, hwD, hbw⟩ := hD.isMinDominatingSet.isDominatingSet b hb_not_D
  simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
    Set.mem_singleton_iff] at hwD
  rcases hwD with rfl | rfl
  · exact hbw.symm
  · exact False.elim (c.valid hbw (hcb.trans hcy.symm))

private lemma adj_y_of_mem_color_zero_ne {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (c : G.Coloring (Fin 2)) {x y : V} (hcx : c x = 0) (hcy : c y = 1)
    (hD : G.IsUniqueMinDominatingSet {x, y}) {a : V} (hca : c a = 0) (hax : a ≠ x) :
    G.Adj y a := by
  have ha_not_D : a ∉ (({x, y} : Finset V) : Set V) := by
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff, not_or]
    exact ⟨hax, fun hay ↦ by rw [hay, hcy] at hca; omega⟩
  obtain ⟨w, hwD, haw⟩ := hD.isMinDominatingSet.isDominatingSet a ha_not_D
  simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
    Set.mem_singleton_iff] at hwD
  rcases hwD with rfl | rfl
  · exact False.elim (c.valid haw (hca.trans hcx.symm))
  · exact haw.symm

/-- **Part 2, Condition 1**: when `D` is a 2-element unique minimum dominating set with
`x, y ∈ D`, `c x = 0`, `c y = 1`, and `G.Adj x y`, every vertex in `Y = {v | c v = 0} \ {x}` has a
non-neighbor in `X = {v | c v = 1} \ {y}` and vice versa. -/
theorem partTwo_condition_one {V : Type*} [Fintype V] {G : SimpleGraph V}
    (c : G.Coloring (Fin 2)) {D : Finset V} (hD : G.IsUniqueMinDominatingSet D)
    (hDcard : D.card = 2) {x y : V} (hx : x ∈ D) (hy : y ∈ D)
    (hcx : c x = 0) (hcy : c y = 1) (hadj : G.Adj x y) :
    (∀ a : V, c a = 0 → a ≠ x → ∃ b : V, c b = 1 ∧ b ≠ y ∧ ¬ G.Adj a b) ∧
      (∀ b : V, c b = 1 → b ≠ y → ∃ a : V, c a = 0 ∧ a ≠ x ∧ ¬ G.Adj a b) := by
  classical
  have hxy : x ≠ y := fun h ↦ by rw [h, hcy] at hcx; omega
  have hDeq : D = {x, y} := finset_eq_pair_of_card_two hDcard hx hy hxy
  subst hDeq
  have hdom2 : G.dominationNumber = 2 := by
    rw [← hD.isMinDominatingSet.card_eq, Finset.card_pair hxy]
  refine ⟨fun a hca hax ↦ ?_, fun b hcb hby ↦ ?_⟩
  · by_contra hall
    push Not at hall
    have hya : y ≠ a := fun h ↦ by rw [← h, hcy] at hca; omega
    have hdom_ya : G.IsDominatingSet (({y, a} : Finset V) : Set V) := by
      intro v hv
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff, not_or] at hv
      rcases finTwo_eq_zero_or_one (c v) with hcv | hcv
      · by_cases hvx : v = x
        · subst hvx
          exact ⟨y, Finset.mem_insert_self y {a}, hadj⟩
        · exact ⟨y, Finset.mem_insert_self y {a},
            (adj_y_of_mem_color_zero_ne c hcx hcy hD hcv hvx).symm⟩
      · exact ⟨a, Finset.mem_insert_of_mem (Finset.mem_singleton_self a),
          (hall v hcv hv.1).symm⟩
    have hcard_ya : ({y, a} : Finset V).card = G.dominationNumber := by
      rw [Finset.card_pair hya, hdom2]
    have heq := hD.unique ⟨hdom_ya, hcard_ya⟩
    have ha_in : a ∈ ({x, y} : Finset V) :=
      heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self a)
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha_in
    rcases ha_in with rfl | rfl
    · exact hax rfl
    · exact hya rfl
  · by_contra hall
    push Not at hall
    have hxb : x ≠ b := fun h ↦ by rw [← h, hcx] at hcb; omega
    have hdom_xb : G.IsDominatingSet (({x, b} : Finset V) : Set V) := by
      intro v hv
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff, not_or] at hv
      rcases finTwo_eq_zero_or_one (c v) with hcv | hcv
      · exact ⟨b, Finset.mem_insert_of_mem (Finset.mem_singleton_self b), hall v hcv hv.1⟩
      · by_cases hvy : v = y
        · subst hvy
          exact ⟨x, Finset.mem_insert_self x {b}, hadj.symm⟩
        · exact ⟨x, Finset.mem_insert_self x {b},
            (adj_x_of_mem_color_one_ne c hcx hcy hD hcv hvy).symm⟩
    have hcard_xb : ({x, b} : Finset V).card = G.dominationNumber := by
      rw [Finset.card_pair hxb, hdom2]
    have heq := hD.unique ⟨hdom_xb, hcard_xb⟩
    have hb_in : b ∈ ({x, y} : Finset V) :=
      heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hb_in
    rcases hb_in with rfl | rfl
    · exact hxb rfl
    · exact hby rfl

/-- **Part 2, Condition 2**: when `D` is a 2-element unique minimum dominating set with
`x, y ∈ D`, `c x = 0`, `c y = 1`, for every non-edge between `a ∈ Y` and `b ∈ X` there exists
either a distinct `a' ∈ Y` non-adjacent to `b` or a distinct `b' ∈ X` non-adjacent to `a`. -/
theorem partTwo_condition_two {V : Type*} [Fintype V] {G : SimpleGraph V}
    (c : G.Coloring (Fin 2)) {D : Finset V} (hD : G.IsUniqueMinDominatingSet D)
    (hDcard : D.card = 2) {x y : V} (hx : x ∈ D) (hy : y ∈ D)
    (hcx : c x = 0) (hcy : c y = 1)
    {a b : V} (hca : c a = 0) (hax : a ≠ x) (hcb : c b = 1) (hby : b ≠ y) :
    (∃ a' : V, c a' = 0 ∧ a' ≠ x ∧ a' ≠ a ∧ ¬ G.Adj a' b) ∨
      (∃ b' : V, c b' = 1 ∧ b' ≠ y ∧ b' ≠ b ∧ ¬ G.Adj a b') := by
  classical
  have hxy : x ≠ y := fun h ↦ by rw [h, hcy] at hcx; omega
  have hDeq : D = {x, y} := finset_eq_pair_of_card_two hDcard hx hy hxy
  subst hDeq
  have hab : a ≠ b := fun h ↦ by rw [h, hcb] at hca; omega
  have hdom2 : G.dominationNumber = 2 := by
    rw [← hD.isMinDominatingSet.card_eq, Finset.card_pair hxy]
  by_contra hnot
  push Not at hnot
  obtain ⟨hall_a, hall_b⟩ := hnot
  have hdom_ab : G.IsDominatingSet (({a, b} : Finset V) : Set V) := by
    intro v hv
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff, not_or] at hv
    rcases finTwo_eq_zero_or_one (c v) with hcv | hcv
    · by_cases hvx : v = x
      · subst hvx
        exact ⟨b, Finset.mem_insert_of_mem (Finset.mem_singleton_self b),
          adj_x_of_mem_color_one_ne c hcx hcy hD hcb hby⟩
      · exact ⟨b, Finset.mem_insert_of_mem (Finset.mem_singleton_self b),
          hall_a v hcv hvx hv.1⟩
    · by_cases hvy : v = y
      · subst hvy
        exact ⟨a, Finset.mem_insert_self a {b},
          adj_y_of_mem_color_zero_ne c hcx hcy hD hca hax⟩
      · exact ⟨a, Finset.mem_insert_self a {b},
          (hall_b v hcv hvy hv.2).symm⟩
  have hcard_ab : ({a, b} : Finset V).card = G.dominationNumber := by
    rw [Finset.card_pair hab, hdom2]
  have heq := hD.unique ⟨hdom_ab, hcard_ab⟩
  have ha_in : a ∈ ({x, y} : Finset V) := heq ▸ Finset.mem_insert_self a {b}
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha_in
  rcases ha_in with rfl | rfl
  · exact hax rfl
  · rw [hcy] at hca; omega

private lemma four_mul_odd_sum_le_sq {a b s : ℤ} (hsum : a + b = 2 * s + 1) :
    4 * (a * b) + 1 ≤ (2 * s + 1) ^ 2 := by
  have hb : b = 2 * s + 1 - a := by linarith
  have hid : (2 * s + 1) ^ 2 - 4 * (a * b) = 4 * ((a - s) * (a - s - 1)) + 1 := by
    rw [hb]; ring
  have hprod : 0 ≤ (a - s) * (a - s - 1) := by
    by_cases h : a - s ≤ 0 <;> nlinarith
  linarith

private lemma adj_opposite_color_arith {n m xCard yCard : ℕ} (hn : 6 ≤ n)
    (hxy_sum : xCard + yCard = n - 2)
    (h3m : 3 * m ≤ 3 * (yCard * xCard) + n + 1) :
    m ≤ bipartiteDomBound n 2 := by
  rw [bipartiteDomBound_two_eq hn]
  split_ifs with he
  · have hdvd := four_dvd_mul_sub_two_of_even he
    rcases he with ⟨k, rfl⟩
    have hk : 3 ≤ k := by omega
    have hsub1 : k + k - 2 = 2 * k - 2 := by omega
    rw [hsub1] at hdvd hxy_sum ⊢
    have hamgm : 4 * (yCard * xCard) ≤ (2 * k - 2) ^ 2 := by
      zify [show 2 ≤ 2 * k by omega] at hxy_sum ⊢
      nlinarith [sq_nonneg ((yCard : ℤ) - xCard)]
    have h12 : 12 * m ≤ 3 * (2 * k - 2) ^ 2 + 4 * (k + k) + 4 := by omega
    have hfinal : 12 * m + 2 * (k + k) ≤ 3 * ((k + k) * (2 * k - 2)) + 16 := by
      zify [show 2 ≤ 2 * k by omega] at h12 ⊢
      nlinarith
    omega
  · have hodd := Nat.not_even_iff_odd.mp he
    have hdvd := four_dvd_sub_one_sq_of_odd hodd
    rcases hodd with ⟨k, rfl⟩
    have hk : 3 ≤ k := by omega
    have hsub1 : 2 * k + 1 - 2 = 2 * k - 1 := by omega
    have hsub2 : 2 * k + 1 - 1 = 2 * k := by omega
    rw [hsub1] at hxy_sum
    rw [hsub2] at hdvd ⊢
    have hamgm : 4 * (yCard * xCard) + 1 ≤ (2 * k - 1) ^ 2 := by
      zify [show 1 ≤ 2 * k by omega] at hxy_sum ⊢
      have hsum' : (yCard : ℤ) + xCard = 2 * ((k : ℤ) - 1) + 1 := by linarith
      have hle := four_mul_odd_sum_le_sq hsum'
      linarith
    have h12 : 12 * m ≤ 3 * (2 * k - 1) ^ 2 + 4 * (2 * k + 1) + 1 := by omega
    have hfinal : 12 * m + 2 * (2 * k + 1) ≤ 3 * ((2 * k) ^ 2) + 10 := by
      zify [show 1 ≤ 2 * k by omega] at h12 ⊢
      nlinarith
    omega

/-- **Part 2 bound**: if `D` is a 2-element unique minimum dominating set of a finite 2-colored
graph `G` on `6 ≤ Fintype.card V` vertices with `x, y ∈ D`, `c x = 0`, `c y = 1`, and `G.Adj x y`,
then `G.edgeSet.ncard ≤ bipartiteDomBound (Fintype.card V) 2`. -/
theorem edgeSet_ncard_le_of_adj_opposite_color {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hn : 6 ≤ Fintype.card V) (c : G.Coloring (Fin 2))
    {D : Finset V} (hD : G.IsUniqueMinDominatingSet D) (hDcard : D.card = 2)
    {x y : V} (hx : x ∈ D) (hy : y ∈ D)
    (hcx : c x = 0) (hcy : c y = 1) (hadj : G.Adj x y) :
    G.edgeSet.ncard ≤ bipartiteDomBound (Fintype.card V) 2 := by
  classical
  have hxy : x ≠ y := G.ne_of_adj hadj
  have hDeq : D = {x, y} := finset_eq_pair_of_card_two hDcard hx hy hxy
  subst hDeq
  let A : Finset V := Finset.univ.filter fun v : V ↦ c v = 0
  let B : Finset V := Finset.univ.filter fun v : V ↦ c v = 1
  let Y : Finset V := A.erase x
  let X : Finset V := B.erase y
  have hxA : x ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ x, hcx⟩
  have hyB : y ∈ B := Finset.mem_filter.mpr ⟨Finset.mem_univ y, hcy⟩
  have hAB_sum : A.card + B.card = Fintype.card V := color_class_zero_add_one c
  have hY_card : Y.card = A.card - 1 := Finset.card_erase_of_mem hxA
  have hX_card : X.card = B.card - 1 := Finset.card_erase_of_mem hyB
  have hA_pos : 1 ≤ A.card := Finset.card_pos.mpr ⟨x, hxA⟩
  have hB_pos : 1 ≤ B.card := Finset.card_pos.mpr ⟨y, hyB⟩
  have hXY_sum : X.card + Y.card = Fintype.card V - 2 := by omega
  let W := {v : V // v ∉ ({x, y} : Finset V)}
  let H : SimpleGraph W := G.induce {v : V | v ∉ ({x, y} : Finset V)}
  let cH : H.Coloring (Fin 2) := Coloring.mk (fun w ↦ c w.1) fun hvw ↦ c.valid hvw
  let Q : SimpleGraph W := bipartiteComplement H cH
  have hW_card : Fintype.card W = Fintype.card V - 2 := by
    rw [Fintype.card_subtype_compl, Fintype.card_coe, Finset.card_pair hxy]
  let embW : W ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  have hW0_map : (Finset.univ.filter fun w : W ↦ cH w = 0).map embW = Y := by
    ext v
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, embW,
      Function.Embedding.coeFn_mk, Y, A, Finset.mem_erase]
    refine ⟨fun ⟨w, hcw, hweq⟩ ↦ ?_, fun ⟨hvx, hcv⟩ ↦ ?_⟩
    · have hw_not := w.2
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw_not
      exact hweq ▸ ⟨hw_not.1, hcw⟩
    · have hv_not : v ∉ ({x, y} : Finset V) := by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨hvx, fun hvy ↦ by rw [hvy, hcy] at hcv; omega⟩
      exact ⟨⟨v, hv_not⟩, hcv, rfl⟩
  have hW0_card : Fintype.card {w : W // cH w = 0} = Y.card := by
    rw [Fintype.card_subtype, ← Finset.card_map embW, hW0_map]
  have hW1_card : Fintype.card {w : W // cH w = 1} = X.card := by
    have hW1_map : (Finset.univ.filter fun w : W ↦ cH w = 1).map embW = X := by
      ext v
      simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, embW,
        Function.Embedding.coeFn_mk, X, B, Finset.mem_erase]
      refine ⟨fun ⟨w, hcw, hweq⟩ ↦ ?_, fun ⟨hvy, hcv⟩ ↦ ?_⟩
      · have hw_not := w.2
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw_not
        exact hweq ▸ ⟨hw_not.2, hcw⟩
      · have hv_not : v ∉ ({x, y} : Finset V) := by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨fun hvx ↦ by rw [hvx, hcx] at hcv; omega, hvy⟩
        exact ⟨⟨v, hv_not⟩, hcv, rfl⟩
    rw [Fintype.card_subtype, ← Finset.card_map embW, hW1_map]
  obtain ⟨hcond1_a, hcond1_b⟩ := partTwo_condition_one c hD (Finset.card_pair hxy)
    (Finset.mem_insert_self x {y}) (Finset.mem_insert_of_mem (Finset.mem_singleton_self y))
    hcx hcy hadj
  have hQ_noiso : ∀ w : W, ∃ z : W, Q.Adj w z := by
    intro w
    have hw_not : w.1 ∉ ({x, y} : Finset V) := w.2
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw_not
    rcases finTwo_eq_zero_or_one (c w.1) with hcw | hcw
    · obtain ⟨b, hcb, hby, hnot_ab⟩ := hcond1_a w.1 hcw hw_not.1
      have hb_not : b ∉ ({x, y} : Finset V) := by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨fun hbx ↦ by rw [hbx, hcx] at hcb; omega, hby⟩
      refine ⟨⟨b, hb_not⟩, ?_⟩
      rw [bipartiteComplement_adj]
      refine ⟨?_, hnot_ab⟩
      change c w.1 ≠ c b
      omega
    · obtain ⟨a, hca, hax, hnot_ab⟩ := hcond1_b w.1 hcw hw_not.2
      have ha_not : a ∉ ({x, y} : Finset V) := by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨hax, fun hay ↦ by rw [hay, hcy] at hca; omega⟩
      refine ⟨⟨a, ha_not⟩, ?_⟩
      rw [bipartiteComplement_adj]
      refine ⟨?_, fun hadj ↦ hnot_ab hadj.symm⟩
      change c w.1 ≠ c a
      omega
  have hQ_adj_ext : ∀ w₁ w₂ : W, Q.Adj w₁ w₂ →
      ∃ w₃ : W, (w₃ ≠ w₂ ∧ Q.Adj w₁ w₃) ∨ (w₃ ≠ w₁ ∧ Q.Adj w₂ w₃) := by
    intro w₁ w₂ hQ12
    rw [bipartiteComplement_adj] at hQ12
    have hw₁_not := w₁.2
    have hw₂_not := w₂.2
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw₁_not hw₂_not
    rcases finTwo_eq_zero_or_one (c w₁.1) with hcw₁ | hcw₁ <;>
      rcases finTwo_eq_zero_or_one (c w₂.1) with hcw₂ | hcw₂
    · exact False.elim (hQ12.1 (by change c w₁.1 = c w₂.1; omega))
    · rcases partTwo_condition_two c hD (Finset.card_pair hxy)
          (Finset.mem_insert_self x {y}) (Finset.mem_insert_of_mem (Finset.mem_singleton_self y))
          hcx hcy hcw₁ hw₁_not.1 hcw₂ hw₂_not.2 with
        ⟨a', hca', ha'x, ha'w₁, hnot_a'⟩ | ⟨b', hcb', hb'y, hb'w₂, hnot_b'⟩
      · have ha'_not : a' ∉ ({x, y} : Finset V) := by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨ha'x, fun ha'y ↦ by rw [ha'y, hcy] at hca'; omega⟩
        refine ⟨⟨a', ha'_not⟩, Or.inr ⟨fun h ↦ ha'w₁ (congrArg Subtype.val h), ?_⟩⟩
        rw [bipartiteComplement_adj]
        refine ⟨?_, fun hadj ↦ hnot_a' hadj.symm⟩
        change c w₂.1 ≠ c a'
        omega
      · have hb'_not : b' ∉ ({x, y} : Finset V) := by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨fun hb'x ↦ by rw [hb'x, hcx] at hcb'; omega, hb'y⟩
        refine ⟨⟨b', hb'_not⟩, Or.inl ⟨fun h ↦ hb'w₂ (congrArg Subtype.val h), ?_⟩⟩
        rw [bipartiteComplement_adj]
        refine ⟨?_, hnot_b'⟩
        change c w₁.1 ≠ c b'
        omega
    · rcases partTwo_condition_two c hD (Finset.card_pair hxy)
          (Finset.mem_insert_self x {y}) (Finset.mem_insert_of_mem (Finset.mem_singleton_self y))
          hcx hcy hcw₂ hw₂_not.1 hcw₁ hw₁_not.2 with
        ⟨a', hca', ha'x, ha'w₂, hnot_a'⟩ | ⟨b', hcb', hb'y, hb'w₁, hnot_b'⟩
      · have ha'_not : a' ∉ ({x, y} : Finset V) := by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨ha'x, fun ha'y ↦ by rw [ha'y, hcy] at hca'; omega⟩
        refine ⟨⟨a', ha'_not⟩, Or.inl ⟨fun h ↦ ha'w₂ (congrArg Subtype.val h), ?_⟩⟩
        rw [bipartiteComplement_adj]
        refine ⟨?_, fun hadj ↦ hnot_a' hadj.symm⟩
        change c w₁.1 ≠ c a'
        omega
      · have hb'_not : b' ∉ ({x, y} : Finset V) := by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨fun hb'x ↦ by rw [hb'x, hcx] at hcb'; omega, hb'y⟩
        refine ⟨⟨b', hb'_not⟩, Or.inr ⟨fun h ↦ hb'w₁ (congrArg Subtype.val h), ?_⟩⟩
        rw [bipartiteComplement_adj]
        refine ⟨?_, hnot_b'⟩
        change c w₂.1 ≠ c b'
        omega
    · exact False.elim (hQ12.1 (by change c w₁.1 = c w₂.1; omega))
  have hQ_min : 2 * (Fintype.card V - 2) ≤ 3 * Q.edgeSet.ncard := by
    rw [← hW_card]
    exact two_mul_card_le_three_mul_edgeSet_ncard_of_no_isolated_of_adj_ext hQ_noiso hQ_adj_ext
  have hHQ_sum : H.edgeSet.ncard + Q.edgeSet.ncard = Y.card * X.card := by
    rw [edgeSet_ncard_add_bipartiteComplement_edgeSet_ncard H cH, hW0_card, hW1_card]
  have hG_H_edges : G.edgeSet.ncard = H.edgeSet.ncard + (Fintype.card V - 1) := by
    rw [bipartite_edgeSet_ncard_eq_sum_color_zero G c,
      bipartite_edgeSet_ncard_eq_sum_color_zero H cH]
    have hA_ins : (Finset.univ.filter fun v : V ↦ c v = 0) = insert x Y := by
      simpa [A, Y] using (Finset.insert_erase hxA).symm
    rw [hA_ins, Finset.sum_insert (Finset.notMem_erase x A)]
    have hdeg_x : G.degree x = B.card := by
      rw [← card_neighborFinset_eq_degree]
      have hnx : G.neighborFinset x = B := by
        ext b
        simp only [mem_neighborFinset, B, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨fun hxb ↦ ?_, fun hcb ↦ ?_⟩
        · have hne := c.valid hxb
          rcases finTwo_eq_zero_or_one (c b) with hcb | hcb <;> simp_all
        · by_cases hby : b = y
          · exact hby ▸ hadj
          · exact adj_x_of_mem_color_one_ne c hcx hcy hD hcb hby
      rw [hnx]
    have hdeg_w : ∀ w : W, cH w = 0 → G.degree w.1 = H.degree w + 1 := by
      intro w hcw
      have hca : c w.1 = 0 := hcw
      have hw_not := w.2
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw_not
      rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
      have hna : G.neighborFinset w.1 = insert y ((H.neighborFinset w).map embW) := by
        ext v
        simp only [mem_neighborFinset, Finset.mem_insert, Finset.mem_map, embW,
          Function.Embedding.coeFn_mk]
        refine ⟨fun hav ↦ ?_, fun hv ↦ ?_⟩
        · by_cases hvy : v = y
          · exact Or.inl hvy
          · have hv_not : v ∉ ({x, y} : Finset V) := by
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
              refine ⟨fun hvx ↦ ?_, hvy⟩
              subst hvx
              exact c.valid hav (hca.trans hcx.symm)
            exact Or.inr ⟨⟨v, hv_not⟩, hav, rfl⟩
        · rcases hv with rfl | ⟨z, hzw, rfl⟩
          · exact (adj_y_of_mem_color_zero_ne c hcx hcy hD hca hw_not.1).symm
          · exact hzw
      have hy_not_map : y ∉ (H.neighborFinset w).map embW := by
        simp only [Finset.mem_map, embW, Function.Embedding.coeFn_mk]
        rintro ⟨z, _, hzy⟩
        exact z.2 (Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr hzy)))
      rw [hna, Finset.card_insert_of_notMem hy_not_map, Finset.card_map]
    have hsum_Y : ∑ a ∈ Y, G.degree a =
        (∑ w ∈ Finset.univ.filter (fun w : W ↦ cH w = 0), H.degree w) + Y.card := by
      rw [← hW0_map, Finset.sum_map]
      have hcongr : ∀ w ∈ Finset.univ.filter (fun w : W ↦ cH w = 0),
          G.degree (embW w) = H.degree w + 1 := fun w hw ↦
        hdeg_w w (Finset.mem_filter.mp hw).2
      rw [Finset.sum_congr rfl hcongr, Finset.sum_add_distrib, Finset.sum_const,
        ← Finset.card_map embW, hW0_map, smul_eq_mul, mul_one]
    rw [hdeg_x, hsum_Y]
    omega
  have h3m : 3 * G.edgeSet.ncard ≤ 3 * (Y.card * X.card) + Fintype.card V + 1 := by
    omega
  exact adj_opposite_color_arith hn hXY_sum h3m

/-! #### Part 3: Dominators `x` and `y` non-adjacent in opposite partite sets -/

/-- **Part 3, relaxed Condition 1**: when `D` is a 2-element unique minimum dominating set with
`x, y ∈ D`, `c x = 0`, `c y = 1`, either every vertex in `X = {v | c v = 1} \ {y}` has a
non-neighbor in `Y = {v | c v = 0} \ {x}` or every vertex in `Y` has a non-neighbor in `X`. -/
theorem partThree_condition_one {V : Type*} [Fintype V] {G : SimpleGraph V}
    (c : G.Coloring (Fin 2)) {D : Finset V} (hD : G.IsUniqueMinDominatingSet D)
    (hDcard : D.card = 2) {x y : V} (hx : x ∈ D) (hy : y ∈ D)
    (hcx : c x = 0) (hcy : c y = 1) :
    (∀ b : V, c b = 1 → b ≠ y → ∃ a : V, c a = 0 ∧ a ≠ x ∧ ¬ G.Adj a b) ∨
      (∀ a : V, c a = 0 → a ≠ x → ∃ b : V, c b = 1 ∧ b ≠ y ∧ ¬ G.Adj a b) := by
  classical
  have hxy : x ≠ y := fun h ↦ by rw [h, hcy] at hcx; omega
  have hDeq : D = {x, y} := finset_eq_pair_of_card_two hDcard hx hy hxy
  subst hDeq
  have hdom2 : G.dominationNumber = 2 := by
    rw [← hD.isMinDominatingSet.card_eq, Finset.card_pair hxy]
  by_contra hnot
  push Not at hnot
  obtain ⟨⟨b, hcb, hby, hall_b⟩, ⟨a, hca, hax, hall_a⟩⟩ := hnot
  have hab : a ≠ b := fun h ↦ by rw [h, hcb] at hca; omega
  have hdom_ab : G.IsDominatingSet (({a, b} : Finset V) : Set V) := by
    intro v hv
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff, not_or] at hv
    rcases finTwo_eq_zero_or_one (c v) with hcv | hcv
    · by_cases hvx : v = x
      · subst hvx
        exact ⟨b, Finset.mem_insert_of_mem (Finset.mem_singleton_self b),
          adj_x_of_mem_color_one_ne c hcx hcy hD hcb hby⟩
      · exact ⟨b, Finset.mem_insert_of_mem (Finset.mem_singleton_self b), hall_b v hcv hvx⟩
    · by_cases hvy : v = y
      · subst hvy
        exact ⟨a, Finset.mem_insert_self a {b},
          adj_y_of_mem_color_zero_ne c hcx hcy hD hca hax⟩
      · exact ⟨a, Finset.mem_insert_self a {b}, (hall_a v hcv hvy).symm⟩
  have hcard_ab : ({a, b} : Finset V).card = G.dominationNumber := by
    rw [Finset.card_pair hab, hdom2]
  have heq := hD.unique ⟨hdom_ab, hcard_ab⟩
  have ha_in : a ∈ ({x, y} : Finset V) := heq ▸ Finset.mem_insert_self a {b}
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha_in
  rcases ha_in with rfl | rfl
  · exact hax rfl
  · rw [hcy] at hca; omega

private lemma add_mul_le_bipartiteDomBound_two {n p q : ℕ} (hn : 6 ≤ n) (hpq : p + q = n - 3) :
    n - 2 + p * q ≤ bipartiteDomBound n 2 := by
  rw [bipartiteDomBound_two_eq hn]
  split_ifs with he
  · have hdvd := four_dvd_mul_sub_two_of_even he
    rcases he with ⟨k, rfl⟩
    have hk : 3 ≤ k := by omega
    have hsub1 : k + k - 3 = 2 * k - 3 := by omega
    have hsub2 : k + k - 2 = 2 * k - 2 := by omega
    rw [hsub1] at hpq
    rw [hsub2] at hdvd ⊢
    have hamgm : 4 * (p * q) + 1 ≤ (2 * k - 3) ^ 2 := by
      zify [show 3 ≤ 2 * k by omega] at hpq ⊢
      have hsum' : (p : ℤ) + q = 2 * ((k : ℤ) - 2) + 1 := by linarith
      have hle := four_mul_odd_sum_le_sq hsum'
      linarith
    have h4 : 4 * (2 * k - 2 + p * q) ≤ (k + k) * (2 * k - 2) := by
      zify [show 2 ≤ 2 * k by omega, show 3 ≤ 2 * k by omega] at hamgm ⊢
      nlinarith
    omega
  · have hodd := Nat.not_even_iff_odd.mp he
    have hdvd := four_dvd_sub_one_sq_of_odd hodd
    rcases hodd with ⟨k, rfl⟩
    have hk : 3 ≤ k := by omega
    have hsub1 : 2 * k + 1 - 3 = 2 * k - 2 := by omega
    have hsub2 : 2 * k + 1 - 2 = 2 * k - 1 := by omega
    have hsub3 : 2 * k + 1 - 1 = 2 * k := by omega
    rw [hsub1] at hpq
    rw [hsub3] at hdvd
    rw [hsub2, hsub3]
    have hamgm : 4 * (p * q) ≤ (2 * k - 2) ^ 2 := by
      zify [show 2 ≤ 2 * k by omega] at hpq ⊢
      have hq : (q : ℤ) = 2 * k - 2 - p := by linarith
      have hid : (2 * (k : ℤ) - 2) ^ 2 - 4 * ((p : ℤ) * q) =
          (2 * (p : ℤ) - (2 * k - 2)) ^ 2 := by rw [hq]; ring
      nlinarith [sq_nonneg (2 * (p : ℤ) - (2 * k - 2))]
    have h4 : 4 * (2 * k - 1 + p * q) ≤ (2 * k) ^ 2 := by
      zify [show 1 ≤ 2 * k by omega, show 2 ≤ 2 * k by omega] at hamgm ⊢
      nlinarith
    omega

/-- **Part 3 bound**: if `D` is a 2-element unique minimum dominating set of a finite 2-colored
graph `G` on `6 ≤ Fintype.card V` vertices without isolated vertices, with `x, y ∈ D`, `c x = 0`,
`c y = 1`, and `¬ G.Adj x y`, then `G.edgeSet.ncard ≤ bipartiteDomBound (Fintype.card V) 2`. -/
theorem edgeSet_ncard_le_of_nonadj_opposite_color {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hn : 6 ≤ Fintype.card V) (c : G.Coloring (Fin 2)) (hnoiso : ∀ v, ∃ u, G.Adj v u)
    {D : Finset V} (hD : G.IsUniqueMinDominatingSet D) (hDcard : D.card = 2)
    {x y : V} (hx : x ∈ D) (hy : y ∈ D)
    (hcx : c x = 0) (hcy : c y = 1) (hnonadj : ¬ G.Adj x y) :
    G.edgeSet.ncard ≤ bipartiteDomBound (Fintype.card V) 2 := by
  classical
  have hxy : x ≠ y := fun h ↦ by rw [h, hcy] at hcx; omega
  have hDeq : D = {x, y} := finset_eq_pair_of_card_two hDcard hx hy hxy
  subst hDeq
  let A : Finset V := Finset.univ.filter fun v : V ↦ c v = 0
  let B : Finset V := Finset.univ.filter fun v : V ↦ c v = 1
  let Y : Finset V := A.erase x
  let X : Finset V := B.erase y
  have hxA : x ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ x, hcx⟩
  have hyB : y ∈ B := Finset.mem_filter.mpr ⟨Finset.mem_univ y, hcy⟩
  have hAB_sum : A.card + B.card = Fintype.card V := color_class_zero_add_one c
  have hY_card : Y.card = A.card - 1 := Finset.card_erase_of_mem hxA
  have hX_card : X.card = B.card - 1 := Finset.card_erase_of_mem hyB
  have hA_pos : 1 ≤ A.card := Finset.card_pos.mpr ⟨x, hxA⟩
  have hB_pos : 1 ≤ B.card := Finset.card_pos.mpr ⟨y, hyB⟩
  have hXY_sum : X.card + Y.card = Fintype.card V - 2 := by omega
  have hX_two : 2 ≤ X.card := by
    have hsub : G.extPrivateNeighborFinset x {x, y} ⊆ X := fun u hu ↦ by
      have hs := (G.mem_extPrivateNeighborFinset x {x, y} u).mp hu
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hs
      have hne := c.valid hs.2.1.symm
      have hcu : c u = 1 := by rcases finTwo_eq_zero_or_one (c u) with h | h <;> simp_all
      exact Finset.mem_erase.mpr ⟨hs.1.2, Finset.mem_filter.mpr ⟨Finset.mem_univ u, hcu⟩⟩
    exact (two_le_card_extPrivateNeighborFinset_of_isUniqueMinDominatingSet hnoiso hD
      (Finset.mem_insert_self x {y})).trans (Finset.card_le_card hsub)
  have hY_two : 2 ≤ Y.card := by
    have hsub : G.extPrivateNeighborFinset y {x, y} ⊆ Y := fun u hu ↦ by
      have hs := (G.mem_extPrivateNeighborFinset y {x, y} u).mp hu
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hs
      have hne := c.valid hs.2.1.symm
      have hcu : c u = 0 := by rcases finTwo_eq_zero_or_one (c u) with h | h <;> simp_all
      exact Finset.mem_erase.mpr ⟨hs.1.1, Finset.mem_filter.mpr ⟨Finset.mem_univ u, hcu⟩⟩
    exact (two_le_card_extPrivateNeighborFinset_of_isUniqueMinDominatingSet hnoiso hD
      (Finset.mem_insert_of_mem (Finset.mem_singleton_self y))).trans (Finset.card_le_card hsub)
  have hdeg_x : G.degree x = X.card := by
    rw [← card_neighborFinset_eq_degree]
    have hnx : G.neighborFinset x = X := by
      ext b
      simp only [mem_neighborFinset, X, B, Finset.mem_erase, Finset.mem_filter,
        Finset.mem_univ, true_and]
      refine ⟨fun hxb ↦ ⟨fun hby ↦ hnonadj (hby ▸ hxb), ?_⟩, fun ⟨hby, hcb⟩ ↦ ?_⟩
      · have hne := c.valid hxb
        rcases finTwo_eq_zero_or_one (c b) with hcb | hcb <;> simp_all
      · exact adj_x_of_mem_color_one_ne c hcx hcy hD hcb hby
    rw [hnx]
  have hdeg_y : G.degree y = Y.card := by
    rw [← card_neighborFinset_eq_degree]
    have hny : G.neighborFinset y = Y := by
      ext a
      simp only [mem_neighborFinset, Y, A, Finset.mem_erase, Finset.mem_filter,
        Finset.mem_univ, true_and]
      refine ⟨fun hya ↦ ⟨fun hax ↦ hnonadj (hax ▸ hya.symm), ?_⟩, fun ⟨hax, hca⟩ ↦ ?_⟩
      · have hne := c.valid hya
        rcases finTwo_eq_zero_or_one (c a) with hca | hca <;> simp_all
      · exact adj_y_of_mem_color_zero_ne c hcx hcy hD hca hax
    rw [hny]
  have hcond1 := partThree_condition_one c hD (Finset.card_pair hxy)
    (Finset.mem_insert_self x {y}) (Finset.mem_insert_of_mem (Finset.mem_singleton_self y)) hcx hcy
  rcases hcond1 with hcond_X | hcond_Y
  · have hdeg_b : ∀ b ∈ X, G.degree b ≤ Y.card := by
      intro b hb
      have hb_mem := Finset.mem_erase.mp hb
      have hcb : c b = 1 := (Finset.mem_filter.mp hb_mem.2).2
      obtain ⟨a₀, hca₀, ha₀x, hnot_ab⟩ := hcond_X b hcb hb_mem.1
      have ha₀Y : a₀ ∈ Y :=
        Finset.mem_erase.mpr ⟨ha₀x, Finset.mem_filter.mpr ⟨Finset.mem_univ a₀, hca₀⟩⟩
      have hsub : G.neighborFinset b ⊆ insert x (Y.erase a₀) := by
        intro a ha
        have hba : G.Adj b a := (mem_neighborFinset G b a).mp ha
        simp only [Finset.mem_insert, Finset.mem_erase, Y, A, Finset.mem_filter,
          Finset.mem_univ, true_and]
        by_cases hax : a = x
        · exact Or.inl hax
        · have ha_ne_a₀ : a ≠ a₀ := fun ha_eq ↦ hnot_ab (ha_eq ▸ hba.symm)
          have hca : c a = 0 := by
            have hne := c.valid hba
            rcases finTwo_eq_zero_or_one (c a) with hca | hca <;> simp_all
          exact Or.inr ⟨ha_ne_a₀, hax, hca⟩
      rw [← card_neighborFinset_eq_degree]
      calc (G.neighborFinset b).card ≤ (insert x (Y.erase a₀)).card := Finset.card_le_card hsub
        _ ≤ (Y.erase a₀).card + 1 := Finset.card_insert_le _ _
        _ = Y.card - 1 + 1 := by rw [Finset.card_erase_of_mem ha₀Y]
        _ ≤ Y.card := by omega
    have hB_ins : (Finset.univ.filter fun v : V ↦ c v = 1) = insert y X := by
      simpa [B, X] using (Finset.insert_erase hyB).symm
    have hG_le : G.edgeSet.ncard ≤ Fintype.card V - 2 + X.card * (Y.card - 1) := by
      rw [bipartite_edgeSet_ncard_eq_sum_color_one G c, hB_ins,
        Finset.sum_insert (Finset.notMem_erase y B), hdeg_y]
      have hsum_le : ∑ b ∈ X, G.degree b ≤ X.card * Y.card := by
        calc ∑ b ∈ X, G.degree b ≤ ∑ _b ∈ X, Y.card := Finset.sum_le_sum hdeg_b
          _ = X.card * Y.card := by simp
      have hmul : Y.card + X.card * Y.card = X.card + Y.card + X.card * (Y.card - 1) := by
        zify [show 1 ≤ Y.card by omega]
        ring
      change Y.card + ∑ b ∈ X, G.degree b ≤ Fintype.card V - 2 + X.card * (Y.card - 1)
      omega
    exact hG_le.trans (add_mul_le_bipartiteDomBound_two hn (by omega))
  · have hdeg_a : ∀ a ∈ Y, G.degree a ≤ X.card := by
      intro a ha
      have ha_mem := Finset.mem_erase.mp ha
      have hca : c a = 0 := (Finset.mem_filter.mp ha_mem.2).2
      obtain ⟨b₀, hcb₀, hb₀y, hnot_ab⟩ := hcond_Y a hca ha_mem.1
      have hb₀X : b₀ ∈ X :=
        Finset.mem_erase.mpr ⟨hb₀y, Finset.mem_filter.mpr ⟨Finset.mem_univ b₀, hcb₀⟩⟩
      have hsub : G.neighborFinset a ⊆ insert y (X.erase b₀) := by
        intro b hb
        have hab : G.Adj a b := (mem_neighborFinset G a b).mp hb
        simp only [Finset.mem_insert, Finset.mem_erase, X, B, Finset.mem_filter,
          Finset.mem_univ, true_and]
        by_cases hby : b = y
        · exact Or.inl hby
        · have hb_ne_b₀ : b ≠ b₀ := fun hb_eq ↦ hnot_ab (hb_eq ▸ hab)
          have hcb : c b = 1 := by
            have hne := c.valid hab
            rcases finTwo_eq_zero_or_one (c b) with hcb | hcb <;> simp_all
          exact Or.inr ⟨hb_ne_b₀, hby, hcb⟩
      rw [← card_neighborFinset_eq_degree]
      calc (G.neighborFinset a).card ≤ (insert y (X.erase b₀)).card := Finset.card_le_card hsub
        _ ≤ (X.erase b₀).card + 1 := Finset.card_insert_le _ _
        _ = X.card - 1 + 1 := by rw [Finset.card_erase_of_mem hb₀X]
        _ ≤ X.card := by omega
    have hA_ins : (Finset.univ.filter fun v : V ↦ c v = 0) = insert x Y := by
      simpa [A, Y] using (Finset.insert_erase hxA).symm
    have hG_le : G.edgeSet.ncard ≤ Fintype.card V - 2 + Y.card * (X.card - 1) := by
      rw [bipartite_edgeSet_ncard_eq_sum_color_zero G c, hA_ins,
        Finset.sum_insert (Finset.notMem_erase x A), hdeg_x]
      have hsum_le : ∑ a ∈ Y, G.degree a ≤ Y.card * X.card := by
        calc ∑ a ∈ Y, G.degree a ≤ ∑ _a ∈ Y, X.card := Finset.sum_le_sum hdeg_a
          _ = Y.card * X.card := by simp
      have hmul : X.card + Y.card * X.card = X.card + Y.card + Y.card * (X.card - 1) := by
        zify [show 1 ≤ X.card by omega]
        ring
      change X.card + ∑ a ∈ Y, G.degree a ≤ Fintype.card V - 2 + Y.card * (X.card - 1)
      omega
    exact hG_le.trans (add_mul_le_bipartiteDomBound_two hn (by omega))

end GammaTwoCases

/-! ### 4. Main Edge-Bound Theorem for $\gamma(G) = 2$ -/

section MainTheorem

/-- **Main theorem for $\gamma(G) = 2$**: every finite bipartite graph without isolated vertices on
`n ≥ 6` vertices with domination number `2` and a unique minimum dominating set has at most
`bipartiteDomBound n 2` edges. -/
theorem edgeSet_ncard_le_bipartiteDomBound_two {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hn : 6 ≤ Fintype.card V) (hbip : G.IsBipartite) (hnoiso : ∀ v, ∃ u, G.Adj v u)
    (hdom : G.dominationNumber = 2) (hU : G.HasUniqueMinDominatingSet) :
    G.edgeSet.ncard ≤ bipartiteDomBound (Fintype.card V) 2 := by
  classical
  obtain ⟨c⟩ := hbip
  obtain ⟨D, hD⟩ := (G.hasUniqueMinDominatingSet_iff_exists_isUniqueMinDominatingSet).mp hU
  have hDcard : D.card = 2 := hD.isMinDominatingSet.card_eq.trans hdom
  obtain ⟨x, y, hxy, hDeq⟩ := Finset.card_eq_two.mp hDcard
  have hx : x ∈ D := hDeq ▸ Finset.mem_insert_self x {y}
  have hy : y ∈ D := hDeq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self y)
  by_cases hcol : c x = c y
  · exact (edgeSet_ncard_le_of_same_color c hnoiso hD hDcard hx hy hxy hcol).trans
      (two_mul_sub_two_sub_four_le_bipartiteDomBound_two hn)
  · rcases finTwo_eq_zero_or_one (c x) with hcx | hcx <;>
      rcases finTwo_eq_zero_or_one (c y) with hcy | hcy
    · exact False.elim (hcol (hcx.trans hcy.symm))
    · by_cases hadj : G.Adj x y
      · exact edgeSet_ncard_le_of_adj_opposite_color hn c hD hDcard hx hy hcx hcy hadj
      · exact edgeSet_ncard_le_of_nonadj_opposite_color hn c hnoiso hD hDcard hx hy hcx hcy hadj
    · by_cases hadj : G.Adj y x
      · exact edgeSet_ncard_le_of_adj_opposite_color hn c hD hDcard hy hx hcy hcx hadj
      · exact edgeSet_ncard_le_of_nonadj_opposite_color hn c hnoiso hD hDcard hy hx hcy hcx hadj
    · exact False.elim (hcol (hcx.trans hcy.symm))

/-- **Closed-form main theorem for $\gamma(G) = 2$**: every finite bipartite graph without
isolated vertices on `n ≥ 6` vertices with domination number `2` and a unique minimum dominating set
has at most `n * (n - 2) / 4` edges when `n` is even and `(n - 1) ^ 2 / 4` edges when `n` is odd.
-/
theorem edgeSet_ncard_le_closed_form_of_dominationNumber_eq_two {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hn : 6 ≤ Fintype.card V) (hbip : G.IsBipartite)
    (hnoiso : ∀ v, ∃ u, G.Adj v u) (hdom : G.dominationNumber = 2)
    (hU : G.HasUniqueMinDominatingSet) :
    G.edgeSet.ncard ≤
      if Even (Fintype.card V) then Fintype.card V * (Fintype.card V - 2) / 4
      else (Fintype.card V - 1) ^ 2 / 4 := by
  rw [← bipartiteDomBound_two_eq hn]
  exact edgeSet_ncard_le_bipartiteDomBound_two hn hbip hnoiso hdom hU

end MainTheorem

end Papers.arxiv_2511_01719

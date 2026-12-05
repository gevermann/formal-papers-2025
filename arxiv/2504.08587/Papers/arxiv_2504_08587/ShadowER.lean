module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jared DeLeo, "Graph shadows and
   edge-regular graphs", arXiv:2504.08587, https://arxiv.org/abs/2504.08587. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_08587.Defs

/-!
# Edge-Regularity Characterizations of Single-Distance Shadow Graphs

Exact parameter and existential characterizations of edge-regularity for the single-distance
`(m, x)`-shadow graph `shadowGraph G m x` of an edge-regular graph `G`, including the `x = 1`
preservation theorem and the complete `x = 0` (`G □ K_m`) specialization (`arXiv:2504.08587`).

## Main declarations

* `Papers.arxiv_2504_08587.card_verts_shadowGraph`,
  `Papers.arxiv_2504_08587.isRegularOfDegree_shadowGraph_iff_of_isEdgeRegularWith`,
  `Papers.arxiv_2504_08587.exists_isRegularOfDegree_shadowGraph_iff_of_isEdgeRegularWith`:
  vertex count and degree regularity characterizations for `shadowGraph G m x`.
* `Papers.arxiv_2504_08587.isEdgeRegularWith_shadowGraph_of_conditions`,
  `Papers.arxiv_2504_08587.isEdgeRegularWith_shadowGraph_iff_of_isEdgeRegularWith`: explicit
  parameter characterization of `(shadowGraph G m x).IsEdgeRegularWith`.
* `Papers.arxiv_2504_08587.isEdgeRegular_shadowGraph_iff_of_pos_or_pos_deg`,
  `Papers.arxiv_2504_08587.isEdgeRegular_shadowGraph_iff_of_pos`,
  `Papers.arxiv_2504_08587.isEdgeRegular_shadowGraph_iff_of_isEdgeRegularWith`,
  `Papers.arxiv_2504_08587.isEdgeRegular_shadowGraph_iff_neighborSet`: existential
  edge-regularity characterizations for `shadowGraph G m x`.
* `Papers.arxiv_2504_08587.isEdgeRegularWith_shadowGraph_one`,
  `Papers.arxiv_2504_08587.isEdgeRegular_shadowGraph_one`,
  `Papers.arxiv_2504_08587.isEdgeRegular_shadowGraph_one_of_isEdgeRegular`: edge-regularity
  preservation for `shadowGraph G m 1`.
* `Papers.arxiv_2504_08587.card_verts_shadowGraph_zero`,
  `Papers.arxiv_2504_08587.isRegularOfDegree_shadowGraph_zero`,
  `Papers.arxiv_2504_08587.isEdgeRegular_shadowGraph_zero_iff`,
  `Papers.arxiv_2504_08587.isEdgeRegular_shadowGraph_zero_iff_of_pos_deg`,
  `Papers.arxiv_2504_08587.isEdgeRegularWith_shadowGraph_zero`,
  `Papers.arxiv_2504_08587.isEdgeRegularWith_shadowGraph_zero_of_deg_zero`,
  `Papers.arxiv_2504_08587.shadowGraph_zero_conditions_iff`,
  `Papers.arxiv_2504_08587.isEdgeRegular_shadowGraph_zero_char_iff`: order, regularity,
  edge-regularity characterization, and `x = 0` condition-reduction results.

## Source correspondence

Corresponds to Section 2 (`\label{thm:charShadowER}` through line 109) of
`main.tex`:
* `\label{thm:charShadowER}`: `isEdgeRegular_shadowGraph_iff_of_pos`,
  `isEdgeRegularWith_shadowGraph_iff_of_isEdgeRegularWith`,
  `isEdgeRegular_shadowGraph_iff_of_pos_or_pos_deg`,
  `isEdgeRegular_shadowGraph_iff_of_isEdgeRegularWith`,
  `isEdgeRegular_shadowGraph_iff_neighborSet`.
* Remark following `\label{thm:charShadowER}` (`x = 1`): `isEdgeRegularWith_shadowGraph_one`,
  `isEdgeRegular_shadowGraph_one`, `isEdgeRegular_shadowGraph_one_of_isEdgeRegular`.
* `\label{cor:0Shadow}`: `card_verts_shadowGraph_zero`, `isRegularOfDegree_shadowGraph_zero`,
  `isEdgeRegular_shadowGraph_zero_iff`, `isEdgeRegular_shadowGraph_zero_iff_of_pos_deg`,
  `isEdgeRegularWith_shadowGraph_zero`, `isEdgeRegularWith_shadowGraph_zero_of_deg_zero`.
* Remark following `\label{cor:0Shadow}` (`x = 0` specialization):
  `shadowGraph_zero_conditions_iff`, `isEdgeRegular_shadowGraph_zero_char_iff`.

## Formalization Notes

* `\label{cor:0Shadow}` in `main.tex` states that for
  `G ∈ ER(n, d, λ)` and `m > 1`, `D_m^0(G)` is edge-regular if and only if `m - 2 = λ`.
  When `d = 0` (`G` edgeless), `G ∈ ER(n, 0, λ)` holds for every `λ`, while `D_m^0(G)` is
  disjoint copies of `K_m`, hence `ER(mn, m - 1, m - 2)` regardless of `λ`. The forward
  implication to `m - 2 = λ` therefore requires `0 < d`; `isEdgeRegular_shadowGraph_zero_iff`
  gives the unconditional equivalence `d = 0 ∨ m - 2 = l`, and
  `isEdgeRegular_shadowGraph_zero_iff_of_pos_deg` gives the positive-degree equivalence.
-/

@[expose] public section

namespace Papers.arxiv_2504_08587

open SimpleGraph

section Helpers

private lemma exists_adj_of_isEdgeRegularWith_pos {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {n d l : ℕ} (hG : G.IsEdgeRegularWith n d l) (hd : 0 < d) :
    ∃ u v : V, G.Adj u v := by
  obtain ⟨u⟩ := hG.nonempty
  have hpos : 0 < (G.neighborFinset u).card := by
    rw [hG.card_neighborFinset_eq u]
    exact hd
  obtain ⟨v, hv⟩ := Finset.card_pos.mp hpos
  exact ⟨u, v, (G.mem_neighborFinset u v).mp hv⟩

private lemma not_adj_of_isEdgeRegularWith_zero {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {n l : ℕ} (hG : G.IsEdgeRegularWith n 0 l) (u v : V) :
    ¬ G.Adj u v := by
  intro huv
  have hpos : 0 < (G.neighborFinset u).card :=
    Finset.card_pos.mpr ⟨v, (G.mem_neighborFinset u v).mpr huv⟩
  rw [hG.card_neighborFinset_eq u] at hpos
  omega

private lemma distSphere_eq_empty_of_no_adj_of_pos {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hno : ∀ u v : V, ¬ G.Adj u v) {x : ℕ} (hx : 0 < x) (v : V) :
    G.distSphereFinset v x = ∅ := by
  ext w
  simp only [SimpleGraph.mem_distSphereFinset, Finset.notMem_empty, iff_false]
  intro hdist
  obtain ⟨p, hp⟩ := SimpleGraph.exists_walk_of_edist_eq_coe hdist
  cases p with
  | nil =>
    simp at hp
    omega
  | cons hadj _ =>
    exact hno _ _ hadj

private lemma card_commonNeighbors_shadowGraph_zero_same {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {n d l : ℕ} (hG : G.IsEdgeRegularWith n d l)
    (m : ℕ) {u v : V} (huv : G.Adj u v) (i : Fin m) :
    Fintype.card ((shadowGraph G m 0).commonNeighbors (u, i) (v, i)) = l := by
  rw [card_commonNeighbors_shadowGraph_same, hG.card_commonNeighbors_eq huv,
    ncard_distSphere_zero_inter_zero_of_ne G (G.ne_of_adj huv), mul_zero, add_zero]

private lemma card_commonNeighbors_shadowGraph_zero_ne {V : Type*} [Fintype V]
    (G : SimpleGraph V) (m : ℕ) (v : V) {i j : Fin m} (hij : i ≠ j) :
    Fintype.card ((shadowGraph G m 0).commonNeighbors (v, i) (v, j)) = m - 2 := by
  rw [card_commonNeighbors_shadowGraph_ne G m 0 v v hij, ncard_distSphere_inter_symm G v v 1 0,
    ncard_distSphere_zero_inter_one_self, ncard_distSphere_zero_inter_self, zero_add, zero_add,
    mul_one]

end Helpers

/-! ### Edge-regularity characterization of `(m, x)`-shadows -/

section ShadowERCharacterization

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {n d l m x : ℕ}

/-- The vertex set of `shadowGraph G m x` has cardinality `m * n` when `G` has `n` vertices. -/
theorem card_verts_shadowGraph (hG : G.IsEdgeRegularWith n d l) (m : ℕ) :
    Fintype.card (V × Fin m) = m * n := by
  rw [Fintype.card_prod, hG.card_eq, Fintype.card_fin, mul_comm]

/-- For `1 < m`, `shadowGraph G m x` is regular of degree `d + (m - 1) * d_x` if and only if
every vertex `v` of `G` has `x`-distance sphere of cardinality `d_x`. -/
theorem isRegularOfDegree_shadowGraph_iff_of_isEdgeRegularWith
    (hG : G.IsEdgeRegularWith n d l) (hm : 1 < m) {d_x : ℕ} :
    (shadowGraph G m x).IsRegularOfDegree (d + (m - 1) * d_x) ↔
      ∀ v : V, (G.distSphereFinset v x).card = d_x := by
  refine ⟨fun hreg v ↦ ?_, fun hcard ⟨v, i⟩ ↦ ?_⟩
  · have hdeg := hreg (v, ⟨0, by omega⟩)
    rw [degree_shadowGraph, hG.degree_eq v] at hdeg
    exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < m - 1) (add_left_cancel hdeg)
  · rw [degree_shadowGraph, hG.degree_eq v, hcard v]

/-- For `1 < m`, `shadowGraph G m x` is regular if and only if all `x`-distance spheres in `G`
have the same cardinality `d_x`. -/
theorem exists_isRegularOfDegree_shadowGraph_iff_of_isEdgeRegularWith
    (hG : G.IsEdgeRegularWith n d l) (hm : 1 < m) :
    (∃ D, (shadowGraph G m x).IsRegularOfDegree D) ↔
      ∃ d_x : ℕ, ∀ v : V, (G.distSphereFinset v x).card = d_x := by
  refine ⟨fun ⟨D, hD⟩ ↦ ?_, fun ⟨d_x, hd⟩ ↦ ?_⟩
  · obtain ⟨v₀⟩ := hG.nonempty
    let i₀ : Fin m := ⟨0, by omega⟩
    have hD_eq : D = d + (m - 1) * (G.distSphereFinset v₀ x).card := by
      have hdeg := hD (v₀, i₀)
      rw [degree_shadowGraph, hG.degree_eq v₀] at hdeg
      exact hdeg.symm
    rw [hD_eq] at hD
    exact ⟨(G.distSphereFinset v₀ x).card,
      (isRegularOfDegree_shadowGraph_iff_of_isEdgeRegularWith hG hm).mp hD⟩
  · exact ⟨d + (m - 1) * d_x,
      (isRegularOfDegree_shadowGraph_iff_of_isEdgeRegularWith hG hm).mpr hd⟩

/-- Sufficient conditions for `shadowGraph G m x` to belong to
`ER(m * n, d + (m - 1) * d_x, l + (m - 1) * l_x)` for any `1 ≤ m` and `x : ℕ`. -/
theorem isEdgeRegularWith_shadowGraph_of_conditions (hG : G.IsEdgeRegularWith n d l)
    (hm : 1 ≤ m) {d_x l_x : ℕ}
    (h1 : ∀ v : V, (G.distSphereFinset v x).card = d_x)
    (h2 : ∀ u v : V, G.Adj u v →
      ((G.distSphereFinset u x : Set V) ∩ G.distSphereFinset v x).ncard = l_x)
    (h3 : ∀ v w : V, w ∈ G.distSphereFinset v x →
      ((G.distSphereFinset v x : Set V) ∩ G.distSphereFinset w 1).ncard +
        ((G.distSphereFinset v 1 : Set V) ∩ G.distSphereFinset w x).ncard +
        (m - 2) * ((G.distSphereFinset v x : Set V) ∩ G.distSphereFinset w x).ncard =
          l + (m - 1) * l_x) :
    (shadowGraph G m x).IsEdgeRegularWith (m * n) (d + (m - 1) * d_x) (l + (m - 1) * l_x) := by
  rcases eq_or_lt_of_le hm with rfl | hm2
  · simp only [one_mul, tsub_self, zero_mul, add_zero]
    exact (shadowGraphOneIso G x).isEdgeRegularWith_iff.mpr hG
  · refine ⟨card_verts_shadowGraph hG m, Nat.mul_pos (by omega) hG.pos, fun ⟨v, i⟩ ↦ ?_,
      fun ⟨v, i⟩ ⟨w, j⟩ hadj ↦ ?_⟩
    · rw [degree_shadowGraph, hG.degree_eq v, h1 v]
    · by_cases hij : i = j
      · subst hij
        have huv : G.Adj v w := shadowGraph_adj_same.mp hadj
        rw [card_commonNeighbors_shadowGraph_same, hG.card_commonNeighbors_eq huv, h2 v w huv]
      · have hvw : w ∈ G.distSphereFinset v x :=
          SimpleGraph.mem_distSphereFinset.mpr ((shadowGraph_adj_ne hij).mp hadj)
        rw [card_commonNeighbors_shadowGraph_ne,
          add_comm ((G.distSphereFinset v 1 : Set V) ∩ G.distSphereFinset w x).ncard]
        · exact h3 v w hvw
        · exact hij

/-- Explicit parameter characterization of `(shadowGraph G m x).IsEdgeRegularWith` for all `1 < m`
and `x : ℕ` when `G ∈ ER(n, d, l)`. -/
theorem isEdgeRegularWith_shadowGraph_iff_of_isEdgeRegularWith
    (hG : G.IsEdgeRegularWith n d l) (hm : 1 < m) {d_x l_x : ℕ} :
    (shadowGraph G m x).IsEdgeRegularWith (m * n) (d + (m - 1) * d_x) (l + (m - 1) * l_x) ↔
      (∀ v : V, (G.distSphereFinset v x).card = d_x) ∧
      (∀ u v : V, G.Adj u v →
        ((G.distSphereFinset u x : Set V) ∩ G.distSphereFinset v x).ncard = l_x) ∧
      (∀ v w : V, w ∈ G.distSphereFinset v x →
        ((G.distSphereFinset v x : Set V) ∩ G.distSphereFinset w 1).ncard +
          ((G.distSphereFinset v 1 : Set V) ∩ G.distSphereFinset w x).ncard +
          (m - 2) * ((G.distSphereFinset v x : Set V) ∩ G.distSphereFinset w x).ncard =
            l + (m - 1) * l_x) := by
  refine ⟨fun hS ↦ ⟨?_, ?_, ?_⟩, fun ⟨h1, h2, h3⟩ ↦
    isEdgeRegularWith_shadowGraph_of_conditions hG hm.le h1 h2 h3⟩
  · exact (isRegularOfDegree_shadowGraph_iff_of_isEdgeRegularWith hG hm).mp hS.regular
  · intro u v huv
    let i₀ : Fin m := ⟨0, by omega⟩
    have hcn := hS.card_commonNeighbors_eq (shadowGraph_adj_same.mpr huv :
      (shadowGraph G m x).Adj (u, i₀) (v, i₀))
    rw [card_commonNeighbors_shadowGraph_same, hG.card_commonNeighbors_eq huv] at hcn
    exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < m - 1) (add_left_cancel hcn)
  · intro v w hw
    let i₀ : Fin m := ⟨0, by omega⟩
    let i₁ : Fin m := ⟨1, by omega⟩
    have hi01 : i₀ ≠ i₁ := Fin.ne_of_val_ne (by dsimp [i₀, i₁]; omega)
    have hadj : (shadowGraph G m x).Adj (v, i₀) (w, i₁) :=
      (shadowGraph_adj_ne hi01).mpr (SimpleGraph.mem_distSphereFinset.mp hw)
    have hcn := hS.card_commonNeighbors_eq hadj
    rw [card_commonNeighbors_shadowGraph_ne G m x v w hi01,
      add_comm ((G.distSphereFinset v 1 : Set V) ∩ G.distSphereFinset w x).ncard] at hcn
    exact hcn

/-- Characterization of edge-regularity of `shadowGraph G m x` for `G ∈ ER(n, d, l)`, `1 < m`,
and `0 < x ∨ 0 < d`. -/
theorem isEdgeRegular_shadowGraph_iff_of_pos_or_pos_deg
    (hG : G.IsEdgeRegularWith n d l) (hx : 0 < x ∨ 0 < d) (hm : 1 < m) :
    (shadowGraph G m x).IsEdgeRegular ↔
      ∃ d_x l_x : ℕ,
        (∀ v : V, (G.distSphereFinset v x).card = d_x) ∧
        (∀ u v : V, G.Adj u v →
          ((G.distSphereFinset u x : Set V) ∩ G.distSphereFinset v x).ncard = l_x) ∧
        (∀ v w : V, w ∈ G.distSphereFinset v x →
          ((G.distSphereFinset v x : Set V) ∩ G.distSphereFinset w 1).ncard +
            ((G.distSphereFinset v 1 : Set V) ∩ G.distSphereFinset w x).ncard +
            (m - 2) * ((G.distSphereFinset v x : Set V) ∩ G.distSphereFinset w x).ncard =
              l + (m - 1) * l_x) := by
  refine ⟨?_, fun ⟨d_x, l_x, h1, h2, h3⟩ ↦
    ⟨m * n, d + (m - 1) * d_x, l + (m - 1) * l_x,
      isEdgeRegularWith_shadowGraph_of_conditions hG hm.le h1 h2 h3⟩⟩
  rintro ⟨N', D', L', hS⟩
  have hN' : N' = m * n := hS.card_eq.symm.trans (card_verts_shadowGraph hG m)
  obtain ⟨v₀⟩ := hG.nonempty
  let i₀ : Fin m := ⟨0, by omega⟩
  let d_x : ℕ := (G.distSphereFinset v₀ x).card
  have hD' : D' = d + (m - 1) * d_x := by
    have hdeg := hS.degree_eq (v₀, i₀)
    rw [degree_shadowGraph, hG.degree_eq v₀] at hdeg
    exact hdeg.symm
  subst hN'
  subst hD'
  by_cases hadj : ∃ u₀ v₁ : V, G.Adj u₀ v₁
  · obtain ⟨u₀, v₁, huv⟩ := hadj
    let l_x : ℕ := ((G.distSphereFinset u₀ x : Set V) ∩ G.distSphereFinset v₁ x).ncard
    have hL' : L' = l + (m - 1) * l_x := by
      have hcn := hS.card_commonNeighbors_eq (shadowGraph_adj_same.mpr huv :
        (shadowGraph G m x).Adj (u₀, i₀) (v₁, i₀))
      rw [card_commonNeighbors_shadowGraph_same, hG.card_commonNeighbors_eq huv] at hcn
      exact hcn.symm
    subst hL'
    exact ⟨d_x, l_x, (isEdgeRegularWith_shadowGraph_iff_of_isEdgeRegularWith hG hm).mp hS⟩
  · have hno : ∀ u v : V, ¬ G.Adj u v := fun u v huv ↦ hadj ⟨u, v, huv⟩
    have hd0 : d = 0 := by
      rw [← hG.card_neighborFinset_eq v₀, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro w hw
      exact hno v₀ w ((G.mem_neighborFinset v₀ w).mp hw)
    have hxpos : 0 < x := hx.resolve_right (by omega)
    have hemp : ∀ v : V, G.distSphereFinset v x = ∅ :=
      distSphere_eq_empty_of_no_adj_of_pos hno hxpos
    refine ⟨0, 0, fun v ↦ by rw [hemp v, Finset.card_empty], fun u v huv ↦ (hno u v huv).elim,
      fun v w hw ↦ ?_⟩
    rw [hemp v] at hw
    exact absurd hw (Finset.notMem_empty w)

/-- For `G ∈ ER(n, d, l)`, `0 < x`, and `1 < m`, `shadowGraph G m x` is edge-regular if and
only if every vertex has `x`-distance sphere of constant size `d_x`, every adjacent pair in `G`
shares `l_x` vertices in its `x`-distance spheres, and every distance-`x` pair `(v, w)` satisfies
`|N^x(v) ∩ N(w)| + |N(v) ∩ N^x(w)| + (m - 2) * |N^x(v) ∩ N^x(w)| = l + (m - 1) * l_x`. -/
theorem isEdgeRegular_shadowGraph_iff_of_pos
    (hG : G.IsEdgeRegularWith n d l) (hx : 0 < x) (hm : 1 < m) :
    (shadowGraph G m x).IsEdgeRegular ↔
      ∃ d_x l_x : ℕ,
        (∀ v : V, (G.distSphereFinset v x).card = d_x) ∧
        (∀ u v : V, G.Adj u v →
          ((G.distSphereFinset u x : Set V) ∩ G.distSphereFinset v x).ncard = l_x) ∧
        (∀ v w : V, w ∈ G.distSphereFinset v x →
          ((G.distSphereFinset v x : Set V) ∩ G.distSphereFinset w 1).ncard +
            ((G.distSphereFinset v 1 : Set V) ∩ G.distSphereFinset w x).ncard +
            (m - 2) * ((G.distSphereFinset v x : Set V) ∩ G.distSphereFinset w x).ncard =
              l + (m - 1) * l_x) :=
  isEdgeRegular_shadowGraph_iff_of_pos_or_pos_deg hG (Or.inl hx) hm

/-- Neighbor-set formulation of the `0 < x`, `1 < m` edge-regularity characterization of
`shadowGraph G m x`. -/
theorem isEdgeRegular_shadowGraph_iff_neighborSet
    (hG : G.IsEdgeRegularWith n d l) (hx : 0 < x) (hm : 1 < m) :
    (shadowGraph G m x).IsEdgeRegular ↔
      ∃ d_x l_x : ℕ,
        (∀ v : V, (G.distSphereFinset v x).card = d_x) ∧
        (∀ u v : V, G.Adj u v →
          ((G.distSphereFinset u x : Set V) ∩ G.distSphereFinset v x).ncard = l_x) ∧
        (∀ v w : V, w ∈ G.distSphereFinset v x →
          ((G.distSphereFinset v x : Set V) ∩ G.neighborSet w).ncard +
            (G.neighborSet v ∩ G.distSphereFinset w x).ncard +
            (m - 2) * ((G.distSphereFinset v x : Set V) ∩ G.distSphereFinset w x).ncard =
              l + (m - 1) * l_x) := by
  rw [isEdgeRegular_shadowGraph_iff_of_pos hG hx hm]
  simp only [distSphere_one_coe]

/-- When `G ∈ ER(n, 0, l)` is edgeless and `1 ≤ m`, `shadowGraph G m 0` is
`(m * n, m - 1, m - 2)`-edge-regular. -/
theorem isEdgeRegularWith_shadowGraph_zero_of_deg_zero
    (hG : G.IsEdgeRegularWith n 0 l) (hm : 1 ≤ m) :
    (shadowGraph G m 0).IsEdgeRegularWith (m * n) (m - 1) (m - 2) := by
  refine ⟨card_verts_shadowGraph hG m, Nat.mul_pos (by omega) hG.pos, fun ⟨v, i⟩ ↦ ?_,
    fun ⟨v, i⟩ ⟨w, j⟩ hadj ↦ ?_⟩
  · rw [degree_shadowGraph, hG.degree_eq v, SimpleGraph.distSphereFinset_zero,
      Finset.card_singleton, mul_one, zero_add]
  · by_cases hij : i = j
    · subst hij
      exact absurd (shadowGraph_adj_same.mp hadj) (not_adj_of_isEdgeRegularWith_zero hG v w)
    · obtain rfl : v = w := SimpleGraph.edist_eq_zero_iff.mp ((shadowGraph_adj_ne hij).mp hadj)
      exact card_commonNeighbors_shadowGraph_zero_ne G m v hij

/-- Unconditional characterization of edge-regularity of `shadowGraph G m x` for all `x : ℕ`
and `1 < m` when `G ∈ ER(n, d, l)`, accounting for the edgeless `x = 0, d = 0` regime. -/
theorem isEdgeRegular_shadowGraph_iff_of_isEdgeRegularWith
    (hG : G.IsEdgeRegularWith n d l) (hm : 1 < m) :
    (shadowGraph G m x).IsEdgeRegular ↔
      (x = 0 ∧ d = 0) ∨
        ∃ d_x l_x : ℕ,
          (∀ v : V, (G.distSphereFinset v x).card = d_x) ∧
          (∀ u v : V, G.Adj u v →
            ((G.distSphereFinset u x : Set V) ∩ G.distSphereFinset v x).ncard = l_x) ∧
          (∀ v w : V, w ∈ G.distSphereFinset v x →
            ((G.distSphereFinset v x : Set V) ∩ G.distSphereFinset w 1).ncard +
              ((G.distSphereFinset v 1 : Set V) ∩ G.distSphereFinset w x).ncard +
              (m - 2) * ((G.distSphereFinset v x : Set V) ∩ G.distSphereFinset w x).ncard =
                l + (m - 1) * l_x) := by
  by_cases hcond : x = 0 ∧ d = 0
  · rcases hcond with ⟨rfl, rfl⟩
    simp only [true_and, true_or, iff_true]
    exact (isEdgeRegularWith_shadowGraph_zero_of_deg_zero hG hm.le).isEdgeRegular
  · have hx : 0 < x ∨ 0 < d := by omega
    rw [isEdgeRegular_shadowGraph_iff_of_pos_or_pos_deg hG hx hm]
    exact (or_iff_right hcond).symm

end ShadowERCharacterization

/-! ### Specialization `x = 1` -/

section ShadowOne

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {n d l m : ℕ}

/-- When `G ∈ ER(n, d, l)` and `1 ≤ m`, `shadowGraph G m 1` belongs to
`ER(m * n, m * d, m * l)`. -/
theorem isEdgeRegularWith_shadowGraph_one (hG : G.IsEdgeRegularWith n d l) (hm : 1 ≤ m) :
    (shadowGraph G m 1).IsEdgeRegularWith (m * n) (m * d) (m * l) := by
  rcases eq_or_lt_of_le hm with rfl | hm2
  · simp only [one_mul]
    exact (shadowGraphOneIso G 1).isEdgeRegularWith_iff.mpr hG
  · have hdeg : d + (m - 1) * d = m * d := by
      calc d + (m - 1) * d = 1 * d + (m - 1) * d := by rw [one_mul]
        _ = (1 + (m - 1)) * d := (Nat.add_mul 1 (m - 1) d).symm
        _ = m * d := by rw [show 1 + (m - 1) = m by omega]
    have hlam : l + (m - 1) * l = m * l := by
      calc l + (m - 1) * l = 1 * l + (m - 1) * l := by rw [one_mul]
        _ = (1 + (m - 1)) * l := (Nat.add_mul 1 (m - 1) l).symm
        _ = m * l := by rw [show 1 + (m - 1) = m by omega]
    rw [← hdeg, ← hlam]
    refine (isEdgeRegularWith_shadowGraph_iff_of_isEdgeRegularWith hG hm2).mpr
      ⟨fun v ↦ ?_, fun u v huv ↦ ?_, fun v w hw ↦ ?_⟩
    · rw [card_distSphere_one, hG.degree_eq v]
    · rw [ncard_distSphere_one_inter_one, hG.card_commonNeighbors_eq huv]
    · have hvw : G.Adj v w :=
        SimpleGraph.edist_eq_one_iff_adj.mp (SimpleGraph.mem_distSphereFinset.mp hw)
      rw [ncard_distSphere_one_inter_one, hG.card_commonNeighbors_eq hvw]
      calc l + l + (m - 2) * l = 2 * l + (m - 2) * l := by rw [two_mul]
        _ = (2 + (m - 2)) * l := (Nat.add_mul 2 (m - 2) l).symm
        _ = m * l := by rw [show 2 + (m - 2) = m by omega]
        _ = l + (m - 1) * l := hlam.symm

/-- When `G ∈ ER(n, d, l)` and `1 < m`, `shadowGraph G m 1` is edge-regular. -/
theorem isEdgeRegular_shadowGraph_one (hG : G.IsEdgeRegularWith n d l) (hm : 1 < m) :
    (shadowGraph G m 1).IsEdgeRegular :=
  (isEdgeRegularWith_shadowGraph_one hG hm.le).isEdgeRegular

/-- Any edge-regular graph `G` yields an edge-regular `(m, 1)`-shadow `shadowGraph G m 1` for
`1 ≤ m`. -/
theorem isEdgeRegular_shadowGraph_one_of_isEdgeRegular (hG : G.IsEdgeRegular) (hm : 1 ≤ m) :
    (shadowGraph G m 1).IsEdgeRegular := by
  obtain ⟨n, d, l, h⟩ := hG
  exact (isEdgeRegularWith_shadowGraph_one h hm).isEdgeRegular

end ShadowOne

/-! ### Specialization `x = 0` (`G □ K_m`) -/

section ShadowZero

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {n d l m : ℕ}

/-- The vertex set of `shadowGraph G m 0` has cardinality `m * n` when `G` has `n` vertices. -/
theorem card_verts_shadowGraph_zero (hG : G.IsEdgeRegularWith n d l) (m : ℕ) :
    Fintype.card (V × Fin m) = m * n :=
  card_verts_shadowGraph hG m

/-- When `G ∈ ER(n, d, l)`, `shadowGraph G m 0` is regular of degree `m - 1 + d` for every
`m : ℕ` (in particular for `1 ≤ m`). -/
theorem isRegularOfDegree_shadowGraph_zero (hG : G.IsEdgeRegularWith n d l) (m : ℕ) :
    (shadowGraph G m 0).IsRegularOfDegree (m - 1 + d) := by
  intro ⟨v, i⟩
  rw [degree_shadowGraph, hG.degree_eq v, SimpleGraph.distSphereFinset_zero, Finset.card_singleton,
    mul_one, add_comm]

/-- When `G ∈ ER(n, d, l)`, `1 < m`, and `m - 2 = l`, `shadowGraph G m 0` belongs to
`ER(m * n, m - 1 + d, m - 2)`. -/
theorem isEdgeRegularWith_shadowGraph_zero (hG : G.IsEdgeRegularWith n d l) (hm : 1 < m)
    (hml : m - 2 = l) :
    (shadowGraph G m 0).IsEdgeRegularWith (m * n) (m - 1 + d) (m - 2) := by
  refine ⟨card_verts_shadowGraph_zero hG m, Nat.mul_pos (by omega) hG.pos,
    isRegularOfDegree_shadowGraph_zero hG m, fun ⟨v, i⟩ ⟨w, j⟩ hadj ↦ ?_⟩
  by_cases hij : i = j
  · subst hij
    rw [card_commonNeighbors_shadowGraph_zero_same hG m (shadowGraph_adj_same.mp hadj), hml]
  · obtain rfl : v = w := SimpleGraph.edist_eq_zero_iff.mp ((shadowGraph_adj_ne hij).mp hadj)
    exact card_commonNeighbors_shadowGraph_zero_ne G m v hij

/-- Sharp characterization of edge-regularity of `shadowGraph G m 0` for `G ∈ ER(n, d, l)` and
`1 < m`: `shadowGraph G m 0` is edge-regular if and only if `d = 0 ∨ m - 2 = l`. -/
theorem isEdgeRegular_shadowGraph_zero_iff (hG : G.IsEdgeRegularWith n d l) (hm : 1 < m) :
    (shadowGraph G m 0).IsEdgeRegular ↔ d = 0 ∨ m - 2 = l := by
  refine ⟨fun ⟨_, _, L', hS⟩ ↦ ?_, fun h ↦ ?_⟩
  · by_cases hd : d = 0
    · exact Or.inl hd
    · obtain ⟨u₀, v₀, huv⟩ := exists_adj_of_isEdgeRegularWith_pos hG (Nat.pos_of_ne_zero hd)
      let i₀ : Fin m := ⟨0, by omega⟩
      let i₁ : Fin m := ⟨1, by omega⟩
      have hi01 : i₀ ≠ i₁ := Fin.ne_of_val_ne (by dsimp [i₀, i₁]; omega)
      have hsame : L' = l := by
        have hcn := hS.card_commonNeighbors_eq (shadowGraph_adj_same.mpr huv :
          (shadowGraph G m 0).Adj (u₀, i₀) (v₀, i₀))
        rw [card_commonNeighbors_shadowGraph_zero_same hG m huv] at hcn
        exact hcn.symm
      have hne : L' = m - 2 := by
        have hadj01 : (shadowGraph G m 0).Adj (u₀, i₀) (u₀, i₁) :=
          (shadowGraph_adj_ne hi01).mpr (by simp)
        have hcn := hS.card_commonNeighbors_eq hadj01
        rw [card_commonNeighbors_shadowGraph_zero_ne G m u₀ hi01] at hcn
        exact hcn.symm
      exact Or.inr (hne.symm.trans hsame)
  · rcases h with rfl | hml
    · exact (isEdgeRegularWith_shadowGraph_zero_of_deg_zero hG hm.le).isEdgeRegular
    · exact (isEdgeRegularWith_shadowGraph_zero hG hm hml).isEdgeRegular

/-- Positive-degree characterization of edge-regularity of `shadowGraph G m 0`: when
`G ∈ ER(n, d, l)` with `0 < d` and `1 < m`, `shadowGraph G m 0` is edge-regular if and only if
`m - 2 = l`. -/
theorem isEdgeRegular_shadowGraph_zero_iff_of_pos_deg (hG : G.IsEdgeRegularWith n d l)
    (hd : 0 < d) (hm : 1 < m) :
    (shadowGraph G m 0).IsEdgeRegular ↔ m - 2 = l := by
  rw [isEdgeRegular_shadowGraph_zero_iff hG hm]
  exact or_iff_right hd.ne'

/-- When `G ∈ ER(n, d, l)` has `0 < d`, the three shadow-characterization conditions at `x = 0`
are satisfied (via `d_0 = 1` and `l_0 = 0`) if and only if `m - 2 = l`. -/
theorem shadowGraph_zero_conditions_iff (hG : G.IsEdgeRegularWith n d l) (hd : 0 < d) (m : ℕ) :
    (∃ d_0 l_0 : ℕ,
      (∀ v : V, (G.distSphereFinset v 0).card = d_0) ∧
      (∀ u v : V, G.Adj u v →
        ((G.distSphereFinset u 0 : Set V) ∩ G.distSphereFinset v 0).ncard = l_0) ∧
      (∀ v w : V, w ∈ G.distSphereFinset v 0 →
        ((G.distSphereFinset v 0 : Set V) ∩ G.distSphereFinset w 1).ncard +
          ((G.distSphereFinset v 1 : Set V) ∩ G.distSphereFinset w 0).ncard +
          (m - 2) * ((G.distSphereFinset v 0 : Set V) ∩ G.distSphereFinset w 0).ncard =
            l + (m - 1) * l_0)) ↔
      m - 2 = l := by
  refine ⟨fun ⟨_, l_0, _, h2, h3⟩ ↦ ?_, fun hml ↦ ⟨1, 0, fun v ↦ ?_, fun u v huv ↦ ?_,
    fun v w hw ↦ ?_⟩⟩
  · obtain ⟨u₀, v₀, huv⟩ := exists_adj_of_isEdgeRegularWith_pos hG hd
    have hl0 : l_0 = 0 := by
      have h0 := h2 u₀ v₀ huv
      rw [ncard_distSphere_zero_inter_zero_of_ne G (G.ne_of_adj huv)] at h0
      exact h0.symm
    have hself := h3 u₀ u₀ (by simp)
    rw [ncard_distSphere_zero_inter_one_self, ncard_distSphere_inter_symm G u₀ u₀ 1 0,
      ncard_distSphere_zero_inter_one_self, ncard_distSphere_zero_inter_self, hl0,
      zero_add, zero_add, mul_one, mul_zero, add_zero] at hself
    exact hself
  · rw [SimpleGraph.distSphereFinset_zero, Finset.card_singleton]
  · exact ncard_distSphere_zero_inter_zero_of_ne G (G.ne_of_adj huv)
  · rw [SimpleGraph.distSphereFinset_zero, Finset.mem_singleton] at hw
    subst hw
    rw [ncard_distSphere_zero_inter_one_self, ncard_distSphere_inter_symm G w w 1 0,
      ncard_distSphere_zero_inter_one_self, ncard_distSphere_zero_inter_self,
      zero_add, zero_add, mul_one, mul_zero, add_zero, hml]

/-- Specialization of the general edge-regular shadow characterization to `x = 0` when `0 < d`
and `1 < m`, showing `shadowGraph G m 0` is edge-regular if and only if the `x = 0` shadow
conditions hold (which by `shadowGraph_zero_conditions_iff` reduce to `m - 2 = l`). -/
theorem isEdgeRegular_shadowGraph_zero_char_iff (hG : G.IsEdgeRegularWith n d l)
    (hd : 0 < d) (hm : 1 < m) :
    (shadowGraph G m 0).IsEdgeRegular ↔
      ∃ d_0 l_0 : ℕ,
        (∀ v : V, (G.distSphereFinset v 0).card = d_0) ∧
        (∀ u v : V, G.Adj u v →
          ((G.distSphereFinset u 0 : Set V) ∩ G.distSphereFinset v 0).ncard = l_0) ∧
        (∀ v w : V, w ∈ G.distSphereFinset v 0 →
          ((G.distSphereFinset v 0 : Set V) ∩ G.distSphereFinset w 1).ncard +
            ((G.distSphereFinset v 1 : Set V) ∩ G.distSphereFinset w 0).ncard +
            (m - 2) * ((G.distSphereFinset v 0 : Set V) ∩ G.distSphereFinset w 0).ncard =
              l + (m - 1) * l_0) :=
  isEdgeRegular_shadowGraph_iff_of_pos_or_pos_deg hG (Or.inr hd) hm

end ShadowZero

end Papers.arxiv_2504_08587

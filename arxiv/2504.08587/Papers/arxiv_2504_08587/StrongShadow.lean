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
# Regularity, Edge-Regularity, and Strong Regularity of Graph Shadows

Exact parameter characterizations for when the single-distance `(m, x)`-shadow `shadowGraph G m x`
of an arbitrary finite simple graph `G` is regular, edge-regular, or strongly regular
(`arXiv:2504.08587`).

## Main declarations

* `Papers.arxiv_2504_08587.isRegularOfDegree_shadowGraph_iff` and
  `Papers.arxiv_2504_08587.exists_isRegularOfDegree_shadowGraph_iff`: Condition 1 characterization
  of `d'`-regularity of `shadowGraph G m x` for all `1 ≤ m`.
* `Papers.arxiv_2504_08587.isEdgeRegularWith_shadowGraph_iff`,
  `Papers.arxiv_2504_08587.isEdgeRegularWith_shadowGraph_iff_of_connected`, and
  `Papers.arxiv_2504_08587.isEdgeRegular_shadowGraph_iff`: Conditions 1–3 characterization of
  edge-regularity of `shadowGraph G m x` for `2 ≤ m` (plus `m = 1` characterizations via
  `shadowGraphOneIso`).
* `Papers.arxiv_2504_08587.isSRGWith_shadowGraph_iff`,
  `Papers.arxiv_2504_08587.isSRGWith_shadowGraph_iff_of_isEdgeRegularWith`, and
  `Papers.arxiv_2504_08587.isStronglyRegular_shadowGraph_iff`: Conditions 1–5 characterization of
  strong regularity of `shadowGraph G m x` for `2 ≤ m` (plus `m = 1` characterizations).
* `Papers.arxiv_2504_08587.card_commonNeighbors_self_add_mul_ncard` and
  `Papers.arxiv_2504_08587.isSRGWith_shadowGraph_top_fin_three`: diagonal analysis of
  Condition 4 and non-vacuity check on `shadowGraph (⊤ : SimpleGraph (Fin 3)) 2 2`.

## Source correspondence

Corresponds to `\label{thm:charShadow}` in Section 2 of `main.tex`:
* Part 1 (regularity): `isRegularOfDegree_shadowGraph_iff`,
  `exists_isRegularOfDegree_shadowGraph_iff`, `isRegularOfDegree_shadowGraph_one_iff`.
* Part 2 (edge-regularity): `isEdgeRegularWith_shadowGraph_iff`,
  `isEdgeRegularWith_shadowGraph_iff_nonempty`,
  `isEdgeRegularWith_shadowGraph_iff_of_connected`, `isEdgeRegular_shadowGraph_iff`,
  `isEdgeRegularWith_shadowGraph_one_iff`.
* Part 3 (strong regularity): `isSRGWith_shadowGraph_iff`, `isSRGWith_shadowGraph_param_iff`,
  `isSRGWith_shadowGraph_iff_of_isEdgeRegularWith`, `isStronglyRegular_shadowGraph_iff`,
  `isSRGWith_shadowGraph_one_iff`.

Note that the proofs require neither `G.Connected` nor `1 ≤ x`; the main equivalences hold for
all `x : ℕ` and arbitrary simple graphs `G` (requiring `[Nonempty V]` only for edge-regularity,
where vertex count positivity `0 < m * Fintype.card V` is part of `IsEdgeRegularWith`).

## Formalization Notes

Two scope clarifications apply to `\label{thm:charShadow}` in `arXiv:2504.08587`:
1. The source states `m ≥ 1` for all three parts, whereas the edge-regularity and
   strong-regularity characterizations require `2 ≤ m`: when `m = 1`, there are no cross-copy
   pairs in `shadowGraph G 1 x ≃g G`, so Conditions 3 and 5 are never tested (for example,
   `shadowGraph (cycleGraph 5) 1 2` is edge-regular while Condition 3 fails). For `m = 1`,
   exact characterizations are given by `isEdgeRegularWith_shadowGraph_one_iff` and
   `isSRGWith_shadowGraph_one_iff`.
2. Condition 4 in the source quantifies over all `u, v` with `u ≁ v` without `u ≠ v`. Since
   `G` is loopless, `¬ G.Adj v v` always holds, so evaluating at `u = v` reproduces the
   left-hand side of Condition 1 and would force `μ'_x = d'_x`, whereas strong regularity only
   constrains distinct non-adjacent pairs `u ≠ v` (for example,
   `shadowGraph (⊤ : SimpleGraph (Fin 3)) 2 2` is strongly regular with parameters
   `(6, 2, 1, 0)` where `0 ≠ 2`).
-/

@[expose] public section

namespace Papers.arxiv_2504_08587

open SimpleGraph

section Helpers

private lemma card_fin_prod (V : Type*) [Fintype V] (m : ℕ) :
    Fintype.card (V × Fin m) = m * Fintype.card V := by
  rw [Fintype.card_prod, Fintype.card_fin, mul_comm]

private lemma adj_commonNeighbors_shadowGraph_iff {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {m x l' : ℕ} (hm : 2 ≤ m) :
    (∀ p q : V × Fin m, (shadowGraph G m x).Adj p q →
        Fintype.card ((shadowGraph G m x).commonNeighbors p q) = l') ↔
      (∀ u v : V, G.Adj u v →
        Fintype.card (G.commonNeighbors u v) +
          (m - 1) * ((G.distSphereFinset u x : Set V) ∩ G.distSphereFinset v x).ncard = l') ∧
      (∀ v w : V, w ∈ G.distSphereFinset v x →
        ((G.distSphereFinset v 1 : Set V) ∩ G.distSphereFinset w x).ncard +
          ((G.distSphereFinset v x : Set V) ∩ G.distSphereFinset w 1).ncard +
          (m - 2) * ((G.distSphereFinset v x : Set V) ∩ G.distSphereFinset w x).ncard = l') := by
  refine ⟨fun h ↦ ⟨fun u v huv ↦ ?_, fun v w hw ↦ ?_⟩, fun ⟨h2, h3⟩ p q hadj ↦ ?_⟩
  · let i : Fin m := ⟨0, by omega⟩
    have hadj' : (shadowGraph G m x).Adj (u, i) (v, i) := shadowGraph_adj_same.mpr huv
    rw [← card_commonNeighbors_shadowGraph_same G m x u v i]
    exact h (u, i) (v, i) hadj'
  · let i : Fin m := ⟨0, by omega⟩
    let j : Fin m := ⟨1, by omega⟩
    have hij : i ≠ j := by simp [i, j, Fin.ext_iff]
    have hadj' : (shadowGraph G m x).Adj (v, i) (w, j) :=
      (shadowGraph_adj_ne hij).mpr (mem_distSphereFinset.mp hw)
    rw [← card_commonNeighbors_shadowGraph_ne G m x v w hij]
    exact h (v, i) (w, j) hadj'
  · rcases p with ⟨u, i⟩
    rcases q with ⟨v, j⟩
    by_cases hij : i = j
    · subst hij
      rw [shadowGraph_adj_same] at hadj
      rw [card_commonNeighbors_shadowGraph_same]
      exact h2 u v hadj
    · rw [shadowGraph_adj_ne hij, ← mem_distSphereFinset] at hadj
      rw [card_commonNeighbors_shadowGraph_ne G m x u v hij]
      exact h3 u v hadj

private lemma not_adj_commonNeighbors_shadowGraph_iff {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {m x mu' : ℕ} (hm : 2 ≤ m) :
    (Pairwise fun p q : V × Fin m ↦ ¬ (shadowGraph G m x).Adj p q →
        Fintype.card ((shadowGraph G m x).commonNeighbors p q) = mu') ↔
      (∀ u v : V, u ≠ v → ¬ G.Adj u v →
        Fintype.card (G.commonNeighbors u v) +
          (m - 1) * ((G.distSphereFinset u x : Set V) ∩ G.distSphereFinset v x).ncard = mu') ∧
      (∀ v w : V, w ∉ G.distSphereFinset v x →
        ((G.distSphereFinset v 1 : Set V) ∩ G.distSphereFinset w x).ncard +
          ((G.distSphereFinset v x : Set V) ∩ G.distSphereFinset w 1).ncard +
          (m - 2) * ((G.distSphereFinset v x : Set V) ∩ G.distSphereFinset w x).ncard = mu') := by
  refine ⟨fun h ↦ ⟨fun u v huv hna ↦ ?_, fun v w hw ↦ ?_⟩, fun ⟨h4, h5⟩ p q hne hna ↦ ?_⟩
  · let i : Fin m := ⟨0, by omega⟩
    have hne' : (u, i) ≠ (v, i) := by simp [huv]
    have hna' : ¬ (shadowGraph G m x).Adj (u, i) (v, i) := by
      simpa [shadowGraph_adj_same] using hna
    rw [← card_commonNeighbors_shadowGraph_same G m x u v i]
    exact h hne' hna'
  · let i : Fin m := ⟨0, by omega⟩
    let j : Fin m := ⟨1, by omega⟩
    have hij : i ≠ j := by simp [i, j, Fin.ext_iff]
    have hne' : (v, i) ≠ (w, j) := by simp [hij]
    have hna' : ¬ (shadowGraph G m x).Adj (v, i) (w, j) := by
      rw [shadowGraph_adj_ne hij, ← mem_distSphereFinset]
      exact hw
    rw [← card_commonNeighbors_shadowGraph_ne G m x v w hij]
    exact h hne' hna'
  · rcases p with ⟨u, i⟩
    rcases q with ⟨v, j⟩
    by_cases hij : i = j
    · subst hij
      have huv : u ≠ v := fun heq ↦ hne (by simp [heq])
      have hna' : ¬ G.Adj u v := by simpa [shadowGraph_adj_same] using hna
      rw [card_commonNeighbors_shadowGraph_same]
      exact h4 u v huv hna'
    · have hw : v ∉ G.distSphereFinset u x := by
        rw [shadowGraph_adj_ne hij, ← mem_distSphereFinset] at hna
        exact hna
      rw [card_commonNeighbors_shadowGraph_ne G m x u v hij]
      exact h5 u v hw

end Helpers

/-! ### Part 1: Regularity of `shadowGraph` -/

section Regularity

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- For `1 ≤ m`, `shadowGraph G m x` is `d'`-regular iff every `v : V` satisfies
`G.degree v + (m - 1) * (G.distSphereFinset v x).card = d'`. Holds without assuming `G.Connected` or
`1 ≤ x`. -/
theorem isRegularOfDegree_shadowGraph_iff {m x d' : ℕ} (hm : 1 ≤ m) :
    (shadowGraph G m x).IsRegularOfDegree d' ↔
      ∀ v : V, G.degree v + (m - 1) * (G.distSphereFinset v x).card = d' := by
  refine ⟨fun hreg v ↦ ?_, fun h ⟨v, i⟩ ↦ ?_⟩
  · have h := hreg (v, ⟨0, hm⟩)
    rwa [degree_shadowGraph] at h
  · rw [degree_shadowGraph]
    exact h v

/-- For `1 ≤ m`, `shadowGraph G m x` is regular for some degree iff
`G.degree v + (m - 1) * (G.distSphereFinset v x).card` is constant across `v : V`. -/
theorem exists_isRegularOfDegree_shadowGraph_iff {m x : ℕ} (hm : 1 ≤ m) :
    (∃ d', (shadowGraph G m x).IsRegularOfDegree d') ↔
      ∃ d', ∀ v : V, G.degree v + (m - 1) * (G.distSphereFinset v x).card = d' :=
  exists_congr fun _ ↦ isRegularOfDegree_shadowGraph_iff hm

/-- For `m = 1`, `shadowGraph G 1 x` is `d'`-regular iff `G` is `d'`-regular. -/
theorem isRegularOfDegree_shadowGraph_one_iff {x d' : ℕ} :
    (shadowGraph G 1 x).IsRegularOfDegree d' ↔ G.IsRegularOfDegree d' := by
  rw [isRegularOfDegree_shadowGraph_iff (m := 1) le_rfl]
  simp [SimpleGraph.IsRegularOfDegree]

end Regularity

/-! ### Part 2: Edge-regularity of `shadowGraph` -/

section EdgeRegularity

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Characterization of edge-regularity for `shadowGraph G m x` when `2 ≤ m` and `Nonempty V`:
`(shadowGraph G m x).IsEdgeRegularWith (m * Fintype.card V) d' l'` holds iff Conditions 1, 2,
and 3 hold. Valid without assuming `G.Connected` or `1 ≤ x`. -/
theorem isEdgeRegularWith_shadowGraph_iff [Nonempty V] {m x d' l' : ℕ} (hm : 2 ≤ m) :
    (shadowGraph G m x).IsEdgeRegularWith (m * Fintype.card V) d' l' ↔
      (∀ v : V, G.degree v + (m - 1) * (G.distSphereFinset v x).card = d') ∧
      (∀ u v : V, G.Adj u v →
        Fintype.card (G.commonNeighbors u v) +
          (m - 1) * ((G.distSphereFinset u x : Set V) ∩ G.distSphereFinset v x).ncard = l') ∧
      (∀ v w : V, w ∈ G.distSphereFinset v x →
        ((G.distSphereFinset v 1 : Set V) ∩ G.distSphereFinset w x).ncard +
          ((G.distSphereFinset v x : Set V) ∩ G.distSphereFinset w 1).ncard +
          (m - 2) * ((G.distSphereFinset v x : Set V) ∩ G.distSphereFinset w x).ncard = l') := by
  rw [SimpleGraph.isEdgeRegularWith_iff, card_fin_prod, eq_self_iff_true, true_and,
    and_iff_right (Nat.mul_pos (by omega) Fintype.card_pos),
    isRegularOfDegree_shadowGraph_iff (by omega), adj_commonNeighbors_shadowGraph_iff hm]

/-- Unassumed-nonemptiness variant of `isEdgeRegularWith_shadowGraph_iff` making `Nonempty V`
explicit on the right-hand side. -/
theorem isEdgeRegularWith_shadowGraph_iff_nonempty {m x d' l' : ℕ} (hm : 2 ≤ m) :
    (shadowGraph G m x).IsEdgeRegularWith (m * Fintype.card V) d' l' ↔
      Nonempty V ∧
      (∀ v : V, G.degree v + (m - 1) * (G.distSphereFinset v x).card = d') ∧
      (∀ u v : V, G.Adj u v →
        Fintype.card (G.commonNeighbors u v) +
          (m - 1) * ((G.distSphereFinset u x : Set V) ∩ G.distSphereFinset v x).ncard = l') ∧
      (∀ v w : V, w ∈ G.distSphereFinset v x →
        ((G.distSphereFinset v 1 : Set V) ∩ G.distSphereFinset w x).ncard +
          ((G.distSphereFinset v x : Set V) ∩ G.distSphereFinset w 1).ncard +
          (m - 2) * ((G.distSphereFinset v x : Set V) ∩ G.distSphereFinset w x).ncard = l') := by
  refine ⟨fun h ↦ ?_, fun ⟨hne, hrest⟩ ↦ (isEdgeRegularWith_shadowGraph_iff hm).mpr hrest⟩
  have hne : Nonempty V := Fintype.card_pos_iff.mp (Nat.pos_of_mul_pos_left h.pos)
  exact ⟨hne, (isEdgeRegularWith_shadowGraph_iff hm).mp h⟩

/-- Arbitrary-parameter variant of `isEdgeRegularWith_shadowGraph_iff` for any `n : ℕ`. -/
theorem isEdgeRegularWith_shadowGraph_param_iff [Nonempty V] {m x n d' l' : ℕ} (hm : 2 ≤ m) :
    (shadowGraph G m x).IsEdgeRegularWith n d' l' ↔
      n = m * Fintype.card V ∧
      (∀ v : V, G.degree v + (m - 1) * (G.distSphereFinset v x).card = d') ∧
      (∀ u v : V, G.Adj u v →
        Fintype.card (G.commonNeighbors u v) +
          (m - 1) * ((G.distSphereFinset u x : Set V) ∩ G.distSphereFinset v x).ncard = l') ∧
      (∀ v w : V, w ∈ G.distSphereFinset v x →
        ((G.distSphereFinset v 1 : Set V) ∩ G.distSphereFinset w x).ncard +
          ((G.distSphereFinset v x : Set V) ∩ G.distSphereFinset w 1).ncard +
          (m - 2) * ((G.distSphereFinset v x : Set V) ∩ G.distSphereFinset w x).ncard = l') := by
  refine ⟨fun h ↦ ?_, fun ⟨hn, hrest⟩ ↦ hn ▸ (isEdgeRegularWith_shadowGraph_iff hm).mpr hrest⟩
  have hcard : n = m * Fintype.card V := h.card_eq.symm.trans (card_fin_prod V m)
  exact ⟨hcard, (isEdgeRegularWith_shadowGraph_iff hm).mp (hcard ▸ h)⟩

/-- Connected-graph specialization of `isEdgeRegularWith_shadowGraph_iff` directly matching the
connectedness hypothesis on `G`. -/
theorem isEdgeRegularWith_shadowGraph_iff_of_connected (hconn : G.Connected) {m x d' l' : ℕ}
    (hm : 2 ≤ m) :
    (shadowGraph G m x).IsEdgeRegularWith (m * Fintype.card V) d' l' ↔
      (∀ v : V, G.degree v + (m - 1) * (G.distSphereFinset v x).card = d') ∧
      (∀ u v : V, G.Adj u v →
        Fintype.card (G.commonNeighbors u v) +
          (m - 1) * ((G.distSphereFinset u x : Set V) ∩ G.distSphereFinset v x).ncard = l') ∧
      (∀ v w : V, w ∈ G.distSphereFinset v x →
        ((G.distSphereFinset v 1 : Set V) ∩ G.distSphereFinset w x).ncard +
          ((G.distSphereFinset v x : Set V) ∩ G.distSphereFinset w 1).ncard +
          (m - 2) * ((G.distSphereFinset v x : Set V) ∩ G.distSphereFinset w x).ncard = l') := by
  have := hconn.nonempty
  exact isEdgeRegularWith_shadowGraph_iff hm

/-- Variant of `isEdgeRegularWith_shadowGraph_iff` writing Condition 3 directly with
`G.neighborSet` instead of `G.distSphereFinset _ 1`. -/
theorem isEdgeRegularWith_shadowGraph_iff_neighborSet [Nonempty V] {m x d' l' : ℕ}
    (hm : 2 ≤ m) :
    (shadowGraph G m x).IsEdgeRegularWith (m * Fintype.card V) d' l' ↔
      (∀ v : V, G.degree v + (m - 1) * (G.distSphereFinset v x).card = d') ∧
      (∀ u v : V, G.Adj u v →
        Fintype.card (G.commonNeighbors u v) +
          (m - 1) * ((G.distSphereFinset u x : Set V) ∩ G.distSphereFinset v x).ncard = l') ∧
      (∀ v w : V, w ∈ G.distSphereFinset v x →
        (G.neighborSet v ∩ (G.distSphereFinset w x : Set V)).ncard +
          ((G.distSphereFinset v x : Set V) ∩ G.neighborSet w).ncard +
          (m - 2) * ((G.distSphereFinset v x : Set V) ∩ G.distSphereFinset w x).ncard = l') := by
  rw [isEdgeRegularWith_shadowGraph_iff hm]
  simp only [distSphere_one_coe]

/-- Unparameterized characterization of `(shadowGraph G m x).IsEdgeRegular` for `2 ≤ m` and
`Nonempty V`. -/
theorem isEdgeRegular_shadowGraph_iff [Nonempty V] {m x : ℕ} (hm : 2 ≤ m) :
    (shadowGraph G m x).IsEdgeRegular ↔
      ∃ d' l',
        (∀ v : V, G.degree v + (m - 1) * (G.distSphereFinset v x).card = d') ∧
        (∀ u v : V, G.Adj u v →
          Fintype.card (G.commonNeighbors u v) +
            (m - 1) * ((G.distSphereFinset u x : Set V) ∩ G.distSphereFinset v x).ncard = l') ∧
        (∀ v w : V, w ∈ G.distSphereFinset v x →
          ((G.distSphereFinset v 1 : Set V) ∩ G.distSphereFinset w x).ncard +
            ((G.distSphereFinset v x : Set V) ∩ G.distSphereFinset w 1).ncard +
            (m - 2) * ((G.distSphereFinset v x : Set V) ∩ G.distSphereFinset w x).ncard = l') := by
  refine ⟨fun ⟨n, d', l', h⟩ ↦ ⟨d', l', ?_⟩,
    fun ⟨d', l', h⟩ ↦ ⟨m * Fintype.card V, d', l', (isEdgeRegularWith_shadowGraph_iff hm).mpr h⟩⟩
  have hcard : n = m * Fintype.card V := h.card_eq.symm.trans (card_fin_prod V m)
  exact (isEdgeRegularWith_shadowGraph_iff hm).mp (hcard ▸ h)

/-- Connected-graph specialization of `isEdgeRegular_shadowGraph_iff`. -/
theorem isEdgeRegular_shadowGraph_iff_of_connected (hconn : G.Connected) {m x : ℕ} (hm : 2 ≤ m) :
    (shadowGraph G m x).IsEdgeRegular ↔
      ∃ d' l',
        (∀ v : V, G.degree v + (m - 1) * (G.distSphereFinset v x).card = d') ∧
        (∀ u v : V, G.Adj u v →
          Fintype.card (G.commonNeighbors u v) +
            (m - 1) * ((G.distSphereFinset u x : Set V) ∩ G.distSphereFinset v x).ncard = l') ∧
        (∀ v w : V, w ∈ G.distSphereFinset v x →
          ((G.distSphereFinset v 1 : Set V) ∩ G.distSphereFinset w x).ncard +
            ((G.distSphereFinset v x : Set V) ∩ G.distSphereFinset w 1).ncard +
            (m - 2) * ((G.distSphereFinset v x : Set V) ∩ G.distSphereFinset w x).ncard = l') := by
  have := hconn.nonempty
  exact isEdgeRegular_shadowGraph_iff hm

/-- For `m = 1`, `shadowGraph G 1 x` is edge-regular with parameters `(Fintype.card V, d', l')`
iff `G` is edge-regular with parameters `(Fintype.card V, d', l')` (Condition 3 is absent). -/
theorem isEdgeRegularWith_shadowGraph_one_iff {x d' l' : ℕ} :
    (shadowGraph G 1 x).IsEdgeRegularWith (Fintype.card V) d' l' ↔
      G.IsEdgeRegularWith (Fintype.card V) d' l' :=
  (shadowGraphOneIso G x).isEdgeRegularWith_iff

/-- For `m = 1`, `shadowGraph G 1 x` is edge-regular iff `G` is edge-regular. -/
theorem isEdgeRegular_shadowGraph_one_iff {x : ℕ} :
    (shadowGraph G 1 x).IsEdgeRegular ↔ G.IsEdgeRegular :=
  (shadowGraphOneIso G x).isEdgeRegular_iff

end EdgeRegularity

/-! ### Part 3: Strong regularity of `shadowGraph` -/

section StrongRegularity

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Characterization of strong regularity for `shadowGraph G m x` when `2 ≤ m`:
`(shadowGraph G m x).IsSRGWith (m * Fintype.card V) d' l' mu'` holds iff Conditions 1–5 hold
(with Condition 4 restricted to distinct non-adjacent pairs `u ≠ v`). Valid without assuming
`G.Connected`, `Nonempty V`, or `1 ≤ x`. -/
theorem isSRGWith_shadowGraph_iff {m x d' l' mu' : ℕ} (hm : 2 ≤ m) :
    (shadowGraph G m x).IsSRGWith (m * Fintype.card V) d' l' mu' ↔
      (∀ v : V, G.degree v + (m - 1) * (G.distSphereFinset v x).card = d') ∧
      (∀ u v : V, G.Adj u v →
        Fintype.card (G.commonNeighbors u v) +
          (m - 1) * ((G.distSphereFinset u x : Set V) ∩ G.distSphereFinset v x).ncard = l') ∧
      (∀ v w : V, w ∈ G.distSphereFinset v x →
        ((G.distSphereFinset v 1 : Set V) ∩ G.distSphereFinset w x).ncard +
          ((G.distSphereFinset v x : Set V) ∩ G.distSphereFinset w 1).ncard +
          (m - 2) * ((G.distSphereFinset v x : Set V) ∩ G.distSphereFinset w x).ncard = l') ∧
      (∀ u v : V, u ≠ v → ¬ G.Adj u v →
        Fintype.card (G.commonNeighbors u v) +
          (m - 1) * ((G.distSphereFinset u x : Set V) ∩ G.distSphereFinset v x).ncard = mu') ∧
      (∀ v w : V, w ∉ G.distSphereFinset v x →
        ((G.distSphereFinset v 1 : Set V) ∩ G.distSphereFinset w x).ncard +
          ((G.distSphereFinset v x : Set V) ∩ G.distSphereFinset w 1).ncard +
          (m - 2) * ((G.distSphereFinset v x : Set V) ∩ G.distSphereFinset w x).ncard = mu') := by
  refine ⟨fun h ↦ ?_, fun ⟨h1, h2, h3, h4, h5⟩ ↦ ?_⟩
  · have hadj := (adj_commonNeighbors_shadowGraph_iff hm).mp h.of_adj
    have hnadj := (not_adj_commonNeighbors_shadowGraph_iff hm).mp h.of_not_adj
    exact ⟨(isRegularOfDegree_shadowGraph_iff (by omega)).mp h.regular,
      hadj.1, hadj.2, hnadj.1, hnadj.2⟩
  · exact
      { card := card_fin_prod V m
        regular := (isRegularOfDegree_shadowGraph_iff (by omega)).mpr h1
        of_adj := (adj_commonNeighbors_shadowGraph_iff hm).mpr ⟨h2, h3⟩
        of_not_adj := (not_adj_commonNeighbors_shadowGraph_iff hm).mpr ⟨h4, h5⟩ }

/-- Arbitrary-parameter variant of `isSRGWith_shadowGraph_iff` for any vertex count `n : ℕ`. -/
theorem isSRGWith_shadowGraph_param_iff {m x n d' l' mu' : ℕ} (hm : 2 ≤ m) :
    (shadowGraph G m x).IsSRGWith n d' l' mu' ↔
      n = m * Fintype.card V ∧
      (∀ v : V, G.degree v + (m - 1) * (G.distSphereFinset v x).card = d') ∧
      (∀ u v : V, G.Adj u v →
        Fintype.card (G.commonNeighbors u v) +
          (m - 1) * ((G.distSphereFinset u x : Set V) ∩ G.distSphereFinset v x).ncard = l') ∧
      (∀ v w : V, w ∈ G.distSphereFinset v x →
        ((G.distSphereFinset v 1 : Set V) ∩ G.distSphereFinset w x).ncard +
          ((G.distSphereFinset v x : Set V) ∩ G.distSphereFinset w 1).ncard +
          (m - 2) * ((G.distSphereFinset v x : Set V) ∩ G.distSphereFinset w x).ncard = l') ∧
      (∀ u v : V, u ≠ v → ¬ G.Adj u v →
        Fintype.card (G.commonNeighbors u v) +
          (m - 1) * ((G.distSphereFinset u x : Set V) ∩ G.distSphereFinset v x).ncard = mu') ∧
      (∀ v w : V, w ∉ G.distSphereFinset v x →
        ((G.distSphereFinset v 1 : Set V) ∩ G.distSphereFinset w x).ncard +
          ((G.distSphereFinset v x : Set V) ∩ G.distSphereFinset w 1).ncard +
          (m - 2) * ((G.distSphereFinset v x : Set V) ∩ G.distSphereFinset w x).ncard = mu') := by
  refine ⟨fun h ↦ ?_, fun ⟨hn, hrest⟩ ↦ hn ▸ (isSRGWith_shadowGraph_iff hm).mpr hrest⟩
  have hcard : n = m * Fintype.card V := h.card.symm.trans (card_fin_prod V m)
  exact ⟨hcard, (isSRGWith_shadowGraph_iff hm).mp (hcard ▸ h)⟩

/-- Given that `shadowGraph G m x` is already `(m * Fintype.card V, d', l')`-edge-regular with
`2 ≤ m`, strong regularity with parameter `mu'` reduces to Conditions 4 and 5. -/
theorem isSRGWith_shadowGraph_iff_of_isEdgeRegularWith {m x d' l' mu' : ℕ} (hm : 2 ≤ m)
    (hER : (shadowGraph G m x).IsEdgeRegularWith (m * Fintype.card V) d' l') :
    (shadowGraph G m x).IsSRGWith (m * Fintype.card V) d' l' mu' ↔
      (∀ u v : V, u ≠ v → ¬ G.Adj u v →
        Fintype.card (G.commonNeighbors u v) +
          (m - 1) * ((G.distSphereFinset u x : Set V) ∩ G.distSphereFinset v x).ncard = mu') ∧
      (∀ v w : V, w ∉ G.distSphereFinset v x →
        ((G.distSphereFinset v 1 : Set V) ∩ G.distSphereFinset w x).ncard +
          ((G.distSphereFinset v x : Set V) ∩ G.distSphereFinset w 1).ncard +
          (m - 2) * ((G.distSphereFinset v x : Set V) ∩ G.distSphereFinset w x).ncard = mu') := by
  rw [hER.isSRGWith_iff, not_adj_commonNeighbors_shadowGraph_iff hm]

/-- Variant of `isSRGWith_shadowGraph_iff` writing Conditions 3 and 5 directly with
`G.neighborSet` instead of `G.distSphereFinset _ 1`. -/
theorem isSRGWith_shadowGraph_iff_neighborSet {m x d' l' mu' : ℕ} (hm : 2 ≤ m) :
    (shadowGraph G m x).IsSRGWith (m * Fintype.card V) d' l' mu' ↔
      (∀ v : V, G.degree v + (m - 1) * (G.distSphereFinset v x).card = d') ∧
      (∀ u v : V, G.Adj u v →
        Fintype.card (G.commonNeighbors u v) +
          (m - 1) * ((G.distSphereFinset u x : Set V) ∩ G.distSphereFinset v x).ncard = l') ∧
      (∀ v w : V, w ∈ G.distSphereFinset v x →
        (G.neighborSet v ∩ (G.distSphereFinset w x : Set V)).ncard +
          ((G.distSphereFinset v x : Set V) ∩ G.neighborSet w).ncard +
          (m - 2) * ((G.distSphereFinset v x : Set V) ∩ G.distSphereFinset w x).ncard = l') ∧
      (∀ u v : V, u ≠ v → ¬ G.Adj u v →
        Fintype.card (G.commonNeighbors u v) +
          (m - 1) * ((G.distSphereFinset u x : Set V) ∩ G.distSphereFinset v x).ncard = mu') ∧
      (∀ v w : V, w ∉ G.distSphereFinset v x →
        (G.neighborSet v ∩ (G.distSphereFinset w x : Set V)).ncard +
          ((G.distSphereFinset v x : Set V) ∩ G.neighborSet w).ncard +
          (m - 2) * ((G.distSphereFinset v x : Set V) ∩ G.distSphereFinset w x).ncard = mu') := by
  rw [isSRGWith_shadowGraph_iff hm]
  simp only [distSphere_one_coe]

/-- Unparameterized characterization of `(shadowGraph G m x).IsStronglyRegular` for `2 ≤ m`. -/
theorem isStronglyRegular_shadowGraph_iff {m x : ℕ} (hm : 2 ≤ m) :
    (shadowGraph G m x).IsStronglyRegular ↔
      ∃ d' l' mu',
        (∀ v : V, G.degree v + (m - 1) * (G.distSphereFinset v x).card = d') ∧
        (∀ u v : V, G.Adj u v →
          Fintype.card (G.commonNeighbors u v) +
            (m - 1) * ((G.distSphereFinset u x : Set V) ∩ G.distSphereFinset v x).ncard = l') ∧
        (∀ v w : V, w ∈ G.distSphereFinset v x →
          ((G.distSphereFinset v 1 : Set V) ∩ G.distSphereFinset w x).ncard +
            ((G.distSphereFinset v x : Set V) ∩ G.distSphereFinset w 1).ncard +
            (m - 2) * ((G.distSphereFinset v x : Set V) ∩ G.distSphereFinset w x).ncard = l') ∧
        (∀ u v : V, u ≠ v → ¬ G.Adj u v →
          Fintype.card (G.commonNeighbors u v) +
            (m - 1) * ((G.distSphereFinset u x : Set V) ∩ G.distSphereFinset v x).ncard = mu') ∧
        (∀ v w : V, w ∉ G.distSphereFinset v x →
          ((G.distSphereFinset v 1 : Set V) ∩ G.distSphereFinset w x).ncard +
            ((G.distSphereFinset v x : Set V) ∩ G.distSphereFinset w 1).ncard +
            (m - 2) * ((G.distSphereFinset v x : Set V) ∩ G.distSphereFinset w x).ncard = mu') := by
  refine ⟨fun ⟨n, d', l', mu', h⟩ ↦ ⟨d', l', mu', ?_⟩,
    fun ⟨d', l', mu', h⟩ ↦
      ⟨m * Fintype.card V, d', l', mu', (isSRGWith_shadowGraph_iff hm).mpr h⟩⟩
  have hcard : n = m * Fintype.card V := h.card.symm.trans (card_fin_prod V m)
  exact (isSRGWith_shadowGraph_iff hm).mp (hcard ▸ h)

/-- For `m = 1`, `shadowGraph G 1 x` is strongly regular with parameters
`(Fintype.card V, d', l', mu')` iff `G` is strongly regular with those parameters (Conditions 3
and 5 are absent). -/
theorem isSRGWith_shadowGraph_one_iff {x d' l' mu' : ℕ} :
    (shadowGraph G 1 x).IsSRGWith (Fintype.card V) d' l' mu' ↔
      G.IsSRGWith (Fintype.card V) d' l' mu' :=
  (shadowGraphOneIso G x).isSRGWith_iff

/-- For `m = 1`, `shadowGraph G 1 x` is strongly regular iff `G` is strongly regular. -/
theorem isStronglyRegular_shadowGraph_one_iff {x : ℕ} :
    (shadowGraph G 1 x).IsStronglyRegular ↔ G.IsStronglyRegular :=
  (shadowGraphOneIso G x).isStronglyRegular_iff

end StrongRegularity

/-! ### Diagonal evaluation of Condition 4 and non-vacuity check -/

section ConditionFourAnalysis

variable {V : Type*} [Fintype V]

/-- On the diagonal `u = v`, the expression appearing in Condition 4 collapses to the expression
appearing in Condition 1. -/
theorem card_commonNeighbors_self_add_mul_ncard (G : SimpleGraph V) [DecidableRel G.Adj]
    (m x : ℕ) (v : V) :
    Fintype.card (G.commonNeighbors v v) +
        (m - 1) * ((G.distSphereFinset v x : Set V) ∩ G.distSphereFinset v x).ncard =
      G.degree v + (m - 1) * (G.distSphereFinset v x).card := by
  rw [Set.fintypeCard_eq_ncard, SimpleGraph.commonNeighbors, Set.inter_self,
    SimpleGraph.ncard_neighborSet, ncard_distSphere_inter_self]

/-- Any graph `G` on a nonempty vertex type satisfying Condition 1 with `d'` and Condition 4
without `u ≠ v` with `mu'` must have `mu' = d'`. -/
theorem eq_of_cond1_of_cond4_without_ne [Nonempty V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {m x d' mu' : ℕ}
    (h1 : ∀ v : V, G.degree v + (m - 1) * (G.distSphereFinset v x).card = d')
    (h4 : ∀ u v : V, ¬ G.Adj u v →
      Fintype.card (G.commonNeighbors u v) +
        (m - 1) * ((G.distSphereFinset u x : Set V) ∩ G.distSphereFinset v x).ncard = mu') :
    mu' = d' := by
  obtain ⟨v⟩ := ‹Nonempty V›
  have hdiag := h4 v v (G.loopless.irrefl v)
  rw [card_commonNeighbors_self_add_mul_ncard] at hdiag
  exact hdiag.symm.trans (h1 v)

/-- Non-vacuity check on `⊤ : SimpleGraph (Fin 3)`: `shadowGraph (⊤ : SimpleGraph (Fin 3)) 2 2`
is strongly regular with parameters `(6, 2, 1, 0)` (illustrating `mu' ≠ d'`). -/
theorem isSRGWith_shadowGraph_top_fin_three :
    (shadowGraph (⊤ : SimpleGraph (Fin 3)) 2 2).IsSRGWith 6 2 1 0 := by
  have hdist : ∀ v : Fin 3, (⊤ : SimpleGraph (Fin 3)).distSphereFinset v 2 = ∅ := by
    intro v
    ext w
    simp only [mem_distSphereFinset, Finset.notMem_empty, iff_false]
    by_cases hvw : v = w
    · subst hvw; simp
    · rw [edist_top_of_ne hvw]; decide
  change (shadowGraph (⊤ : SimpleGraph (Fin 3)) 2 2).IsSRGWith
    (2 * Fintype.card (Fin 3)) 2 1 0
  refine (isSRGWith_shadowGraph_iff (by omega)).mpr ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro v
    have hdeg : (⊤ : SimpleGraph (Fin 3)).degree v = 2 := IsRegularOfDegree.top v
    simp [hdist v, hdeg]
  · intro u v huv
    rw [hdist u, hdist v]
    simp [card_commonNeighbors_top huv.ne]
  · intro v w hw
    simp [hdist v] at hw
  · intro u v huv hna
    exact (hna ((top_adj u v).mpr huv)).elim
  · intro v w _
    rw [hdist v, hdist w]
    simp

end ConditionFourAnalysis

end Papers.arxiv_2504_08587

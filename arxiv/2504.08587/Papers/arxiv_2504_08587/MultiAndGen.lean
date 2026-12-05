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
# Multi-Distance and Generalized Graph Shadows

Characterization of edge-regularity for multi-distance shadows `multiShadowGraph G m X` and
self-indexed generalized shadows `genShadowGraph G G x` of edge-regular graphs, together with the
sharp characterization of edge-regularity for `genShadowGraph G G 1` (`arXiv:2504.08587`,
Sections 3 and 4).

## Main declarations

* `Papers.arxiv_2504_08587.isRegularOfDegree_multiShadowGraph_iff`,
  `Papers.arxiv_2504_08587.exists_isRegularOfDegree_multiShadowGraph_iff`: regularity criteria
  for `multiShadowGraph G m X` when `1 < m`.
* `Papers.arxiv_2504_08587.isEdgeRegularWith_multiShadowGraph_of_conds`,
  `Papers.arxiv_2504_08587.isEdgeRegularWith_multiShadowGraph_iff`,
  `Papers.arxiv_2504_08587.isEdgeRegular_multiShadowGraph_iff_of_pos_deg`,
  `Papers.arxiv_2504_08587.isEdgeRegular_multiShadowGraph_iff`: edge-regularity
  characterizations for `multiShadowGraph G m X`.
* `Papers.arxiv_2504_08587.isRegularOfDegree_genShadowGraph_self_iff`,
  `Papers.arxiv_2504_08587.exists_isRegularOfDegree_genShadowGraph_self_iff`: regularity
  criteria for `genShadowGraph G G x`.
* `Papers.arxiv_2504_08587.isEdgeRegularWith_genShadowGraph_self_of_conds`,
  `Papers.arxiv_2504_08587.isEdgeRegularWith_genShadowGraph_self_iff`,
  `Papers.arxiv_2504_08587.isEdgeRegular_genShadowGraph_self_iff`: unconditional
  edge-regularity characterization for `genShadowGraph G G x`.
* `Papers.arxiv_2504_08587.isEdgeRegularWith_genShadowGraph_self_one_of_deg_zero`,
  `Papers.arxiv_2504_08587.isEdgeRegularWith_genShadowGraph_self_one_of_triFree`,
  `Papers.arxiv_2504_08587.isEdgeRegularWith_genShadowGraph_self_one_of_deg_eq_succ`,
  `Papers.arxiv_2504_08587.isEdgeRegular_genShadowGraph_self_one_of_eq_zero_or_succ`,
  `Papers.arxiv_2504_08587.isEdgeRegular_genShadowGraph_self_one_iff`: sharp
  characterization `d = 0 ∨ l = 0 ∨ d = l + 1` for `genShadowGraph G G 1`.

## Source correspondence

Corresponds to Sections 3 and 4 of `main.tex`:
* `\label{thm:charMultShadowER}`: `isEdgeRegular_multiShadowGraph_iff`,
  `isEdgeRegular_multiShadowGraph_iff_of_pos_deg`, `isEdgeRegularWith_multiShadowGraph_of_conds`,
  `isEdgeRegularWith_multiShadowGraph_iff`.
* `\label{thm: GeneralizedGGShadow}`: `isEdgeRegular_genShadowGraph_self_iff`,
  `isEdgeRegularWith_genShadowGraph_self_of_conds`,
  `isEdgeRegularWith_genShadowGraph_self_iff`.
* `\label{cor:GeneralizedShadowERGG}`: `isEdgeRegular_genShadowGraph_self_one_iff`,
  `isEdgeRegular_genShadowGraph_self_one_of_eq_zero_or_succ`,
  `isEdgeRegularWith_genShadowGraph_self_one_of_deg_zero`,
  `isEdgeRegularWith_genShadowGraph_self_one_of_triFree`,
  `isEdgeRegularWith_genShadowGraph_self_one_of_deg_eq_succ`.

## Formalization Notes

* In `\label{thm:charMultShadowER}`, the hypothesis `1 < m` (from `\label{def: MultiShadow}`) is
  omitted in the theorem text; moreover, when `d = 0` and `0 ∈ X`, `multiShadowGraph G m X`
  can be edge-regular while the third condition fails for arbitrary `l` in `ER(n, 0, l)` (the
  standing restriction `∀ k ∈ X, 1 ≤ k` from `\label{def: MultiShadow}`, or `0 < d`, restores the
  equivalence).
* `\label{cor:GeneralizedShadowERGG}` is false as stated without an additional condition: for
  `G ∈ ER(n, d, l)`, `genShadowGraph G G 1` is edge-regular if and only if
  `d = 0 ∨ l = 0 ∨ d = l + 1`.
-/

@[expose] public section

namespace Papers.arxiv_2504_08587

open SimpleGraph

/-! ### Auxiliary graph-degree and cancellation lemmas -/

section Helpers

private lemma adj_of_deg_pos {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {d : ℕ} (hdeg : G.IsRegularOfDegree d) (hd : 0 < d) (v : V) : ∃ u : V, G.Adj v u := by
  have hcard : 0 < (G.neighborFinset v).card := by
    rw [SimpleGraph.card_neighborFinset_eq_degree, hdeg v]
    exact hd
  obtain ⟨u, hu⟩ := Finset.card_pos.mp hcard
  exact ⟨u, (SimpleGraph.mem_neighborFinset G v u).mp hu⟩

private lemma not_adj_of_deg_zero {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hdeg : G.IsRegularOfDegree 0) (u v : V) : ¬ G.Adj u v := by
  intro hadj
  have hmem : v ∈ G.neighborFinset u := (SimpleGraph.mem_neighborFinset G u v).mpr hadj
  have hcard := Finset.card_pos.mpr ⟨v, hmem⟩
  rw [SimpleGraph.card_neighborFinset_eq_degree, hdeg u] at hcard
  exact Nat.lt_irrefl 0 hcard

private lemma not_mem_distSphere_of_deg_zero {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hdeg : G.IsRegularOfDegree 0) {v w : V} {k : ℕ} (hk : 1 ≤ k) :
    w ∉ G.distSphereFinset v k := by
  intro hw
  rw [SimpleGraph.mem_distSphereFinset] at hw
  obtain ⟨p, hp⟩ := SimpleGraph.exists_walk_of_edist_eq_coe hw
  cases p with
  | nil => simp at hp; omega
  | @cons _ z _ hadj _ => exact not_adj_of_deg_zero hdeg v z hadj

end Helpers

/-! ### Multi-distance shadows (`multiShadowGraph`) -/

section MultiShadowER

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- A `(m, X)`-shadow (`1 < m`) of a `d`-regular graph is `(d + (m - 1) * dbar)`-regular if and
only if every vertex has `X`-sphere sum equal to `dbar`. -/
theorem isRegularOfDegree_multiShadowGraph_iff {d m : ℕ} {X : Finset ℕ}
    (hG : G.IsRegularOfDegree d) (hm : 1 < m) (dbar : ℕ) :
    (multiShadowGraph G m X).IsRegularOfDegree (d + (m - 1) * dbar) ↔
      ∀ v : V, ∑ k ∈ X, (G.distSphereFinset v k).card = dbar := by
  refine ⟨fun hreg v ↦ ?_, fun h1 ⟨v, i⟩ ↦ ?_⟩
  · have hdeg := hreg (v, ⟨0, by omega⟩)
    rw [degree_multiShadowGraph, hG v] at hdeg
    exact Nat.mul_left_cancel (by omega) (Nat.add_left_cancel hdeg)
  · rw [degree_multiShadowGraph, hG v, h1 v]

/-- A `(m, X)`-shadow (`1 < m`) of a nonempty `d`-regular graph is regular if and only if the
`X`-sphere sum is constant across `V`. -/
theorem exists_isRegularOfDegree_multiShadowGraph_iff [Nonempty V] {d m : ℕ} {X : Finset ℕ}
    (hG : G.IsRegularOfDegree d) (hm : 1 < m) :
    (∃ D : ℕ, (multiShadowGraph G m X).IsRegularOfDegree D) ↔
      ∃ dbar : ℕ, ∀ v : V, ∑ k ∈ X, (G.distSphereFinset v k).card = dbar := by
  refine ⟨fun ⟨D, hreg⟩ ↦ ?_, fun ⟨dbar, h1⟩ ↦
    ⟨d + (m - 1) * dbar, (isRegularOfDegree_multiShadowGraph_iff hG hm dbar).mpr h1⟩⟩
  obtain ⟨v₀⟩ := ‹Nonempty V›
  refine ⟨∑ k ∈ X, (G.distSphereFinset v₀ k).card, fun v ↦ ?_⟩
  have hv := hreg (v, ⟨0, by omega⟩)
  have hv₀ := hreg (v₀, ⟨0, by omega⟩)
  rw [degree_multiShadowGraph, hG v] at hv
  rw [degree_multiShadowGraph, hG v₀] at hv₀
  exact Nat.mul_left_cancel (by omega) (Nat.add_left_cancel (hv.trans hv₀.symm))

/-- Sufficient conditions for `multiShadowGraph G m X` (`2 ≤ m`) to be edge-regular with
parameters `(m * n, d + (m - 1) * dbar, l + (m - 1) * lbar)`. -/
theorem isEdgeRegularWith_multiShadowGraph_of_conds {n d l m : ℕ} {X : Finset ℕ}
    (hG : G.IsEdgeRegularWith n d l) (hm : 2 ≤ m) {dbar lbar : ℕ}
    (h1 : ∀ v : V, ∑ k ∈ X, (G.distSphereFinset v k).card = dbar)
    (h2 : ∀ u v : V, G.Adj u v →
      ∑ k ∈ X, ∑ j ∈ X, ((G.distSphereFinset u k : Set V) ∩ G.distSphereFinset v j).ncard = lbar)
    (h3 : ∀ v w : V, (∃ q ∈ X, w ∈ G.distSphereFinset v q) →
      (∑ k ∈ X, ((G.distSphereFinset v 1 : Set V) ∩ G.distSphereFinset w k).ncard) +
        (∑ j ∈ X, ((G.distSphereFinset v j : Set V) ∩ G.distSphereFinset w 1).ncard) +
        (m - 2) * ∑ k ∈ X, ∑ j ∈ X,
          ((G.distSphereFinset v k : Set V) ∩ G.distSphereFinset w j).ncard = l + (m - 1) * lbar) :
    (multiShadowGraph G m X).IsEdgeRegularWith (m * n) (d + (m - 1) * dbar)
      (l + (m - 1) * lbar) := by
  refine ⟨by rw [Fintype.card_prod, Fintype.card_fin, hG.card_eq, mul_comm],
    Nat.mul_pos (by omega) hG.pos,
    (isRegularOfDegree_multiShadowGraph_iff hG.regular (by omega) dbar).mpr h1, ?_⟩
  rintro ⟨v, i⟩ ⟨w, j⟩ hadj
  rcases multiShadowGraph_adj.mp hadj with ⟨hij, hadjG⟩ | ⟨hij, q, hqX, hdist⟩
  · subst hij
    rw [card_commonNeighbors_multiShadowGraph_same, hG.card_commonNeighbors_eq hadjG,
      h2 v w hadjG]
  · rw [card_commonNeighbors_multiShadowGraph_ne G m X v w hij]
    exact h3 v w ⟨q, hqX, SimpleGraph.mem_distSphereFinset.mpr hdist⟩

/-- Exact `IsEdgeRegularWith` characterization for `multiShadowGraph G m X` (`1 < m`). -/
theorem isEdgeRegularWith_multiShadowGraph_iff {n d l m : ℕ} {X : Finset ℕ}
    (hG : G.IsEdgeRegularWith n d l) (hm : 1 < m) {dbar lbar : ℕ} :
    (multiShadowGraph G m X).IsEdgeRegularWith (m * n) (d + (m - 1) * dbar)
        (l + (m - 1) * lbar) ↔
      (∀ v : V, ∑ k ∈ X, (G.distSphereFinset v k).card = dbar) ∧
      (∀ u v : V, G.Adj u v →
        ∑ k ∈ X, ∑ j ∈ X,
          ((G.distSphereFinset u k : Set V) ∩ G.distSphereFinset v j).ncard = lbar) ∧
      (∀ v w : V, (∃ q ∈ X, w ∈ G.distSphereFinset v q) →
        (∑ k ∈ X, ((G.distSphereFinset v 1 : Set V) ∩ G.distSphereFinset w k).ncard) +
          (∑ j ∈ X, ((G.distSphereFinset v j : Set V) ∩ G.distSphereFinset w 1).ncard) +
          (m - 2) * ∑ k ∈ X, ∑ j ∈ X,
            ((G.distSphereFinset v k : Set V) ∩ G.distSphereFinset w j).ncard =
              l + (m - 1) * lbar) := by
  refine ⟨fun hM ↦ ⟨(isRegularOfDegree_multiShadowGraph_iff hG.regular hm dbar).mp hM.regular,
    ?_, ?_⟩, fun ⟨h1, h2, h3⟩ ↦ isEdgeRegularWith_multiShadowGraph_of_conds hG hm h1 h2 h3⟩
  · intro u v huv
    have hadj : (multiShadowGraph G m X).Adj (u, ⟨0, by omega⟩) (v, ⟨0, by omega⟩) :=
      multiShadowGraph_adj_same.mpr huv
    have hcnt := hM.card_commonNeighbors_eq hadj
    rw [card_commonNeighbors_multiShadowGraph_same, hG.card_commonNeighbors_eq huv] at hcnt
    exact Nat.mul_left_cancel (by omega) (Nat.add_left_cancel hcnt)
  · rintro v w ⟨q, hqX, hw⟩
    have hij : (⟨0, by omega⟩ : Fin m) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
    have hadj : (multiShadowGraph G m X).Adj (v, ⟨0, by omega⟩) (w, ⟨1, by omega⟩) :=
      (multiShadowGraph_adj_ne hij).mpr ⟨q, hqX, SimpleGraph.mem_distSphereFinset.mp hw⟩
    have hcnt := hM.card_commonNeighbors_eq hadj
    rwa [card_commonNeighbors_multiShadowGraph_ne G m X v w hij] at hcnt

private lemma isEdgeRegular_multiShadowGraph_mp {n d l m : ℕ} {X : Finset ℕ}
    (hG : G.IsEdgeRegularWith n d l) (hdx : 0 < d ∨ ∀ k ∈ X, 1 ≤ k) (hm : 1 < m)
    (hM : (multiShadowGraph G m X).IsEdgeRegular) :
    ∃ dbar lbar : ℕ,
      (∀ v : V, ∑ k ∈ X, (G.distSphereFinset v k).card = dbar) ∧
      (∀ u v : V, G.Adj u v →
        ∑ k ∈ X, ∑ j ∈ X,
          ((G.distSphereFinset u k : Set V) ∩ G.distSphereFinset v j).ncard = lbar) ∧
      (∀ v w : V, (∃ q ∈ X, w ∈ G.distSphereFinset v q) →
        (∑ k ∈ X, ((G.distSphereFinset v 1 : Set V) ∩ G.distSphereFinset w k).ncard) +
          (∑ j ∈ X, ((G.distSphereFinset v j : Set V) ∩ G.distSphereFinset w 1).ncard) +
          (m - 2) * ∑ k ∈ X, ∑ j ∈ X,
            ((G.distSphereFinset v k : Set V) ∩ G.distSphereFinset w j).ncard =
              l + (m - 1) * lbar) := by
  obtain ⟨N, D, L, hMD⟩ := hM
  have : Nonempty V := hG.nonempty
  obtain ⟨dbar, h1⟩ := (exists_isRegularOfDegree_multiShadowGraph_iff hG.regular hm).mp
    ⟨D, hMD.regular⟩
  by_cases hd0 : d = 0
  · have hreg0 : G.IsRegularOfDegree 0 := hd0 ▸ hG.regular
    have hX : ∀ k ∈ X, 1 ≤ k := hdx.resolve_left (by omega)
    refine ⟨dbar, 0, h1, fun u v huv ↦ absurd huv (not_adj_of_deg_zero hreg0 u v), ?_⟩
    rintro v w ⟨q, hqX, hw⟩
    exact absurd hw (not_mem_distSphere_of_deg_zero hreg0 (hX q hqX))
  · obtain ⟨v₀⟩ := hG.nonempty
    obtain ⟨u₀, hu₀⟩ := adj_of_deg_pos hG.regular (by omega) v₀
    let i₀ : Fin m := ⟨0, by omega⟩
    let i₁ : Fin m := ⟨1, by omega⟩
    have hi01 : i₀ ≠ i₁ := by simp [i₀, i₁, Fin.ext_iff]
    let lbar : ℕ :=
      ∑ k ∈ X, ∑ j ∈ X, ((G.distSphereFinset v₀ k : Set V) ∩ G.distSphereFinset u₀ j).ncard
    have hL : L = l + (m - 1) * lbar := by
      have hadj₀ : (multiShadowGraph G m X).Adj (v₀, i₀) (u₀, i₀) :=
        multiShadowGraph_adj_same.mpr hu₀
      have hcnt := hMD.card_commonNeighbors_eq hadj₀
      rw [card_commonNeighbors_multiShadowGraph_same, hG.card_commonNeighbors_eq hu₀] at hcnt
      exact hcnt.symm
    refine ⟨dbar, lbar, h1, fun u v huv ↦ ?_, fun v w ⟨q, hqX, hw⟩ ↦ ?_⟩
    · have hadj : (multiShadowGraph G m X).Adj (u, i₀) (v, i₀) :=
        multiShadowGraph_adj_same.mpr huv
      have hcnt := hMD.card_commonNeighbors_eq hadj
      rw [card_commonNeighbors_multiShadowGraph_same, hG.card_commonNeighbors_eq huv, hL] at hcnt
      exact Nat.mul_left_cancel (by omega) (Nat.add_left_cancel hcnt)
    · have hadj : (multiShadowGraph G m X).Adj (v, i₀) (w, i₁) :=
        (multiShadowGraph_adj_ne hi01).mpr ⟨q, hqX, SimpleGraph.mem_distSphereFinset.mp hw⟩
      have hcnt := hMD.card_commonNeighbors_eq hadj
      rw [card_commonNeighbors_multiShadowGraph_ne G m X v w hi01, hL] at hcnt
      exact hcnt

/-- Edge-regularity characterization for `multiShadowGraph G m X` (`1 < m`) on edge-regular
graphs of positive degree (without requiring `1 ≤ k` on `X`). -/
theorem isEdgeRegular_multiShadowGraph_iff_of_pos_deg {n d l m : ℕ} {X : Finset ℕ}
    (hG : G.IsEdgeRegularWith n d l) (hd : 0 < d) (hm : 1 < m) :
    (multiShadowGraph G m X).IsEdgeRegular ↔
      ∃ dbar lbar : ℕ,
        (∀ v : V, ∑ k ∈ X, (G.distSphereFinset v k).card = dbar) ∧
        (∀ u v : V, G.Adj u v →
          ∑ k ∈ X, ∑ j ∈ X,
            ((G.distSphereFinset u k : Set V) ∩ G.distSphereFinset v j).ncard = lbar) ∧
        (∀ v w : V, (∃ q ∈ X, w ∈ G.distSphereFinset v q) →
          (∑ k ∈ X, ((G.distSphereFinset v 1 : Set V) ∩ G.distSphereFinset w k).ncard) +
            (∑ j ∈ X, ((G.distSphereFinset v j : Set V) ∩ G.distSphereFinset w 1).ncard) +
            (m - 2) * ∑ k ∈ X, ∑ j ∈ X,
              ((G.distSphereFinset v k : Set V) ∩ G.distSphereFinset w j).ncard =
                l + (m - 1) * lbar) :=
  ⟨isEdgeRegular_multiShadowGraph_mp hG (Or.inl hd) hm,
    fun ⟨_, _, h1, h2, h3⟩ ↦
      (isEdgeRegularWith_multiShadowGraph_of_conds hG hm h1 h2 h3).isEdgeRegular⟩

/-- Characterization of edge-regularity for the `(m, X)`-shadow of an edge-regular graph `G`
when `1 < m` and every distance in `X` is at least `1`. -/
theorem isEdgeRegular_multiShadowGraph_iff {n d l m : ℕ} {X : Finset ℕ}
    (hG : G.IsEdgeRegularWith n d l) (hX : ∀ k ∈ X, 1 ≤ k) (hm : 1 < m) :
    (multiShadowGraph G m X).IsEdgeRegular ↔
      ∃ dbar lbar : ℕ,
        (∀ v : V, ∑ k ∈ X, (G.distSphereFinset v k).card = dbar) ∧
        (∀ u v : V, G.Adj u v →
          ∑ k ∈ X, ∑ j ∈ X,
            ((G.distSphereFinset u k : Set V) ∩ G.distSphereFinset v j).ncard = lbar) ∧
        (∀ v w : V, (∃ q ∈ X, w ∈ G.distSphereFinset v q) →
          (∑ k ∈ X, ((G.distSphereFinset v 1 : Set V) ∩ G.distSphereFinset w k).ncard) +
            (∑ j ∈ X, ((G.distSphereFinset v j : Set V) ∩ G.distSphereFinset w 1).ncard) +
            (m - 2) * ∑ k ∈ X, ∑ j ∈ X,
              ((G.distSphereFinset v k : Set V) ∩ G.distSphereFinset w j).ncard =
                l + (m - 1) * lbar) :=
  ⟨isEdgeRegular_multiShadowGraph_mp hG (Or.inr hX) hm,
    fun ⟨_, _, h1, h2, h3⟩ ↦
      (isEdgeRegularWith_multiShadowGraph_of_conds hG hm h1 h2 h3).isEdgeRegular⟩

end MultiShadowER

/-! ### Self-indexed generalized shadows (`genShadowGraph G G x`) -/

section GeneralizedGGShadow

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Regularity characterization for `genShadowGraph G G x` when `G` is `d`-regular. -/
theorem isRegularOfDegree_genShadowGraph_self_iff {d : ℕ} (hG : G.IsRegularOfDegree d)
    (x dbar : ℕ) :
    (genShadowGraph G G x).IsRegularOfDegree dbar ↔
      ∀ v : V, d * (1 + (G.distSphereFinset v x).card) = dbar := by
  refine ⟨fun hreg v ↦ ?_, fun h1 ⟨v, i⟩ ↦ ?_⟩
  · have hdeg := hreg (v, v)
    rw [degree_genShadowGraph, hG v] at hdeg
    rw [Nat.mul_add, Nat.mul_one]
    exact hdeg
  · rw [degree_genShadowGraph, hG v, hG i, ← h1 v, Nat.mul_add, Nat.mul_one]

/-- Existence of a regular degree on `genShadowGraph G G x` for a `d`-regular graph. -/
theorem exists_isRegularOfDegree_genShadowGraph_self_iff {d : ℕ}
    (hG : G.IsRegularOfDegree d) (x : ℕ) :
    (∃ D : ℕ, (genShadowGraph G G x).IsRegularOfDegree D) ↔
      ∃ dbar : ℕ, ∀ v : V, d * (1 + (G.distSphereFinset v x).card) = dbar :=
  ⟨fun ⟨D, hreg⟩ ↦ ⟨D, (isRegularOfDegree_genShadowGraph_self_iff hG x D).mp hreg⟩,
    fun ⟨dbar, h1⟩ ↦ ⟨dbar, (isRegularOfDegree_genShadowGraph_self_iff hG x dbar).mpr h1⟩⟩

/-- Sufficient conditions for `genShadowGraph G G x` to be `(n * n, dbar, lbar)`-edge-regular. -/
theorem isEdgeRegularWith_genShadowGraph_self_of_conds {n d l x dbar lbar : ℕ}
    (hG : G.IsEdgeRegularWith n d l)
    (h1 : ∀ v : V, d * (1 + (G.distSphereFinset v x).card) = dbar)
    (h2 : ∀ u v : V, G.Adj u v →
      l + d * ((G.distSphereFinset u x : Set V) ∩ G.distSphereFinset v x).ncard = lbar)
    (h3 : ∀ v w : V, w ∈ G.distSphereFinset v x →
      ((G.distSphereFinset v 1 : Set V) ∩ G.distSphereFinset w x).ncard +
        ((G.distSphereFinset v x : Set V) ∩ G.distSphereFinset w 1).ncard +
        l * ((G.distSphereFinset v x : Set V) ∩ G.distSphereFinset w x).ncard = lbar) :
    (genShadowGraph G G x).IsEdgeRegularWith (n * n) dbar lbar := by
  refine ⟨by rw [Fintype.card_prod, hG.card_eq], Nat.mul_pos hG.pos hG.pos,
    (isRegularOfDegree_genShadowGraph_self_iff hG.regular x dbar).mpr h1, ?_⟩
  rintro ⟨v, i⟩ ⟨w, j⟩ hadj
  rcases genShadowGraph_adj.mp hadj with ⟨hij, hadjG⟩ | ⟨hij, hdist⟩
  · subst hij
    rw [card_commonNeighbors_genShadowGraph_same, hG.card_commonNeighbors_eq hadjG, hG.degree_eq i]
    exact h2 v w hadjG
  · rw [card_commonNeighbors_genShadowGraph_adj G G x v w hij, hG.card_commonNeighbors_eq hij]
    exact h3 v w (SimpleGraph.mem_distSphereFinset.mpr hdist)

/-- Exact `IsEdgeRegularWith` characterization for `genShadowGraph G G x` under `0 < d ∨ 1 ≤ x`.
Note that when `d = 0` and `x = 0`, `genShadowGraph G G 0` is edgeless (`ER(n * n, 0, lbar)` for
any `lbar`), whereas the third condition pins `lbar = l`. -/
theorem isEdgeRegularWith_genShadowGraph_self_iff {n d l x dbar lbar : ℕ}
    (hG : G.IsEdgeRegularWith n d l) (hdx : 0 < d ∨ 1 ≤ x) :
    (genShadowGraph G G x).IsEdgeRegularWith (n * n) dbar lbar ↔
      (∀ v : V, d * (1 + (G.distSphereFinset v x).card) = dbar) ∧
      (∀ u v : V, G.Adj u v →
        l + d * ((G.distSphereFinset u x : Set V) ∩ G.distSphereFinset v x).ncard = lbar) ∧
      (∀ v w : V, w ∈ G.distSphereFinset v x →
        ((G.distSphereFinset v 1 : Set V) ∩ G.distSphereFinset w x).ncard +
          ((G.distSphereFinset v x : Set V) ∩ G.distSphereFinset w 1).ncard +
          l * ((G.distSphereFinset v x : Set V) ∩ G.distSphereFinset w x).ncard = lbar) := by
  refine ⟨fun hM ↦ ⟨(isRegularOfDegree_genShadowGraph_self_iff hG.regular x dbar).mp hM.regular,
    ?_, ?_⟩, fun ⟨h1, h2, h3⟩ ↦ isEdgeRegularWith_genShadowGraph_self_of_conds hG h1 h2 h3⟩
  · intro u v huv
    obtain ⟨i₀⟩ := hG.nonempty
    have hadj : (genShadowGraph G G x).Adj (u, i₀) (v, i₀) := genShadowGraph_adj_same.mpr huv
    have hcnt := hM.card_commonNeighbors_eq hadj
    rwa [card_commonNeighbors_genShadowGraph_same, hG.card_commonNeighbors_eq huv,
      hG.degree_eq i₀] at hcnt
  · intro v w hw
    by_cases hd0 : d = 0
    · have hreg0 : G.IsRegularOfDegree 0 := hd0 ▸ hG.regular
      exact absurd hw (not_mem_distSphere_of_deg_zero hreg0 (hdx.resolve_left (by omega)))
    · obtain ⟨i₀⟩ := hG.nonempty
      obtain ⟨j₀, hij₀⟩ := adj_of_deg_pos hG.regular (by omega) i₀
      have hadj : (genShadowGraph G G x).Adj (v, i₀) (w, j₀) :=
        genShadowGraph_adj.mpr (Or.inr ⟨hij₀, SimpleGraph.mem_distSphereFinset.mp hw⟩)
      have hcnt := hM.card_commonNeighbors_eq hadj
      rwa [card_commonNeighbors_genShadowGraph_adj G G x v w hij₀,
        hG.card_commonNeighbors_eq hij₀] at hcnt

/-- Unconditional characterization of edge-regularity for the self-indexed generalized shadow
`genShadowGraph G G x` of an edge-regular graph `G`. -/
theorem isEdgeRegular_genShadowGraph_self_iff {n d l : ℕ} (hG : G.IsEdgeRegularWith n d l)
    (x : ℕ) :
    (genShadowGraph G G x).IsEdgeRegular ↔
      ∃ dbar lbar : ℕ,
        (∀ v : V, d * (1 + (G.distSphereFinset v x).card) = dbar) ∧
        (∀ u v : V, G.Adj u v →
          l + d * ((G.distSphereFinset u x : Set V) ∩ G.distSphereFinset v x).ncard = lbar) ∧
        (∀ v w : V, w ∈ G.distSphereFinset v x →
          ((G.distSphereFinset v 1 : Set V) ∩ G.distSphereFinset w x).ncard +
            ((G.distSphereFinset v x : Set V) ∩ G.distSphereFinset w 1).ncard +
            l * ((G.distSphereFinset v x : Set V) ∩ G.distSphereFinset w x).ncard = lbar) := by
  refine ⟨fun ⟨N, D, L, hM⟩ ↦ ?_, fun ⟨_, _, h1, h2, h3⟩ ↦
    (isEdgeRegularWith_genShadowGraph_self_of_conds hG h1 h2 h3).isEdgeRegular⟩
  by_cases hd0 : d = 0
  · subst hd0
    have hreg0 : G.IsRegularOfDegree 0 := hG.regular
    refine ⟨0, l, fun v ↦ by simp, fun u v huv ↦ absurd huv (not_adj_of_deg_zero hreg0 u v),
      fun v w hw ↦ ?_⟩
    rcases x with _ | x
    · rw [SimpleGraph.distSphereFinset_zero, Finset.mem_singleton] at hw
      subst hw
      rw [ncard_distSphere_zero_inter_one_self, Set.inter_comm,
        ncard_distSphere_zero_inter_one_self, ncard_distSphere_zero_inter_self, zero_add,
        zero_add, mul_one]
    · exact absurd hw (not_mem_distSphere_of_deg_zero hreg0 (by omega))
  · have hM' : (genShadowGraph G G x).IsEdgeRegularWith (n * n) D L :=
      ⟨by rw [Fintype.card_prod, hG.card_eq], Nat.mul_pos hG.pos hG.pos, hM.regular,
        fun a b hab ↦ hM.card_commonNeighbors_eq hab⟩
    exact ⟨D, L, (isEdgeRegularWith_genShadowGraph_self_iff hG (Or.inl (by omega))).mp hM'⟩

/-- When `d = 0`, the generalized shadow `genShadowGraph G G 1` is edgeless and belongs to
`ER(n * n, 0, 0)`. -/
theorem isEdgeRegularWith_genShadowGraph_self_one_of_deg_zero {n d l : ℕ}
    (hG : G.IsEdgeRegularWith n d l) (hd : d = 0) :
    (genShadowGraph G G 1).IsEdgeRegularWith (n * n) 0 0 := by
  subst hd
  have hreg0 : G.IsRegularOfDegree 0 := hG.regular
  exact isEdgeRegularWith_genShadowGraph_self_of_conds hG
    (fun _ ↦ by simp)
    (fun u v huv ↦ absurd huv (not_adj_of_deg_zero hreg0 u v))
    (fun v w hw ↦ absurd hw (not_mem_distSphere_of_deg_zero hreg0 (le_refl 1)))

/-- When `G` is triangle-free (`l = 0`), `genShadowGraph G G 1` is edge-regular with parameters
`(n * n, d * (1 + d), 0)`. -/
theorem isEdgeRegularWith_genShadowGraph_self_one_of_triFree {n d l : ℕ}
    (hG : G.IsEdgeRegularWith n d l) (hl : l = 0) :
    (genShadowGraph G G 1).IsEdgeRegularWith (n * n) (d * (1 + d)) 0 := by
  subst hl
  refine isEdgeRegularWith_genShadowGraph_self_of_conds hG (fun v ↦ ?_) (fun u v huv ↦ ?_)
    (fun v w hw ↦ ?_)
  · rw [card_distSphere_one, hG.degree_eq v]
  · rw [ncard_distSphere_one_inter_one, hG.card_commonNeighbors_eq huv, mul_zero, zero_add]
  · have hvw : G.Adj v w :=
      SimpleGraph.edist_eq_one_iff_adj.mp (SimpleGraph.mem_distSphereFinset.mp hw)
    rw [ncard_distSphere_one_inter_one, hG.card_commonNeighbors_eq hvw, zero_mul, add_zero]

/-- When `d = l + 1` (each connected component of `G` is `K_{d+1}`), `genShadowGraph G G 1` is
edge-regular with parameters `(n * n, d * (1 + d), l * (1 + d))`. -/
theorem isEdgeRegularWith_genShadowGraph_self_one_of_deg_eq_succ {n d l : ℕ}
    (hG : G.IsEdgeRegularWith n d l) (hdl : d = l + 1) :
    (genShadowGraph G G 1).IsEdgeRegularWith (n * n) (d * (1 + d)) (l * (1 + d)) := by
  refine isEdgeRegularWith_genShadowGraph_self_of_conds hG (fun v ↦ ?_) (fun u v huv ↦ ?_)
    (fun v w hw ↦ ?_)
  · rw [card_distSphere_one, hG.degree_eq v]
  · rw [ncard_distSphere_one_inter_one, hG.card_commonNeighbors_eq huv,
      Nat.mul_add, Nat.mul_one, mul_comm l d]
  · have hvw : G.Adj v w :=
      SimpleGraph.edist_eq_one_iff_adj.mp (SimpleGraph.mem_distSphereFinset.mp hw)
    rw [ncard_distSphere_one_inter_one, hG.card_commonNeighbors_eq hvw, hdl,
      Nat.mul_add, Nat.mul_one, Nat.mul_add, Nat.mul_one]
    omega

/-- Sufficient condition under which `genShadowGraph G G 1` is edge-regular for
`G ∈ ER(n, d, l)`: holds whenever `d = 0`, `l = 0`, or `d = l + 1`. -/
theorem isEdgeRegular_genShadowGraph_self_one_of_eq_zero_or_succ {n d l : ℕ}
    (hG : G.IsEdgeRegularWith n d l) (h : d = 0 ∨ l = 0 ∨ d = l + 1) :
    (genShadowGraph G G 1).IsEdgeRegular := by
  rcases h with hd | hl | hdl
  · exact (isEdgeRegularWith_genShadowGraph_self_one_of_deg_zero hG hd).isEdgeRegular
  · exact (isEdgeRegularWith_genShadowGraph_self_one_of_triFree hG hl).isEdgeRegular
  · exact (isEdgeRegularWith_genShadowGraph_self_one_of_deg_eq_succ hG hdl).isEdgeRegular

/-- Sharp characterization of edge-regularity for `genShadowGraph G G 1` when `G ∈ ER(n, d, l)`:
it is edge-regular if and only if `d = 0`, `l = 0`, or `d = l + 1`. -/
theorem isEdgeRegular_genShadowGraph_self_one_iff {n d l : ℕ}
    (hG : G.IsEdgeRegularWith n d l) :
    (genShadowGraph G G 1).IsEdgeRegular ↔ d = 0 ∨ l = 0 ∨ d = l + 1 := by
  refine ⟨fun hM ↦ ?_, isEdgeRegular_genShadowGraph_self_one_of_eq_zero_or_succ hG⟩
  by_cases hd0 : d = 0
  · exact Or.inl hd0
  · right
    obtain ⟨dbar, lbar, _, h2, h3⟩ := (isEdgeRegular_genShadowGraph_self_iff hG 1).mp hM
    obtain ⟨v₀⟩ := hG.nonempty
    obtain ⟨u₀, hu₀⟩ := adj_of_deg_pos hG.regular (by omega) v₀
    have hc2 := h2 v₀ u₀ hu₀
    have hc3 := h3 v₀ u₀
      (SimpleGraph.mem_distSphereFinset.mpr (SimpleGraph.edist_eq_one_iff_adj.mpr hu₀))
    rw [ncard_distSphere_one_inter_one, hG.card_commonNeighbors_eq hu₀] at hc2 hc3
    have heq : l + d * l = l + l + l * l := hc2.trans hc3.symm
    by_cases hl0 : l = 0
    · exact Or.inl hl0
    · right
      have hmul : d * l = (l + 1) * l := by
        calc d * l = l + l * l := by omega
          _ = (l + 1) * l := by rw [Nat.add_mul, Nat.one_mul, add_comm]
      exact Nat.mul_right_cancel (by omega) hmul

end GeneralizedGGShadow

end Papers.arxiv_2504_08587

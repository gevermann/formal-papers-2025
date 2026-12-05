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

public import Papers.arxiv_2504_08587.ShadowER
public import Papers.arxiv_2504_08587.StrongShadow
public import Papers.arxiv_2504_08587.MultiAndGen
public import Mathlib.Combinatorics.SimpleGraph.CompleteMultipartite

import PaperLib.Combinatorics.SimpleGraph.Bandwidth.DistancePowers
import PaperLib.Combinatorics.SimpleGraph.GraphBurning

/-!
# Concrete Examples, Strongly Regular Witnesses, and Source Discrepancy Counterexamples

Concrete figure and text examples, non-trivial strongly regular and edge-regular shadow witnesses,
and genuine-carrier counterexamples for every source erratum in `arXiv:2504.08587`.

## Main declarations

* **Figure and concrete text examples**:
  * `Papers.arxiv_2504_08587.isEdgeRegularWith_shadowGraph_cycleGraph_four_three_two`:
    `shadowGraph (cycleGraph 4) 3 2` belongs to `ER(12, 4, 0)` (with adjacency witnesses).
  * `Papers.arxiv_2504_08587.isEdgeRegularWith_cycleGraph_five`,
    `Papers.arxiv_2504_08587.isSRGWith_cycleGraph_five`,
    `Papers.arxiv_2504_08587.not_isEdgeRegular_shadowGraph_cycleGraph_five_two_two`,
    `Papers.arxiv_2504_08587.not_cond3_shadowGraph_cycleGraph_five_two_two`:
    `cycleGraph 5` is `(5, 2, 0, 1)`-strongly regular while `shadowGraph (cycleGraph 5) 2 2` is
    not edge-regular (Condition 3 fails).
  * `Papers.arxiv_2504_08587.isEdgeRegularWith_shadowGraph_top_fin_three_three_zero` and
    `Papers.arxiv_2504_08587.isEdgeRegularWith_shadowGraph_cycleGraph_three_three_zero`:
    `D_3^0(K_3) ∈ ER(9, 4, 1)`.
  * `Papers.arxiv_2504_08587.not_isRegular_pathGraph_three`,
    `Papers.arxiv_2504_08587.shadowGraphTwoTwoPathThreeIsoCycleSix`,
    `Papers.arxiv_2504_08587.isEdgeRegularWith_shadowGraph_pathGraph_three_two_two`:
    non-regular `pathGraph 3` yields `shadowGraph (pathGraph 3) 2 2 ≃g cycleGraph 6 ∈ ER(6, 2, 0)`.
  * `Papers.arxiv_2504_08587.card_verts_multiShadowGraph_pathGraph_four`,
    `Papers.arxiv_2504_08587.not_isEdgeRegular_multiShadowGraph_pathGraph_four`:
    vertex count `8`, degrees `3` vs `5`, and non-edge-regularity of
    `multiShadowGraph (pathGraph 4) 2 {1, 2}`.
  * `Papers.arxiv_2504_08587.card_verts_genShadowGraph_pathGraph_three_cycleGraph_four`,
    `Papers.arxiv_2504_08587.not_isEdgeRegular_genShadowGraph_pathGraph_three_cycleGraph_four`:
    vertex count `12`, degrees `3` vs `6`, and non-edge-regularity of
    `genShadowGraph (pathGraph 3) (cycleGraph 4) 1`.
* **Strongly regular and edge-regular shadow witnesses**:
  * `Papers.arxiv_2504_08587.isSRGWith_shadowGraph_cycleGraph_three_two_two`,
    `Papers.arxiv_2504_08587.isEdgeRegularWith_shadowGraph_cycleGraph_four_two_one`,
    `Papers.arxiv_2504_08587.isSRGWith_shadowGraph_cycleGraph_four_two_one`,
    `Papers.arxiv_2504_08587.isEdgeRegularWith_shadowGraph_cycleGraph_five_two_one`,
    `Papers.arxiv_2504_08587.not_isStronglyRegular_shadowGraph_cycleGraph_five_two_one`:
    non-trivial strongly regular shadows and a non-strongly-regular `ER(10, 4, 0)` shadow.
* **Source discrepancy counterexamples**:
  * `Papers.arxiv_2504_08587.erratum_corZeroShadow_counterexample`: edgeless
    `(⊥ : SimpleGraph (Fin 2)) ∈ ER(2, 0, 1)` gives `ER(4, 1, 0)` at `(m, x) = (2, 0)` despite
    `2 - 2 ≠ 1`.
  * `Papers.arxiv_2504_08587.erratum_charShadow_m_one_part2_counterexample`,
    `Papers.arxiv_2504_08587.erratum_charShadow_m_one_part3_counterexample`,
    `Papers.arxiv_2504_08587.erratum_charShadow_m_one_int_counterexample`:
    connected `cycleGraph 5` at `m = 1, x = 2` satisfies `IsSRGWith 5 2 0 1` while Conditions 3
    and 5 fail (both over `ℕ` and over `ℤ`).
  * `Papers.arxiv_2504_08587.erratum_charShadow_cond4_without_ne_counterexample`,
    `Papers.arxiv_2504_08587.erratum_charShadow_cond4_without_ne_no_params`:
    `(⊤ : SimpleGraph (Fin 3))` at `(m, x) = (2, 2)` yields `IsSRGWith 6 2 1 0` while unguarded
    Condition 4 fails at `u = v = 0`.
  * `Papers.arxiv_2504_08587.erratum_charMultShadowER_m_one_counterexample` (`m = 1` on
    `cycleGraph 5` with `X = {2}`), plus standing-hypothesis sharpness witnesses
    `Papers.arxiv_2504_08587.erratum_charMultShadowER_deg_zero_zero_mem_counterexample` and
    `Papers.arxiv_2504_08587.erratum_charMultShadowER_deg_zero_zero_mem_int_counterexample`
    (`d = 0, 0 ∈ X` on `⊥ : SimpleGraph (Fin 2)`).
  * `Papers.arxiv_2504_08587.erratum_corGeneralizedShadowERGG_commonNeighbors_discrepancy`,
    `Papers.arxiv_2504_08587.erratum_corGeneralizedShadowERGG_counterexample`:
    the connected octahedron `completeEquipartiteGraph 3 2 ∈ ER(6, 4, 2)` yields non-edge-regular
    `genShadowGraph G G 1` (`10 ≠ 8` common neighbors across same-copy vs cross-copy edges).

## Source correspondence

Corresponds to all figures, text examples, and source discrepancies in
`main.tex`:
* `\label{fig:D23Of4Cycle}`: `isEdgeRegularWith_shadowGraph_cycleGraph_four_three_two` and
  adjacency lemmas.
* `\label{fig:D22Of5Cycle}`: `isEdgeRegularWith_cycleGraph_five`,
  `not_isEdgeRegular_shadowGraph_cycleGraph_five_two_two`,
  `not_cond3_shadowGraph_cycleGraph_five_two_two`.
* `\label{fig:D03OfK3}`: `isEdgeRegularWith_shadowGraph_top_fin_three_three_zero`,
  `isEdgeRegularWith_shadowGraph_cycleGraph_three_three_zero`.
* `\label{fig:D22OfP3}` and text paragraph on non-regular base graphs:
  `not_isRegular_pathGraph_three`, `shadowGraphTwoTwoPathThreeIsoCycleSix`,
  `isEdgeRegularWith_shadowGraph_pathGraph_three_two_two`.
* Remark on strongly regular shadows: `isSRGWith_shadowGraph_cycleGraph_three_two_two`,
  `isEdgeRegularWith_shadowGraph_cycleGraph_four_two_one`,
  `isSRGWith_shadowGraph_cycleGraph_four_two_one`,
  `isEdgeRegularWith_shadowGraph_cycleGraph_five_two_one`,
  `not_isStronglyRegular_shadowGraph_cycleGraph_five_two_one`.
* `\label{fig:D122OfP4}`: `card_verts_multiShadowGraph_pathGraph_four`,
  `degree_multiShadowGraph_pathGraph_four_zero`,
  `degree_multiShadowGraph_pathGraph_four_one`,
  `not_isEdgeRegular_multiShadowGraph_pathGraph_four`,
  `multiShadowGraph_pathGraph_four_adj_witness`.
* `\label{fig:D4OfP3C4}`: `card_verts_genShadowGraph_pathGraph_three_cycleGraph_four`,
  `degree_genShadowGraph_pathGraph_three_cycleGraph_four_zero`,
  `degree_genShadowGraph_pathGraph_three_cycleGraph_four_one`,
  `not_isEdgeRegular_genShadowGraph_pathGraph_three_cycleGraph_four`,
  `genShadowGraph_pathGraph_three_cycleGraph_four_adj_witness`.
* `\label{cor:0Shadow}`,
  `\label{cor:GeneralizedShadowERGG}` errata counterexamples in the final section.

## Formalization Notes

Documents and constructs compiling genuine-carrier counterexamples for all four source discrepancies
items recorded in `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2504_08587

open SimpleGraph

/-! ### Private distance-sphere and adjacency helpers for concrete graphs -/

section Helpers

private lemma distSphere_cycleGraph_four_two (v : Fin 4) :
    (cycleGraph 4).distSphereFinset v 2 = {v + 2} := by
  ext w
  rw [SimpleGraph.mem_distSphereFinset, edist_cycleGraph]
  fin_cases v <;> fin_cases w <;> decide

private lemma distSphere_cycleGraph_five_one (v : Fin 5) :
    (cycleGraph 5).distSphereFinset v 1 = {v - 1, v + 1} := by
  rw [distSphereFinset_one, cycleGraph_neighborFinset]

private lemma distSphere_cycleGraph_five_two (v : Fin 5) :
    (cycleGraph 5).distSphereFinset v 2 = {v + 2, v + 3} := by
  ext w
  rw [SimpleGraph.mem_distSphereFinset, edist_cycleGraph]
  fin_cases v <;> fin_cases w <;> decide

private lemma mem_distSphere_pathGraph {n k : ℕ} {u v : Fin n} :
    v ∈ (pathGraph n).distSphereFinset u k ↔ Int.natAbs ((u.val : ℤ) - (v.val : ℤ)) = k := by
  rw [SimpleGraph.mem_distSphereFinset, edist_pathGraph, Nat.cast_inj]

private lemma distSphere_pathGraph_four_zero_one :
    (pathGraph 4).distSphereFinset 0 1 = {1} := by
  ext w; rw [mem_distSphere_pathGraph]; fin_cases w <;> decide

private lemma distSphere_pathGraph_four_zero_two :
    (pathGraph 4).distSphereFinset 0 2 = {2} := by
  ext w; rw [mem_distSphere_pathGraph]; fin_cases w <;> decide

private lemma distSphere_pathGraph_four_one_one :
    (pathGraph 4).distSphereFinset 1 1 = {0, 2} := by
  ext w; rw [mem_distSphere_pathGraph]; fin_cases w <;> decide

private lemma distSphere_pathGraph_four_one_two :
    (pathGraph 4).distSphereFinset 1 2 = {3} := by
  ext w; rw [mem_distSphere_pathGraph]; fin_cases w <;> decide

private lemma distSphere_pathGraph_three_zero_one :
    (pathGraph 3).distSphereFinset 0 1 = {1} := by
  ext w; rw [mem_distSphere_pathGraph]; fin_cases w <;> decide

private lemma distSphere_pathGraph_three_one_one :
    (pathGraph 3).distSphereFinset 1 1 = {0, 2} := by
  ext w; rw [mem_distSphere_pathGraph]; fin_cases w <;> decide

private lemma degree_pathGraph_four_zero : (pathGraph 4).degree 0 = 1 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter]
  decide

private lemma degree_pathGraph_four_one : (pathGraph 4).degree 1 = 2 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter]
  decide

private lemma degree_pathGraph_three_zero : (pathGraph 3).degree 0 = 1 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter]
  decide

private lemma degree_pathGraph_three_one : (pathGraph 3).degree 1 = 2 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter]
  decide

private lemma ncard_coe_finset_inter {α : Type*} [DecidableEq α] (s t : Finset α) :
    ((s : Set α) ∩ (t : Set α)).ncard = (s ∩ t).card := by
  rw [← Finset.coe_inter, Set.ncard_coe_finset]

private def isoMultiShadowGraphSingleton {V : Type*} (G : SimpleGraph V) (m x : ℕ) :
    multiShadowGraph G m {x} ≃g shadowGraph G m x where
  toEquiv := Equiv.refl (V × Fin m)
  map_rel_iff' {a b} := by simp [multiShadowGraph_adj, shadowGraph_adj]

end Helpers

/-! ### Figure and concrete text examples -/

section FigureExamples

/-- `D_3^2(C_4)` belongs to `ER(12, 4, 0)`. -/
theorem isEdgeRegularWith_shadowGraph_cycleGraph_four_three_two :
    (shadowGraph (cycleGraph 4) 3 2).IsEdgeRegularWith 12 4 0 := by
  have hbase := isEdgeRegularWith_cycleGraph_four
  change (shadowGraph (cycleGraph 4) 3 2).IsEdgeRegularWith
    (3 * 4) (2 + (3 - 1) * 1) (0 + (3 - 1) * 0)
  refine (isEdgeRegularWith_shadowGraph_iff_of_isEdgeRegularWith hbase (by omega)).mpr
    ⟨fun v ↦ ?_, fun u v huv ↦ ?_, fun v w hw ↦ ?_⟩
  · rw [distSphere_cycleGraph_four_two v, Finset.card_singleton]
  · rw [distSphere_cycleGraph_four_two u, distSphere_cycleGraph_four_two v,
      ncard_coe_finset_inter]
    revert u v huv
    decide
  · rw [distSphere_cycleGraph_four_two v] at hw
    rw [Finset.mem_singleton] at hw
    subst hw
    rw [distSphere_cycleGraph_four_two v, distSphere_cycleGraph_four_two (v + 2),
      distSphereFinset_one, distSphereFinset_one, ncard_coe_finset_inter,
      ncard_coe_finset_inter, ncard_coe_finset_inter]
    fin_cases v <;> decide

/-- Same-copy adjacency witness in `D_3^2(C_4)`. -/
theorem shadowGraph_cycleGraph_four_three_two_adj_same :
    (shadowGraph (cycleGraph 4) 3 2).Adj (0, 0) (1, 0) :=
  shadowGraph_adj_same.mpr (by decide)

/-- Same-copy non-adjacency witness in `D_3^2(C_4)`. -/
theorem shadowGraph_cycleGraph_four_three_two_not_adj_same :
    ¬ (shadowGraph (cycleGraph 4) 3 2).Adj (0, 0) (2, 0) := by
  rw [shadowGraph_adj_same]
  decide

/-- Cross-copy distance-`2` adjacency witness in `D_3^2(C_4)`. -/
theorem shadowGraph_cycleGraph_four_three_two_adj_cross :
    (shadowGraph (cycleGraph 4) 3 2).Adj (0, 0) (2, 1) := by
  rw [shadowGraph_adj_ne (by decide : (0 : Fin 3) ≠ 1), edist_cycleGraph]
  decide

/-- Cross-copy non-adjacency witnesses in `D_3^2(C_4)` for distances `0` and `1`. -/
theorem shadowGraph_cycleGraph_four_three_two_not_adj_cross :
    ¬ (shadowGraph (cycleGraph 4) 3 2).Adj (0, 0) (0, 1) ∧
      ¬ (shadowGraph (cycleGraph 4) 3 2).Adj (0, 0) (1, 1) := by
  refine ⟨?_, ?_⟩
  · rw [shadowGraph_adj_ne (by decide : (0 : Fin 3) ≠ 1), edist_cycleGraph]
    decide
  · rw [shadowGraph_adj_ne (by decide : (0 : Fin 3) ≠ 1), edist_cycleGraph]
    decide

/-- The `5`-cycle `cycleGraph 5` is `(5, 2, 0)`-edge-regular. -/
theorem isEdgeRegularWith_cycleGraph_five : (cycleGraph 5).IsEdgeRegularWith 5 2 0 :=
  ⟨rfl, by decide, fun _ ↦ cycleGraph_degree_three_le, fun x y hxy ↦ by
    rw [← SimpleGraph.card_neighborFinset_inter_eq_card_commonNeighbors]
    revert x y hxy
    decide⟩

/-- The `5`-cycle `cycleGraph 5` is strongly regular with parameters `(5, 2, 0, 1)`. -/
theorem isSRGWith_cycleGraph_five : (cycleGraph 5).IsSRGWith 5 2 0 1 :=
  isEdgeRegularWith_cycleGraph_five.isSRGWith_iff.mpr fun x y hne hna ↦ by
    rw [← SimpleGraph.card_neighborFinset_inter_eq_card_commonNeighbors]
    revert x y hne hna
    decide

/-- Condition 3 of the edge-regular shadow characterization fails for `C_5` at `(m, x) = (2, 2)`. -/
theorem not_cond3_shadowGraph_cycleGraph_five_two_two :
    ¬ ∃ d_2 l_2 : ℕ,
      (∀ v : Fin 5, ((cycleGraph 5).distSphereFinset v 2).card = d_2) ∧
      (∀ u v : Fin 5, (cycleGraph 5).Adj u v →
        (((cycleGraph 5).distSphereFinset u 2 : Set (Fin 5)) ∩
            (cycleGraph 5).distSphereFinset v 2).ncard = l_2) ∧
      (∀ v w : Fin 5, w ∈ (cycleGraph 5).distSphereFinset v 2 →
        (((cycleGraph 5).distSphereFinset v 2 : Set (Fin 5)) ∩
            (cycleGraph 5).distSphereFinset w 1).ncard +
          (((cycleGraph 5).distSphereFinset v 1 : Set (Fin 5)) ∩
            (cycleGraph 5).distSphereFinset w 2).ncard +
          (2 - 2) * (((cycleGraph 5).distSphereFinset v 2 : Set (Fin 5)) ∩
            (cycleGraph 5).distSphereFinset w 2).ncard = 0 + (2 - 1) * l_2) := by
  rintro ⟨_, l_2, _, h2, h3⟩
  have hadj : (cycleGraph 5).Adj 0 1 := by decide
  have hl2 := h2 0 1 hadj
  rw [distSphere_cycleGraph_five_two 0, distSphere_cycleGraph_five_two 1,
    ncard_coe_finset_inter] at hl2
  have hl2_val : 1 = l_2 := by
    have hc : (({0 + 2, 0 + 3} : Finset (Fin 5)) ∩ {1 + 2, 1 + 3}).card = 1 := by decide
    exact hc.symm.trans hl2
  have hw : (2 : Fin 5) ∈ (cycleGraph 5).distSphereFinset 0 2 := by
    rw [distSphere_cycleGraph_five_two 0]
    decide
  have hc3 := h3 0 2 hw
  rw [distSphere_cycleGraph_five_two 0, distSphere_cycleGraph_five_two 2,
    distSphere_cycleGraph_five_one 0, distSphere_cycleGraph_five_one 2,
    ncard_coe_finset_inter, ncard_coe_finset_inter, ncard_coe_finset_inter] at hc3
  have hc3_lhs : (({0 + 2, 0 + 3} : Finset (Fin 5)) ∩ {2 - 1, 2 + 1}).card +
      (({0 - 1, 0 + 1} : Finset (Fin 5)) ∩ {2 + 2, 2 + 3}).card +
      (2 - 2) * (({0 + 2, 0 + 3} : Finset (Fin 5)) ∩ {2 + 2, 2 + 3}).card = 2 := by decide
  rw [hc3_lhs, ← hl2_val] at hc3
  omega

/-- `D_2^2(C_5)` is not edge-regular. -/
theorem not_isEdgeRegular_shadowGraph_cycleGraph_five_two_two :
    ¬ (shadowGraph (cycleGraph 5) 2 2).IsEdgeRegular := by
  rw [isEdgeRegular_shadowGraph_iff_of_pos isEdgeRegularWith_cycleGraph_five (by omega) (by omega)]
  exact not_cond3_shadowGraph_cycleGraph_five_two_two

/-- `D_3^0(K_3)` belongs to `ER(9, 4, 1)`. -/
theorem isEdgeRegularWith_shadowGraph_top_fin_three_three_zero :
    (shadowGraph (⊤ : SimpleGraph (Fin 3)) 3 0).IsEdgeRegularWith 9 4 1 :=
  isEdgeRegularWith_shadowGraph_zero isEdgeRegularWith_top_fin_three (by omega) rfl

/-- `D_3^0(C_3)` belongs to `ER(9, 4, 1)`. -/
theorem isEdgeRegularWith_shadowGraph_cycleGraph_three_three_zero :
    (shadowGraph (cycleGraph 3) 3 0).IsEdgeRegularWith 9 4 1 := by
  rw [SimpleGraph.cycleGraph_three_eq_top]
  exact isEdgeRegularWith_shadowGraph_top_fin_three_three_zero

/-- The path graph `pathGraph 3` is not regular of any degree. -/
theorem not_isRegular_pathGraph_three (d : ℕ) : ¬ (pathGraph 3).IsRegularOfDegree d := by
  intro hreg
  have h0 := (hreg 0).symm.trans degree_pathGraph_three_zero
  have h1 := (hreg 1).symm.trans degree_pathGraph_three_one
  omega

/-- Explicit graph isomorphism `shadowGraph (pathGraph 3) 2 2 ≃g cycleGraph 6` sending
`(v, i) ↦ i * 3 + v`. -/
def shadowGraphTwoTwoPathThreeIsoCycleSix :
    shadowGraph (pathGraph 3) 2 2 ≃g cycleGraph 6 where
  toFun u := ⟨u.2.val * 3 + u.1.val, by omega⟩
  invFun k := (⟨k.val % 3, Nat.mod_lt _ (by decide)⟩, ⟨k.val / 3, by omega⟩)
  left_inv u := by
    rcases u with ⟨⟨v, hv⟩, ⟨i, hi⟩⟩
    ext <;> dsimp <;> omega
  right_inv k := by
    ext
    dsimp
    omega
  map_rel_iff' {u v} := by
    rw [shadowGraph_adj, edist_pathGraph]
    simp only [Nat.cast_inj]
    rcases u with ⟨u1, u2⟩
    rcases v with ⟨v1, v2⟩
    dsimp only
    fin_cases u1 <;> fin_cases u2 <;> fin_cases v1 <;> fin_cases v2 <;>
      decide

@[simp, grind =]
theorem shadowGraphTwoTwoPathThreeIsoCycleSix_apply (u : Fin 3 × Fin 2) :
    shadowGraphTwoTwoPathThreeIsoCycleSix u = ⟨u.2.val * 3 + u.1.val, by omega⟩ := rfl

@[simp, grind =]
theorem shadowGraphTwoTwoPathThreeIsoCycleSix_symm_apply (k : Fin 6) :
    shadowGraphTwoTwoPathThreeIsoCycleSix.symm k =
      (⟨k.val % 3, Nat.mod_lt _ (by decide)⟩, ⟨k.val / 3, by omega⟩) := rfl

/-- `D_2^2(P_3)` belongs to `ER(6, 2, 0)` despite `pathGraph 3` being non-regular. -/
theorem isEdgeRegularWith_shadowGraph_pathGraph_three_two_two :
    (shadowGraph (pathGraph 3) 2 2).IsEdgeRegularWith 6 2 0 :=
  shadowGraphTwoTwoPathThreeIsoCycleSix.isEdgeRegularWith_iff.mpr isEdgeRegularWith_cycleGraph_six

/-- The vertex set of `D_2^{1,2}(P_4)` has cardinality `8`. -/
theorem card_verts_multiShadowGraph_pathGraph_four : Fintype.card (Fin 4 × Fin 2) = 8 := by
  decide

/-- In `D_2^{1,2}(P_4)`, vertex `(0, 0)` has degree `3`. -/
theorem degree_multiShadowGraph_pathGraph_four_zero :
    (multiShadowGraph (pathGraph 4) 2 {1, 2}).degree (0, 0) = 3 := by
  rw [degree_multiShadowGraph, degree_pathGraph_four_zero,
    Finset.sum_pair (by decide : (1 : ℕ) ≠ 2), distSphere_pathGraph_four_zero_one,
    distSphere_pathGraph_four_zero_two]
  decide

/-- In `D_2^{1,2}(P_4)`, vertex `(1, 0)` has degree `5`. -/
theorem degree_multiShadowGraph_pathGraph_four_one :
    (multiShadowGraph (pathGraph 4) 2 {1, 2}).degree (1, 0) = 5 := by
  rw [degree_multiShadowGraph, degree_pathGraph_four_one,
    Finset.sum_pair (by decide : (1 : ℕ) ≠ 2), distSphere_pathGraph_four_one_one,
    distSphere_pathGraph_four_one_two]
  decide

/-- `D_2^{1,2}(P_4)` is not edge-regular (and not regular). -/
theorem not_isEdgeRegular_multiShadowGraph_pathGraph_four :
    ¬ (multiShadowGraph (pathGraph 4) 2 {1, 2}).IsEdgeRegular := by
  rintro ⟨_, d, _, _, _, hreg, _⟩
  have h0 := (hreg (0, 0)).symm.trans degree_multiShadowGraph_pathGraph_four_zero
  have h1 := (hreg (1, 0)).symm.trans degree_multiShadowGraph_pathGraph_four_one
  omega

/-- Cross-copy adjacency and non-adjacency witnesses in `D_2^{1,2}(P_4)`. -/
theorem multiShadowGraph_pathGraph_four_adj_witness :
    (multiShadowGraph (pathGraph 4) 2 {1, 2}).Adj (0, 0) (1, 1) ∧
      (multiShadowGraph (pathGraph 4) 2 {1, 2}).Adj (0, 0) (2, 1) ∧
      ¬ (multiShadowGraph (pathGraph 4) 2 {1, 2}).Adj (0, 0) (3, 1) ∧
      ¬ (multiShadowGraph (pathGraph 4) 2 {1, 2}).Adj (0, 0) (0, 1) := by
  have hne : (0 : Fin 2) ≠ 1 := by decide
  simp only [multiShadowGraph_adj_ne hne, edist_pathGraph]
  refine ⟨⟨1, by decide, by decide⟩, ⟨2, by decide, by decide⟩, ?_, ?_⟩
  · rintro ⟨k, hk, hdist⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl <;> revert hdist <;> decide
  · rintro ⟨k, hk, hdist⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl <;> revert hdist <;> decide

/-- The vertex set of `D_4^1(P_3, C_4)` has cardinality `12`. -/
theorem card_verts_genShadowGraph_pathGraph_three_cycleGraph_four :
    Fintype.card (Fin 3 × Fin 4) = 12 := by
  decide

/-- In `D_4^1(P_3, C_4)`, vertex `(0, 0)` has degree `3`. -/
theorem degree_genShadowGraph_pathGraph_three_cycleGraph_four_zero :
    (genShadowGraph (pathGraph 3) (cycleGraph 4) 1).degree (0, 0) = 3 := by
  rw [degree_genShadowGraph, degree_pathGraph_three_zero, distSphere_pathGraph_three_zero_one,
    Finset.card_singleton, SimpleGraph.cycleGraph_degree_three_le]

/-- In `D_4^1(P_3, C_4)`, vertex `(1, 0)` has degree `6`. -/
theorem degree_genShadowGraph_pathGraph_three_cycleGraph_four_one :
    (genShadowGraph (pathGraph 3) (cycleGraph 4) 1).degree (1, 0) = 6 := by
  rw [degree_genShadowGraph, degree_pathGraph_three_one, distSphere_pathGraph_three_one_one,
    SimpleGraph.cycleGraph_degree_three_le]
  decide

/-- `D_4^1(P_3, C_4)` is not edge-regular (and not regular). -/
theorem not_isEdgeRegular_genShadowGraph_pathGraph_three_cycleGraph_four :
    ¬ (genShadowGraph (pathGraph 3) (cycleGraph 4) 1).IsEdgeRegular := by
  rintro ⟨_, d, _, _, _, hreg, _⟩
  have h0 := (hreg (0, 0)).symm.trans degree_genShadowGraph_pathGraph_three_cycleGraph_four_zero
  have h1 := (hreg (1, 0)).symm.trans degree_genShadowGraph_pathGraph_three_cycleGraph_four_one
  omega

/-- Cross-fiber adjacency and non-adjacency witnesses in `D_4^1(P_3, C_4)`. -/
theorem genShadowGraph_pathGraph_three_cycleGraph_four_adj_witness :
    (genShadowGraph (pathGraph 3) (cycleGraph 4) 1).Adj (0, 0) (1, 1) ∧
      (genShadowGraph (pathGraph 3) (cycleGraph 4) 1).Adj (0, 0) (1, 3) ∧
      ¬ (genShadowGraph (pathGraph 3) (cycleGraph 4) 1).Adj (0, 0) (1, 2) ∧
      ¬ (genShadowGraph (pathGraph 3) (cycleGraph 4) 1).Adj (0, 0) (2, 1) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [genShadowGraph_adj_ne (by decide : (0 : Fin 4) ≠ 1), edist_pathGraph]
    exact ⟨by decide, by decide⟩
  · rw [genShadowGraph_adj_ne (by decide : (0 : Fin 4) ≠ 3), edist_pathGraph]
    exact ⟨by decide, by decide⟩
  · rw [genShadowGraph_adj_ne (by decide : (0 : Fin 4) ≠ 2), edist_pathGraph]
    intro h
    revert h
    decide
  · rw [genShadowGraph_adj_ne (by decide : (0 : Fin 4) ≠ 1), edist_pathGraph]
    intro h
    revert h
    decide

end FigureExamples

/-! ### Strongly regular and non-trivial edge-regular shadow witnesses -/

section StronglyRegularWitnesses

/-- `D_2^2(C_3)` is strongly regular with parameters `(6, 2, 1, 0)`. -/
theorem isSRGWith_shadowGraph_cycleGraph_three_two_two :
    (shadowGraph (cycleGraph 3) 2 2).IsSRGWith 6 2 1 0 := by
  rw [SimpleGraph.cycleGraph_three_eq_top]
  exact isSRGWith_shadowGraph_top_fin_three

/-- From `C_4 ∈ SR(4, 2, 0, 2)`, the `(2, 1)`-shadow `D_2^1(C_4)` belongs to `ER(8, 4, 0)`. -/
theorem isEdgeRegularWith_shadowGraph_cycleGraph_four_two_one :
    (shadowGraph (cycleGraph 4) 2 1).IsEdgeRegularWith 8 4 0 :=
  isEdgeRegularWith_shadowGraph_one isSRGWith_cycleGraph_four.isEdgeRegularWith_of_nonempty
    (by decide)

/-- `D_2^1(C_4)` is strongly regular with parameters `(8, 4, 0, 4)`. -/
theorem isSRGWith_shadowGraph_cycleGraph_four_two_one :
    (shadowGraph (cycleGraph 4) 2 1).IsSRGWith 8 4 0 4 := by
  have hER := isEdgeRegularWith_shadowGraph_cycleGraph_four_two_one
  change (shadowGraph (cycleGraph 4) 2 1).IsEdgeRegularWith (2 * Fintype.card (Fin 4)) 4 0 at hER
  change (shadowGraph (cycleGraph 4) 2 1).IsSRGWith (2 * Fintype.card (Fin 4)) 4 0 4
  refine (isSRGWith_shadowGraph_iff_of_isEdgeRegularWith (by decide) hER).mpr ⟨?_, ?_⟩
  · intro u v huv hna
    rw [ncard_distSphere_one_inter_one]
    have h4 := isSRGWith_cycleGraph_four.of_not_adj huv hna
    omega
  · intro v w hw
    simp only [distSphereFinset_one, ncard_coe_finset_inter] at hw ⊢
    revert v w hw
    decide

/-- `D_2^1(C_5)` belongs to `ER(10, 4, 0)` (built from the strongly regular base `C_5`). -/
theorem isEdgeRegularWith_shadowGraph_cycleGraph_five_two_one :
    (shadowGraph (cycleGraph 5) 2 1).IsEdgeRegularWith 10 4 0 :=
  isEdgeRegularWith_shadowGraph_one isSRGWith_cycleGraph_five.isEdgeRegularWith_of_nonempty
    (by decide)

/-- Although `C_5 ∈ SR(5, 2, 0, 1)`, its `(2, 1)`-shadow `D_2^1(C_5) ∈ ER(10, 4, 0)` is not
strongly regular (`2 ≠ 4` common neighbors across same-copy vs cross-copy non-adjacent pairs). -/
theorem not_isStronglyRegular_shadowGraph_cycleGraph_five_two_one :
    ¬ (shadowGraph (cycleGraph 5) 2 1).IsStronglyRegular := by
  rintro ⟨_, _, _, mu', hS⟩
  have hsame := hS.of_not_adj (by decide : ((0 : Fin 5), (0 : Fin 2)) ≠ (2, 0)) (by
    rw [shadowGraph_adj_same]
    decide)
  have hcross := hS.of_not_adj (by decide : ((0 : Fin 5), (0 : Fin 2)) ≠ (0, 1)) (by
    rw [shadowGraph_adj_ne (by decide : (0 : Fin 2) ≠ 1), edist_cycleGraph]
    decide)
  rw [card_commonNeighbors_shadowGraph_same, ncard_distSphere_one_inter_one,
    isSRGWith_cycleGraph_five.of_not_adj (by decide) (by decide)] at hsame
  rw [card_commonNeighbors_shadowGraph_ne (cycleGraph 5) 2 1 0 0 (by decide : (0 : Fin 2) ≠ 1),
    ncard_distSphere_inter_self, card_distSphere_one, cycleGraph_degree_three_le] at hcross
  omega

end StronglyRegularWitnesses

/-! ### Genuine-carrier counterexamples for source discrepancies -/

section ErrataCounterexamples

/-- The `2`-vertex edgeless graph `(⊥ : SimpleGraph (Fin 2))` belongs to `ER(2, 0, 1)`. -/
theorem isEdgeRegularWith_bot_fin_two :
    (⊥ : SimpleGraph (Fin 2)).IsEdgeRegularWith 2 0 1 :=
  ⟨rfl, by decide, SimpleGraph.IsRegularOfDegree.bot, fun _ _ h ↦ h.elim⟩

/-- The `(2, 0)`-shadow of `(⊥ : SimpleGraph (Fin 2))` belongs to `ER(4, 1, 0)`. -/
theorem isEdgeRegularWith_shadowGraph_bot_fin_two_two_zero :
    (shadowGraph (⊥ : SimpleGraph (Fin 2)) 2 0).IsEdgeRegularWith 4 1 0 :=
  isEdgeRegularWith_shadowGraph_zero_of_deg_zero isEdgeRegularWith_bot_fin_two (by decide)

/-- **Erratum 1 counterexample (`cor:0Shadow`, `d = 0`)**: `(⊥ : SimpleGraph (Fin 2)) ∈ ER(2, 0, 1)`
with `m = 2 > 1` satisfies `2 - 2 ≠ 1`, yet `shadowGraph (⊥ : SimpleGraph (Fin 2)) 2 0` is
edge-regular (`ER(4, 1, 0)`). -/
theorem erratum_corZeroShadow_counterexample :
    (⊥ : SimpleGraph (Fin 2)).IsEdgeRegularWith 2 0 1 ∧
      1 < (2 : ℕ) ∧
      2 - 2 ≠ 1 ∧
      (shadowGraph (⊥ : SimpleGraph (Fin 2)) 2 0).IsEdgeRegularWith 4 1 0 ∧
      (shadowGraph (⊥ : SimpleGraph (Fin 2)) 2 0).IsEdgeRegular ∧
      ¬ ((shadowGraph (⊥ : SimpleGraph (Fin 2)) 2 0).IsEdgeRegular ↔ 2 - 2 = 1) := by
  have hER := isEdgeRegularWith_shadowGraph_bot_fin_two_two_zero
  refine ⟨isEdgeRegularWith_bot_fin_two, by decide, by decide, hER, hER.isEdgeRegular, ?_⟩
  intro hiff
  have h := hiff.mp hER.isEdgeRegular
  omega

/-- `shadowGraph (cycleGraph 5) 1 2` is `(5, 2, 0)`-edge-regular. -/
theorem isEdgeRegularWith_shadowGraph_cycleGraph_five_one_two :
    (shadowGraph (cycleGraph 5) 1 2).IsEdgeRegularWith 5 2 0 :=
  isEdgeRegularWith_shadowGraph_one_iff.mpr isEdgeRegularWith_cycleGraph_five

/-- `shadowGraph (cycleGraph 5) 1 2` is strongly regular with parameters `(5, 2, 0, 1)`. -/
theorem isSRGWith_shadowGraph_cycleGraph_five_one_two :
    (shadowGraph (cycleGraph 5) 1 2).IsSRGWith 5 2 0 1 :=
  isSRGWith_shadowGraph_one_iff.mpr isSRGWith_cycleGraph_five

/-- **Erratum 2a counterexample (`thm:charShadow` Part 2, `m = 1`)**: `cycleGraph 5` is finite,
simple, and connected, `shadowGraph (cycleGraph 5) 1 2 ∈ ER(5, 2, 0)`, yet Conditions 1–3 fail
at `m = 1, x = 2` (Condition 3 yields `2 ≠ 0`). -/
theorem erratum_charShadow_m_one_part2_counterexample :
    (cycleGraph 5).Connected ∧
      1 ≤ (1 : ℕ) ∧ 1 ≤ (2 : ℕ) ∧
      (shadowGraph (cycleGraph 5) 1 2).IsEdgeRegularWith (1 * Fintype.card (Fin 5)) 2 0 ∧
      ¬ ∃ d' l' : ℕ,
        (∀ v : Fin 5,
          (cycleGraph 5).degree v + (1 - 1) * ((cycleGraph 5).distSphereFinset v 2).card = d') ∧
        (∀ u v : Fin 5, (cycleGraph 5).Adj u v →
          Fintype.card ((cycleGraph 5).commonNeighbors u v) +
            (1 - 1) * (((cycleGraph 5).distSphereFinset u 2 : Set (Fin 5)) ∩
              (cycleGraph 5).distSphereFinset v 2).ncard = l') ∧
        (∀ v w : Fin 5, w ∈ (cycleGraph 5).distSphereFinset v 2 →
          (((cycleGraph 5).distSphereFinset v 1 : Set (Fin 5)) ∩
              (cycleGraph 5).distSphereFinset w 2).ncard +
            (((cycleGraph 5).distSphereFinset v 2 : Set (Fin 5)) ∩
              (cycleGraph 5).distSphereFinset w 1).ncard +
            (1 - 2) * (((cycleGraph 5).distSphereFinset v 2 : Set (Fin 5)) ∩
              (cycleGraph 5).distSphereFinset w 2).ncard = l') := by
  refine ⟨SimpleGraph.connected_cycleGraph_add_one, le_rfl, by decide,
    isEdgeRegularWith_shadowGraph_cycleGraph_five_one_two, ?_⟩
  rintro ⟨_, l', _, h2, h3⟩
  have hl2 := h2 0 1 (by decide)
  rw [isEdgeRegularWith_cycleGraph_five.card_commonNeighbors_eq (by decide)] at hl2
  simp only [Nat.sub_self, zero_mul, add_zero] at hl2
  have hw : (2 : Fin 5) ∈ (cycleGraph 5).distSphereFinset 0 2 := by
    rw [distSphere_cycleGraph_five_two 0]
    decide
  have hc3 := h3 0 2 hw
  rw [distSphere_cycleGraph_five_one 0, distSphere_cycleGraph_five_two 2,
    distSphere_cycleGraph_five_two 0, distSphere_cycleGraph_five_one 2,
    ncard_coe_finset_inter, ncard_coe_finset_inter, ncard_coe_finset_inter] at hc3
  have hlhs : (({0 - 1, 0 + 1} : Finset (Fin 5)) ∩ {2 + 2, 2 + 3}).card +
      (({0 + 2, 0 + 3} : Finset (Fin 5)) ∩ {2 - 1, 2 + 1}).card +
      (1 - 2) * (({0 + 2, 0 + 3} : Finset (Fin 5)) ∩ {2 + 2, 2 + 3}).card = 2 := by decide
  omega

/-- **Erratum 2a counterexample (`thm:charShadow` Part 3, `m = 1`)**:
`shadowGraph (cycleGraph 5) 1 2 ∈ SR(5, 2, 0, 1)`, yet at `(d', l', mu') = (2, 0, 1)` (the unique
values forced by Conditions 1, 2, and 4) Condition 5 fails at `v = 0, w = 0` (`0 ≠ 1`). -/
theorem erratum_charShadow_m_one_part3_counterexample :
    (cycleGraph 5).Connected ∧
      (shadowGraph (cycleGraph 5) 1 2).IsSRGWith (1 * Fintype.card (Fin 5)) 2 0 1 ∧
      ¬ ∃ mu' : ℕ,
        (∀ u v : Fin 5, u ≠ v → ¬ (cycleGraph 5).Adj u v →
          Fintype.card ((cycleGraph 5).commonNeighbors u v) +
            (1 - 1) * (((cycleGraph 5).distSphereFinset u 2 : Set (Fin 5)) ∩
              (cycleGraph 5).distSphereFinset v 2).ncard = mu') ∧
        (∀ v w : Fin 5, w ∉ (cycleGraph 5).distSphereFinset v 2 →
          (((cycleGraph 5).distSphereFinset v 1 : Set (Fin 5)) ∩
              (cycleGraph 5).distSphereFinset w 2).ncard +
            (((cycleGraph 5).distSphereFinset v 2 : Set (Fin 5)) ∩
              (cycleGraph 5).distSphereFinset w 1).ncard +
            (1 - 2) * (((cycleGraph 5).distSphereFinset v 2 : Set (Fin 5)) ∩
              (cycleGraph 5).distSphereFinset w 2).ncard = mu') := by
  refine ⟨SimpleGraph.connected_cycleGraph_add_one,
    isSRGWith_shadowGraph_cycleGraph_five_one_two, ?_⟩
  rintro ⟨mu', h4, h5⟩
  have hmu := h4 0 2 (by decide) (by decide)
  rw [isSRGWith_cycleGraph_five.of_not_adj (by decide) (by decide)] at hmu
  simp only [Nat.sub_self, zero_mul, add_zero] at hmu
  have h00 : (0 : Fin 5) ∉ (cycleGraph 5).distSphereFinset 0 2 := by
    rw [distSphere_cycleGraph_five_two 0]
    decide
  have hc5 := h5 0 0 h00
  rw [distSphere_cycleGraph_five_one 0, distSphere_cycleGraph_five_two 0,
    ncard_coe_finset_inter, ncard_coe_finset_inter, ncard_coe_finset_inter] at hc5
  have hlhs : (({0 - 1, 0 + 1} : Finset (Fin 5)) ∩ {0 + 2, 0 + 3}).card +
      (({0 + 2, 0 + 3} : Finset (Fin 5)) ∩ {0 - 1, 0 + 1}).card +
      (1 - 2) * (({0 + 2, 0 + 3} : Finset (Fin 5)) ∩ {0 + 2, 0 + 3}).card = 0 := by decide
  omega

/-- **Erratum 2a integer-subtraction check (`thm:charShadow`, `m = 1`)**: even with un-truncated
integer subtraction `((1 : ℤ) - 2) = -1`, both Condition 3 (`2 ≠ 0`) and Condition 5 (`-2 ≠ 1`)
fail for `cycleGraph 5` at `m = 1, x = 2`. -/
theorem erratum_charShadow_m_one_int_counterexample :
    (cycleGraph 5).Connected ∧
      (shadowGraph (cycleGraph 5) 1 2).IsSRGWith 5 2 0 1 ∧
      ¬ (∀ v w : Fin 5, w ∈ (cycleGraph 5).distSphereFinset v 2 →
          ((((cycleGraph 5).distSphereFinset v 1 : Set (Fin 5)) ∩
              (cycleGraph 5).distSphereFinset w 2).ncard : ℤ) +
            ((((cycleGraph 5).distSphereFinset v 2 : Set (Fin 5)) ∩
              (cycleGraph 5).distSphereFinset w 1).ncard : ℤ) +
            ((1 : ℤ) - 2) * ((((cycleGraph 5).distSphereFinset v 2 : Set (Fin 5)) ∩
              (cycleGraph 5).distSphereFinset w 2).ncard : ℤ) = 0) ∧
      ¬ (∀ v w : Fin 5, w ∉ (cycleGraph 5).distSphereFinset v 2 →
          ((((cycleGraph 5).distSphereFinset v 1 : Set (Fin 5)) ∩
              (cycleGraph 5).distSphereFinset w 2).ncard : ℤ) +
            ((((cycleGraph 5).distSphereFinset v 2 : Set (Fin 5)) ∩
              (cycleGraph 5).distSphereFinset w 1).ncard : ℤ) +
            ((1 : ℤ) - 2) * ((((cycleGraph 5).distSphereFinset v 2 : Set (Fin 5)) ∩
              (cycleGraph 5).distSphereFinset w 2).ncard : ℤ) = 1) := by
  refine ⟨SimpleGraph.connected_cycleGraph_add_one,
    isSRGWith_shadowGraph_cycleGraph_five_one_two, ?_, ?_⟩
  · intro h3
    have hw : (2 : Fin 5) ∈ (cycleGraph 5).distSphereFinset 0 2 := by
      rw [distSphere_cycleGraph_five_two 0]
      decide
    have hc3 := h3 0 2 hw
    rw [distSphere_cycleGraph_five_one 0, distSphere_cycleGraph_five_two 2,
      distSphere_cycleGraph_five_two 0, distSphere_cycleGraph_five_one 2,
      ncard_coe_finset_inter, ncard_coe_finset_inter, ncard_coe_finset_inter] at hc3
    have hlhs : ((({0 - 1, 0 + 1} : Finset (Fin 5)) ∩ {2 + 2, 2 + 3}).card : ℤ) +
        ((({0 + 2, 0 + 3} : Finset (Fin 5)) ∩ {2 - 1, 2 + 1}).card : ℤ) +
        ((1 : ℤ) - 2) * ((({0 + 2, 0 + 3} : Finset (Fin 5)) ∩ {2 + 2, 2 + 3}).card : ℤ) =
          2 := by decide
    omega
  · intro h5
    have h00 : (0 : Fin 5) ∉ (cycleGraph 5).distSphereFinset 0 2 := by
      rw [distSphere_cycleGraph_five_two 0]
      decide
    have hc5 := h5 0 0 h00
    rw [distSphere_cycleGraph_five_one 0, distSphere_cycleGraph_five_two 0,
      ncard_coe_finset_inter, ncard_coe_finset_inter, ncard_coe_finset_inter] at hc5
    have hlhs : ((({0 - 1, 0 + 1} : Finset (Fin 5)) ∩ {0 + 2, 0 + 3}).card : ℤ) +
        ((({0 + 2, 0 + 3} : Finset (Fin 5)) ∩ {0 - 1, 0 + 1}).card : ℤ) +
        ((1 : ℤ) - 2) * ((({0 + 2, 0 + 3} : Finset (Fin 5)) ∩ {0 + 2, 0 + 3}).card : ℤ) =
          -2 := by decide
    omega

/-- **Erratum 2b counterexample (`thm:charShadow` Condition 4 missing `u ≠ v`)**:
`(⊤ : SimpleGraph (Fin 3))` is connected and `shadowGraph (⊤ : SimpleGraph (Fin 3)) 2 2` is
`(6, 2, 1, 0)`-strongly regular, yet Condition 4 without `u ≠ v` fails at `u = v = 0` (`2 ≠ 0`). -/
theorem erratum_charShadow_cond4_without_ne_counterexample :
    (⊤ : SimpleGraph (Fin 3)).Connected ∧
      (shadowGraph (⊤ : SimpleGraph (Fin 3)) 2 2).IsSRGWith 6 2 1 0 ∧
      ¬ (∀ u v : Fin 3, ¬ (⊤ : SimpleGraph (Fin 3)).Adj u v →
        Fintype.card ((⊤ : SimpleGraph (Fin 3)).commonNeighbors u v) +
          (2 - 1) * (((⊤ : SimpleGraph (Fin 3)).distSphereFinset u 2 : Set (Fin 3)) ∩
            (⊤ : SimpleGraph (Fin 3)).distSphereFinset v 2).ncard = 0) := by
  refine ⟨SimpleGraph.connected_top, isSRGWith_shadowGraph_top_fin_three, fun h4 ↦ ?_⟩
  have hdiag := h4 0 0 ((⊤ : SimpleGraph (Fin 3)).loopless.irrefl 0)
  rw [card_commonNeighbors_self_add_mul_ncard] at hdiag
  have hdeg : (⊤ : SimpleGraph (Fin 3)).degree 0 = 2 := IsRegularOfDegree.top 0
  omega

/-- For `(⊤ : SimpleGraph (Fin 3))` at `(m, x) = (2, 2)`, no parameters `(d', l', mu')` satisfy
Conditions 1–5 if Condition 4 omits `u ≠ v`. -/
theorem erratum_charShadow_cond4_without_ne_no_params :
    ¬ ∃ d' l' mu' : ℕ,
      (∀ v : Fin 3, (⊤ : SimpleGraph (Fin 3)).degree v +
        (2 - 1) * ((⊤ : SimpleGraph (Fin 3)).distSphereFinset v 2).card = d') ∧
      (∀ u v : Fin 3, (⊤ : SimpleGraph (Fin 3)).Adj u v →
        Fintype.card ((⊤ : SimpleGraph (Fin 3)).commonNeighbors u v) +
          (2 - 1) * (((⊤ : SimpleGraph (Fin 3)).distSphereFinset u 2 : Set (Fin 3)) ∩
            (⊤ : SimpleGraph (Fin 3)).distSphereFinset v 2).ncard = l') ∧
      (∀ v w : Fin 3, w ∈ (⊤ : SimpleGraph (Fin 3)).distSphereFinset v 2 →
        (((⊤ : SimpleGraph (Fin 3)).distSphereFinset v 1 : Set (Fin 3)) ∩
            (⊤ : SimpleGraph (Fin 3)).distSphereFinset w 2).ncard +
          (((⊤ : SimpleGraph (Fin 3)).distSphereFinset v 2 : Set (Fin 3)) ∩
            (⊤ : SimpleGraph (Fin 3)).distSphereFinset w 1).ncard +
          (2 - 2) * (((⊤ : SimpleGraph (Fin 3)).distSphereFinset v 2 : Set (Fin 3)) ∩
            (⊤ : SimpleGraph (Fin 3)).distSphereFinset w 2).ncard = l') ∧
      (∀ u v : Fin 3, ¬ (⊤ : SimpleGraph (Fin 3)).Adj u v →
        Fintype.card ((⊤ : SimpleGraph (Fin 3)).commonNeighbors u v) +
          (2 - 1) * (((⊤ : SimpleGraph (Fin 3)).distSphereFinset u 2 : Set (Fin 3)) ∩
            (⊤ : SimpleGraph (Fin 3)).distSphereFinset v 2).ncard = mu') ∧
      (∀ v w : Fin 3, w ∉ (⊤ : SimpleGraph (Fin 3)).distSphereFinset v 2 →
        (((⊤ : SimpleGraph (Fin 3)).distSphereFinset v 1 : Set (Fin 3)) ∩
            (⊤ : SimpleGraph (Fin 3)).distSphereFinset w 2).ncard +
          (((⊤ : SimpleGraph (Fin 3)).distSphereFinset v 2 : Set (Fin 3)) ∩
            (⊤ : SimpleGraph (Fin 3)).distSphereFinset w 1).ncard +
          (2 - 2) * (((⊤ : SimpleGraph (Fin 3)).distSphereFinset v 2 : Set (Fin 3)) ∩
            (⊤ : SimpleGraph (Fin 3)).distSphereFinset w 2).ncard = mu') := by
  rintro ⟨d', l', mu', h1, h2, h3, h4, h5⟩
  have heq : mu' = d' := eq_of_cond1_of_cond4_without_ne h1 h4
  have hsrg : (shadowGraph (⊤ : SimpleGraph (Fin 3)) 2 2).IsSRGWith
      (2 * Fintype.card (Fin 3)) d' l' mu' := by
    refine (isSRGWith_shadowGraph_iff (by omega)).mpr ⟨h1, h2, h3, ?_, h5⟩
    intro u v _ hna
    exact h4 u v hna
  have hmu0 := hsrg.of_not_adj (by decide : ((0 : Fin 3), (0 : Fin 2)) ≠ (0, 1)) (by
    rw [shadowGraph_adj_ne (by decide : (0 : Fin 2) ≠ 1), edist_self]
    decide)
  have hmu_ref := isSRGWith_shadowGraph_top_fin_three.of_not_adj
    (by decide : ((0 : Fin 3), (0 : Fin 2)) ≠ (0, 1)) (by
      rw [shadowGraph_adj_ne (by decide : (0 : Fin 2) ≠ 1), edist_self]
      decide)
  have hd_ref : (shadowGraph (⊤ : SimpleGraph (Fin 3)) 2 2).degree (0, 0) = 2 :=
    isSRGWith_shadowGraph_top_fin_three.regular (0, 0)
  have hd' : (shadowGraph (⊤ : SimpleGraph (Fin 3)) 2 2).degree (0, 0) = d' :=
    hsrg.regular (0, 0)
  omega

/-- `multiShadowGraph (cycleGraph 5) 1 {2}` is `(5, 2, 0)`-edge-regular. -/
theorem isEdgeRegularWith_multiShadowGraph_cycleGraph_five_one :
    (multiShadowGraph (cycleGraph 5) 1 {2}).IsEdgeRegularWith 5 2 0 :=
  (isoMultiShadowGraphSingleton (cycleGraph 5) 1 2).isEdgeRegularWith_iff.mpr
    isEdgeRegularWith_shadowGraph_cycleGraph_five_one_two

/-- **Erratum 3a counterexample (`thm:charMultShadowER`, `m = 1` omitted)**:
`cycleGraph 5 ∈ ER(5, 2, 0)` and `X = {2}` (with `∀ k ∈ X, 1 ≤ k`), and
`multiShadowGraph (cycleGraph 5) 1 {2}` is edge-regular (`ER(5, 2, 0)`), yet Conditions 1–3 fail
both over `ℕ` and over `ℤ` (`2 ≠ 0`). -/
theorem erratum_charMultShadowER_m_one_counterexample :
    (cycleGraph 5).IsEdgeRegularWith 5 2 0 ∧
      (∀ k ∈ ({2} : Finset ℕ), 1 ≤ k) ∧
      (multiShadowGraph (cycleGraph 5) 1 {2}).IsEdgeRegular ∧
      (¬ ∃ dbar lbar : ℕ,
        (∀ v : Fin 5, ∑ k ∈ ({2} : Finset ℕ), ((cycleGraph 5).distSphereFinset v k).card = dbar) ∧
        (∀ u v : Fin 5, (cycleGraph 5).Adj u v →
          ∑ k ∈ ({2} : Finset ℕ), ∑ j ∈ ({2} : Finset ℕ),
            (((cycleGraph 5).distSphereFinset u k : Set (Fin 5)) ∩
              (cycleGraph 5).distSphereFinset v j).ncard = lbar) ∧
        (∀ v w : Fin 5, (∃ q ∈ ({2} : Finset ℕ), w ∈ (cycleGraph 5).distSphereFinset v q) →
          (∑ k ∈ ({2} : Finset ℕ), (((cycleGraph 5).distSphereFinset v 1 : Set (Fin 5)) ∩
              (cycleGraph 5).distSphereFinset w k).ncard) +
            (∑ j ∈ ({2} : Finset ℕ), (((cycleGraph 5).distSphereFinset v j : Set (Fin 5)) ∩
              (cycleGraph 5).distSphereFinset w 1).ncard) +
            (1 - 2) * ∑ k ∈ ({2} : Finset ℕ), ∑ j ∈ ({2} : Finset ℕ),
              (((cycleGraph 5).distSphereFinset v k : Set (Fin 5)) ∩
                (cycleGraph 5).distSphereFinset w j).ncard = 0 + (1 - 1) * lbar)) ∧
      (¬ ∃ dbar lbar : ℤ,
        (∀ v : Fin 5,
          ∑ k ∈ ({2} : Finset ℕ), (((cycleGraph 5).distSphereFinset v k).card : ℤ) = dbar) ∧
        (∀ u v : Fin 5, (cycleGraph 5).Adj u v →
          ∑ k ∈ ({2} : Finset ℕ), ∑ j ∈ ({2} : Finset ℕ),
            ((((cycleGraph 5).distSphereFinset u k : Set (Fin 5)) ∩
              (cycleGraph 5).distSphereFinset v j).ncard : ℤ) = lbar) ∧
        (∀ v w : Fin 5, (∃ q ∈ ({2} : Finset ℕ), w ∈ (cycleGraph 5).distSphereFinset v q) →
          (∑ k ∈ ({2} : Finset ℕ), ((((cycleGraph 5).distSphereFinset v 1 : Set (Fin 5)) ∩
              (cycleGraph 5).distSphereFinset w k).ncard : ℤ)) +
            (∑ j ∈ ({2} : Finset ℕ), ((((cycleGraph 5).distSphereFinset v j : Set (Fin 5)) ∩
              (cycleGraph 5).distSphereFinset w 1).ncard : ℤ)) +
            ((1 : ℤ) - 2) * ∑ k ∈ ({2} : Finset ℕ), ∑ j ∈ ({2} : Finset ℕ),
              ((((cycleGraph 5).distSphereFinset v k : Set (Fin 5)) ∩
                (cycleGraph 5).distSphereFinset w j).ncard : ℤ) =
              (0 : ℤ) + ((1 : ℤ) - 1) * lbar)) := by
  have hw : (2 : Fin 5) ∈ (cycleGraph 5).distSphereFinset 0 2 := by
    rw [distSphere_cycleGraph_five_two 0]
    decide
  refine ⟨isEdgeRegularWith_cycleGraph_five, by decide,
    isEdgeRegularWith_multiShadowGraph_cycleGraph_five_one.isEdgeRegular, ?_, ?_⟩
  · rintro ⟨_, lbar, _, _, h3⟩
    have hc3 := h3 0 2 ⟨2, by simp, hw⟩
    simp only [Finset.sum_singleton, distSphere_cycleGraph_five_one,
      distSphere_cycleGraph_five_two, ncard_coe_finset_inter] at hc3
    have hlhs : (({0 - 1, 0 + 1} : Finset (Fin 5)) ∩ {2 + 2, 2 + 3}).card +
        (({0 + 2, 0 + 3} : Finset (Fin 5)) ∩ {2 - 1, 2 + 1}).card +
        (1 - 2) * (({0 + 2, 0 + 3} : Finset (Fin 5)) ∩ {2 + 2, 2 + 3}).card = 2 := by decide
    omega
  · rintro ⟨_, lbar, _, _, h3⟩
    have hc3 := h3 0 2 ⟨2, by simp, hw⟩
    simp only [Finset.sum_singleton, distSphere_cycleGraph_five_one,
      distSphere_cycleGraph_five_two, ncard_coe_finset_inter] at hc3
    have hlhs : ((({0 - 1, 0 + 1} : Finset (Fin 5)) ∩ {2 + 2, 2 + 3}).card : ℤ) +
        ((({0 + 2, 0 + 3} : Finset (Fin 5)) ∩ {2 - 1, 2 + 1}).card : ℤ) +
        ((1 : ℤ) - 2) * ((({0 + 2, 0 + 3} : Finset (Fin 5)) ∩ {2 + 2, 2 + 3}).card : ℤ) =
          2 := by decide
    omega

/-- `multiShadowGraph (⊥ : SimpleGraph (Fin 2)) 2 {0}` is `(4, 1, 0)`-edge-regular. -/
theorem isEdgeRegularWith_multiShadowGraph_bot_fin_two_zero :
    (multiShadowGraph (⊥ : SimpleGraph (Fin 2)) 2 {0}).IsEdgeRegularWith 4 1 0 :=
  (isoMultiShadowGraphSingleton (⊥ : SimpleGraph (Fin 2)) 2 0).isEdgeRegularWith_iff.mpr
    isEdgeRegularWith_shadowGraph_bot_fin_two_two_zero

/-- **Sharpness witness (`thm:charMultShadowER`, `d = 0` and `0 ∈ X`)**:
`(⊥ : SimpleGraph (Fin 2)) ∈ ER(2, 0, 1)` with `m = 2 > 1` and `X = {0}` (outside the standing
`1 ≤ x_i` hypothesis of `\label{def: MultiShadow}`) gives edge-regular
`multiShadowGraph (⊥ : SimpleGraph (Fin 2)) 2 {0} ∈ ER(4, 1, 0)`, yet Condition 3 fails for all
`lbar : ℕ` (`0 ≠ 1 + lbar`), showing why `0 < d ∨ ∀ k ∈ X, 1 ≤ k` is needed. -/
theorem erratum_charMultShadowER_deg_zero_zero_mem_counterexample :
    (⊥ : SimpleGraph (Fin 2)).IsEdgeRegularWith 2 0 1 ∧
      1 < (2 : ℕ) ∧
      (multiShadowGraph (⊥ : SimpleGraph (Fin 2)) 2 {0}).IsEdgeRegular ∧
      ¬ ∃ dbar lbar : ℕ,
        (∀ v : Fin 2, ∑ k ∈ ({0} : Finset ℕ),
          ((⊥ : SimpleGraph (Fin 2)).distSphereFinset v k).card = dbar) ∧
        (∀ u v : Fin 2, (⊥ : SimpleGraph (Fin 2)).Adj u v →
          ∑ k ∈ ({0} : Finset ℕ), ∑ j ∈ ({0} : Finset ℕ),
            (((⊥ : SimpleGraph (Fin 2)).distSphereFinset u k : Set (Fin 2)) ∩
              (⊥ : SimpleGraph (Fin 2)).distSphereFinset v j).ncard = lbar) ∧
        (∀ v w : Fin 2, (∃ q ∈ ({0} : Finset ℕ),
            w ∈ (⊥ : SimpleGraph (Fin 2)).distSphereFinset v q) →
          (∑ k ∈ ({0} : Finset ℕ), (((⊥ : SimpleGraph (Fin 2)).distSphereFinset v 1 : Set (Fin 2)) ∩
              (⊥ : SimpleGraph (Fin 2)).distSphereFinset w k).ncard) +
            (∑ j ∈ ({0} : Finset ℕ),
              (((⊥ : SimpleGraph (Fin 2)).distSphereFinset v j : Set (Fin 2)) ∩
                (⊥ : SimpleGraph (Fin 2)).distSphereFinset w 1).ncard) +
            (2 - 2) * ∑ k ∈ ({0} : Finset ℕ), ∑ j ∈ ({0} : Finset ℕ),
              (((⊥ : SimpleGraph (Fin 2)).distSphereFinset v k : Set (Fin 2)) ∩
                (⊥ : SimpleGraph (Fin 2)).distSphereFinset w j).ncard = 1 + (2 - 1) * lbar) := by
  refine ⟨isEdgeRegularWith_bot_fin_two, by decide,
    isEdgeRegularWith_multiShadowGraph_bot_fin_two_zero.isEdgeRegular, ?_⟩
  rintro ⟨_, lbar, _, _, h3⟩
  have h00 : (0 : Fin 2) ∈ (⊥ : SimpleGraph (Fin 2)).distSphereFinset 0 0 := by simp
  have hc3 := h3 0 0 ⟨0, by simp, h00⟩
  simp only [Finset.sum_singleton] at hc3
  rw [ncard_distSphere_inter_symm _ (0 : Fin 2) 0 1 0, ncard_distSphere_zero_inter_one_self,
    ncard_distSphere_zero_inter_self] at hc3
  omega

/-- Over `ℤ` as well, `(⊥ : SimpleGraph (Fin 2)) ∈ ER(2, 0, 2)` at `m = 3, X = {0}` has
edge-regular `multiShadowGraph` while Condition 3 (`1 = 2 + 2 * lbar`) fails for all `lbar : ℤ`. -/
theorem erratum_charMultShadowER_deg_zero_zero_mem_int_counterexample :
    (⊥ : SimpleGraph (Fin 2)).IsEdgeRegularWith 2 0 2 ∧
      1 < (3 : ℕ) ∧
      (multiShadowGraph (⊥ : SimpleGraph (Fin 2)) 3 {0}).IsEdgeRegularWith 6 2 1 ∧
      ¬ ∃ lbar : ℤ,
        ∀ v w : Fin 2, (∃ q ∈ ({0} : Finset ℕ),
            w ∈ (⊥ : SimpleGraph (Fin 2)).distSphereFinset v q) →
          (∑ k ∈ ({0} : Finset ℕ),
            ((((⊥ : SimpleGraph (Fin 2)).distSphereFinset v 1 : Set (Fin 2)) ∩
              (⊥ : SimpleGraph (Fin 2)).distSphereFinset w k).ncard : ℤ)) +
            (∑ j ∈ ({0} : Finset ℕ),
              ((((⊥ : SimpleGraph (Fin 2)).distSphereFinset v j : Set (Fin 2)) ∩
                (⊥ : SimpleGraph (Fin 2)).distSphereFinset w 1).ncard : ℤ)) +
            ((3 : ℤ) - 2) * ∑ k ∈ ({0} : Finset ℕ), ∑ j ∈ ({0} : Finset ℕ),
              ((((⊥ : SimpleGraph (Fin 2)).distSphereFinset v k : Set (Fin 2)) ∩
                (⊥ : SimpleGraph (Fin 2)).distSphereFinset w j).ncard : ℤ) =
              2 + ((3 : ℤ) - 1) * lbar := by
  have hG : (⊥ : SimpleGraph (Fin 2)).IsEdgeRegularWith 2 0 2 :=
    ⟨rfl, by decide, SimpleGraph.IsRegularOfDegree.bot, fun _ _ h ↦ h.elim⟩
  have hM : (multiShadowGraph (⊥ : SimpleGraph (Fin 2)) 3 {0}).IsEdgeRegularWith 6 2 1 :=
    (isoMultiShadowGraphSingleton (⊥ : SimpleGraph (Fin 2)) 3 0).isEdgeRegularWith_iff.mpr
      (isEdgeRegularWith_shadowGraph_zero_of_deg_zero hG (by decide))
  refine ⟨hG, by decide, hM, ?_⟩
  rintro ⟨lbar, h3⟩
  have h00 : (0 : Fin 2) ∈ (⊥ : SimpleGraph (Fin 2)).distSphereFinset 0 0 := by simp
  have hc3 := h3 0 0 ⟨0, by simp, h00⟩
  simp only [Finset.sum_singleton] at hc3
  rw [ncard_distSphere_inter_symm _ (0 : Fin 2) 0 1 0, ncard_distSphere_zero_inter_one_self,
    ncard_distSphere_zero_inter_self] at hc3
  omega

/-- The `6`-vertex octahedron `completeEquipartiteGraph 3 2` (`K_{2,2,2}`) is connected. -/
theorem connected_completeEquipartiteGraph_three_two :
    (completeEquipartiteGraph 3 2).Connected := by
  refine (SimpleGraph.connected_iff _).mpr ⟨fun u v ↦ ?_, ⟨(0, 0)⟩⟩
  by_cases huv : u.1 = v.1
  · have hne : u.1 ≠ u.1 + 1 := by
      rcases u with ⟨u1, _⟩
      dsimp
      fin_cases u1 <;> decide
    have hk1 : (completeEquipartiteGraph 3 2).Adj u (u.1 + 1, 0) :=
      SimpleGraph.completeEquipartiteGraph_adj.mpr hne
    have hk2 : (completeEquipartiteGraph 3 2).Adj (u.1 + 1, 0) v :=
      SimpleGraph.completeEquipartiteGraph_adj.mpr (huv ▸ hne.symm)
    exact hk1.reachable.trans hk2.reachable
  · exact (SimpleGraph.completeEquipartiteGraph_adj.mpr huv).reachable

/-- The `6`-vertex octahedron `completeEquipartiteGraph 3 2` belongs to `ER(6, 4, 2)`. -/
theorem isEdgeRegularWith_completeEquipartiteGraph_three_two :
    (completeEquipartiteGraph 3 2).IsEdgeRegularWith 6 4 2 := by
  refine ⟨by decide, by decide, fun v ↦ SimpleGraph.degree_completeEquipartiteGraph v,
    fun u v huv ↦ ?_⟩
  rw [← SimpleGraph.card_neighborFinset_inter_eq_card_commonNeighbors]
  revert u v huv
  decide

/-- The `6`-vertex octahedron `completeEquipartiteGraph 3 2` is strongly regular with parameters
`(6, 4, 2, 4)`. -/
theorem isSRGWith_completeEquipartiteGraph_three_two :
    (completeEquipartiteGraph 3 2).IsSRGWith 6 4 2 4 :=
  isEdgeRegularWith_completeEquipartiteGraph_three_two.isSRGWith_iff.mpr fun u v hne hna ↦ by
    rw [← SimpleGraph.card_neighborFinset_inter_eq_card_commonNeighbors]
    revert u v hne hna
    decide

/-- For `G := completeEquipartiteGraph 3 2 ∈ ER(6, 4, 2)`, the self-indexed generalized shadow
`genShadowGraph G G 1` is not edge-regular. -/
theorem not_isEdgeRegular_genShadowGraph_completeEquipartiteGraph_three_two :
    ¬ (genShadowGraph (completeEquipartiteGraph 3 2)
        (completeEquipartiteGraph 3 2) 1).IsEdgeRegular := by
  rw [isEdgeRegular_genShadowGraph_self_one_iff
    isEdgeRegularWith_completeEquipartiteGraph_three_two]
  decide

/-- Concrete common-neighbor discrepancy for **Erratum 4** on `G := completeEquipartiteGraph 3 2`:
adjacent vertices `((0, 0), (0, 0))` and `((1, 0), (0, 0))` (same copy) share `10` common
neighbors in `genShadowGraph G G 1`, whereas adjacent vertices `((0, 0), (0, 0))` and
`((1, 0), (1, 0))` (distinct adjacent copies) share `8` common neighbors. -/
theorem erratum_corGeneralizedShadowERGG_commonNeighbors_discrepancy :
    let G := completeEquipartiteGraph 3 2
    let u₀ : Fin 3 × Fin 2 := (0, 0)
    let v₀ : Fin 3 × Fin 2 := (1, 0)
    (genShadowGraph G G 1).Adj (u₀, u₀) (v₀, u₀) ∧
      (genShadowGraph G G 1).Adj (u₀, u₀) (v₀, v₀) ∧
      Fintype.card ((genShadowGraph G G 1).commonNeighbors (u₀, u₀) (v₀, u₀)) = 10 ∧
      Fintype.card ((genShadowGraph G G 1).commonNeighbors (u₀, u₀) (v₀, v₀)) = 8 := by
  intro G u₀ v₀
  have hadjG : G.Adj u₀ v₀ := SimpleGraph.completeEquipartiteGraph_adj.mpr (by decide)
  have hne : u₀ ≠ v₀ := hadjG.ne
  have hER := isEdgeRegularWith_completeEquipartiteGraph_three_two
  refine ⟨genShadowGraph_adj_same.mpr hadjG, ?_, ?_, ?_⟩
  · rw [genShadowGraph_adj_ne hne, Nat.cast_one, SimpleGraph.edist_eq_one_iff_adj]
    exact ⟨hadjG, hadjG⟩
  · rw [card_commonNeighbors_genShadowGraph_same, hER.card_commonNeighbors_eq hadjG,
      hER.degree_eq u₀, ncard_distSphere_one_inter_one, hER.card_commonNeighbors_eq hadjG]
  · rw [card_commonNeighbors_genShadowGraph_adj G G 1 u₀ v₀ hadjG,
      ncard_distSphere_one_inter_one, hER.card_commonNeighbors_eq hadjG]

/-- **Erratum 4 counterexample (`cor:GeneralizedShadowERGG`)**:
`G := completeEquipartiteGraph 3 2` is finite, simple, connected, and `(6, 4, 2)`-edge-regular
(with `0 < 4`, `0 < 2`, `4 ≠ 2 + 1`), yet `genShadowGraph G G 1` is not edge-regular. -/
theorem erratum_corGeneralizedShadowERGG_counterexample :
    (completeEquipartiteGraph 3 2).Connected ∧
      (completeEquipartiteGraph 3 2).IsEdgeRegularWith 6 4 2 ∧
      0 < (4 : ℕ) ∧ 0 < (2 : ℕ) ∧ 4 ≠ 2 + 1 ∧
      ¬ (genShadowGraph (completeEquipartiteGraph 3 2)
        (completeEquipartiteGraph 3 2) 1).IsEdgeRegular :=
  ⟨connected_completeEquipartiteGraph_three_two,
    isEdgeRegularWith_completeEquipartiteGraph_three_two, by decide, by decide, by decide,
    not_isEdgeRegular_genShadowGraph_completeEquipartiteGraph_three_two⟩

end ErrataCounterexamples

end Papers.arxiv_2504_08587

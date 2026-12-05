module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ali Mohammadian, Milad Poursoltani, Behruz
   Tayfeh-Rezaie, "On saturation numbers of complete multipartite graphs and even cycles",
   arXiv:2506.09767, https://arxiv.org/abs/2506.09767. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2506_09767/README.md.
-/

public import PaperLib.Combinatorics.ExtremalGraphTheory.Saturation.Asymptotics
public import PaperLib.Combinatorics.ExtremalGraphTheory.Saturation.FurediKim
public import Papers.arxiv_2506_09767.CorePartition
public import Papers.arxiv_2506_09767.DischargingFamilies
public import Papers.arxiv_2506_09767.TwinReduction

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2506_09767.CycleNeighbors
import Papers.arxiv_2506_09767.DischargingBounds
import Papers.arxiv_2506_09767.FamilyFBound
import Papers.arxiv_2506_09767.MateDischarging
import Papers.arxiv_2506_09767.TreeShapes
import Papers.arxiv_2506_09767.TreeWeights

/-!
# Linear Saturation Asymptotics for Large Even Cycles

Completes the discharging proof and global asymptotics under standard Lean axioms for even cycles
`C_{2ℓ}` (`14 ≤ ℓ`, i.e., even `k ≥ 28`): global edge-weight distribution over `B ∪ D_0 ∪ D`,
charge transfer from `β` to `γ_final` up to `2 * |ℱ| * α`, root-level discharging at every
`x ∈ D_0` and `y ∈ B` (under bounded twin paths), reduction from general `C_{2ℓ}`-saturated
graphs, and the headline asymptotic result `sat(n, C_k) = ((k - 3) / (k - 4)) * n + O(1)`.

## Main declarations

* `Papers.arxiv_2506_09767.CoreSetup.card_edgeFinset_ge_of_hasBoundedTwinPaths`: discharging
  edge lower bound `|E(G)| ≥ (1 + α) |V(G)| - 2(1 + α) |M| - 2 α |ℱ|` under bounded twin
  paths.
* `Papers.arxiv_2506_09767.exists_linear_lower_bound_of_isSaturated_cycleGraph`: uniform `O(1)`
  excess lower bound `|E(G)| ≥ (1 + α) |V(G)| - C` for all finite `C_{2ℓ}`-saturated graphs
  (`14 ≤ ℓ`).
* `Papers.arxiv_2506_09767.hasLinearSaturationWith_cycleGraph_even`:
  `sat(n, C_k) = ((k - 3) / (k - 4)) * n + O(1)` for all even `k ≥ 28`.
* `Papers.arxiv_2506_09767.saturationNumber_cycleGraph_even_isBigO`: `Asymptotics.IsBigO` form.
* `Papers.arxiv_2506_09767.hasLinearSaturation_cycleGraph_even`: verification of Tuza's linear
  saturation property for every even cycle `C_k` with `k ≥ 28`.
* `Papers.arxiv_2506_09767.hasLinearSaturationWith_cycleGraph_28`: concrete witness on `C_{28}`
  with slope `25 / 24`.

## Source correspondence

Corresponds to `arXiv:2506.09767v1` (`MultipartiteCycleSat_6_11.tex`):
* Section 1 & Section 4.2, Theorem 1.2 (`\label{mainEC}`, lines 210–213 and 1472–1530).
* Section 1, Tuza verification (lines 221–227).

## Formalization Notes

None.
-/

public section

open Asymptotics Filter Finset SimpleGraph

namespace Papers.arxiv_2506_09767

namespace CoreSetup

variable {ℓ : ℕ} {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-! ### 1. Global Vertex Partition and Subtree Overweight Accounting -/

private lemma disjoint_partition (cs : CoreSetup ℓ G) (hℓ : 14 ≤ ℓ) :
    Disjoint cs.core cs.setA ∧
    Disjoint (cs.core ∪ cs.setA) cs.setB ∧
    Disjoint (cs.core ∪ cs.setA ∪ cs.setB) cs.setD0 ∧
    Disjoint (cs.core ∪ cs.setA ∪ cs.setB ∪ cs.setD0) cs.setD := by
  have hcut : 2 ≤ degCutoff ℓ := by rw [degCutoff_apply]; omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact Finset.disjoint_left.mpr fun _ hvM hvA ↦ (cs.mem_setA.mp hvA).1 hvM
  · rw [Finset.disjoint_left]; rintro v hvMA hvB
    have hB := cs.mem_setB.mp hvB
    rcases mem_union.mp hvMA with hvM | hvA
    · exact hB.1 hvM
    · have := (cs.mem_setA.mp hvA).2.1; omega
  · rw [Finset.disjoint_left]; rintro v hvMAB hv0
    have h0 := cs.mem_setD0.mp hv0
    rcases mem_union.mp hvMAB with hvMA | hvB
    · rcases mem_union.mp hvMA with hvM | hvA
      · exact h0.1 hvM
      · exact h0.2.1 hvA
    · exact h0.2.2.1 hvB
  · rw [Finset.disjoint_left]; rintro v hvMAB0 hvD
    have hr := cs.mem_remD.mp (cs.setD_subset_remD hvD)
    rcases mem_union.mp hvMAB0 with hvMAB | hv0
    · rcases mem_union.mp hvMAB with hvMA | hvB
      · rcases mem_union.mp hvMA with hvM | hvA
        · exact hr.1 hvM
        · exact hr.2.1 hvA
      · exact hr.2.2.1 hvB
    · exact hr.2.2.2 hv0

private lemma disjoint_setB_setD0 (cs : CoreSetup ℓ G) : Disjoint cs.setB cs.setD0 :=
  Finset.disjoint_left.mpr fun _ hvB hv0 ↦ (cs.mem_setD0.mp hv0).2.2.1 hvB

private lemma disjoint_setD0_setD (cs : CoreSetup ℓ G) : Disjoint cs.setD0 cs.setD :=
  Finset.disjoint_left.mpr fun _ hv0 hvD ↦
    (cs.mem_remD.mp (cs.setD_subset_remD hvD)).2.2.2 hv0

private lemma disjoint_roots_setD (cs : CoreSetup ℓ G) : Disjoint cs.roots cs.setD := by
  rw [cs.roots_def, Finset.disjoint_union_left]
  exact ⟨Finset.disjoint_left.mpr fun _ hvB hvD ↦
      (cs.mem_remD.mp (cs.setD_subset_remD hvD)).2.2.1 hvB,
    cs.disjoint_setD0_setD⟩

private lemma card_univ_partition (cs : CoreSetup ℓ G) (hℓ : 14 ≤ ℓ)
    (hG : IsSaturated (cycleGraph (2 * ℓ)) G) :
    Fintype.card V =
      cs.core.card + cs.setA.card + cs.roots.card + cs.setD.card := by
  obtain ⟨hMA, hMAB, hMAB0, hMABD⟩ := cs.disjoint_partition hℓ
  have hpart := congrArg Finset.card (cs.univ_eq_partition hℓ hG)
  rw [Finset.card_univ, Finset.card_union_of_disjoint hMABD,
    Finset.card_union_of_disjoint hMAB0, Finset.card_union_of_disjoint hMAB,
    Finset.card_union_of_disjoint hMA] at hpart
  have hroots : cs.roots.card = cs.setB.card + cs.setD0.card := by
    rw [cs.roots_def, Finset.card_union_of_disjoint cs.disjoint_setB_setD0]
  omega

private lemma edge_budget_lower_bound (cs : CoreSetup ℓ G) (hℓ : 14 ≤ ℓ) :
    (cs.setD0.card : ℝ) + (cs.setD.card : ℝ) +
        (1 / 2 : ℝ) * ∑ x ∈ cs.roots, (cs.grayDeg x : ℝ) +
        ∑ v ∈ cs.setD, cs.vertexWeight v ≤
      (G.edgeFinset.card : ℝ) := by
  have hedge := cs.card_edgeFinset_eq_card_blackEdges_add_card_grayEdges
  have hblk := cs.card_blackEdges
  rw [Finset.card_union_of_disjoint cs.disjoint_setD0_setD] at hblk
  have hgray : ∑ x ∈ cs.roots, cs.grayDeg x + ∑ v ∈ cs.setD, cs.grayDeg v ≤
      2 * cs.grayEdges.card := by
    rw [← cs.sum_grayDeg_eq_two_mul_card_grayEdges,
      ← Finset.sum_union cs.disjoint_roots_setD]
    exact Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
  have hgray_r : (∑ x ∈ cs.roots, (cs.grayDeg x : ℝ)) +
      ∑ v ∈ cs.setD, (cs.grayDeg v : ℝ) ≤ 2 * (cs.grayEdges.card : ℝ) := by
    exact_mod_cast hgray
  have hwt := cs.sum_vertexWeight_setD (by omega : 3 ≤ ℓ)
  have hcast_e : (G.edgeFinset.card : ℝ) =
      (cs.setD0.card : ℝ) + (cs.setD.card : ℝ) + (cs.grayEdges.card : ℝ) := by
    exact_mod_cast hedge.trans (by rw [hblk])
  linarith

private lemma sum_vertexWeight_sub_root_eps_le (cs : CoreSetup ℓ G) (hℓ : 14 ≤ ℓ)
    (hG : IsSaturated (cycleGraph (2 * ℓ)) G) :
    (cs.setD.card : ℝ) * alphaVal ℓ + (cs.roots.card : ℝ) * alphaVal ℓ +
        ∑ u ∈ (cs.layerD 1).filter (fun u ↦ 2 ≤ G.degree u), cs.treeBeta u ≤
      ∑ v ∈ cs.setD, cs.vertexWeight v +
        ∑ x ∈ cs.roots, (epsVal G x : ℝ) * alphaVal ℓ := by
  classical
  let D1_ge2 := (cs.layerD 1).filter (fun u ↦ 2 ≤ G.degree u)
  let D1_eq1 := (cs.layerD 1).filter (fun u ↦ G.degree u = 1)
  have hdisj_D1 : Disjoint D1_ge2 D1_eq1 :=
    Finset.disjoint_left.mpr fun u h2 h1 ↦ by
      have := (mem_filter.mp h2).2
      have := (mem_filter.mp h1).2
      omega
  have hunion_D1 : cs.layerD 1 = D1_ge2 ∪ D1_eq1 := by
    ext u; simp only [D1_ge2, D1_eq1, mem_union, mem_filter]
    refine ⟨fun hu1 ↦ ?_, fun h ↦ h.elim And.left And.left⟩
    have := cs.one_le_degree_of_mem_setD (cs.mem_setD_of_mem_layerD_one (by omega) hu1)
    by_cases hd : 2 ≤ G.degree u
    · exact Or.inl ⟨hu1, hd⟩
    · exact Or.inr ⟨hu1, by omega⟩
  have hD_card : (cs.setD.card : ℝ) =
      ∑ u ∈ cs.layerD 1, ((cs.subtreeVerts u).card : ℝ) := by
    have hc : cs.setD.card = ∑ u ∈ cs.layerD 1, (cs.subtreeVerts u).card := by
      rw [← cs.biUnion_layerD_one_subtreeVerts,
        Finset.card_biUnion cs.subtreeVerts_disjoint_of_layerD_one]
    exact_mod_cast hc
  have hD_wt : ∑ v ∈ cs.setD, cs.vertexWeight v =
      ∑ u ∈ cs.layerD 1, ∑ x ∈ cs.subtreeVerts u, cs.vertexWeight x := by
    rw [← cs.biUnion_layerD_one_subtreeVerts,
      Finset.sum_biUnion cs.subtreeVerts_disjoint_of_layerD_one]
  have hge2_sum : ∀ u ∈ D1_ge2,
      ∑ x ∈ cs.subtreeVerts u, cs.vertexWeight x =
        ((cs.subtreeVerts u).card : ℝ) * alphaVal ℓ + cs.treeBeta u := fun u _ ↦ by
    rw [treeBeta_def, sum_sub_distrib, sum_const, nsmul_eq_mul]; ring
  have heq1_sum : ∀ u ∈ D1_eq1,
      ∑ x ∈ cs.subtreeVerts u, cs.vertexWeight x =
        ((cs.subtreeVerts u).card : ℝ) * alphaVal ℓ - alphaVal ℓ := fun u hu ↦ by
    have hu1 := (mem_filter.mp hu).1
    have hu_deg1 := (mem_filter.mp hu).2
    have huD := cs.mem_setD_of_mem_layerD_one (by omega) hu1
    obtain ⟨hch, hgu0⟩ := (cs.degree_eq_one_iff_of_mem_setD huD).mp hu_deg1
    have hverts := (cs.subtreeVerts_eq_singleton_iff huD).mpr hch
    have hsg0 : cs.subtreeGray u = 0 := by rw [subtreeGray_def, hverts, sum_singleton, hgu0]
    have hwt0 : cs.vertexWeight u = 0 := by rw [vertexWeight_def, hsg0, hgu0]; simp
    rw [hverts, sum_singleton, card_singleton, Nat.cast_one, one_mul, hwt0]; ring
  have hcard_sum : ∑ u ∈ D1_ge2, ((cs.subtreeVerts u).card : ℝ) * alphaVal ℓ +
      ∑ u ∈ D1_eq1, ((cs.subtreeVerts u).card : ℝ) * alphaVal ℓ =
      (cs.setD.card : ℝ) * alphaVal ℓ := by
    rw [← Finset.sum_union hdisj_D1, ← hunion_D1, ← Finset.sum_mul, ← hD_card]
  have hwt_eq : ∑ v ∈ cs.setD, cs.vertexWeight v =
      (cs.setD.card : ℝ) * alphaVal ℓ + ∑ u ∈ D1_ge2, cs.treeBeta u -
        (D1_eq1.card : ℝ) * alphaVal ℓ := by
    rw [hD_wt, hunion_D1, Finset.sum_union hdisj_D1, Finset.sum_congr rfl hge2_sum,
      Finset.sum_congr rfl heq1_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.sum_const, nsmul_eq_mul]
    linarith
  have hroot_card : D1_eq1.card ≤ (cs.roots.filter fun x ↦ epsVal G x = 2).card := by
    refine Finset.card_le_card_of_injOn cs.rootOf (fun u hu ↦ ?_) (fun u₁ hu₁ u₂ hu₂ heq ↦ ?_)
    · have hu1 := (mem_filter.mp hu).1
      have hu_deg1 := (mem_filter.mp hu).2
      have hr := cs.rootOf_mem_roots (by omega) hu1
      have hge2 := cs.two_le_degree_of_mem_roots hℓ hr
      have heps2 : epsVal G (cs.rootOf u) = 2 :=
        epsVal_eq_two_of_not_no_pendant hge2 fun hpend ↦
          hpend u (cs.adj_rootOf (by omega) hu1).symm hu_deg1
      exact mem_filter.mpr ⟨hr, heps2⟩
    · by_contra hne
      have hu₁1 := (mem_filter.mp hu₁).1
      have hu₂1 := (mem_filter.mp hu₂).1
      have hu₁_deg1 := (mem_filter.mp hu₁).2
      have hu₂_deg1 := (mem_filter.mp hu₂).2
      have hV := cs.card_ge_three_of_mem_setD hℓ hG (cs.mem_setD_of_mem_layerD_one (by omega) hu₁1)
      have hge3 := three_le_degree_of_adj_degree_eq_one (by omega : 5 ≤ 2 * ℓ) hV hG hu₁_deg1
        (cs.adj_rootOf (by omega) hu₁1) (Or.inr (heq ▸ (cs.adj_rootOf (by omega) hu₂1).symm))
        (Ne.symm hne)
      omega
  have hroot_eps : ∑ x ∈ cs.roots, (epsVal G x : ℝ) =
      (cs.roots.card : ℝ) + ((cs.roots.filter fun x ↦ epsVal G x = 2).card : ℝ) := by
    have heach : ∀ x ∈ cs.roots, (epsVal G x : ℝ) =
        1 + if epsVal G x = 2 then (1 : ℝ) else 0 := fun x hx ↦ by
      have h1 := cs.one_le_epsVal_of_mem_roots hℓ hx
      have h2 : epsVal G x ≤ 2 := epsVal_le_two x
      by_cases heq2 : epsVal G x = 2
      · rw [heq2]; norm_num
      · have heq1 : epsVal G x = 1 := by omega
        rw [heq1]; norm_num
    rw [Finset.sum_congr rfl heach, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
      mul_one, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hroot_mul : (cs.roots.card : ℝ) * alphaVal ℓ + (D1_eq1.card : ℝ) * alphaVal ℓ ≤
      ∑ x ∈ cs.roots, (epsVal G x : ℝ) * alphaVal ℓ := by
    rw [← Finset.sum_mul, hroot_eps, add_mul]
    have hcast : (D1_eq1.card : ℝ) ≤ ((cs.roots.filter fun x ↦ epsVal G x = 2).card : ℝ) := by
      exact_mod_cast hroot_card
    have hα := (alphaVal_pos (by omega : 3 ≤ ℓ)).le
    linarith [mul_le_mul_of_nonneg_right hcast hα]
  linarith

/-! ### 2. Global Charge Transfer from `β` to `γ_final` -/

private lemma gammaFinal_sum_le_treeBeta_add_familyF (cs : CoreSetup ℓ G) (hℓ : 14 ≤ ℓ)
    (hG : IsSaturated (cycleGraph (2 * ℓ)) G) :
    ∑ u ∈ (cs.layerD 1).filter (fun u ↦ 2 ≤ G.degree u), cs.gammaFinal u ≤
      ∑ u ∈ (cs.layerD 1).filter (fun u ↦ 2 ≤ G.degree u), cs.treeBeta u +
        2 * (cs.familyF.card : ℝ) * alphaVal ℓ := by
  classical
  let D1_ge2 := (cs.layerD 1).filter (fun u ↦ 2 ≤ G.degree u)
  let Pos := D1_ge2.filter cs.IsPositiveTree
  let B : V → Finset V := fun u ↦ insert u (cs.connectedNullTrees u)
  have hα := (alphaVal_pos (by omega : 3 ≤ ℓ)).le
  have hPos_sub : Pos ⊆ D1_ge2 := Finset.filter_subset _ _
  have hF_sub_Pos : cs.familyF ⊆ Pos := fun u hu ↦ by
    have hpos := (cs.mem_familyF.mp hu).1
    exact mem_filter.mpr
      ⟨mem_filter.mpr ⟨(cs.isPositiveTree_iff.mp hpos).1,
        cs.two_le_degree_of_isPositiveTree hℓ hpos⟩, hpos⟩
  have hnull_mem_D1 : ∀ {o : V}, cs.IsNullTree o → o ∈ D1_ge2 := fun {o} ho ↦ by
    have ho1 := (cs.isNullTree_iff.mp ho).1
    have hdeg2 := cs.degree_of_isFigOneTree ((cs.isNullTree_iff_isFigOneTree hℓ hG ho1).mp ho)
    exact mem_filter.mpr ⟨ho1, by omega⟩
  have hB_sub : ∀ u ∈ Pos, B u ⊆ D1_ge2 := fun u hu o ho ↦ by
    rcases mem_insert.mp ho with rfl | hoZ
    · exact hPos_sub hu
    · exact hnull_mem_D1 (cs.mem_connectedNullTrees.mp hoZ).1
  have hPos_biUnion_sub : Pos.biUnion B ⊆ D1_ge2 := Finset.biUnion_subset.mpr hB_sub
  have hdisj_B : (Pos : Set V).PairwiseDisjoint B := fun u₁ hu₁ u₂ hu₂ hne ↦ by
    have hp₁ := (mem_filter.mp hu₁).2
    have hp₂ := (mem_filter.mp hu₂).2
    have hu₁1 := (cs.isPositiveTree_iff.mp hp₁).1
    have hu₂1 := (cs.isPositiveTree_iff.mp hp₂).1
    refine Finset.disjoint_left.mpr fun o ho₁ ho₂ ↦ ?_
    rcases mem_insert.mp ho₁ with rfl | ho₁Z <;> rcases mem_insert.mp ho₂ with h2 | ho₂Z
    · exact hne h2
    · exact absurd (cs.mem_connectedNullTrees.mp ho₂Z).1 fun hnull ↦
        by linarith [(cs.isPositiveTree_iff.mp hp₁).2, (cs.isNullTree_iff.mp hnull).2]
    · exact absurd (cs.mem_connectedNullTrees.mp ho₁Z).1 fun hnull ↦ by
        rw [h2] at hnull
        linarith [(cs.isPositiveTree_iff.mp hp₂).2, (cs.isNullTree_iff.mp hnull).2]
    · exact Finset.disjoint_left.mp
        (cs.connectedNullTrees_disjoint_of_ne hℓ hG hu₁1 hu₂1 hne) ho₁Z ho₂Z
  have hout_N : ∀ o ∈ D1_ge2 \ Pos.biUnion B, o ∈ cs.familyN := fun o ho ↦ by
    obtain ⟨hoD1, ho_not_B⟩ := mem_sdiff.mp ho
    have ho1 := (mem_filter.mp hoD1).1
    have ho2 := (mem_filter.mp hoD1).2
    have hbeta0 : cs.treeBeta o = 0 := by
      by_contra hne0
      have hpos : cs.IsPositiveTree o := cs.isPositiveTree_iff.mpr
        ⟨ho1, lt_of_le_of_ne (cs.treeBeta_nonneg_of_two_le_degree hℓ hG
          (cs.mem_setD_of_mem_layerD_one (by omega) ho1) ho2) (Ne.symm hne0)⟩
      exact ho_not_B (mem_biUnion.mpr ⟨o, mem_filter.mpr ⟨hoD1, hpos⟩, mem_insert_self _ _⟩)
    have ho_null : cs.IsNullTree o := cs.isNullTree_iff.mpr ⟨ho1, hbeta0⟩
    by_contra hoN
    have hoM : ¬∃ g : V, cs.HasMate g o := fun ⟨g, hg⟩ ↦ by
      have hg_pair := cs.hasMate_iff.mp hg
      have hgpos := (cs.mem_familyG.mp hg_pair.1).1
      have hgD1 : g ∈ D1_ge2 := mem_filter.mpr ⟨(cs.isPositiveTree_iff.mp hgpos).1,
        cs.two_le_degree_of_isPositiveTree hℓ hgpos⟩
      exact ho_not_B (mem_biUnion.mpr
        ⟨g, mem_filter.mpr ⟨hgD1, hgpos⟩, mem_insert_of_mem hg_pair.2⟩)
    obtain ⟨u, _, hu_pos, _, hoZ⟩ :=
      cs.exists_positiveTree_or_mate_of_isNullTree hℓ hG ho_null hoN hoM
    have huD1 : u ∈ D1_ge2 := mem_filter.mpr ⟨(cs.isPositiveTree_iff.mp hu_pos).1,
      cs.two_le_degree_of_isPositiveTree hℓ hu_pos⟩
    exact ho_not_B (mem_biUnion.mpr ⟨u, mem_filter.mpr ⟨huD1, hu_pos⟩, mem_insert_of_mem hoZ⟩)
  have hsum_gf_eq : ∑ u ∈ D1_ge2, cs.gammaFinal u =
      ∑ u ∈ Pos, (cs.gammaFinal u + ∑ o ∈ cs.connectedNullTrees u, cs.gammaFinal o) := by
    rw [← Finset.sum_sdiff hPos_biUnion_sub]
    have hzero : ∑ o ∈ D1_ge2 \ Pos.biUnion B, cs.gammaFinal o = 0 :=
      Finset.sum_eq_zero fun o ho ↦ cs.gammaFinal_eq_zero_of_mem_familyN (hout_N o ho)
    rw [hzero, zero_add, Finset.sum_biUnion hdisj_B]
    refine Finset.sum_congr rfl fun u hu ↦ ?_
    have hpos := (mem_filter.mp hu).2
    have hu_not_Z : u ∉ cs.connectedNullTrees u := fun hZ ↦
      by linarith [(cs.isPositiveTree_iff.mp hpos).2,
        (cs.isNullTree_iff.mp (cs.mem_connectedNullTrees.mp hZ).1).2]
    exact Finset.sum_insert hu_not_Z
  have hstep : ∀ u ∈ Pos,
      cs.gammaFinal u + ∑ o ∈ cs.connectedNullTrees u, cs.gammaFinal o ≤
        cs.treeBeta u + (if u ∈ cs.familyF then 2 * alphaVal ℓ else 0) := fun u hu ↦ by
    have hpos := (mem_filter.mp hu).2
    by_cases huG : u ∈ cs.familyG
    · have huF : u ∉ cs.familyF := fun hF ↦ cs.notMem_familyG_of_mem_familyF hF huG
      obtain ⟨v, hv_eq⟩ := Finset.card_eq_one.mp
        (cs.card_connectedNullTrees_eq_one_of_mem_familyG huG)
      have hmate : cs.HasMate u v := cs.hasMate_iff.mpr ⟨huG, hv_eq ▸ mem_singleton_self v⟩
      rw [hv_eq, Finset.sum_singleton, cs.gammaFinal_add_mate_eq_treeBeta hℓ hG hmate,
        ite_eq_right huF, add_zero]
    · rw [cs.gammaFinal_eq_gammaInit_of_isPositiveTree_notMem_familyG hpos huG]
      have hZ_eq : ∑ o ∈ cs.connectedNullTrees u, cs.gammaFinal o =
          ∑ o ∈ cs.connectedNullTrees u, cs.gammaInit o :=
        Finset.sum_congr rfl fun o ho ↦
          cs.gammaFinal_eq_gammaInit_of_mem_connectedNullTrees_of_notMem_familyG hℓ hG hpos huG ho
      rw [hZ_eq]
      by_cases huF : u ∈ cs.familyF
      · rw [ite_eq_left huF]
        linarith [cs.gammaInit_le_two_mul_alpha (by omega : 3 ≤ ℓ) u,
          cs.sum_gammaInit_connectedNullTrees_le_treeBeta_of_mem_familyF hℓ hG huF]
      · rw [ite_eq_right huF, add_zero]
        exact cs.gammaInit_add_sum_connectedNullTrees_le_treeBeta hℓ hG hpos huG huF
  have hsum_pos_le : ∑ u ∈ Pos, cs.treeBeta u ≤ ∑ u ∈ D1_ge2, cs.treeBeta u := by
    refine Finset.sum_le_sum_of_subset_of_nonneg hPos_sub fun o ho _ ↦ ?_
    have ho1 := (mem_filter.mp ho).1
    have ho2 := (mem_filter.mp ho).2
    exact cs.treeBeta_nonneg_of_two_le_degree hℓ hG
      (cs.mem_setD_of_mem_layerD_one (by omega) ho1) ho2
  have hsum_F : ∑ u ∈ Pos, (if u ∈ cs.familyF then 2 * alphaVal ℓ else 0) =
      2 * (cs.familyF.card : ℝ) * alphaVal ℓ := by
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hF_sub_Pos,
      Finset.sum_const, nsmul_eq_mul]
    ring
  have hle1 : ∑ u ∈ D1_ge2, cs.gammaFinal u ≤
      ∑ u ∈ Pos, cs.treeBeta u + ∑ u ∈ Pos, (if u ∈ cs.familyF then 2 * alphaVal ℓ else 0) :=
    calc ∑ u ∈ D1_ge2, cs.gammaFinal u
        = ∑ u ∈ Pos, (cs.gammaFinal u + ∑ o ∈ cs.connectedNullTrees u, cs.gammaFinal o) :=
          hsum_gf_eq
      _ ≤ ∑ u ∈ Pos, (cs.treeBeta u + if u ∈ cs.familyF then 2 * alphaVal ℓ else 0) :=
          Finset.sum_le_sum hstep
      _ = ∑ u ∈ Pos, cs.treeBeta u + ∑ u ∈ Pos, (if u ∈ cs.familyF then 2 * alphaVal ℓ else 0) :=
          Finset.sum_add_distrib
  linarith

/-! ### 3. Local Discharging Bounds at Roots `D_0` and `B` -/

private lemma neighbor_mem_of_notMem_grayEdges (cs : CoreSetup ℓ G)
    {x z : V} (hx : x ∈ cs.roots) (hxz : G.Adj x z) (hng : s(x, z) ∉ cs.grayEdges) :
    cs.blackParent x = some z ∨ (z ∈ cs.layerD 1 ∧ cs.rootOf z = x) := by
  have hbe : s(x, z) ∈ cs.blackEdges := by
    by_contra hnb
    exact hng (cs.mem_grayEdges.mpr ⟨mem_edgeFinset.mpr hxz, hnb⟩)
  obtain ⟨a, b, hab, he⟩ := cs.mem_blackEdges.mp hbe
  rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Or.inl hab
  · right
    have hzD : z ∈ cs.setD := by
      by_contra hzD
      by_cases hz0 : z ∈ cs.setD0
      · obtain ⟨m, hmM, hm_eq, _⟩ := cs.exists_blackParent_of_mem_setD0 hz0
        rw [hm_eq] at hab; cases Option.some.inj hab
        exact cs.notMem_core_of_mem_roots hx hmM
      · rw [cs.blackParent_eq_none_iff.mpr ⟨hz0, hzD⟩] at hab; simp at hab
    have hd1 : cs.distToRoots z = 1 := by
      have h1 := (cs.mem_layerD_distToRoots_of_mem_setD hzD).1.1
      have hle := cs.distToRoots_le_of_reachable hx (Walk.cons hxz.symm Walk.nil).reachable
      have hdist : G.dist z x ≤ 1 := (G.dist_le (Walk.cons hxz.symm Walk.nil)).trans_eq (by simp)
      omega
    have hz1 : z ∈ cs.layerD 1 := by
      rw [← hd1]; exact (cs.mem_layerD_distToRoots_of_mem_setD hzD).2
    have hroot : cs.rootOf z = x := by rw [rootOf_apply, hab]; rfl
    exact ⟨hz1, hroot⟩

private lemma gammaFinal_eq_gammaInit_of_three_le_degree (cs : CoreSetup ℓ G) (hℓ : 14 ≤ ℓ)
    (hG : IsSaturated (cycleGraph (2 * ℓ)) G) {u : V} (hu1 : u ∈ cs.layerD 1)
    (hu3 : 3 ≤ G.degree u) :
    cs.IsPositiveTree u ∧ cs.gammaFinal u = cs.gammaInit u ∧ ¬cs.IsZeroTree u := by
  classical
  have huD := cs.mem_setD_of_mem_layerD_one (by omega) hu1
  have hne_null : ¬cs.IsNullTree u := fun hnull ↦ by
    have := cs.degree_of_isFigOneTree ((cs.isNullTree_iff_isFigOneTree hℓ hG hu1).mp hnull)
    omega
  have hpos : cs.IsPositiveTree u := by
    refine cs.isPositiveTree_iff.mpr
      ⟨hu1, lt_of_le_of_ne (cs.treeBeta_nonneg_of_two_le_degree hℓ hG huD (by omega)) ?_⟩
    intro heq
    exact hne_null (cs.isNullTree_iff.mpr ⟨hu1, heq.symm⟩)
  have huN : u ∉ cs.familyN := fun hN ↦ hne_null (cs.mem_familyN.mp hN).1
  have huG : u ∉ cs.familyG := fun hG' ↦ by
    have := cs.degree_eq_two_of_isLeafGrayChain (cs.isFigTwoOne_iff.mp (cs.mem_familyG.mp hG').2.1)
      u (cs.self_mem_subtreeVerts huD)
    omega
  have huM : ¬∃ g : V, cs.HasMate g u := fun ⟨g, hg⟩ ↦
    hne_null (cs.mem_connectedNullTrees.mp (cs.hasMate_iff.mp hg).2).1
  have hgf : cs.gammaFinal u = cs.gammaInit u := by
    rw [gammaFinal_def]
    simp only [huN, ↓reduceIte, huG, ↓reduceDIte, huM]
  have hnz : ¬cs.IsZeroTree u := fun hz ↦ by
    have h0 := (cs.isZeroTree_iff.mp hz).2.2
    rw [hgf] at h0
    have hα := alphaVal_pos (by omega : 3 ≤ ℓ)
    by_cases hgp : 0 < cs.grayDeg (cs.rootOf u)
    · rw [cs.gammaInit_eq_alpha_div_three_of_pos_grayDeg (Or.inl hpos) hgp] at h0; linarith
    · by_cases h23 : epsVal G (cs.rootOf u) = 2 ∧ G.degree (cs.rootOf u) = 3
      · rw [cs.gammaInit_eq_two_mul_alpha_of_zero_grayDeg hpos (by omega) h23.1 h23.2] at h0
        linarith
      · rw [cs.gammaInit_eq_alpha_of_isPositiveTree hpos (by omega) h23] at h0; linarith
  exact ⟨hpos, hgf, hnz⟩

private lemma setD0_root_discharge (cs : CoreSetup ℓ G) (hℓ : 14 ≤ ℓ)
    (hG : IsSaturated (cycleGraph (2 * ℓ)) G) {x : V} (hx0 : x ∈ cs.setD0) :
    (epsVal G x : ℝ) * alphaVal ℓ ≤
      (1 / 2 : ℝ) * (cs.grayDeg x : ℝ) +
        ∑ u ∈ ((cs.layerD 1).filter (fun u ↦ 2 ≤ G.degree u)).filter
          (fun u ↦ cs.rootOf u = x), cs.gammaFinal u := by
  classical
  let D1_ge2 := (cs.layerD 1).filter (fun u ↦ 2 ≤ G.degree u)
  let U_x := D1_ge2.filter (fun u ↦ cs.rootOf u = x)
  have hα := alphaVal_pos (by omega : 3 ≤ ℓ)
  have hxR : x ∈ cs.roots := cs.mem_roots.mpr (Or.inr hx0)
  have hsum_nn : 0 ≤ ∑ u ∈ U_x, cs.gammaFinal u :=
    Finset.sum_nonneg fun u _ ↦ cs.gammaFinal_nonneg (by omega : 3 ≤ ℓ) u
  by_cases hgpos : 0 < cs.grayDeg x
  · have hα_le : alphaVal ℓ ≤ 1 / 24 := by
      rw [alphaVal_def]
      have hden : (24 : ℝ) ≤ 2 * (ℓ : ℝ) - 4 := by
        have : (14 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
        linarith
      rw [one_div_le_one_div (by linarith) (by positivity)]
      exact hden
    have heps_le : (epsVal G x : ℝ) ≤ 2 := by exact_mod_cast epsVal_le_two x
    have hg1 : (1 : ℝ) ≤ (cs.grayDeg x : ℝ) := by exact_mod_cast hgpos
    nlinarith
  · have hg0 : cs.grayDeg x = 0 := by omega
    obtain ⟨m, hmM, hbp_x, hxm⟩ := cs.exists_blackParent_of_mem_setD0 hx0
    have hm2 := cs.two_le_degree_of_mem_core_adj_notMem_core hℓ hmM
      (cs.notMem_core_of_mem_roots hxR) hxm.symm
    let L_x := (cs.layerD 1).filter (fun z ↦ cs.rootOf z = x)
    have hnb_eq : G.neighborFinset x = insert m L_x := by
      ext z; simp only [mem_neighborFinset, mem_insert, L_x, mem_filter]
      constructor
      · intro hxz
        have hng : s(x, z) ∉ cs.grayEdges := fun hg ↦ by
          have := cs.pos_grayDeg_of_mem_grayEdges hg (Sym2.mem_mk_left _ _)
          omega
        rcases cs.neighbor_mem_of_notMem_grayEdges hxR hxz hng with hbp | hmem
        · exact Or.inl (Option.some.inj (hbp.symm.trans hbp_x))
        · exact Or.inr hmem
      · rintro (rfl | ⟨hz1, rfl⟩)
        · exact hxm
        · exact (cs.adj_rootOf (by omega) hz1).symm
    have hm_not_L' : m ∉ L_x := fun hmL ↦
      (cs.mem_remD.mp (cs.setD_subset_remD
        (cs.mem_setD_of_mem_layerD_one (by omega) (mem_filter.mp hmL).1))).1 hmM
    have hdeg_x : G.degree x = 1 + L_x.card := by
      rw [← card_neighborFinset_eq_degree, hnb_eq, card_insert_of_notMem hm_not_L', add_comm]
    have hx_ge2 := cs.two_le_degree_of_mem_setD0 hx0
    have heps_12 : epsVal G x = 1 ∨ epsVal G x = 2 := by
      have := cs.one_le_epsVal_of_mem_roots hℓ hxR
      have : epsVal G x ≤ 2 := epsVal_le_two x
      omega
    rcases heps_12 with heps1 | heps2
    · have hU_eq : U_x = L_x := by
        ext u; simp only [U_x, D1_ge2, L_x, mem_filter]
        refine ⟨fun ⟨⟨hu1, _⟩, hrx⟩ ↦ ⟨hu1, hrx⟩, fun ⟨hu1, hrx⟩ ↦ ⟨⟨hu1, ?_⟩, hrx⟩⟩
        have h1 := cs.one_le_degree_of_mem_setD (cs.mem_setD_of_mem_layerD_one (by omega) hu1)
        have hne1 := degree_ne_one_of_epsVal_eq_one heps1
          (hrx ▸ (cs.adj_rootOf (by omega) hu1).symm)
        omega
      rw [heps1, Nat.cast_one, one_mul, hg0, Nat.cast_zero, mul_zero, zero_add]
      change alphaVal ℓ ≤ ∑ u ∈ U_x, cs.gammaFinal u
      by_cases hcard1 : U_x.card = 1
      · obtain ⟨u, hu_eq⟩ := Finset.card_eq_one.mp hcard1
        have huU : u ∈ U_x := hu_eq ▸ mem_singleton_self u
        have huD1 := mem_filter.mp (mem_filter.mp huU).1
        have hrx := (mem_filter.mp huU).2
        have hdeg2 : G.degree (cs.rootOf u) = 2 := by rw [hrx, hdeg_x, ← hU_eq, hcard1]
        rw [hu_eq, Finset.sum_singleton, cs.gammaFinal_eq_alpha_of_degree_rootOf_eq_two hℓ hG
          huD1.1 huD1.2 hdeg2 (hrx ▸ hg0)]
      · by_cases hcard2 : U_x.card = 2
        · obtain ⟨u₁, u₂, h12, hu_eq⟩ := Finset.card_eq_two.mp hcard2
          have hu₁U : u₁ ∈ U_x := by rw [hu_eq]; simp
          have hu₂U : u₂ ∈ U_x := by rw [hu_eq]; simp
          have hu₁D1 := mem_filter.mp (mem_filter.mp hu₁U).1
          have hu₂D1 := mem_filter.mp (mem_filter.mp hu₂U).1
          have hr₁ := (mem_filter.mp hu₁U).2
          have hr₂ := (mem_filter.mp hu₂U).2
          have hdeg3 : G.degree x = 3 := by rw [hdeg_x, ← hU_eq, hcard2]
          rw [hu_eq, Finset.sum_pair h12]
          by_cases hz₁ : cs.IsZeroTree u₁
          · have hz₂ : ¬cs.IsZeroTree u₂ := fun hz₂' ↦ by
              have hle1 := cs.card_isZeroTree_le_one_of_grayDeg_eq_zero hℓ hG hxR hg0
                (Z := {u₁, u₂}) fun u hu ↦ by
                  rcases mem_insert.mp hu with rfl | hmem
                  · exact ⟨hz₁, hr₁⟩
                  · rw [mem_singleton.mp hmem]; exact ⟨hz₂', hr₂⟩
              rw [card_pair h12] at hle1; omega
            have hhalf₂ : ¬cs.IsHalfAlphaTree u₂ := fun hhalf ↦
              cs.not_isZeroTree_and_isHalfAlphaTree_of_degree_eq_three hℓ hG hdeg3 hz₁ hhalf hr₁ hr₂
            have hgf₁ := cs.gammaFinal_nonneg (by omega : 3 ≤ ℓ) u₁
            have hgf₂ :=
              cs.alpha_le_gammaFinal_of_not_isZeroTree_of_not_isHalfAlphaTree_of_grayDeg_eq_zero
                hℓ hG hu₂D1.1 hu₂D1.2 hz₂ hhalf₂ (hr₂ ▸ hg0)
            linarith
          · by_cases hz₂ : cs.IsZeroTree u₂
            · have hhalf₁ : ¬cs.IsHalfAlphaTree u₁ := fun hhalf ↦
                cs.not_isZeroTree_and_isHalfAlphaTree_of_degree_eq_three hℓ hG hdeg3 hz₂ hhalf
                  hr₂ hr₁
              have hgf₁ :=
                cs.alpha_le_gammaFinal_of_not_isZeroTree_of_not_isHalfAlphaTree_of_grayDeg_eq_zero
                  hℓ hG hu₁D1.1 hu₁D1.2 hz₁ hhalf₁ (hr₁ ▸ hg0)
              have hgf₂ := cs.gammaFinal_nonneg (by omega : 3 ≤ ℓ) u₂
              linarith
            · have hgf₁ := cs.alpha_div_two_le_gammaFinal_of_not_isZeroTree_of_grayDeg_eq_zero hℓ hG
                hu₁D1.1 hu₁D1.2 hz₁ (hr₁ ▸ hg0)
              have hgf₂ := cs.alpha_div_two_le_gammaFinal_of_not_isZeroTree_of_grayDeg_eq_zero hℓ hG
                hu₂D1.1 hu₂D1.2 hz₂ (hr₂ ▸ hg0)
              linarith
        · have hge3 : 3 ≤ U_x.card := by rw [hU_eq] at *; omega
          let Z_x := U_x.filter cs.IsZeroTree
          let N_x := U_x.filter (fun u ↦ ¬cs.IsZeroTree u)
          have hZ_le : Z_x.card ≤ 1 := cs.card_isZeroTree_le_one_of_grayDeg_eq_zero hℓ hG hxR hg0
            fun u hu ↦ ⟨(mem_filter.mp hu).2, (mem_filter.mp (mem_filter.mp hu).1).2⟩
          have hZN : Z_x.card + N_x.card = U_x.card :=
            Finset.card_filter_add_card_filter_not (s := U_x) cs.IsZeroTree
          have hN_ge2 : 2 ≤ N_x.card := by omega
          have hsub_N : N_x ⊆ U_x := Finset.filter_subset _ _
          have hN_sum : (N_x.card : ℝ) * (alphaVal ℓ / 2) ≤ ∑ u ∈ N_x, cs.gammaFinal u := by
            rw [← nsmul_eq_mul]
            exact Finset.card_nsmul_le_sum N_x cs.gammaFinal (alphaVal ℓ / 2) fun u hu ↦
              have huU := hsub_N hu
              have huD1 := mem_filter.mp (mem_filter.mp huU).1
              cs.alpha_div_two_le_gammaFinal_of_not_isZeroTree_of_grayDeg_eq_zero hℓ hG
                huD1.1 huD1.2 (mem_filter.mp hu).2 ((mem_filter.mp huU).2 ▸ hg0)
          have hcast_N : (2 : ℝ) ≤ (N_x.card : ℝ) := by exact_mod_cast hN_ge2
          have hN_le_U : ∑ u ∈ N_x, cs.gammaFinal u ≤ ∑ u ∈ U_x, cs.gammaFinal u :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub_N fun u _ _ ↦
              cs.gammaFinal_nonneg (by omega : 3 ≤ ℓ) u
          nlinarith
    · rw [heps2, Nat.cast_two, hg0, Nat.cast_zero, mul_zero, zero_add]
      change 2 * alphaVal ℓ ≤ ∑ u ∈ U_x, cs.gammaFinal u
      have hex_pend : ∃ y : V, G.Adj x y ∧ G.degree y = 1 := by
        by_contra! hpend
        have := epsVal_eq_one_of_no_pendant hx_ge2 hpend
        omega
      obtain ⟨y, hxy, hy1⟩ := hex_pend
      have hyL : y ∈ L_x := by
        have hy_nb : y ∈ insert m L_x := hnb_eq ▸ (mem_neighborFinset G x y).mpr hxy
        rcases mem_insert.mp hy_nb with rfl | hyL
        · omega
        · exact hyL
      have hV := cs.card_ge_three_of_mem_setD hℓ hG
        (cs.mem_setD_of_mem_layerD_one (by omega) (mem_filter.mp hyL).1)
      have hdeg_x_ge3 : 3 ≤ G.degree x :=
        three_le_degree_of_adj_degree_eq_one (by omega : 5 ≤ 2 * ℓ) hV hG hy1 hxy.symm
          (Or.inl rfl) hxy.ne
      have hU_eq : U_x = L_x.erase y := by
        ext u; simp only [U_x, D1_ge2, L_x, mem_erase, mem_filter]
        constructor
        · rintro ⟨⟨hu1, hu2⟩, hrx⟩
          exact ⟨fun heq ↦ by subst heq; omega, hu1, hrx⟩
        · rintro ⟨huy, hu1, hrx⟩
          have hu_ge3 := three_le_degree_of_adj_degree_eq_one (by omega : 5 ≤ 2 * ℓ) hV hG hy1
            hxy.symm (Or.inr (hrx ▸ (cs.adj_rootOf (by omega) hu1).symm)) huy
          exact ⟨⟨hu1, by omega⟩, hrx⟩
      have hU_card : U_x.card + 2 = G.degree x := by
        have hcr := Finset.card_erase_add_one hyL
        rw [← hU_eq] at hcr
        omega
      have hu_ge3_of_mem : ∀ u ∈ U_x, 3 ≤ G.degree u := fun u hu ↦ by
        have hu_er := hU_eq ▸ hu
        have hu1 := (mem_filter.mp (mem_of_mem_erase hu_er)).1
        have hrx := (mem_filter.mp (mem_of_mem_erase hu_er)).2
        exact three_le_degree_of_adj_degree_eq_one (by omega : 5 ≤ 2 * ℓ) hV hG hy1 hxy.symm
          (Or.inr (hrx ▸ (cs.adj_rootOf (by omega) hu1).symm)) (ne_of_mem_erase hu_er)
      by_cases hdeg3 : G.degree x = 3
      · have hcard1 : U_x.card = 1 := by omega
        obtain ⟨u, hu_eq⟩ := Finset.card_eq_one.mp hcard1
        have huU : u ∈ U_x := hu_eq ▸ mem_singleton_self u
        have hu1 := (mem_filter.mp (mem_filter.mp huU).1).1
        have hrx := (mem_filter.mp huU).2
        have ⟨hpos, hgf, _⟩ :=
          cs.gammaFinal_eq_gammaInit_of_three_le_degree hℓ hG hu1 (hu_ge3_of_mem u huU)
        rw [hu_eq, Finset.sum_singleton, hgf,
          cs.gammaInit_eq_two_mul_alpha_of_zero_grayDeg hpos (hrx ▸ hg0) (hrx ▸ heps2)
            (hrx ▸ hdeg3)]
      · have hcard2 : 2 ≤ U_x.card := by omega
        have heach : ∀ u ∈ U_x, cs.gammaFinal u = alphaVal ℓ := fun u hu ↦ by
          have hu1 := (mem_filter.mp (mem_filter.mp hu).1).1
          have hrx := (mem_filter.mp hu).2
          have ⟨hpos, hgf, _⟩ :=
            cs.gammaFinal_eq_gammaInit_of_three_le_degree hℓ hG hu1 (hu_ge3_of_mem u hu)
          rw [hgf]
          exact cs.gammaInit_eq_alpha_of_isPositiveTree hpos (hrx ▸ hg0)
            (fun h23 ↦ hdeg3 (hrx ▸ h23.2))
        rw [Finset.sum_congr rfl heach, Finset.sum_const, nsmul_eq_mul]
        have hcast2 : (2 : ℝ) ≤ (U_x.card : ℝ) := by exact_mod_cast hcard2
        exact mul_le_mul_of_nonneg_right hcast2 hα.le

private lemma setB_root_discharge (cs : CoreSetup ℓ G) (hℓ : 14 ≤ ℓ)
    (hG : IsSaturated (cycleGraph (2 * ℓ)) G) (hbound : HasBoundedTwinPaths ℓ G)
    {y : V} (hyB : y ∈ cs.setB) :
    1 + (epsVal G y : ℝ) * alphaVal ℓ ≤
      (1 / 2 : ℝ) * (cs.grayDeg y : ℝ) +
        ∑ u ∈ ((cs.layerD 1).filter (fun u ↦ 2 ≤ G.degree u)).filter
          (fun u ↦ cs.rootOf u = y), cs.gammaFinal u := by
  classical
  let D1_ge2 := (cs.layerD 1).filter (fun u ↦ 2 ≤ G.degree u)
  let D1_eq1 := (cs.layerD 1).filter (fun u ↦ G.degree u = 1)
  let U_y := D1_ge2.filter (fun u ↦ cs.rootOf u = y)
  let P_y := D1_eq1.filter (fun u ↦ cs.rootOf u = y)
  let L_y := (cs.layerD 1).filter (fun z ↦ cs.rootOf z = y)
  let Z_y := U_y.filter cs.IsZeroTree
  let N_y := U_y.filter (fun u ↦ ¬cs.IsZeroTree u)
  have hα := alphaVal_pos (by omega : 3 ≤ ℓ)
  have hyR : y ∈ cs.roots := cs.mem_roots.mpr (Or.inl hyB)
  have hyM : y ∉ cs.core := (cs.mem_setB.mp hyB).1
  have hy_deg : 6 * ℓ - 5 ≤ G.degree y := by
    have := (cs.mem_setB.mp hyB).2; rwa [degCutoff_apply] at this
  have hV := card_ge_three_of_not_mem_core hℓ hG cs ⟨y, hyM⟩
  have hnb_sub : G.neighborFinset y ⊆
      (G.neighborFinset y).filter (fun z ↦ s(y, z) ∈ cs.grayEdges) ∪ L_y := by
    intro z hz
    rw [mem_union, mem_filter]
    dsimp only [L_y]
    rw [mem_filter]
    by_cases hg : s(y, z) ∈ cs.grayEdges
    · exact Or.inl ⟨hz, hg⟩
    · have hyz := (mem_neighborFinset G y z).mp hz
      rcases cs.neighbor_mem_of_notMem_grayEdges hyR hyz hg with hbp | hmem
      · rw [cs.blackParent_eq_none_of_mem_core_or_setB (Or.inr hyB)] at hbp; simp at hbp
      · exact Or.inr hmem
  have hgray_le : ((G.neighborFinset y).filter (fun z ↦ s(y, z) ∈ cs.grayEdges)).card ≤
      cs.grayDeg y :=
    cs.card_le_grayDeg_of_forall_mem_grayEdges fun _ hz ↦ (mem_filter.mp hz).2
  have hL_eq : L_y = U_y ∪ P_y := by
    ext u; simp only [L_y, U_y, P_y, D1_ge2, D1_eq1, mem_union, mem_filter]
    refine ⟨fun ⟨hu1, hry⟩ ↦ ?_, fun h ↦ h.elim (fun h ↦ ⟨h.1.1, h.2⟩) (fun h ↦ ⟨h.1.1, h.2⟩)⟩
    have := cs.one_le_degree_of_mem_setD (cs.mem_setD_of_mem_layerD_one (by omega) hu1)
    by_cases hd : 2 ≤ G.degree u
    · exact Or.inl ⟨⟨hu1, hd⟩, hry⟩
    · exact Or.inr ⟨⟨hu1, by omega⟩, hry⟩
  have hUP_disj : Disjoint U_y P_y :=
    Finset.disjoint_left.mpr fun u huU huP ↦ by
      have := (mem_filter.mp (mem_filter.mp huU).1).2
      have := (mem_filter.mp (mem_filter.mp huP).1).2
      omega
  have hdeg_le : G.degree y ≤ cs.grayDeg y + U_y.card + P_y.card := by
    rw [← card_neighborFinset_eq_degree]
    have h1 := Finset.card_le_card hnb_sub
    have h2 := Finset.card_union_le
      ((G.neighborFinset y).filter (fun z ↦ s(y, z) ∈ cs.grayEdges)) L_y
    rw [hL_eq] at h1
    rw [hL_eq, Finset.card_union_of_disjoint hUP_disj] at h2
    omega
  have hZN_card : Z_y.card + N_y.card = U_y.card :=
    Finset.card_filter_add_card_filter_not (s := U_y) cs.IsZeroTree
  have hN_sum : (N_y.card : ℝ) * (alphaVal ℓ / 3) ≤ ∑ u ∈ U_y, cs.gammaFinal u := by
    have hsubN : N_y ⊆ U_y := Finset.filter_subset _ _
    have hN_le : (N_y.card : ℝ) * (alphaVal ℓ / 3) ≤ ∑ u ∈ N_y, cs.gammaFinal u := by
      rw [← nsmul_eq_mul]
      exact Finset.card_nsmul_le_sum N_y cs.gammaFinal (alphaVal ℓ / 3) fun u hu ↦
        have huD1 := mem_filter.mp (mem_filter.mp (hsubN hu)).1
        cs.alpha_div_three_le_gammaFinal_of_not_isZeroTree hℓ hG huD1.1 huD1.2
          (mem_filter.mp hu).2
    exact hN_le.trans (Finset.sum_le_sum_of_subset_of_nonneg hsubN fun u _ _ ↦
      cs.gammaFinal_nonneg (by omega : 3 ≤ ℓ) u)
  have hα_id : ((ℓ : ℝ) - 2) * alphaVal ℓ = 1 / 2 := by
    have h := sub_two_mul_alphaVal (by omega : 3 ≤ ℓ)
    rwa [Nat.cast_sub (by omega : 2 ≤ ℓ), Nat.cast_two] at h
  have hbase_id : (6 * (ℓ : ℝ) - 6) * (alphaVal ℓ / 3) = 1 + 2 * alphaVal ℓ := by
    have h1 : (6 * (ℓ : ℝ) - 6) * (alphaVal ℓ / 3) =
        2 * (((ℓ : ℝ) - 2) * alphaVal ℓ) + 2 * alphaVal ℓ := by ring
    rw [h1, hα_id]; ring
  have hℓ_r : (14 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
  have heps_12 : epsVal G y = 1 ∨ epsVal G y = 2 := by
    have := cs.one_le_epsVal_of_mem_roots hℓ hyR
    have : epsVal G y ≤ 2 := epsVal_le_two y
    omega
  rcases heps_12 with heps1 | heps2
  · have hP0 : P_y.card = 0 := by
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro u huP
      have hu1 := (mem_filter.mp (mem_filter.mp huP).1).1
      have hud := (mem_filter.mp (mem_filter.mp huP).1).2
      have hry := (mem_filter.mp huP).2
      exact degree_ne_one_of_epsVal_eq_one heps1 (hry ▸ (cs.adj_rootOf (by omega) hu1).symm) hud
    rw [heps1, Nat.cast_one, one_mul]
    by_cases hg0 : cs.grayDeg y = 0
    · have hZ_le : Z_y.card ≤ 1 := cs.card_isZeroTree_le_one_of_grayDeg_eq_zero hℓ hG hyR hg0
        fun u hu ↦ ⟨(mem_filter.mp hu).2, (mem_filter.mp (mem_filter.mp hu).1).2⟩
      have hN_ge : 6 * (ℓ : ℝ) - 6 ≤ (N_y.card : ℝ) := by
        have hnat : 6 * ℓ - 6 ≤ N_y.card := by omega
        have hcast : ((6 * ℓ - 6 : ℕ) : ℝ) ≤ (N_y.card : ℝ) := by exact_mod_cast hnat
        rw [Nat.cast_sub (by omega : 6 ≤ 6 * ℓ)] at hcast
        push_cast at hcast
        linarith
      have hmul := mul_le_mul_of_nonneg_right hN_ge (by linarith : 0 ≤ alphaVal ℓ / 3)
      have hg0_r : (0 : ℝ) ≤ (1 / 2 : ℝ) * (cs.grayDeg y : ℝ) := by positivity
      linarith
    · have hgpos : 0 < cs.grayDeg y := Nat.pos_of_ne_zero hg0
      have hZ_le : Z_y.card ≤ 3 * cs.grayDeg y :=
        cs.card_isZeroTree_le_three_mul_grayDeg_of_mem_setB_of_pos_grayDeg hℓ hG hbound hyB hgpos
          fun u hu ↦ ⟨(mem_filter.mp hu).2, (mem_filter.mp (mem_filter.mp hu).1).2⟩
      have hN_ge : 6 * (ℓ : ℝ) - 5 - 4 * (cs.grayDeg y : ℝ) ≤ (N_y.card : ℝ) := by
        have hnat : 6 * ℓ - 5 ≤ 4 * cs.grayDeg y + N_y.card := by omega
        have hcast : ((6 * ℓ - 5 : ℕ) : ℝ) ≤ (4 * (cs.grayDeg y : ℝ) + (N_y.card : ℝ)) := by
          exact_mod_cast hnat
        rw [Nat.cast_sub (by omega : 5 ≤ 6 * ℓ)] at hcast
        push_cast at hcast
        linarith
      have hmul := mul_le_mul_of_nonneg_right hN_ge (by linarith : 0 ≤ alphaVal ℓ / 3)
      have hg_r : (1 : ℝ) ≤ (cs.grayDeg y : ℝ) := by exact_mod_cast hgpos
      have halg : (1 / 2 : ℝ) * (cs.grayDeg y : ℝ) +
          (6 * (ℓ : ℝ) - 5 - 4 * (cs.grayDeg y : ℝ)) * (alphaVal ℓ / 3) =
          (6 * (ℓ : ℝ) - 6) * (alphaVal ℓ / 3) +
            (alphaVal ℓ / 3) * (1 + (3 * (ℓ : ℝ) - 10) * (cs.grayDeg y : ℝ)) := by
        have : (1 / 2 : ℝ) = ((ℓ : ℝ) - 2) * alphaVal ℓ := hα_id.symm
        rw [this]; ring
      have hdiff_nn : 0 ≤ (alphaVal ℓ / 3) * (1 + (3 * (ℓ : ℝ) - 10) * (cs.grayDeg y : ℝ)) := by
        have h1 : 0 ≤ 1 + (3 * (ℓ : ℝ) - 10) * (cs.grayDeg y : ℝ) := by nlinarith
        exact mul_nonneg (by linarith) h1
      linarith
  · have hP_le : P_y.card ≤ 1 := by
      by_contra hgt
      obtain ⟨w₁, hw₁, w₂, hw₂, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < P_y.card)
      have hw₁1 := (mem_filter.mp (mem_filter.mp hw₁).1).1
      have hw₂1 := (mem_filter.mp (mem_filter.mp hw₂).1).1
      have hw₁d := (mem_filter.mp (mem_filter.mp hw₁).1).2
      have hw₂d := (mem_filter.mp (mem_filter.mp hw₂).1).2
      have hr₁ := (mem_filter.mp hw₁).2
      have hr₂ := (mem_filter.mp hw₂).2
      have hge3 := three_le_degree_of_adj_degree_eq_one (by omega : 5 ≤ 2 * ℓ) hV hG hw₁d
        (cs.adj_rootOf (by omega) hw₁1)
        (Or.inr ((hr₁.trans hr₂.symm) ▸ (cs.adj_rootOf (by omega) hw₂1).symm)) hne.symm
      omega
    have hy_ge2 := cs.two_le_degree_of_mem_roots hℓ hyR
    have hex_pend : ∃ w : V, G.Adj y w ∧ G.degree w = 1 := by
      by_contra! hpend
      have := epsVal_eq_one_of_no_pendant hy_ge2 hpend
      omega
    obtain ⟨w, hyw, hw1⟩ := hex_pend
    have hZ0 : Z_y.card = 0 := by
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro u huZ
      have huU := (mem_filter.mp huZ).1
      have huD1 := mem_filter.mp (mem_filter.mp huU).1
      have hry := (mem_filter.mp huU).2
      have huw : u ≠ w := fun heq ↦ by subst heq; omega
      have hge3 := three_le_degree_of_adj_degree_eq_one (by omega : 5 ≤ 2 * ℓ) hV hG hw1
        hyw.symm (Or.inr (hry ▸ (cs.adj_rootOf (by omega) huD1.1).symm)) huw
      exact (cs.gammaFinal_eq_gammaInit_of_three_le_degree hℓ hG huD1.1 hge3).2.2
        (mem_filter.mp huZ).2
    have hN_ge : 6 * (ℓ : ℝ) - 6 - (cs.grayDeg y : ℝ) ≤ (N_y.card : ℝ) := by
      have hnat : 6 * ℓ - 5 ≤ cs.grayDeg y + N_y.card + 1 := by omega
      have hcast : ((6 * ℓ - 5 : ℕ) : ℝ) ≤ (cs.grayDeg y : ℝ) + (N_y.card : ℝ) + 1 := by
        exact_mod_cast hnat
      rw [Nat.cast_sub (by omega : 5 ≤ 6 * ℓ)] at hcast
      push_cast at hcast
      linarith
    have hmul := mul_le_mul_of_nonneg_right hN_ge (by linarith : 0 ≤ alphaVal ℓ / 3)
    have halg : (1 / 2 : ℝ) * (cs.grayDeg y : ℝ) +
        (6 * (ℓ : ℝ) - 6 - (cs.grayDeg y : ℝ)) * (alphaVal ℓ / 3) =
        (6 * (ℓ : ℝ) - 6) * (alphaVal ℓ / 3) +
          (alphaVal ℓ / 3) * ((3 * (ℓ : ℝ) - 7) * (cs.grayDeg y : ℝ)) := by
      have : (1 / 2 : ℝ) = ((ℓ : ℝ) - 2) * alphaVal ℓ := hα_id.symm
      rw [this]; ring
    have hdiff_nn : 0 ≤ (alphaVal ℓ / 3) * ((3 * (ℓ : ℝ) - 7) * (cs.grayDeg y : ℝ)) := by
      have h1 : 0 ≤ (3 * (ℓ : ℝ) - 7) * (cs.grayDeg y : ℝ) := by nlinarith
      exact mul_nonneg (by linarith) h1
    rw [heps2, Nat.cast_two]
    linarith

/-! ### 4. Global Discharging Lower Bound and Reduction to Bounded Twin Paths -/

/-- Under `HasBoundedTwinPaths ℓ G` (`14 ≤ ℓ`), any finite `C_{2ℓ}`-saturated graph `G` with
core setup `cs` satisfies `|E(G)| ≥ (1 + α) |V(G)| - 2(1 + α) |M| - 2 α |ℱ|`. -/
theorem card_edgeFinset_ge_of_hasBoundedTwinPaths (cs : CoreSetup ℓ G) (hℓ : 14 ≤ ℓ)
    (hG : IsSaturated (cycleGraph (2 * ℓ)) G) (hbound : HasBoundedTwinPaths ℓ G) :
    (1 + alphaVal ℓ) * (Fintype.card V : ℝ) -
        (2 * (1 + alphaVal ℓ) * (cs.core.card : ℝ) + 2 * (cs.familyF.card : ℝ) * alphaVal ℓ) ≤
      (G.edgeFinset.card : ℝ) := by
  classical
  let D1_ge2 := (cs.layerD 1).filter (fun u ↦ 2 ≤ G.degree u)
  have hpart : (Fintype.card V : ℝ) =
      (cs.core.card : ℝ) + (cs.setA.card : ℝ) + (cs.roots.card : ℝ) + (cs.setD.card : ℝ) := by
    exact_mod_cast cs.card_univ_partition hℓ hG
  have hA_le : (cs.setA.card : ℝ) ≤ (cs.core.card : ℝ) := by
    exact_mod_cast cs.card_setA_le_card_core hℓ hG
  have hα := (alphaVal_pos (by omega : 3 ≤ ℓ)).le
  have hV_step : (1 + alphaVal ℓ) * (Fintype.card V : ℝ) -
      2 * (1 + alphaVal ℓ) * (cs.core.card : ℝ) ≤
      (cs.roots.card : ℝ) + (cs.setD.card : ℝ) +
        ((cs.setD.card : ℝ) + (cs.roots.card : ℝ)) * alphaVal ℓ := by
    nlinarith
  have hroots_card : (cs.roots.card : ℝ) = (cs.setB.card : ℝ) + (cs.setD0.card : ℝ) := by
    rw [cs.roots_def, Finset.card_union_of_disjoint cs.disjoint_setB_setD0]; push_cast; rfl
  have hfiber : ∑ u ∈ D1_ge2, cs.gammaFinal u =
      ∑ x ∈ cs.roots, ∑ u ∈ D1_ge2.filter (fun u ↦ cs.rootOf u = x), cs.gammaFinal u :=
    (Finset.sum_fiberwise_of_maps_to (fun u hu ↦ cs.rootOf_mem_roots (by omega)
      (mem_filter.mp hu).1) cs.gammaFinal).symm
  have hroot_sum : (cs.setB.card : ℝ) + ∑ x ∈ cs.roots, (epsVal G x : ℝ) * alphaVal ℓ ≤
      (1 / 2 : ℝ) * ∑ x ∈ cs.roots, (cs.grayDeg x : ℝ) +
        ∑ u ∈ D1_ge2, cs.gammaFinal u := by
    have hsplit_B : ∑ x ∈ cs.roots,
        (if x ∈ cs.setB then (1 : ℝ) else 0) + ∑ x ∈ cs.roots, (epsVal G x : ℝ) * alphaVal ℓ =
        ∑ x ∈ cs.roots, ((if x ∈ cs.setB then (1 : ℝ) else 0) +
          (epsVal G x : ℝ) * alphaVal ℓ) :=
      (Finset.sum_add_distrib).symm
    have hB_count : ∑ x ∈ cs.roots, (if x ∈ cs.setB then (1 : ℝ) else 0) =
        (cs.setB.card : ℝ) := by
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter,
        Finset.inter_eq_right.mpr (cs.roots_def ▸ Finset.subset_union_left),
        Finset.sum_const, nsmul_eq_mul, mul_one]
    have hRHS_eq : (1 / 2 : ℝ) * ∑ x ∈ cs.roots, (cs.grayDeg x : ℝ) +
          ∑ u ∈ D1_ge2, cs.gammaFinal u =
        ∑ x ∈ cs.roots, ((1 / 2 : ℝ) * (cs.grayDeg x : ℝ) +
          ∑ u ∈ D1_ge2.filter (fun u ↦ cs.rootOf u = x), cs.gammaFinal u) := by
      rw [hfiber, Finset.mul_sum, ← Finset.sum_add_distrib]
    rw [← hB_count, hsplit_B, hRHS_eq]
    refine Finset.sum_le_sum fun x hx ↦ ?_
    rcases cs.mem_roots.mp hx with hxB | hx0
    · rw [ite_eq_left hxB]
      exact cs.setB_root_discharge hℓ hG hbound hxB
    · have hnotB : x ∉ cs.setB := fun hB ↦
        Finset.disjoint_left.mp cs.disjoint_setB_setD0 hB hx0
      rw [ite_eq_right hnotB, zero_add]
      exact cs.setD0_root_discharge hℓ hG hx0
  dsimp only [D1_ge2] at hroot_sum
  linarith [cs.edge_budget_lower_bound hℓ, cs.sum_vertexWeight_sub_root_eps_le hℓ hG,
    cs.gammaFinal_sum_le_treeBeta_add_familyF hℓ hG]

end CoreSetup

/-! ### 5. Unconditional Even-Cycle Asymptotics (`2ℓ ≥ 28`) and `C_{28}` Witness -/

/-- For every `14 ≤ ℓ`, there is a constant `C : ℝ` such that every finite `C_{2ℓ}`-saturated
graph `G` satisfies `(1 + alphaVal ℓ) * |V(G)| - C ≤ |E(G)|`. -/
theorem exists_linear_lower_bound_of_isSaturated_cycleGraph {ℓ : ℕ} (hℓ : 14 ≤ ℓ) :
    ∃ C : ℝ, ∀ {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      IsSaturated (cycleGraph (2 * ℓ)) G →
      (1 + alphaVal ℓ) * (Fintype.card V : ℝ) - C ≤ (G.edgeFinset.card : ℝ) := by
  obtain ⟨C_core, hC_core⟩ := exists_card_core_le.{0} hℓ
  obtain ⟨C_F, hC_F⟩ := exists_card_familyF_le.{0} hℓ
  refine ⟨2 * (1 + alphaVal ℓ) * (C_core : ℝ) + 2 * (C_F : ℝ) * alphaVal ℓ, ?_⟩
  intro V _ _ G _ hG
  obtain ⟨n', G', _, _, hG'sat, hG'bound, hexcess⟩ := exists_reduced_saturated_graph hℓ G hG
  obtain ⟨cs'⟩ := exists_coreSetup hℓ G' hG'sat
  have hmain := cs'.card_edgeFinset_ge_of_hasBoundedTwinPaths hℓ hG'sat hG'bound
  have hc1 : (cs'.core.card : ℝ) ≤ (C_core : ℝ) := by exact_mod_cast hC_core G' hG'sat cs'
  have hc2 : (cs'.familyF.card : ℝ) ≤ (C_F : ℝ) := by exact_mod_cast hC_F G' hG'sat cs'
  have hα := (alphaVal_pos (by omega : 3 ≤ ℓ)).le
  have hC_bound : 2 * (1 + alphaVal ℓ) * (cs'.core.card : ℝ) +
      2 * (cs'.familyF.card : ℝ) * alphaVal ℓ ≤
      2 * (1 + alphaVal ℓ) * (C_core : ℝ) + 2 * (C_F : ℝ) * alphaVal ℓ := by
    nlinarith
  rw [Fintype.card_fin] at hmain
  linarith

private lemma one_add_alphaVal_eq_slope {k : ℕ} (hk : 28 ≤ k) (heven : Even k) :
    1 + alphaVal (k / 2) = ((k : ℝ) - 3) / ((k : ℝ) - 4) := by
  have hk_eq : 2 * (k / 2) = k := by obtain ⟨ℓ, rfl⟩ := heven; omega
  have hden_ne : (k : ℝ) - 4 ≠ 0 := by
    have : (28 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have hhalf : 2 * ((k / 2 : ℕ) : ℝ) = (k : ℝ) := by exact_mod_cast hk_eq
  rw [alphaVal_def]; dsimp only; rw [hhalf]
  field_simp [hden_ne]
  ring

private lemma cycleGraph_ne_bot {k : ℕ} (hk : 3 ≤ k) : cycleGraph k ≠ ⊥ := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = m + 3 := ⟨k - 3, by omega⟩
  intro hbot
  have hadj : (cycleGraph (m + 3)).Adj 0 1 := by
    rw [SimpleGraph.cycleGraph_adj]; right; exact sub_zero 1
  rw [hbot] at hadj
  exact hadj

/-- Asymptotic saturation number for large even cycles: for every even integer `k ≥ 28`,
`sat(n, C_k) = ((k - 3) / (k - 4)) * n + O(1)`. -/
theorem hasLinearSaturationWith_cycleGraph_even {k : ℕ} (hk : 28 ≤ k) (heven : Even k) :
    HasLinearSaturationWith (cycleGraph k) (((k : ℝ) - 3) / ((k : ℝ) - 4)) := by
  classical
  let ℓ := k / 2
  have hk_eq : 2 * ℓ = k := by obtain ⟨m, rfl⟩ := heven; omega
  have hℓ : 14 ≤ ℓ := by omega
  obtain ⟨C_low, hC_low⟩ := exists_linear_lower_bound_of_isSaturated_cycleGraph hℓ
  let c : ℝ := ((k : ℝ) - 3) / ((k : ℝ) - 4)
  have hc_eq : 1 + alphaVal ℓ = c := one_add_alphaVal_eq_slope hk heven
  have hne_bot : cycleGraph k ≠ ⊥ := cycleGraph_ne_bot (by omega)
  let B_large : ℝ := max C_low ((k - 4).choose 2 : ℝ)
  let B_small : ℝ :=
    ∑ m ∈ Finset.range (2 * k - 5), |(saturationNumber m (cycleGraph k) : ℝ) - c * m|
  refine ⟨max B_small B_large, fun n ↦ ?_⟩
  by_cases hn : 2 * k - 5 ≤ n
  · have hup := PaperLib.SimpleGraph.saturationNumber_cycleGraph_lt (by omega : 7 ≤ k) hn
    obtain ⟨G, _, hGsat, hGcard⟩ := exists_isSaturated_card_edgeFinset_eq_saturationNumber n hne_bot
    have hGsat' : IsSaturated (cycleGraph (2 * ℓ)) G := by rwa [hk_eq]
    have hlow := hC_low G hGsat'
    rw [hc_eq, Fintype.card_fin, hGcard] at hlow
    have h1 : (saturationNumber n (cycleGraph k) : ℝ) - c * n ≤ B_large := by
      have : ((k - 4).choose 2 : ℝ) ≤ B_large := le_max_right _ _
      linarith
    have h2 : -B_large ≤ (saturationNumber n (cycleGraph k) : ℝ) - c * n := by
      have : C_low ≤ B_large := le_max_left _ _
      linarith
    exact (abs_le.mpr ⟨h2, h1⟩).trans (le_max_right _ _)
  · have hmem : n ∈ Finset.range (2 * k - 5) := Finset.mem_range.mpr (by omega)
    have hle : |(saturationNumber n (cycleGraph k) : ℝ) - c * n| ≤ B_small := by
      dsimp [B_small]
      exact Finset.single_le_sum
        (f := fun m : ℕ ↦ |(saturationNumber m (cycleGraph k) : ℝ) - c * m|)
        (fun _ _ ↦ abs_nonneg _) hmem
    exact hle.trans (le_max_left _ _)

/-- Big-$O$ formulation of the asymptotic saturation number for large even cycles: for every even
integer `k ≥ 28`, `sat(n, C_k) - ((k - 3) / (k - 4)) * n = O(1)` as `n → ∞`. -/
theorem saturationNumber_cycleGraph_even_isBigO {k : ℕ} (hk : 28 ≤ k) (heven : Even k) :
    (fun n : ℕ ↦
      (saturationNumber n (cycleGraph k) : ℝ) - (((k : ℝ) - 3) / ((k : ℝ) - 4)) * (n : ℝ))
      =O[Filter.atTop] (fun _ : ℕ ↦ (1 : ℝ)) :=
  (hasLinearSaturationWith_cycleGraph_even hk heven).isBigO

/-- Verification of Tuza's linear saturation property for every even cycle `C_k` with
`k ≥ 28`. -/
theorem hasLinearSaturation_cycleGraph_even {k : ℕ} (hk : 28 ≤ k) (heven : Even k) :
    HasLinearSaturation (cycleGraph k) :=
  ⟨_, hasLinearSaturationWith_cycleGraph_even hk heven⟩

/-- Concrete intended-domain witness at `k = 28`: `sat(n, C_{28}) = (25 / 24) * n + O(1)`. -/
theorem hasLinearSaturationWith_cycleGraph_28 :
    HasLinearSaturationWith (cycleGraph 28) (25 / 24 : ℝ) := by
  have h := hasLinearSaturationWith_cycleGraph_even (by omega : 28 ≤ 28) ⟨14, rfl⟩
  have hslope : (((28 : ℕ) : ℝ) - 3) / (((28 : ℕ) : ℝ) - 4) = (25 / 24 : ℝ) := by norm_num
  rwa [hslope] at h

end Papers.arxiv_2506_09767

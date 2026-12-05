module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Murff and Xerxes D. Arsiwalla,
   "Upper Bounds on the Chromatic Index of Linear Hypergraphs", arXiv:2510.07494 (v1),
   https://arxiv.org/abs/2510.07494v1. Original paper copyright (c) 2025 Thomas Murff and
   Xerxes D. Arsiwalla, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import Papers.arxiv_2510_07494.ExampleCommon

/-!
# Section 5 Example 2: Combinatorial Quotients, `Γ₇`, and `H*_{Γ₇}` (`\label{fig2}`--`\label{fig5}`)

This module formalizes the exact 31-vertex, 12-hyperedge linear loopless hypergraph and proper
minimal 7-coloring drawn in Figures 2--5 (`Figure2.png`--`Figure5.png`, `\label{fig2}`--
`\label{fig5}`, `main.tex` lines 492--522) of Thomas Murff and Xerxes D. Arsiwalla,
*Upper Bounds on the Chromatic Index of Linear Hypergraphs* (`arXiv:2510.07494v1`).

Colors `0..6 : Fin 7` correspond 1-to-1 with paper colors `1..7` (`0` = yellow, `1` = green,
`2` = red, `3` = light blue, `4` = magenta, `5` = royal blue, `6` = purple):
- Left 5-uniform flower at `0 = (1,2,3,4)`: `{0..4}` (`0`), `{0,5..8}` (`1`), `{0,9..12}` (`2`),
  `{0,13..16}` (`3`).
- Bridge triple: `{16, 17, 18}` (`0`).
- Right cluster at `19 = (1,2,3,4,5,6)`: six triples `{19,20,21}` (`0`), `{19,22,23}` (`1`),
  `{19,24,25}` (`2`), `{19,26,18}` (`3`), `{19,27,28}` (`4`), `{19,29,30}` (`5`), plus the
  6-edge ring `{20, 22, 24, 26, 27, 29}` (`6`).

We establish every structural invariant depicted in Figures 2--5 and Section 5:
- `fig2Hypergraph` is linear and loopless with `minRank = 3`, `chromaticIndex = 7`, and
  `twoSectionMaxDegree = 16` (attained at `0`; `twoSectionDegree 19 = 12`).
- `IncQuot fig2Hypergraph` has cardinality `20` (`Figure3.png`), `ThetaQuot fig2Hypergraph
  fig2Color 0` has cardinality `9` (`Figure4.png`), `(gammaSet fig2Hypergraph fig2Color 0 6)`
  consists of the two classes `(5,7)` and `(6,7)` (`ncard = 2`, `Figure4.png`), and
  `derivedColorHypergraph fig2Hypergraph fig2Color 0 6` has vertex set `{4, 5, 6}` (`{5, 6, 7}`)
  and hyperedges `{{4, 6}, {5, 6}}` (`{{5, 7}, {6, 7}}`, `Figure5.png`).
- `derivedHellyHypergraph fig2Hypergraph fig2Color 0` does **not** satisfy the Helly property
  (`¬ (derivedHellyHypergraph fig2Hypergraph fig2Color 0).IsHelly`), motivating Figures 6--10.
- Discrepancy checks (`main.tex` line 520): `fig2Hypergraph_twoSectionMaxDegree` (`16 ≠ 20`),
  `example2_arithmetic_counterexample` (`(2 + 1) / (3 - 1) * 20 + 1 = 31 ≠ 21`),
  `example2_paper_arithmetic`, and the genuine Theorem 2 evaluation on `fig2Hypergraph` (`9 ≤ 25`).

All declarations in this module live in `namespace Papers.arxiv_2510_07494`.
-/

public section

namespace Papers.arxiv_2510_07494

open scoped Finset Hypergraph
open Hypergraph

/-- The 12 hyperedges of Figure 2 (`\label{fig2}`, `Figure2.png`) on `Fin 31`. -/
@[expose] def fig2Edge : Fin 12 → Finset (Fin 31)
  | 0 => {0, 1, 2, 3, 4}
  | 1 => {0, 5, 6, 7, 8}
  | 2 => {0, 9, 10, 11, 12}
  | 3 => {0, 13, 14, 15, 16}
  | 4 => {16, 17, 18}
  | 5 => {19, 20, 21}
  | 6 => {19, 22, 23}
  | 7 => {19, 24, 25}
  | 8 => {19, 26, 18}
  | 9 => {19, 27, 28}
  | 10 => {19, 29, 30}
  | 11 => {20, 22, 24, 26, 27, 29}

/-- Minimal proper 7-coloring index map of Figure 2 (`0..6` represent paper colors `1..7`). -/
@[expose] def fig2ColorIdx : Fin 12 → Fin 7
  | 0 => 0
  | 1 => 1
  | 2 => 2
  | 3 => 3
  | 4 => 0
  | 5 => 0
  | 6 => 1
  | 7 => 2
  | 8 => 3
  | 9 => 4
  | 10 => 5
  | 11 => 6

/-- Injectivity of `fig2Edge`. -/
theorem fig2Edge_injective : Function.Injective fig2Edge := by decide

private lemma fig2Edge_linear : ∀ i j : Fin 12, i ≠ j → (fig2Edge i ∩ fig2Edge j).card ≤ 1 := by
  decide

private lemma fig2Edge_two_le_card : ∀ i : Fin 12, 2 ≤ (fig2Edge i).card := by decide
private lemma fig2Edge_three_le_card : ∀ i : Fin 12, 3 ≤ (fig2Edge i).card := by decide

private lemma fig2ColorIdx_proper :
    ∀ i j : Fin 12, i ≠ j → ¬ Disjoint (fig2Edge i) (fig2Edge j) →
      fig2ColorIdx i ≠ fig2ColorIdx j := by
  decide

private def fig2Clique : Fin 7 → Fin 12
  | 0 => 5
  | 1 => 6
  | 2 => 7
  | 3 => 8
  | 4 => 9
  | 5 => 10
  | 6 => 11

private lemma fig2Clique_injective : Function.Injective fig2Clique := by decide

private lemma fig2Clique_inter :
    ∀ a b : Fin 7, a ≠ b → ¬ Disjoint (fig2Edge (fig2Clique a)) (fig2Edge (fig2Clique b)) := by
  decide

/-- The 31-vertex, 12-edge linear loopless hypergraph drawn in Figure 2. -/
@[expose] def fig2Hypergraph : Hypergraph (Fin 31) := mkFinHypergraph fig2Edge

/-- The minimal proper 7-coloring drawn in Figure 2. -/
@[expose] noncomputable def fig2Color : E(fig2Hypergraph) → Fin 7 :=
  fig2ColorIdx ∘ (mkFinEdgeEquiv fig2Edge fig2Edge_injective).symm

theorem fig2Hypergraph_isLinear : fig2Hypergraph.IsLinear :=
  mkFinHypergraph_isLinear fig2Edge_linear

theorem fig2Hypergraph_isLoopless : fig2Hypergraph.IsLoopless :=
  mkFinHypergraph_isLoopless fig2Edge_two_le_card

theorem fig2Hypergraph_minRank : fig2Hypergraph.minRank = 3 := by
  rw [fig2Hypergraph, mkFinHypergraph_minRank_eq]
  decide

theorem fig2Hypergraph_chromaticIndex_and_minimal :
    fig2Hypergraph.chromaticIndex = 7 ∧ IsMinimalProperEdgeColoring fig2Hypergraph fig2Color :=
  mkFinHypergraph_chromaticIndex_eq_and_isMinimal fig2Edge_injective fig2ColorIdx
    fig2ColorIdx_proper fig2Clique fig2Clique_injective fig2Clique_inter

/-- Exact two-section maximum degree of Figure 2: `Δ([H]₂) = 16` (attained at left center `0`),
contrasting with the Section 5 text value `20` (`main.tex` line 520). -/
theorem fig2Hypergraph_twoSectionMaxDegree :
    fig2Hypergraph.twoSectionMaxDegree = 16 ∧
      fig2Hypergraph.twoSectionDegree 0 = fig2Hypergraph.twoSectionMaxDegree ∧
      fig2Hypergraph.twoSectionDegree 19 = 12 ∧
      fig2Hypergraph.twoSectionMaxDegree ≠ 20 := by
  have hV : V(fig2Hypergraph).Finite := Set.toFinite _
  have hts0 : fig2Hypergraph.twoSectionDegree 0 = 16 := by
    rw [fig2Hypergraph,
      mkFinHypergraph_twoSectionDegree_eq fig2Edge_injective fig2Hypergraph_isLinear]
    decide
  have hts19 : fig2Hypergraph.twoSectionDegree 19 = 12 := by
    rw [fig2Hypergraph,
      mkFinHypergraph_twoSectionDegree_eq fig2Edge_injective fig2Hypergraph_isLinear]
    decide
  have hts_le : ∀ u : Fin 31, fig2Hypergraph.twoSectionDegree u ≤ 16 := fun u ↦ by
    rw [fig2Hypergraph,
      mkFinHypergraph_twoSectionDegree_eq fig2Edge_injective fig2Hypergraph_isLinear]
    revert u; decide
  have hmax : fig2Hypergraph.twoSectionMaxDegree = 16 := by
    refine le_antisymm ?_ (le_trans (le_of_eq hts0.symm)
      (fig2Hypergraph.twoSectionDegree_le_twoSectionMaxDegree hV 0))
    rw [twoSectionMaxDegree_def]; refine csSup_le' ?_; rintro _ ⟨u, _, rfl⟩; exact hts_le u
  exact ⟨hmax, by rw [hts0, hmax], hts19, by omega⟩

private lemma fig2_incRel_iff (u v : Fin 31) :
    IncRel fig2Hypergraph u v ↔ ∀ i : Fin 12, u ∈ fig2Edge i ↔ v ∈ fig2Edge i := by
  rw [incRel_iff]
  constructor
  · intro h i
    constructor <;> intro hu
    · have hmem : (fig2Edge i : Set (Fin 31)) ∈ fig2Hypergraph.incEdges v := by
        rw [← h]; exact ⟨⟨i, rfl⟩, Finset.mem_coe.mpr hu⟩
      exact Finset.mem_coe.mp hmem.2
    · have hmem : (fig2Edge i : Set (Fin 31)) ∈ fig2Hypergraph.incEdges u := by
        rw [h]; exact ⟨⟨i, rfl⟩, Finset.mem_coe.mpr hu⟩
      exact Finset.mem_coe.mp hmem.2
  · intro h
    ext e
    simp only [mem_incEdges_iff, fig2Hypergraph, mkFinHypergraph_edgeSet, Set.mem_range]
    constructor <;> rintro ⟨⟨i, rfl⟩, hi⟩
    · exact ⟨⟨i, rfl⟩, Finset.mem_coe.mpr ((h i).mp (Finset.mem_coe.mp hi))⟩
    · exact ⟨⟨i, rfl⟩, Finset.mem_coe.mpr ((h i).mpr (Finset.mem_coe.mp hi))⟩

private def fig2IncClass : Fin 31 → Fin 20
  | 0 => 0
  | 1 => 1 | 2 => 1 | 3 => 1 | 4 => 1
  | 5 => 2 | 6 => 2 | 7 => 2 | 8 => 2
  | 9 => 3 | 10 => 3 | 11 => 3 | 12 => 3
  | 13 => 4 | 14 => 4 | 15 => 4
  | 16 => 5
  | 17 => 6
  | 18 => 7
  | 19 => 8
  | 20 => 9
  | 21 => 10
  | 22 => 11
  | 23 => 12
  | 24 => 13
  | 25 => 14
  | 26 => 15
  | 27 => 16
  | 28 => 17
  | 29 => 18
  | _ => 19

private def fig2IncRep : Fin 20 → Fin 31
  | 0 => 0 | 1 => 1 | 2 => 5 | 3 => 9 | 4 => 13
  | 5 => 16 | 6 => 17 | 7 => 18 | 8 => 19 | 9 => 20
  | 10 => 21 | 11 => 22 | 12 => 23 | 13 => 24 | 14 => 25
  | 15 => 26 | 16 => 27 | 17 => 28 | 18 => 29 | _ => 30

/-- Exact cardinality of $V/\!\sim$ in Figure 3 (`Figure3.png`): `20` incidence equivalence
classes. -/
theorem fig2Hypergraph_incQuot_card : Nat.card (IncQuot fig2Hypergraph) = 20 := by
  have hclass : ∀ u v : Fin 31, (∀ i : Fin 12, u ∈ fig2Edge i ↔ v ∈ fig2Edge i) →
      fig2IncClass u = fig2IncClass v := by decide
  have hrep : ∀ u : Fin 31, ∀ i : Fin 12,
      fig2IncRep (fig2IncClass u) ∈ fig2Edge i ↔ u ∈ fig2Edge i := by decide
  have hleft : ∀ a : Fin 20, fig2IncClass (fig2IncRep a) = a := by decide
  let e : IncQuot fig2Hypergraph ≃ Fin 20 :=
    { toFun := Quotient.lift fig2IncClass fun u v h ↦ hclass u v ((fig2_incRel_iff u v).mp h)
      invFun := fun a ↦ ⟦fig2IncRep a⟧
      left_inv := Quotient.ind fun u ↦ Quotient.sound ((fig2_incRel_iff _ _).mpr (hrep u))
      right_inv := hleft }
  rw [Nat.card_congr e, Nat.card_fin]

private lemma fig2_cStar_zero :
    cStar fig2Hypergraph fig2Color 0 = ({0, 1, 2, 3} : Set (Fin 7)) := by
  change cStar (mkFinHypergraph fig2Edge)
      (fig2ColorIdx ∘ (mkFinEdgeEquiv fig2Edge fig2Edge_injective).symm) 0 =
    ({0, 1, 2, 3} : Set (Fin 7))
  ext col
  rw [mem_cStar_mkFinHypergraph_iff]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  revert col; decide

private def fig2ThetaRep : Fin 9 → Fin 31
  | 0 => 19
  | 1 => 20
  | 2 => 22
  | 3 => 24
  | 4 => 26
  | 5 => 27
  | 6 => 29
  | 7 => 28
  | 8 => 30

private def fig2ThetaClass : Fin 31 → Fin 9
  | 19 => 0
  | 20 => 1
  | 22 => 2
  | 24 => 3
  | 26 => 4
  | 27 => 5
  | 29 => 6
  | 28 => 7
  | 30 => 8
  | _ => 0

private lemma fig2ThetaRep_omega (a : Fin 9) :
    (⟦fig2ThetaRep a⟧ : IncQuot fig2Hypergraph) ∈ omegaSet fig2Hypergraph fig2Color 0 := by
  rw [mem_omegaSet_iff, cStarQuot_mk, cStarQuot_mk, fig2_cStar_zero]
  change ∃ col : Fin 7, col ∈ cStar (mkFinHypergraph fig2Edge)
      (fig2ColorIdx ∘ (mkFinEdgeEquiv fig2Edge fig2Edge_injective).symm) (fig2ThetaRep a) ∧
      col ∉ ({0, 1, 2, 3} : Set (Fin 7))
  simp_rw [mem_cStar_mkFinHypergraph_iff]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  revert a; decide

private noncomputable def fig2ThetaEquiv : ThetaQuot fig2Hypergraph fig2Color 0 ≃ Fin 9 := by
  let fwd : Fin 9 → ThetaQuot fig2Hypergraph fig2Color 0 := fun a ↦
    ⟦⟨⟦fig2ThetaRep a⟧, fig2ThetaRep_omega a⟩⟧
  have hbij : Function.Bijective fwd := by
    refine ⟨?_, ?_⟩
    · intro a b hEq
      have hset : cStar fig2Hypergraph fig2Color (fig2ThetaRep a) =
          cStar fig2Hypergraph fig2Color (fig2ThetaRep b) := by
        simpa [fwd] using congrArg (cStarTheta fig2Hypergraph fig2Color 0) hEq
      have hiff : ∀ col : Fin 7,
          (∃ i : Fin 12, fig2ThetaRep a ∈ fig2Edge i ∧ fig2ColorIdx i = col) ↔
            (∃ i : Fin 12, fig2ThetaRep b ∈ fig2Edge i ∧ fig2ColorIdx i = col) := fun col ↦ by
        have hmem := Set.ext_iff.mp hset col
        change col ∈ cStar (mkFinHypergraph fig2Edge)
            (fig2ColorIdx ∘ (mkFinEdgeEquiv fig2Edge fig2Edge_injective).symm)
            (fig2ThetaRep a) ↔
          col ∈ cStar (mkFinHypergraph fig2Edge)
            (fig2ColorIdx ∘ (mkFinEdgeEquiv fig2Edge fig2Edge_injective).symm)
            (fig2ThetaRep b) at hmem
        simp only [mem_cStar_mkFinHypergraph_iff] at hmem
        exact hmem
      exact (by decide : ∀ x y : Fin 9,
        (∀ col : Fin 7, (∃ i : Fin 12, fig2ThetaRep x ∈ fig2Edge i ∧ fig2ColorIdx i = col) ↔
          (∃ i : Fin 12, fig2ThetaRep y ∈ fig2Edge i ∧ fig2ColorIdx i = col)) →
        x = y) a b hiff
    · refine Quotient.ind fun ⟨q, hq⟩ ↦ ?_
      obtain ⟨u, rfl⟩ := Quotient.exists_rep q
      have hmem_om : ∃ col : Fin 7,
          (∃ i : Fin 12, u ∈ fig2Edge i ∧ fig2ColorIdx i = col) ∧
            col ∉ ({0, 1, 2, 3} : Set (Fin 7)) := by
        rw [mem_omegaSet_iff, cStarQuot_mk, cStarQuot_mk, fig2_cStar_zero] at hq
        rcases hq with ⟨col, hcu, hnot⟩
        change col ∈ cStar (mkFinHypergraph fig2Edge)
            (fig2ColorIdx ∘ (mkFinEdgeEquiv fig2Edge fig2Edge_injective).symm) u at hcu
        rw [mem_cStar_mkFinHypergraph_iff] at hcu
        exact ⟨col, hcu, hnot⟩
      have hu_match : ∀ col : Fin 7,
          (∃ i : Fin 12, fig2ThetaRep (fig2ThetaClass u) ∈ fig2Edge i ∧ fig2ColorIdx i = col) ↔
            (∃ i : Fin 12, u ∈ fig2Edge i ∧ fig2ColorIdx i = col) := by
        have hall : ∀ w : Fin 31,
            (∃ col : Fin 7, (∃ i : Fin 12, w ∈ fig2Edge i ∧ fig2ColorIdx i = col) ∧
              col ∉ ({0, 1, 2, 3} : Set (Fin 7))) →
            ∀ col : Fin 7,
              (∃ i : Fin 12, fig2ThetaRep (fig2ThetaClass w) ∈ fig2Edge i ∧
                fig2ColorIdx i = col) ↔
              (∃ i : Fin 12, w ∈ fig2Edge i ∧ fig2ColorIdx i = col) := by
          intro w hw
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
          revert w hw; decide
        exact hall u hmem_om
      refine ⟨fig2ThetaClass u, cStarTheta_injective fig2Hypergraph fig2Color 0 ?_⟩
      ext col
      simp only [fwd, cStarTheta_mk, cStarQuot_mk]
      change col ∈ cStar (mkFinHypergraph fig2Edge)
          (fig2ColorIdx ∘ (mkFinEdgeEquiv fig2Edge fig2Edge_injective).symm)
          (fig2ThetaRep (fig2ThetaClass u)) ↔
        col ∈ cStar (mkFinHypergraph fig2Edge)
          (fig2ColorIdx ∘ (mkFinEdgeEquiv fig2Edge fig2Edge_injective).symm) u
      simp only [mem_cStar_mkFinHypergraph_iff]
      exact hu_match col
  exact (Equiv.ofBijective fwd hbij).symm

/-- Exact structure of $\Omega/\theta$, $\Gamma_7$, and $H^*_{\Gamma_7}$ in Figures 4--5
(`Figure4.png`, `Figure5.png`):
- `Nat.card (ThetaQuot fig2Hypergraph fig2Color 0) = 9`;
- `(gammaSet fig2Hypergraph fig2Color 0 6).ncard = 2` (the two classes `(5,7)` and `(6,7)`);
- `V(derivedColorHypergraph fig2Hypergraph fig2Color 0 6) = {4, 5, 6}` (paper `{5, 6, 7}`);
- `E(derivedColorHypergraph fig2Hypergraph fig2Color 0 6) = {{4, 6}, {5, 6}}` (`{{5, 7}, {6, 7}}`).
-/
theorem fig2_theta_gamma_and_derivedColor :
    Nat.card (ThetaQuot fig2Hypergraph fig2Color 0) = 9 ∧
      (gammaSet fig2Hypergraph fig2Color 0 6).ncard = 2 ∧
      V(derivedColorHypergraph fig2Hypergraph fig2Color 0 6) = ({4, 5, 6} : Set (Fin 7)) ∧
      E(derivedColorHypergraph fig2Hypergraph fig2Color 0 6) =
        ({({4, 6} : Set (Fin 7)), ({5, 6} : Set (Fin 7))} : Set (Set (Fin 7))) := by
  have hcardTheta : Nat.card (ThetaQuot fig2Hypergraph fig2Color 0) = 9 := by
    rw [Nat.card_congr fig2ThetaEquiv, Nat.card_fin]
  let z₅ : ThetaQuot fig2Hypergraph fig2Color 0 := ⟦⟨⟦27⟧, fig2ThetaRep_omega 5⟩⟧
  let z₆ : ThetaQuot fig2Hypergraph fig2Color 0 := ⟦⟨⟦29⟧, fig2ThetaRep_omega 6⟩⟧
  have hcStar27 : cStarTheta fig2Hypergraph fig2Color 0 z₅ = ({4, 6} : Set (Fin 7)) := by
    rw [cStarTheta_mk, cStarQuot_mk]
    change cStar (mkFinHypergraph fig2Edge)
        (fig2ColorIdx ∘ (mkFinEdgeEquiv fig2Edge fig2Edge_injective).symm) 27 =
      ({4, 6} : Set (Fin 7))
    ext col; rw [mem_cStar_mkFinHypergraph_iff]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; revert col; decide
  have hcStar29 : cStarTheta fig2Hypergraph fig2Color 0 z₆ = ({5, 6} : Set (Fin 7)) := by
    rw [cStarTheta_mk, cStarQuot_mk]
    change cStar (mkFinHypergraph fig2Edge)
        (fig2ColorIdx ∘ (mkFinEdgeEquiv fig2Edge fig2Edge_injective).symm) 29 =
      ({5, 6} : Set (Fin 7))
    ext col; rw [mem_cStar_mkFinHypergraph_iff]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; revert col; decide
  have hzne : z₅ ≠ z₆ := fun h ↦ by
    have hset := congrArg (cStarTheta fig2Hypergraph fig2Color 0) h
    rw [hcStar27, hcStar29] at hset
    have : (4 : Fin 7) ∈ ({5, 6} : Set (Fin 7)) := hset ▸ Set.mem_insert 4 _
    revert this; decide
  have hz₅_mem : z₅ ∈ gammaSet fig2Hypergraph fig2Color 0 6 := by
    refine ⟨4, ?_, by decide, ?_⟩
    · rw [cStarQuot_mk, fig2_cStar_zero]; decide
    · rw [hcStar27]; rintro col (rfl | rfl) <;> decide
  have hz₆_mem : z₆ ∈ gammaSet fig2Hypergraph fig2Color 0 6 := by
    refine ⟨5, ?_, by decide, ?_⟩
    · rw [cStarQuot_mk, fig2_cStar_zero]; decide
    · rw [hcStar29]; rintro col (rfl | rfl) <;> decide
  have hgamma_eq : gammaSet fig2Hypergraph fig2Color 0 6 = {z₅, z₆} := by
    ext z
    refine ⟨fun hz ↦ ?_, ?_⟩
    · obtain ⟨cᵢ, hcᵢ_not, hcᵢ_ne, hsub⟩ := mem_gammaSet_iff.mp hz
      have h6 : (6 : Fin 7) ∈ cStarTheta fig2Hypergraph fig2Color 0 z := hsub (Set.mem_insert 6 _)
      have hci : cᵢ ∈ cStarTheta fig2Hypergraph fig2Color 0 z :=
        hsub (Set.mem_insert_of_mem 6 (Set.mem_singleton cᵢ))
      rw [cStarQuot_mk, fig2_cStar_zero] at hcᵢ_not
      revert h6 hci
      refine Quotient.inductionOn z fun ⟨q, _⟩ h6 hci ↦ ?_
      obtain ⟨u, rfl⟩ := Quotient.exists_rep q
      rw [cStarTheta_mk, cStarQuot_mk] at h6 hci
      change (6 : Fin 7) ∈ cStar (mkFinHypergraph fig2Edge)
          (fig2ColorIdx ∘ (mkFinEdgeEquiv fig2Edge fig2Edge_injective).symm) u at h6
      change cᵢ ∈ cStar (mkFinHypergraph fig2Edge)
          (fig2ColorIdx ∘ (mkFinEdgeEquiv fig2Edge fig2Edge_injective).symm) u at hci
      rw [mem_cStar_mkFinHypergraph_iff] at h6 hci
      have hu : u = 27 ∨ u = 29 := by
        have hcheck : ∀ w : Fin 31, (∃ i : Fin 12, w ∈ fig2Edge i ∧ fig2ColorIdx i = 6) →
            (∃ col : Fin 7, col ∉ ({0, 1, 2, 3} : Set (Fin 7)) ∧ col ≠ 6 ∧
              ∃ i : Fin 12, w ∈ fig2Edge i ∧ fig2ColorIdx i = col) →
            w = 27 ∨ w = 29 := by
          intro w hw₁ hw₂
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw₂
          revert w hw₁ hw₂; decide
        exact hcheck u h6 ⟨cᵢ, hcᵢ_not, hcᵢ_ne, hci⟩
      rcases hu with rfl | rfl
      · left; apply cStarTheta_injective fig2Hypergraph fig2Color 0; rw [hcStar27]
      · right; apply cStarTheta_injective fig2Hypergraph fig2Color 0; rw [hcStar29]
    · rintro (rfl | rfl) <;> assumption
  have hgamma_card : (gammaSet fig2Hypergraph fig2Color 0 6).ncard = 2 := by
    rw [hgamma_eq, Set.ncard_pair hzne]
  have hE_eq : E(derivedColorHypergraph fig2Hypergraph fig2Color 0 6) =
      ({({4, 6} : Set (Fin 7)), ({5, 6} : Set (Fin 7))} : Set (Set (Fin 7))) := by
    rw [derivedColorHypergraph_edgeSet, hgamma_eq, Set.image_pair, hcStar27, hcStar29]
  have hV_eq : V(derivedColorHypergraph fig2Hypergraph fig2Color 0 6) =
      ({4, 5, 6} : Set (Fin 7)) := by
    rw [derivedColorHypergraph_vertexSet, hgamma_eq]
    ext col; simp only [Set.mem_iUnion, Set.mem_insert_iff, Set.mem_singleton_iff, exists_prop]
    constructor
    · rintro ⟨_, (rfl | rfl), hc⟩
      · rw [hcStar27] at hc; rcases hc with rfl | rfl <;> simp
      · rw [hcStar29] at hc; rcases hc with rfl | rfl <;> simp
    · rintro (rfl | rfl | rfl)
      · exact ⟨z₅, Or.inl rfl, by rw [hcStar27]; simp⟩
      · exact ⟨z₆, Or.inr rfl, by rw [hcStar29]; simp⟩
      · exact ⟨z₅, Or.inl rfl, by rw [hcStar27]; simp⟩
  exact ⟨hcardTheta, hgamma_card, hV_eq, hE_eq⟩

/-- In Figures 2--5, the derived hypergraph `derivedHellyHypergraph fig2Hypergraph fig2Color 0`
does **not** have the Helly property (`Γ_5 ∩ Γ_6 ∩ Γ_7 = ∅`), motivating Figures 6--10. -/
theorem fig2_derivedHellyHypergraph_not_isHelly :
    ¬ (derivedHellyHypergraph fig2Hypergraph fig2Color 0).IsHelly := by
  intro hHelly
  have hmissing : ∀ c₀ ∈ ({4, 5, 6} : Finset (Fin 7)),
      c₀ ∉ cStarQuot fig2Hypergraph fig2Color ⟦0⟧ := fun c₀ hc₀ ↦ by
    rw [cStarQuot_mk, fig2_cStar_zero]
    fin_cases c₀ <;> revert hc₀ <;> decide
  have h4 : gammaSet fig2Hypergraph fig2Color 0 4 ∈
      E(derivedHellyHypergraph fig2Hypergraph fig2Color 0) :=
    ⟨4, ⟨trivial, hmissing 4 (by decide)⟩, rfl⟩
  have h5 : gammaSet fig2Hypergraph fig2Color 0 5 ∈
      E(derivedHellyHypergraph fig2Hypergraph fig2Color 0) :=
    ⟨5, ⟨trivial, hmissing 5 (by decide)⟩, rfl⟩
  have h6 : gammaSet fig2Hypergraph fig2Color 0 6 ∈
      E(derivedHellyHypergraph fig2Hypergraph fig2Color 0) :=
    ⟨6, ⟨trivial, hmissing 6 (by decide)⟩, rfl⟩
  let ℱ : Finset (Set (ThetaQuot fig2Hypergraph fig2Color 0)) :=
    {gammaSet fig2Hypergraph fig2Color 0 4, gammaSet fig2Hypergraph fig2Color 0 5,
      gammaSet fig2Hypergraph fig2Color 0 6}
  have hℱ_sub : (ℱ : Set (Set (ThetaQuot fig2Hypergraph fig2Color 0))) ⊆
      E(derivedHellyHypergraph fig2Hypergraph fig2Color 0) := by
    intro s hs
    simp only [ℱ, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hs
    rcases hs with rfl | rfl | rfl <;> assumption
  have hcard : 2 ≤ (Set.univ \ cStarQuot fig2Hypergraph fig2Color ⟦0⟧).ncard := by
    have hsub : ({4, 5} : Set (Fin 7)) ⊆ Set.univ \ cStarQuot fig2Hypergraph fig2Color ⟦0⟧ := by
      rintro col (rfl | rfl) <;> exact ⟨trivial, hmissing _ (by decide)⟩
    have h2 : ({4, 5} : Set (Fin 7)).ncard = 2 := Set.ncard_pair (by decide)
    exact h2 ▸ Set.ncard_le_ncard hsub (Set.toFinite _)
  obtain ⟨z, hz⟩ := hHelly ℱ ⟨gammaSet fig2Hypergraph fig2Color 0 4, by simp [ℱ]⟩ hℱ_sub
    fun _ hs₁ _ hs₂ ↦
      pairwise_inter_nonempty_derivedHellyHypergraph fig2Hypergraph_chromaticIndex_and_minimal.2
        hcard (hℱ_sub hs₁) (hℱ_sub hs₂)
  have hmem4 : z ∈ gammaSet fig2Hypergraph fig2Color 0 4 :=
    Set.mem_iInter₂.mp hz _ (by simp [ℱ])
  have hmem5 : z ∈ gammaSet fig2Hypergraph fig2Color 0 5 :=
    Set.mem_iInter₂.mp hz _ (by simp [ℱ])
  have hmem6 : z ∈ gammaSet fig2Hypergraph fig2Color 0 6 :=
    Set.mem_iInter₂.mp hz _ (by simp [ℱ])
  obtain ⟨_, _, _, hsub4⟩ := mem_gammaSet_iff.mp hmem4
  obtain ⟨_, _, _, hsub5⟩ := mem_gammaSet_iff.mp hmem5
  obtain ⟨_, _, _, hsub6⟩ := mem_gammaSet_iff.mp hmem6
  have hc4 := hsub4 (Set.mem_insert 4 _)
  have hc5 := hsub5 (Set.mem_insert 5 _)
  have hc6 := hsub6 (Set.mem_insert 6 _)
  revert hc4 hc5 hc6
  refine Quotient.inductionOn z fun ⟨q, _⟩ hc4 hc5 hc6 ↦ ?_
  obtain ⟨u, rfl⟩ := Quotient.exists_rep q
  rw [cStarTheta_mk, cStarQuot_mk] at hc4 hc5 hc6
  change (4 : Fin 7) ∈ cStar (mkFinHypergraph fig2Edge)
      (fig2ColorIdx ∘ (mkFinEdgeEquiv fig2Edge fig2Edge_injective).symm) u at hc4
  change (5 : Fin 7) ∈ cStar (mkFinHypergraph fig2Edge)
      (fig2ColorIdx ∘ (mkFinEdgeEquiv fig2Edge fig2Edge_injective).symm) u at hc5
  change (6 : Fin 7) ∈ cStar (mkFinHypergraph fig2Edge)
      (fig2ColorIdx ∘ (mkFinEdgeEquiv fig2Edge fig2Edge_injective).symm) u at hc6
  rw [mem_cStar_mkFinHypergraph_iff] at hc4 hc5 hc6
  exact (by decide : ∀ w : Fin 31,
    ¬ ((∃ i : Fin 12, w ∈ fig2Edge i ∧ fig2ColorIdx i = 4) ∧
       (∃ i : Fin 12, w ∈ fig2Edge i ∧ fig2ColorIdx i = 5) ∧
       (∃ i : Fin 12, w ∈ fig2Edge i ∧ fig2ColorIdx i = 6))) u ⟨hc4, hc5, hc6⟩

/-- Numerical evaluation from Section 5 (`main.tex` line 520) for $|\Gamma_7| = 2$,
$ar(V,E) = 3$, and $\Delta([(V,E)]_2) = 20$: `7 + 2 ≤ (2 + 1) / (3 - 1) * 20 + 1` (`9 ≤ 31`). -/
theorem example2_paper_arithmetic :
    (7 : ℝ) + 2 ≤ ((2 : ℝ) + 1) / ((3 : ℝ) - 1) * 20 + 1 := by norm_num

/-- Verification of the Section 5 arithmetic slip (`main.tex` line 520): substituting
$|\Gamma_7| = 2$, $ar(V,E) = 3$, and $\Delta([(V,E)]_2) = 20$ into
$\frac{|\Gamma_7| + 1}{ar(V,E) - 1} \cdot \Delta([(V,E)]_2) + 1$ gives `31` rather than
`21`. -/
theorem example2_arithmetic_counterexample :
    ((2 : ℝ) + 1) / ((3 : ℝ) - 1) * 20 + 1 = 31 ∧
      ((2 : ℝ) + 1) / ((3 : ℝ) - 1) * 20 + 1 ≠ 21 := by
  constructor <;> norm_num

/-- **Section 5 Figures 2--5 (`\label{fig2}`--`\label{fig5}`, `main.tex` lines 492--522).**
Joint witness on `fig2Hypergraph` with minimal proper 7-coloring `fig2Color` and vertex `0`:
- `minRank = 3`, `chromaticIndex = 7`, `twoSectionMaxDegree = 16` (`twoSectionDegree 0 = 16`);
- `Nat.card (IncQuot fig2Hypergraph) = 20`, `Nat.card (ThetaQuot fig2Hypergraph fig2Color 0) = 9`,
  `(gammaSet fig2Hypergraph fig2Color 0 6).ncard = 2`,
  `V(derivedColorHypergraph fig2Hypergraph fig2Color 0 6) = {4, 5, 6}`;
- Theorem 2 (`chromaticIndex_add_ncard_gamma_le`) gives `9 ≤ (3 / 2) * 16 + 1 = 25`, while
  `derivedHellyHypergraph fig2Hypergraph fig2Color 0` fails the Helly property. -/
theorem example2_figures2_to_5_witness :
    fig2Hypergraph.IsLinear ∧
      fig2Hypergraph.IsLoopless ∧
      fig2Hypergraph.minRank = 3 ∧
      fig2Hypergraph.chromaticIndex = 7 ∧
      IsMinimalProperEdgeColoring fig2Hypergraph fig2Color ∧
      fig2Hypergraph.twoSectionMaxDegree = 16 ∧
      fig2Hypergraph.twoSectionDegree 0 = fig2Hypergraph.twoSectionMaxDegree ∧
      Nat.card (IncQuot fig2Hypergraph) = 20 ∧
      Nat.card (ThetaQuot fig2Hypergraph fig2Color 0) = 9 ∧
      (6 : Fin 7) ∉ cStarQuot fig2Hypergraph fig2Color ⟦0⟧ ∧
      (gammaSet fig2Hypergraph fig2Color 0 6).ncard = 2 ∧
      (fig2Hypergraph.chromaticIndex : ℝ) + ((gammaSet fig2Hypergraph fig2Color 0 6).ncard : ℝ) ≤
        (((gammaSet fig2Hypergraph fig2Color 0 6).ncard : ℝ) + 1) /
          ((fig2Hypergraph.minRank : ℝ) - 1) * (fig2Hypergraph.twoSectionMaxDegree : ℝ) + 1 ∧
      (((gammaSet fig2Hypergraph fig2Color 0 6).ncard : ℝ) + 1) /
          ((fig2Hypergraph.minRank : ℝ) - 1) * (fig2Hypergraph.twoSectionMaxDegree : ℝ) + 1 = 25 ∧
      ¬ (derivedHellyHypergraph fig2Hypergraph fig2Color 0).IsHelly := by
  obtain ⟨hχ, hmin⟩ := fig2Hypergraph_chromaticIndex_and_minimal
  obtain ⟨htsMax, hts0, _, _⟩ := fig2Hypergraph_twoSectionMaxDegree
  obtain ⟨hTheta, hGamma, _, _⟩ := fig2_theta_gamma_and_derivedColor
  have hc6 : (6 : Fin 7) ∉ cStarQuot fig2Hypergraph fig2Color ⟦0⟧ := by
    rw [cStarQuot_mk, fig2_cStar_zero]; decide
  have hthm2 := chromaticIndex_add_ncard_gamma_le fig2Hypergraph_isLinear fig2Hypergraph_isLoopless
    hmin hc6
  have hrhs : (((gammaSet fig2Hypergraph fig2Color 0 6).ncard : ℝ) + 1) /
      ((fig2Hypergraph.minRank : ℝ) - 1) * (fig2Hypergraph.twoSectionMaxDegree : ℝ) + 1 = 25 := by
    rw [hGamma, fig2Hypergraph_minRank, htsMax]; norm_num
  exact ⟨fig2Hypergraph_isLinear, fig2Hypergraph_isLoopless, fig2Hypergraph_minRank, hχ, hmin,
    htsMax, hts0, fig2Hypergraph_incQuot_card, hTheta, hc6, hGamma, hthm2, hrhs,
    fig2_derivedHellyHypergraph_not_isHelly⟩

end Papers.arxiv_2510_07494

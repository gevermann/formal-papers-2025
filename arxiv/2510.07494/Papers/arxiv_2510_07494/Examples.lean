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
# Section 5 Helly Example (`\label{fig6}`--`\label{fig10}`) and Remaining Witnesses

This module formalizes:
1. **Helly derived hypergraph example (`fig6Hypergraph`, `fig6Color`, Figures 6--10)**: the exact
   31-vertex, 13-hyperedge linear loopless hypergraph and proper minimal 7-coloring drawn in
   Figures 6--10 (`Figure6.png`--`Figure10.png`, `\label{fig6}`--`\label{fig10}`, `main.tex` lines
   524--564). In addition to the 12 edges of Figure 2 (`fig6Edge 0..10`), the right cluster replaces
   the closed 6-ring by the 6-edge horseshoe `{27, 22, 24, 30, 26, 20}` (color `6`) and adds the
   4-edge magenta crescent `{25, 30, 18, 21}` (color `4`), giving vertex `30` the missing-color
   signature `(6,5,7)` (`{4, 5, 6}` in `Fin 7`). Consequently:
   - `fig6Hypergraph` is linear and loopless with `minRank = 3`, `chromaticIndex = 7`, and
     `twoSectionMaxDegree = 16` (`twoSectionDegree 0 = 16`).
   - `IncQuot fig6Hypergraph` has `20` classes (`Figure7.png`), and `ThetaQuot fig6Hypergraph
     fig6Color 0` has `12` classes (`Figure8.png`).
   - `Γ₅` has cardinality `3`, `Γ₆` has cardinality `2`, `Γ₇` has cardinality `2`, and
     `derivedColorHypergraph fig6Hypergraph fig6Color 0 4` ($H^*_{\Gamma_5}$, `Figure10.png`)
     has vertex set `Set.univ` (`{0..6}` = `{1..7}`) and hyperedges
     `{{0,1,2,3,4,5}, {4,6}, {4,5,6}}`.
   - Every $\Gamma_{c_i}$ contains the $\theta$-class `(6,5,7)` of vertex `30` (`Figure9.png`), so
     `(derivedHellyHypergraph fig6Hypergraph fig6Color 0).IsHelly` holds and Theorem 2.1 yields
     `fig6Hypergraph.chromaticIndex ≤ fig6Hypergraph.twoSectionMaxDegree + 1` (`7 ≤ 16 + 1`).
2. **Joint intended-domain witnesses for Corollary 4.14 and Corollary 2.2**:
   - `cor414Hypergraph` / `cor414Color` (`cor414_witness`): 9-edge 3-uniform linear loopless
     hypergraph on `Fin 11` (Fano plane plus `{1, 7, 8}` and `{1, 9, 10}`) where `|Γ₄| = 1`
     satisfies `1 + 1 ≤ 3 - 1` (Corollary 4.14).
   - `ex3Hypergraph` / `ex3Color` (`example3_clique_witness`): 9-edge 3-uniform linear loopless
     star hypergraph on `Fin 19` where `8 > 3^2 - 3 + 1 = 7` witnesses Corollary 2.2.

All declarations in this module live in `namespace Papers.arxiv_2510_07494`.
-/

public section

namespace Papers.arxiv_2510_07494

open scoped Finset Hypergraph
open Hypergraph

/-! ### 1. Section 5 Helly Example (Figures 6--10) -/

section HellyExample

/-- The 13 hyperedges of Figure 6 (`\label{fig6}`, `Figure6.png`) on `Fin 31`: edges `0..10`
match Figure 2, edge `11 = {25, 30, 18, 21}` is the magenta crescent (color `4` = paper `5`), and
edge `12 = {27, 22, 24, 30, 26, 20}` is the white horseshoe ring (color `6` = paper `7`). -/
@[expose] def fig6Edge : Fin 13 → Finset (Fin 31)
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
  | 11 => {25, 30, 18, 21}
  | 12 => {27, 22, 24, 30, 26, 20}

/-- Minimal proper 7-coloring index map of Figure 6 (`0..6` represent paper colors `1..7`). -/
@[expose] def fig6ColorIdx : Fin 13 → Fin 7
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
  | 11 => 4
  | 12 => 6

/-- Injectivity of `fig6Edge`. -/
theorem fig6Edge_injective : Function.Injective fig6Edge := by decide

private lemma fig6Edge_linear : ∀ i j : Fin 13, i ≠ j → (fig6Edge i ∩ fig6Edge j).card ≤ 1 := by
  decide

private lemma fig6Edge_two_le_card : ∀ i : Fin 13, 2 ≤ (fig6Edge i).card := by decide

private lemma fig6ColorIdx_proper :
    ∀ i j : Fin 13, i ≠ j → ¬ Disjoint (fig6Edge i) (fig6Edge j) →
      fig6ColorIdx i ≠ fig6ColorIdx j := by
  decide

private def fig6Clique : Fin 7 → Fin 13
  | 0 => 5
  | 1 => 6
  | 2 => 7
  | 3 => 8
  | 4 => 9
  | 5 => 10
  | 6 => 12

private lemma fig6Clique_injective : Function.Injective fig6Clique := by decide

private lemma fig6Clique_inter :
    ∀ a b : Fin 7, a ≠ b → ¬ Disjoint (fig6Edge (fig6Clique a)) (fig6Edge (fig6Clique b)) := by
  decide

/-- The 31-vertex, 13-edge linear loopless hypergraph drawn in Figure 6. -/
@[expose] def fig6Hypergraph : Hypergraph (Fin 31) := mkFinHypergraph fig6Edge

/-- The minimal proper 7-coloring drawn in Figure 6. -/
@[expose] noncomputable def fig6Color : E(fig6Hypergraph) → Fin 7 :=
  fig6ColorIdx ∘ (mkFinEdgeEquiv fig6Edge fig6Edge_injective).symm

theorem fig6Hypergraph_isLinear : fig6Hypergraph.IsLinear :=
  mkFinHypergraph_isLinear fig6Edge_linear

theorem fig6Hypergraph_isLoopless : fig6Hypergraph.IsLoopless :=
  mkFinHypergraph_isLoopless fig6Edge_two_le_card

theorem fig6Hypergraph_minRank : fig6Hypergraph.minRank = 3 := by
  rw [fig6Hypergraph, mkFinHypergraph_minRank_eq]
  decide

theorem fig6Hypergraph_chromaticIndex_and_minimal :
    fig6Hypergraph.chromaticIndex = 7 ∧ IsMinimalProperEdgeColoring fig6Hypergraph fig6Color :=
  mkFinHypergraph_chromaticIndex_eq_and_isMinimal fig6Edge_injective fig6ColorIdx
    fig6ColorIdx_proper fig6Clique fig6Clique_injective fig6Clique_inter

/-- Exact two-section maximum degree of Figure 6: `Δ([H]₂) = 16`, attained at `0`. -/
theorem fig6Hypergraph_twoSectionMaxDegree :
    fig6Hypergraph.twoSectionMaxDegree = 16 ∧
      fig6Hypergraph.twoSectionDegree 0 = fig6Hypergraph.twoSectionMaxDegree := by
  have hV : V(fig6Hypergraph).Finite := Set.toFinite _
  have hts0 : fig6Hypergraph.twoSectionDegree 0 = 16 := by
    rw [fig6Hypergraph,
      mkFinHypergraph_twoSectionDegree_eq fig6Edge_injective fig6Hypergraph_isLinear]
    decide
  have hts_le : ∀ u : Fin 31, fig6Hypergraph.twoSectionDegree u ≤ 16 := fun u ↦ by
    rw [fig6Hypergraph,
      mkFinHypergraph_twoSectionDegree_eq fig6Edge_injective fig6Hypergraph_isLinear]
    revert u; decide
  have hmax : fig6Hypergraph.twoSectionMaxDegree = 16 := by
    refine le_antisymm ?_ (le_trans (le_of_eq hts0.symm)
      (fig6Hypergraph.twoSectionDegree_le_twoSectionMaxDegree hV 0))
    rw [twoSectionMaxDegree_def]; refine csSup_le' ?_; rintro _ ⟨u, _, rfl⟩; exact hts_le u
  exact ⟨hmax, by rw [hts0, hmax]⟩

private lemma fig6_incRel_iff (u v : Fin 31) :
    IncRel fig6Hypergraph u v ↔ ∀ i : Fin 13, u ∈ fig6Edge i ↔ v ∈ fig6Edge i := by
  rw [incRel_iff]
  constructor
  · intro h i
    constructor <;> intro hu
    · have hmem : (fig6Edge i : Set (Fin 31)) ∈ fig6Hypergraph.incEdges v := by
        rw [← h]; exact ⟨⟨i, rfl⟩, Finset.mem_coe.mpr hu⟩
      exact Finset.mem_coe.mp hmem.2
    · have hmem : (fig6Edge i : Set (Fin 31)) ∈ fig6Hypergraph.incEdges u := by
        rw [h]; exact ⟨⟨i, rfl⟩, Finset.mem_coe.mpr hu⟩
      exact Finset.mem_coe.mp hmem.2
  · intro h
    ext e
    simp only [mem_incEdges_iff, fig6Hypergraph, mkFinHypergraph_edgeSet, Set.mem_range]
    constructor <;> rintro ⟨⟨i, rfl⟩, hi⟩
    · exact ⟨⟨i, rfl⟩, Finset.mem_coe.mpr ((h i).mp (Finset.mem_coe.mp hi))⟩
    · exact ⟨⟨i, rfl⟩, Finset.mem_coe.mpr ((h i).mpr (Finset.mem_coe.mp hi))⟩

private def fig6IncClass : Fin 31 → Fin 20
  | 0 => 0
  | 1 => 1 | 2 => 1 | 3 => 1 | 4 => 1
  | 5 => 2 | 6 => 2 | 7 => 2 | 8 => 2
  | 9 => 3 | 10 => 3 | 11 => 3 | 12 => 3
  | 13 => 4 | 14 => 4 | 15 => 4
  | 16 => 5 | 17 => 6 | 18 => 7 | 19 => 8 | 20 => 9
  | 21 => 10 | 22 => 11 | 23 => 12 | 24 => 13 | 25 => 14
  | 26 => 15 | 27 => 16 | 28 => 17 | 29 => 18 | _ => 19

private def fig6IncRep : Fin 20 → Fin 31
  | 0 => 0 | 1 => 1 | 2 => 5 | 3 => 9 | 4 => 13
  | 5 => 16 | 6 => 17 | 7 => 18 | 8 => 19 | 9 => 20
  | 10 => 21 | 11 => 22 | 12 => 23 | 13 => 24 | 14 => 25
  | 15 => 26 | 16 => 27 | 17 => 28 | 18 => 29 | _ => 30

/-- Exact cardinality of $V/\!\sim$ in Figure 7 (`Figure7.png`): `20` incidence equivalence
classes. -/
theorem fig6Hypergraph_incQuot_card : Nat.card (IncQuot fig6Hypergraph) = 20 := by
  have hclass : ∀ u v : Fin 31, (∀ i : Fin 13, u ∈ fig6Edge i ↔ v ∈ fig6Edge i) →
      fig6IncClass u = fig6IncClass v := by decide
  have hrep : ∀ u : Fin 31, ∀ i : Fin 13,
      fig6IncRep (fig6IncClass u) ∈ fig6Edge i ↔ u ∈ fig6Edge i := by decide
  have hleft : ∀ a : Fin 20, fig6IncClass (fig6IncRep a) = a := by decide
  let e : IncQuot fig6Hypergraph ≃ Fin 20 :=
    { toFun := Quotient.lift fig6IncClass fun u v h ↦ hclass u v ((fig6_incRel_iff u v).mp h)
      invFun := fun a ↦ ⟦fig6IncRep a⟧
      left_inv := Quotient.ind fun u ↦ Quotient.sound ((fig6_incRel_iff _ _).mpr (hrep u))
      right_inv := hleft }
  rw [Nat.card_congr e, Nat.card_fin]

private lemma fig6_cStar_zero :
    cStar fig6Hypergraph fig6Color 0 = ({0, 1, 2, 3} : Set (Fin 7)) := by
  change cStar (mkFinHypergraph fig6Edge)
      (fig6ColorIdx ∘ (mkFinEdgeEquiv fig6Edge fig6Edge_injective).symm) 0 =
    ({0, 1, 2, 3} : Set (Fin 7))
  ext col
  rw [mem_cStar_mkFinHypergraph_iff]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  revert col; decide

private def fig6ThetaRep : Fin 12 → Fin 31
  | 0 => 18 | 1 => 19 | 2 => 20 | 3 => 21
  | 4 => 22 | 5 => 24 | 6 => 25 | 7 => 26
  | 8 => 27 | 9 => 28 | 10 => 29 | 11 => 30

private def fig6ThetaClass : Fin 31 → Fin 12
  | 18 => 0 | 19 => 1 | 20 => 2 | 21 => 3
  | 22 => 4 | 24 => 5 | 25 => 6 | 26 => 7
  | 27 => 8 | 28 => 9 | 29 => 10 | 30 => 11
  | _ => 0

private lemma fig6ThetaRep_omega (a : Fin 12) :
    (⟦fig6ThetaRep a⟧ : IncQuot fig6Hypergraph) ∈ omegaSet fig6Hypergraph fig6Color 0 := by
  rw [mem_omegaSet_iff, cStarQuot_mk, cStarQuot_mk, fig6_cStar_zero]
  change ∃ col : Fin 7, col ∈ cStar (mkFinHypergraph fig6Edge)
      (fig6ColorIdx ∘ (mkFinEdgeEquiv fig6Edge fig6Edge_injective).symm) (fig6ThetaRep a) ∧
      col ∉ ({0, 1, 2, 3} : Set (Fin 7))
  simp_rw [mem_cStar_mkFinHypergraph_iff]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  revert a; decide

private noncomputable def fig6ThetaEquiv : ThetaQuot fig6Hypergraph fig6Color 0 ≃ Fin 12 := by
  let fwd : Fin 12 → ThetaQuot fig6Hypergraph fig6Color 0 := fun a ↦
    ⟦⟨⟦fig6ThetaRep a⟧, fig6ThetaRep_omega a⟩⟧
  have hbij : Function.Bijective fwd := by
    refine ⟨?_, ?_⟩
    · intro a b hEq
      have hset : cStar fig6Hypergraph fig6Color (fig6ThetaRep a) =
          cStar fig6Hypergraph fig6Color (fig6ThetaRep b) := by
        simpa [fwd] using congrArg (cStarTheta fig6Hypergraph fig6Color 0) hEq
      have hiff : ∀ col : Fin 7,
          (∃ i : Fin 13, fig6ThetaRep a ∈ fig6Edge i ∧ fig6ColorIdx i = col) ↔
            (∃ i : Fin 13, fig6ThetaRep b ∈ fig6Edge i ∧ fig6ColorIdx i = col) := fun col ↦ by
        have hmem := Set.ext_iff.mp hset col
        change col ∈ cStar (mkFinHypergraph fig6Edge)
            (fig6ColorIdx ∘ (mkFinEdgeEquiv fig6Edge fig6Edge_injective).symm)
            (fig6ThetaRep a) ↔
          col ∈ cStar (mkFinHypergraph fig6Edge)
            (fig6ColorIdx ∘ (mkFinEdgeEquiv fig6Edge fig6Edge_injective).symm)
            (fig6ThetaRep b) at hmem
        simp only [mem_cStar_mkFinHypergraph_iff] at hmem
        exact hmem
      exact (by decide : ∀ x y : Fin 12,
        (∀ col : Fin 7, (∃ i : Fin 13, fig6ThetaRep x ∈ fig6Edge i ∧ fig6ColorIdx i = col) ↔
          (∃ i : Fin 13, fig6ThetaRep y ∈ fig6Edge i ∧ fig6ColorIdx i = col)) →
        x = y) a b hiff
    · refine Quotient.ind fun ⟨q, hq⟩ ↦ ?_
      obtain ⟨u, rfl⟩ := Quotient.exists_rep q
      have hmem_om : ∃ col : Fin 7,
          (∃ i : Fin 13, u ∈ fig6Edge i ∧ fig6ColorIdx i = col) ∧
            col ∉ ({0, 1, 2, 3} : Set (Fin 7)) := by
        rw [mem_omegaSet_iff, cStarQuot_mk, cStarQuot_mk, fig6_cStar_zero] at hq
        rcases hq with ⟨col, hcu, hnot⟩
        change col ∈ cStar (mkFinHypergraph fig6Edge)
            (fig6ColorIdx ∘ (mkFinEdgeEquiv fig6Edge fig6Edge_injective).symm) u at hcu
        rw [mem_cStar_mkFinHypergraph_iff] at hcu
        exact ⟨col, hcu, hnot⟩
      have hu_match : ∀ col : Fin 7,
          (∃ i : Fin 13, fig6ThetaRep (fig6ThetaClass u) ∈ fig6Edge i ∧ fig6ColorIdx i = col) ↔
            (∃ i : Fin 13, u ∈ fig6Edge i ∧ fig6ColorIdx i = col) := by
        have hall : ∀ w : Fin 31,
            (∃ col : Fin 7, (∃ i : Fin 13, w ∈ fig6Edge i ∧ fig6ColorIdx i = col) ∧
              col ∉ ({0, 1, 2, 3} : Set (Fin 7))) →
            ∀ col : Fin 7,
              (∃ i : Fin 13, fig6ThetaRep (fig6ThetaClass w) ∈ fig6Edge i ∧
                fig6ColorIdx i = col) ↔
              (∃ i : Fin 13, w ∈ fig6Edge i ∧ fig6ColorIdx i = col) := by
          intro w hw
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
          revert w hw; decide
        exact hall u hmem_om
      refine ⟨fig6ThetaClass u, cStarTheta_injective fig6Hypergraph fig6Color 0 ?_⟩
      ext col
      simp only [fwd, cStarTheta_mk, cStarQuot_mk]
      change col ∈ cStar (mkFinHypergraph fig6Edge)
          (fig6ColorIdx ∘ (mkFinEdgeEquiv fig6Edge fig6Edge_injective).symm)
          (fig6ThetaRep (fig6ThetaClass u)) ↔
        col ∈ cStar (mkFinHypergraph fig6Edge)
          (fig6ColorIdx ∘ (mkFinEdgeEquiv fig6Edge fig6Edge_injective).symm) u
      simp only [mem_cStar_mkFinHypergraph_iff]
      exact hu_match col
  exact (Equiv.ofBijective fwd hbij).symm

/-- Exact structure of $\Omega/\theta$, $\Gamma_5$, $\Gamma_6$, $\Gamma_7$, $H^*_{\Gamma_5}$,
and $V(H_\Gamma)$ in Figures 8--10 (`Figure8.png`--`Figure10.png`):
- `Nat.card (ThetaQuot fig6Hypergraph fig6Color 0) = 12`;
- `(gammaSet fig6Hypergraph fig6Color 0 4).ncard = 3`,
  `(gammaSet fig6Hypergraph fig6Color 0 5).ncard = 2`,
  `(gammaSet fig6Hypergraph fig6Color 0 6).ncard = 2`;
- `V(derivedColorHypergraph fig6Hypergraph fig6Color 0 4) = Set.univ` (all 7 colors);
- `E(derivedColorHypergraph fig6Hypergraph fig6Color 0 4)` has the 3 edges
  `{0, 1, 2, 3, 4, 5}`, `{4, 6}`, and `{4, 5, 6}` (paper `{1..6}`, `{5, 7}`, `{5, 6, 7}`);
- `V(derivedHellyHypergraph fig6Hypergraph fig6Color 0).ncard = 3` (the 3 classes
  `(1,2,3,4,5,6)`, `(5,7)`, `(6,5,7)` in `Figure9.png`). -/
theorem fig6_theta_gamma_and_derivedColor :
    Nat.card (ThetaQuot fig6Hypergraph fig6Color 0) = 12 ∧
      (gammaSet fig6Hypergraph fig6Color 0 4).ncard = 3 ∧
      (gammaSet fig6Hypergraph fig6Color 0 5).ncard = 2 ∧
      (gammaSet fig6Hypergraph fig6Color 0 6).ncard = 2 ∧
      V(derivedColorHypergraph fig6Hypergraph fig6Color 0 4) = Set.univ ∧
      E(derivedColorHypergraph fig6Hypergraph fig6Color 0 4) =
        ({({0, 1, 2, 3, 4, 5} : Set (Fin 7)), ({4, 6} : Set (Fin 7)),
          ({4, 5, 6} : Set (Fin 7))} : Set (Set (Fin 7))) ∧
      V(derivedHellyHypergraph fig6Hypergraph fig6Color 0).ncard = 3 := by
  have hcardTheta : Nat.card (ThetaQuot fig6Hypergraph fig6Color 0) = 12 := by
    rw [Nat.card_congr fig6ThetaEquiv, Nat.card_fin]
  let z19 : ThetaQuot fig6Hypergraph fig6Color 0 := ⟦⟨⟦19⟧, fig6ThetaRep_omega 1⟩⟧
  let z27 : ThetaQuot fig6Hypergraph fig6Color 0 := ⟦⟨⟦27⟧, fig6ThetaRep_omega 8⟩⟧
  let z30 : ThetaQuot fig6Hypergraph fig6Color 0 := ⟦⟨⟦30⟧, fig6ThetaRep_omega 11⟩⟧
  have hc19 : cStarTheta fig6Hypergraph fig6Color 0 z19 = ({0, 1, 2, 3, 4, 5} : Set (Fin 7)) := by
    rw [cStarTheta_mk, cStarQuot_mk]
    change cStar (mkFinHypergraph fig6Edge)
        (fig6ColorIdx ∘ (mkFinEdgeEquiv fig6Edge fig6Edge_injective).symm) 19 =
      ({0, 1, 2, 3, 4, 5} : Set (Fin 7))
    ext col; rw [mem_cStar_mkFinHypergraph_iff]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; revert col; decide
  have hc27 : cStarTheta fig6Hypergraph fig6Color 0 z27 = ({4, 6} : Set (Fin 7)) := by
    rw [cStarTheta_mk, cStarQuot_mk]
    change cStar (mkFinHypergraph fig6Edge)
        (fig6ColorIdx ∘ (mkFinEdgeEquiv fig6Edge fig6Edge_injective).symm) 27 =
      ({4, 6} : Set (Fin 7))
    ext col; rw [mem_cStar_mkFinHypergraph_iff]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; revert col; decide
  have hc30 : cStarTheta fig6Hypergraph fig6Color 0 z30 = ({4, 5, 6} : Set (Fin 7)) := by
    rw [cStarTheta_mk, cStarQuot_mk]
    change cStar (mkFinHypergraph fig6Edge)
        (fig6ColorIdx ∘ (mkFinEdgeEquiv fig6Edge fig6Edge_injective).symm) 30 =
      ({4, 5, 6} : Set (Fin 7))
    ext col; rw [mem_cStar_mkFinHypergraph_iff]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; revert col; decide
  have h19_27 : z19 ≠ z27 := fun h ↦ by
    have hset := congrArg (cStarTheta fig6Hypergraph fig6Color 0) h
    rw [hc19, hc27] at hset
    have : (0 : Fin 7) ∈ ({4, 6} : Set (Fin 7)) := hset ▸ Set.mem_insert 0 _
    revert this; decide
  have h19_30 : z19 ≠ z30 := fun h ↦ by
    have hset := congrArg (cStarTheta fig6Hypergraph fig6Color 0) h
    rw [hc19, hc30] at hset
    have : (0 : Fin 7) ∈ ({4, 5, 6} : Set (Fin 7)) := hset ▸ Set.mem_insert 0 _
    revert this; decide
  have h27_30 : z27 ≠ z30 := fun h ↦ by
    have hset := congrArg (cStarTheta fig6Hypergraph fig6Color 0) h
    rw [hc27, hc30] at hset
    have : (5 : Fin 7) ∈ ({4, 6} : Set (Fin 7)) := hset.symm ▸ by decide
    revert this; decide
  have hmem_z : ∀ (c₀ : Fin 7) (u : Fin 31) (z : ThetaQuot fig6Hypergraph fig6Color 0),
      z ∈ gammaSet fig6Hypergraph fig6Color 0 c₀ →
      ∀ (P : Fin 31 → Prop) [DecidablePred P],
      (∀ w : Fin 31, (∃ i : Fin 13, w ∈ fig6Edge i ∧ fig6ColorIdx i = c₀) →
        (∃ col : Fin 7, col ∉ ({0, 1, 2, 3} : Set (Fin 7)) ∧ col ≠ c₀ ∧
          ∃ i : Fin 13, w ∈ fig6Edge i ∧ fig6ColorIdx i = col) → P w) →
      (∃ w : Fin 31, P w ∧
        (∀ col : Fin 7, col ∈ cStarTheta fig6Hypergraph fig6Color 0 z ↔
          ∃ i : Fin 13, w ∈ fig6Edge i ∧ fig6ColorIdx i = col)) := by
    intro c₀ _ z hz P _ hP
    obtain ⟨cᵢ, hcᵢ_not, hcᵢ_ne, hsub⟩ := mem_gammaSet_iff.mp hz
    rw [cStarQuot_mk, fig6_cStar_zero] at hcᵢ_not
    have hc₀ := hsub (Set.mem_insert c₀ _)
    have hci := hsub (Set.mem_insert_of_mem c₀ (Set.mem_singleton cᵢ))
    revert hc₀ hci
    refine Quotient.inductionOn z fun ⟨q, _⟩ hc₀ hci ↦ ?_
    obtain ⟨w, rfl⟩ := Quotient.exists_rep q
    rw [cStarTheta_mk, cStarQuot_mk] at hc₀ hci
    change c₀ ∈ cStar (mkFinHypergraph fig6Edge)
        (fig6ColorIdx ∘ (mkFinEdgeEquiv fig6Edge fig6Edge_injective).symm) w at hc₀
    change cᵢ ∈ cStar (mkFinHypergraph fig6Edge)
        (fig6ColorIdx ∘ (mkFinEdgeEquiv fig6Edge fig6Edge_injective).symm) w at hci
    rw [mem_cStar_mkFinHypergraph_iff] at hc₀ hci
    refine ⟨w, hP w hc₀ ⟨cᵢ, hcᵢ_not, hcᵢ_ne, hci⟩, fun col ↦ ?_⟩
    rw [cStarTheta_mk, cStarQuot_mk]
    change col ∈ cStar (mkFinHypergraph fig6Edge)
        (fig6ColorIdx ∘ (mkFinEdgeEquiv fig6Edge fig6Edge_injective).symm) w ↔ _
    exact mem_cStar_mkFinHypergraph_iff fig6Edge_injective fig6ColorIdx w col
  have hz19_eq : ∀ z : ThetaQuot fig6Hypergraph fig6Color 0,
      (∀ col : Fin 7, col ∈ cStarTheta fig6Hypergraph fig6Color 0 z ↔
        ∃ i : Fin 13, 19 ∈ fig6Edge i ∧ fig6ColorIdx i = col) → z = z19 := fun z hz ↦ by
    apply cStarTheta_injective fig6Hypergraph fig6Color 0
    rw [hc19]; ext col; rw [hz col]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; revert col; decide
  have hz27_eq : ∀ z : ThetaQuot fig6Hypergraph fig6Color 0,
      (∀ col : Fin 7, col ∈ cStarTheta fig6Hypergraph fig6Color 0 z ↔
        ∃ i : Fin 13, 27 ∈ fig6Edge i ∧ fig6ColorIdx i = col) → z = z27 := fun z hz ↦ by
    apply cStarTheta_injective fig6Hypergraph fig6Color 0
    rw [hc27]; ext col; rw [hz col]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; revert col; decide
  have hz30_eq : ∀ z : ThetaQuot fig6Hypergraph fig6Color 0,
      (∀ col : Fin 7, col ∈ cStarTheta fig6Hypergraph fig6Color 0 z ↔
        ∃ i : Fin 13, 30 ∈ fig6Edge i ∧ fig6ColorIdx i = col) → z = z30 := fun z hz ↦ by
    apply cStarTheta_injective fig6Hypergraph fig6Color 0
    rw [hc30]; ext col; rw [hz col]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; revert col; decide
  have hG4 : gammaSet fig6Hypergraph fig6Color 0 4 = {z19, z27, z30} := by
    ext z; constructor
    · intro hz
      obtain ⟨w, hw, hset⟩ := hmem_z 4 19 z hz (fun w ↦ w = 19 ∨ w = 27 ∨ w = 30) (by
        intro w hw₁ hw₂
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw₂
        revert w hw₁ hw₂; decide)
      rcases hw with rfl | rfl | rfl
      · exact Or.inl (hz19_eq z hset)
      · exact Or.inr (Or.inl (hz27_eq z hset))
      · exact Or.inr (Or.inr (hz30_eq z hset))
    · rintro (rfl | rfl | rfl)
      · exact ⟨5, by rw [cStarQuot_mk, fig6_cStar_zero]; decide, by decide,
          by rw [hc19]; rintro col (rfl | rfl) <;> decide⟩
      · exact ⟨6, by rw [cStarQuot_mk, fig6_cStar_zero]; decide, by decide, by rw [hc27]⟩
      · exact ⟨5, by rw [cStarQuot_mk, fig6_cStar_zero]; decide, by decide,
          by rw [hc30]; rintro col (rfl | rfl) <;> decide⟩
  have hG5 : gammaSet fig6Hypergraph fig6Color 0 5 = {z19, z30} := by
    ext z; constructor
    · intro hz
      obtain ⟨w, hw, hset⟩ := hmem_z 5 19 z hz (fun w ↦ w = 19 ∨ w = 30) (by
        intro w hw₁ hw₂
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw₂
        revert w hw₁ hw₂; decide)
      rcases hw with rfl | rfl
      · exact Or.inl (hz19_eq z hset)
      · exact Or.inr (hz30_eq z hset)
    · rintro (rfl | rfl)
      · exact ⟨4, by rw [cStarQuot_mk, fig6_cStar_zero]; decide, by decide,
          by rw [hc19]; rintro col (rfl | rfl) <;> decide⟩
      · exact ⟨4, by rw [cStarQuot_mk, fig6_cStar_zero]; decide, by decide,
          by rw [hc30]; rintro col (rfl | rfl) <;> decide⟩
  have hG6 : gammaSet fig6Hypergraph fig6Color 0 6 = {z27, z30} := by
    ext z; constructor
    · intro hz
      obtain ⟨w, hw, hset⟩ := hmem_z 6 27 z hz (fun w ↦ w = 27 ∨ w = 30) (by
        intro w hw₁ hw₂
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw₂
        revert w hw₁ hw₂; decide)
      rcases hw with rfl | rfl
      · exact Or.inl (hz27_eq z hset)
      · exact Or.inr (hz30_eq z hset)
    · rintro (rfl | rfl)
      · exact ⟨4, by rw [cStarQuot_mk, fig6_cStar_zero]; decide, by decide,
          by rw [hc27]; rintro col (rfl | rfl) <;> decide⟩
      · exact ⟨4, by rw [cStarQuot_mk, fig6_cStar_zero]; decide, by decide,
          by rw [hc30]; rintro col (rfl | rfl) <;> decide⟩
  have hnc4 : (gammaSet fig6Hypergraph fig6Color 0 4).ncard = 3 := by
    rw [hG4, Set.ncard_insert_of_notMem (by simp [h19_27, h19_30]), Set.ncard_pair h27_30]
  have hnc5 : (gammaSet fig6Hypergraph fig6Color 0 5).ncard = 2 := by
    rw [hG5, Set.ncard_pair h19_30]
  have hnc6 : (gammaSet fig6Hypergraph fig6Color 0 6).ncard = 2 := by
    rw [hG6, Set.ncard_pair h27_30]
  have hE5 : E(derivedColorHypergraph fig6Hypergraph fig6Color 0 4) =
      ({({0, 1, 2, 3, 4, 5} : Set (Fin 7)), ({4, 6} : Set (Fin 7)),
        ({4, 5, 6} : Set (Fin 7))} : Set (Set (Fin 7))) := by
    rw [derivedColorHypergraph_edgeSet, hG4, Set.image_insert_eq, Set.image_pair, hc19, hc27, hc30]
  have hV5 : V(derivedColorHypergraph fig6Hypergraph fig6Color 0 4) = Set.univ := by
    rw [derivedColorHypergraph_vertexSet, hG4]
    ext col
    simp only [Set.mem_iUnion, Set.mem_insert_iff, Set.mem_singleton_iff, exists_prop, Set.mem_univ,
      iff_true]
    fin_cases col
    · exact ⟨z19, Or.inl rfl, by rw [hc19]; decide⟩
    · exact ⟨z19, Or.inl rfl, by rw [hc19]; decide⟩
    · exact ⟨z19, Or.inl rfl, by rw [hc19]; decide⟩
    · exact ⟨z19, Or.inl rfl, by rw [hc19]; decide⟩
    · exact ⟨z19, Or.inl rfl, by rw [hc19]; decide⟩
    · exact ⟨z19, Or.inl rfl, by rw [hc19]; decide⟩
    · exact ⟨z30, Or.inr (Or.inr rfl), by rw [hc30]; decide⟩
  have hV_H : V(derivedHellyHypergraph fig6Hypergraph fig6Color 0) = {z19, z27, z30} := by
    rw [derivedHellyHypergraph_vertexSet]
    ext z
    simp only [Set.mem_iUnion, Set.mem_sdiff, Set.mem_univ, true_and, cStarQuot_mk,
      fig6_cStar_zero, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨col, hnot, hmem⟩
      fin_cases col
      · simp at hnot
      · simp at hnot
      · simp at hnot
      · simp at hnot
      · change z ∈ gammaSet fig6Hypergraph fig6Color 0 4 at hmem
        rw [hG4] at hmem; simpa using hmem
      · change z ∈ gammaSet fig6Hypergraph fig6Color 0 5 at hmem
        rw [hG5] at hmem; rcases hmem with rfl | rfl <;> simp
      · change z ∈ gammaSet fig6Hypergraph fig6Color 0 6 at hmem
        rw [hG6] at hmem; rcases hmem with rfl | rfl <;> simp
    · rintro (rfl | rfl | rfl)
      · exact ⟨4, by decide, by rw [hG4]; simp⟩
      · exact ⟨4, by decide, by rw [hG4]; simp⟩
      · exact ⟨4, by decide, by rw [hG4]; simp⟩
  have hncV_H : V(derivedHellyHypergraph fig6Hypergraph fig6Color 0).ncard = 3 := by
    rw [hV_H, Set.ncard_insert_of_notMem (by simp [h19_27, h19_30]), Set.ncard_pair h27_30]
  exact ⟨hcardTheta, hnc4, hnc5, hnc6, hV5, hE5, hncV_H⟩

/-- **Section 5 Helly Example (`\label{fig6}`--`\label{fig10}`, `main.tex` lines 524--564).**
On `fig6Hypergraph` with minimal proper 7-coloring `fig6Color`, vertex `30` (`(6,5,7)`) covers all
three missing colors `{4, 5, 6}` outside `cStarQuot fig6Hypergraph fig6Color ⟦0⟧`. Hence
`(derivedHellyHypergraph fig6Hypergraph fig6Color 0).IsHelly` holds and Theorem 2.1
(`chromaticIndex_le_twoSectionMaxDegree_add_one_of_isHelly_derivedHelly`) gives
`fig6Hypergraph.chromaticIndex ≤ fig6Hypergraph.twoSectionMaxDegree + 1` (`7 ≤ 16 + 1`). -/
theorem example2_helly_figures6_to_10_witness :
    fig6Hypergraph.IsLinear ∧
      fig6Hypergraph.IsLoopless ∧
      fig6Hypergraph.minRank = 3 ∧
      fig6Hypergraph.chromaticIndex = 7 ∧
      IsMinimalProperEdgeColoring fig6Hypergraph fig6Color ∧
      fig6Hypergraph.twoSectionMaxDegree = 16 ∧
      fig6Hypergraph.twoSectionDegree 0 = fig6Hypergraph.twoSectionMaxDegree ∧
      Nat.card (IncQuot fig6Hypergraph) = 20 ∧
      Nat.card (ThetaQuot fig6Hypergraph fig6Color 0) = 12 ∧
      Set.univ \ cStarQuot fig6Hypergraph fig6Color ⟦0⟧ ⊆ cStar fig6Hypergraph fig6Color 30 ∧
      (derivedHellyHypergraph fig6Hypergraph fig6Color 0).IsHelly ∧
      fig6Hypergraph.chromaticIndex ≤ fig6Hypergraph.twoSectionMaxDegree + 1 := by
  obtain ⟨hχ, hmin⟩ := fig6Hypergraph_chromaticIndex_and_minimal
  obtain ⟨htsMax, hts0⟩ := fig6Hypergraph_twoSectionMaxDegree
  obtain ⟨hTheta, _, _, _, _, _, _⟩ := fig6_theta_gamma_and_derivedColor
  have hc30 : Set.univ \ cStarQuot fig6Hypergraph fig6Color ⟦0⟧ ⊆
      cStar fig6Hypergraph fig6Color 30 := by
    intro col hcol
    rw [cStarQuot_mk, fig6_cStar_zero] at hcol
    change col ∈ cStar (mkFinHypergraph fig6Edge)
        (fig6ColorIdx ∘ (mkFinEdgeEquiv fig6Edge fig6Edge_injective).symm) 30
    rw [mem_cStar_mkFinHypergraph_iff]
    have hnot := hcol.2
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hnot
    revert col hnot; decide
  have hcard2 : 2 ≤ (Set.univ \ cStarQuot fig6Hypergraph fig6Color ⟦0⟧).ncard := by
    have hsub : ({4, 5} : Set (Fin 7)) ⊆ Set.univ \ cStarQuot fig6Hypergraph fig6Color ⟦0⟧ := by
      rintro col (rfl | rfl) <;> (refine ⟨trivial, ?_⟩; rw [cStarQuot_mk, fig6_cStar_zero]; decide)
    have h2 : ({4, 5} : Set (Fin 7)).ncard = 2 := Set.ncard_pair (by decide)
    exact h2 ▸ Set.ncard_le_ncard hsub (Set.toFinite _)
  have hHelly : (derivedHellyHypergraph fig6Hypergraph fig6Color 0).IsHelly :=
    isHelly_derivedHellyHypergraph_of_subset_cStar hcard2 ⟨30, hc30⟩
  exact ⟨fig6Hypergraph_isLinear, fig6Hypergraph_isLoopless, fig6Hypergraph_minRank, hχ, hmin,
    htsMax, hts0, fig6Hypergraph_incQuot_card, hTheta, hc30, hHelly,
    chromaticIndex_le_twoSectionMaxDegree_add_one_of_isHelly_derivedHelly
      fig6Hypergraph_isLinear fig6Hypergraph_isLoopless fig6Hypergraph_minRank.ge hmin hHelly⟩

end HellyExample

/-! ### 2. Joint Intended-Domain Witnesses for Corollary 4.14 and Corollary 2.2 -/

section CorollaryWitnesses

/-- The 9 hyperedges of `cor414Hypergraph` on `Fin 11`: the 7 lines of the Fano plane on `Fin 7`
together with `{1, 7, 8}` and `{1, 9, 10}`. -/
@[expose] def cor414Edge : Fin 9 → Finset (Fin 11)
  | 0 => {0, 1, 3}
  | 1 => {1, 2, 4}
  | 2 => {2, 3, 5}
  | 3 => {3, 4, 6}
  | 4 => {4, 5, 0}
  | 5 => {5, 6, 1}
  | 6 => {6, 0, 2}
  | 7 => {1, 7, 8}
  | 8 => {1, 9, 10}

/-- Proper 7-coloring index map on `cor414Edge`. -/
@[expose] def cor414ColorIdx : Fin 9 → Fin 7
  | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 3 | 4 => 4
  | 5 => 5 | 6 => 6 | 7 => 3 | 8 => 2

theorem cor414Edge_injective : Function.Injective cor414Edge := by decide
private lemma cor414Edge_uniform : ∀ i : Fin 9, (cor414Edge i).card = 3 := by decide
private lemma cor414Edge_linear :
    ∀ i j : Fin 9, i ≠ j → (cor414Edge i ∩ cor414Edge j).card ≤ 1 := by decide
private lemma cor414ColorIdx_proper :
    ∀ i j : Fin 9, i ≠ j → ¬ Disjoint (cor414Edge i) (cor414Edge j) →
      cor414ColorIdx i ≠ cor414ColorIdx j := by decide
private def cor414FanoClique : Fin 7 → Fin 9 := Fin.castLE (by omega)
private lemma cor414FanoClique_injective : Function.Injective cor414FanoClique := by decide
private lemma cor414FanoClique_inter :
    ∀ a b : Fin 7, a ≠ b →
      ¬ Disjoint (cor414Edge (cor414FanoClique a)) (cor414Edge (cor414FanoClique b)) := by decide

/-- 9-edge 3-uniform linear loopless hypergraph on `Fin 11` witnessing Corollary 4.14. -/
@[expose] def cor414Hypergraph : Hypergraph (Fin 11) := mkFinHypergraph cor414Edge

/-- Minimal proper 7-coloring of `cor414Hypergraph`. -/
@[expose] noncomputable def cor414Color : E(cor414Hypergraph) → Fin 7 :=
  cor414ColorIdx ∘ (mkFinEdgeEquiv cor414Edge cor414Edge_injective).symm

/-- **Joint intended-domain witness for Corollary 4.14.** At the maximum two-section degree
vertex `1` (`twoSectionDegree 1 = 10`) and missing color `4`, `(gammaSet ... 1 4).ncard = 1`
satisfies `1 + 1 ≤ 3 - 1`, jointly inhabiting `chromaticIndex_add_ncard_gamma_le` and
`chromaticIndex_le_twoSectionMaxDegree_add_one_of_ncard_gamma_le`. -/
theorem cor414_witness :
    cor414Hypergraph.IsUniform 3 ∧
      cor414Hypergraph.IsLinear ∧
      cor414Hypergraph.IsLoopless ∧
      cor414Hypergraph.minRank = 3 ∧
      cor414Hypergraph.chromaticIndex = 7 ∧
      IsMinimalProperEdgeColoring cor414Hypergraph cor414Color ∧
      cor414Hypergraph.twoSectionMaxDegree = 10 ∧
      cor414Hypergraph.twoSectionDegree 1 = cor414Hypergraph.twoSectionMaxDegree ∧
      (4 : Fin 7) ∉ cStarQuot cor414Hypergraph cor414Color ⟦1⟧ ∧
      (gammaSet cor414Hypergraph cor414Color 1 4).ncard = 1 ∧
      (gammaSet cor414Hypergraph cor414Color 1 4).ncard + 1 ≤ cor414Hypergraph.minRank - 1 ∧
      cor414Hypergraph.chromaticIndex ≤ cor414Hypergraph.twoSectionMaxDegree + 1 := by
  have hV : V(cor414Hypergraph).Finite := Set.toFinite _
  have hunif : cor414Hypergraph.IsUniform 3 := mkFinHypergraph_isUniform cor414Edge_uniform
  have hlin : cor414Hypergraph.IsLinear := mkFinHypergraph_isLinear cor414Edge_linear
  have hloop : cor414Hypergraph.IsLoopless := hunif.isLoopless (by omega)
  obtain ⟨hχ, hmin⟩ := mkFinHypergraph_chromaticIndex_eq_and_isMinimal cor414Edge_injective
    cor414ColorIdx cor414ColorIdx_proper cor414FanoClique cor414FanoClique_injective
    cor414FanoClique_inter
  have hminRank : cor414Hypergraph.minRank = 3 :=
    hunif.minRank_eq ⟨(cor414Edge 0 : Set (Fin 11)), Set.mem_range_self 0⟩
  have hdeg1 : cor414Hypergraph.degree 1 = 5 := by
    rw [cor414Hypergraph, mkFinHypergraph_degree_eq cor414Edge_injective 1]; decide
  have hdeg_le : ∀ u : Fin 11, cor414Hypergraph.degree u ≤ 5 := fun u ↦ by
    rw [cor414Hypergraph, mkFinHypergraph_degree_eq cor414Edge_injective u]; revert u; decide
  have hmaxDeg : cor414Hypergraph.maxDegree = 5 := by
    refine le_antisymm ?_ (le_trans (le_of_eq hdeg1.symm)
      (cor414Hypergraph.degree_le_maxDegree hV
        (show (1 : Fin 11) ∈ V(cor414Hypergraph) from Set.mem_univ 1)))
    rw [maxDegree_def]; refine csSup_le' ?_; rintro _ ⟨u, _, rfl⟩; exact hdeg_le u
  have htsMax : cor414Hypergraph.twoSectionMaxDegree = 10 := by
    rw [hlin.twoSectionMaxDegree_eq_mul_maxDegree_of_isUniform hV hunif, hmaxDeg]
  have hts1 : cor414Hypergraph.twoSectionDegree 1 = cor414Hypergraph.twoSectionMaxDegree := by
    rw [hlin.twoSectionDegree_eq_mul_degree_of_isUniform hV hunif 1, hdeg1, htsMax]
  have hc1 : cStar cor414Hypergraph cor414Color 1 = ({0, 1, 2, 3, 5} : Set (Fin 7)) := by
    change cStar (mkFinHypergraph cor414Edge)
        (cor414ColorIdx ∘ (mkFinEdgeEquiv cor414Edge cor414Edge_injective).symm) 1 =
      ({0, 1, 2, 3, 5} : Set (Fin 7))
    ext col; rw [mem_cStar_mkFinHypergraph_iff]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; revert col; decide
  have hc0 : cStar cor414Hypergraph cor414Color 0 = ({0, 4, 6} : Set (Fin 7)) := by
    change cStar (mkFinHypergraph cor414Edge)
        (cor414ColorIdx ∘ (mkFinEdgeEquiv cor414Edge cor414Edge_injective).symm) 0 =
      ({0, 4, 6} : Set (Fin 7))
    ext col; rw [mem_cStar_mkFinHypergraph_iff]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; revert col; decide
  have hc4_not : (4 : Fin 7) ∉ cStarQuot cor414Hypergraph cor414Color ⟦1⟧ := by
    rw [cStarQuot_mk, hc1]; decide
  have h0_om : (⟦0⟧ : IncQuot cor414Hypergraph) ∈ omegaSet cor414Hypergraph cor414Color 1 :=
    ⟨4, by rw [cStarQuot_mk, hc0]; decide, hc4_not⟩
  let z₀ : ThetaQuot cor414Hypergraph cor414Color 1 := ⟦⟨⟦0⟧, h0_om⟩⟧
  have hz₀_mem : z₀ ∈ gammaSet cor414Hypergraph cor414Color 1 4 :=
    ⟨6, by rw [cStarQuot_mk, hc1]; decide, by decide, by
      rw [cStarTheta_mk, cStarQuot_mk, hc0]; rintro col (rfl | rfl) <;> decide⟩
  have hgamma_eq : gammaSet cor414Hypergraph cor414Color 1 4 = {z₀} := by
    ext z
    refine ⟨fun hz ↦ Set.mem_singleton_iff.mpr ?_, fun hz ↦ (Set.mem_singleton_iff.mp hz) ▸ hz₀_mem⟩
    apply cStarTheta_injective cor414Hypergraph cor414Color 1
    obtain ⟨cᵢ, hcᵢ_not, hcᵢ_ne, hsub⟩ := mem_gammaSet_iff.mp hz
    have h4_mem := hsub (Set.mem_insert 4 _)
    have hci_mem := hsub (Set.mem_insert_of_mem 4 (Set.mem_singleton cᵢ))
    revert h4_mem hci_mem
    refine Quotient.inductionOn z fun ⟨q, _⟩ h4_mem hci_mem ↦ ?_
    obtain ⟨u, rfl⟩ := Quotient.exists_rep q
    dsimp only [z₀]
    simp_rw [cStarTheta_mk, cStarQuot_mk]
    rw [hc0]
    rw [cStarTheta_mk, cStarQuot_mk] at h4_mem hci_mem
    rw [cStarQuot_mk, hc1] at hcᵢ_not
    change (4 : Fin 7) ∈ cStar (mkFinHypergraph cor414Edge)
        (cor414ColorIdx ∘ (mkFinEdgeEquiv cor414Edge cor414Edge_injective).symm) u at h4_mem
    change cᵢ ∈ cStar (mkFinHypergraph cor414Edge)
        (cor414ColorIdx ∘ (mkFinEdgeEquiv cor414Edge cor414Edge_injective).symm) u at hci_mem
    rw [mem_cStar_mkFinHypergraph_iff] at h4_mem hci_mem
    have hu0 : u = 0 := by
      have hcheck : ∀ w : Fin 11, (∃ i : Fin 9, w ∈ cor414Edge i ∧ cor414ColorIdx i = 4) →
          (∃ col : Fin 7, (∃ i : Fin 9, w ∈ cor414Edge i ∧ cor414ColorIdx i = col) ∧
            col ∉ ({0, 1, 2, 3, 5} : Set (Fin 7)) ∧ col ≠ 4) → w = 0 := by
        intro w hw₁ hw₂
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw₂
        revert w hw₁ hw₂; decide
      exact hcheck u h4_mem ⟨cᵢ, hci_mem, hcᵢ_not, hcᵢ_ne⟩
    subst hu0
    change cStar (mkFinHypergraph cor414Edge)
        (cor414ColorIdx ∘ (mkFinEdgeEquiv cor414Edge cor414Edge_injective).symm) 0 =
      ({0, 4, 6} : Set (Fin 7))
    ext col; rw [mem_cStar_mkFinHypergraph_iff]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; revert col; decide
  have hgamma_card : (gammaSet cor414Hypergraph cor414Color 1 4).ncard = 1 := by
    rw [hgamma_eq, Set.ncard_singleton]
  have hgamma_le : (gammaSet cor414Hypergraph cor414Color 1 4).ncard + 1 ≤
      cor414Hypergraph.minRank - 1 := by
    rw [hgamma_card, hminRank]
  exact ⟨hunif, hlin, hloop, hminRank, hχ, hmin, htsMax, hts1, hc4_not, hgamma_card, hgamma_le,
    chromaticIndex_le_twoSectionMaxDegree_add_one_of_ncard_gamma_le hlin hloop hmin
      ⟨4, hc4_not, hgamma_le⟩⟩

/-- The 9 star triples `{0, 2i+1, 2i+2}` of `ex3Hypergraph` on `Fin 19`. -/
@[expose] def ex3Edge (i : Fin 9) : Finset (Fin 19) :=
  {0, ⟨2 * i.1 + 1, by omega⟩, ⟨2 * i.1 + 2, by omega⟩}

/-- Injectivity of `ex3Edge`. -/
theorem ex3Edge_injective : Function.Injective ex3Edge := by decide
private lemma ex3Edge_uniform : ∀ i : Fin 9, (ex3Edge i).card = 3 := by decide
private lemma ex3Edge_linear : ∀ i j : Fin 9, i ≠ j → (ex3Edge i ∩ ex3Edge j).card ≤ 1 := by
  decide
private lemma ex3Edge_inter : ∀ i j : Fin 9, i ≠ j → ¬ Disjoint (ex3Edge i) (ex3Edge j) := by
  decide
private lemma ex3Color_proper :
    ∀ i j : Fin 9, i ≠ j → ¬ Disjoint (ex3Edge i) (ex3Edge j) → i ≠ j := fun _ _ h _ ↦ h

/-- The 9-edge 3-uniform linear loopless star hypergraph on `Fin 19`. -/
@[expose] def ex3Hypergraph : Hypergraph (Fin 19) := mkFinHypergraph ex3Edge

/-- The minimal proper 9-coloring of `ex3Hypergraph`. -/
@[expose] noncomputable def ex3Color : E(ex3Hypergraph) → Fin 9 :=
  id ∘ (mkFinEdgeEquiv ex3Edge ex3Edge_injective).symm

/-- **Joint intended-domain witness for Corollary 2.2.**
On the 3-uniform linear loopless hypergraph `ex3Hypergraph` (`3 ≤ 3`) with minimal proper
9-coloring `ex3Color`, at the non-isolated vertex `v = 1`, the 8 hyperedges `{1, …, 8}` form a
pairwise-intersecting family `ℱ` of cardinality `8 > 3^2 - 3 + 1 = 7` whose color image equals
`Set.univ \ cStarQuot ex3Hypergraph ex3Color ⟦1⟧`, jointly inhabiting
`chromaticIndex_le_twoSectionMaxDegree_add_one_of_clique_gt` and
`natCard_le_twoSectionMaxDegree_add_one_of_clique_gt`. -/
theorem example3_clique_witness :
    ex3Hypergraph.IsUniform 3 ∧
      ex3Hypergraph.IsLinear ∧
      ex3Hypergraph.IsLoopless ∧
      IsMinimalProperEdgeColoring ex3Hypergraph ex3Color ∧
      ex3Hypergraph.chromaticIndex = 9 ∧
      ∃ (v : Fin 19) (ℱ : Set E(ex3Hypergraph)),
        v ∈ V(ex3Hypergraph) ∧
        (∀ e₁ ∈ ℱ, ∀ e₂ ∈ ℱ, ((e₁ : Set (Fin 19)) ∩ (e₂ : Set (Fin 19))).Nonempty) ∧
        ex3Color '' ℱ = Set.univ \ cStarQuot ex3Hypergraph ex3Color ⟦v⟧ ∧
        3 ^ 2 - 3 + 1 < ℱ.ncard ∧
        ex3Hypergraph.chromaticIndex ≤ ex3Hypergraph.twoSectionMaxDegree + 1 := by
  have hunif : ex3Hypergraph.IsUniform 3 := mkFinHypergraph_isUniform ex3Edge_uniform
  have hlin : ex3Hypergraph.IsLinear := mkFinHypergraph_isLinear ex3Edge_linear
  have hloop : ex3Hypergraph.IsLoopless := hunif.isLoopless (by omega)
  obtain ⟨hχ, hmin⟩ := mkFinHypergraph_chromaticIndex_eq_and_isMinimal ex3Edge_injective id
    ex3Color_proper id Function.injective_id ex3Edge_inter
  let eEquiv : Fin 9 ≃ E(ex3Hypergraph) := mkFinEdgeEquiv ex3Edge ex3Edge_injective
  let ℱ : Set E(ex3Hypergraph) := eEquiv '' {i : Fin 9 | i ≠ 0}
  have h0_mem : ∀ k : Fin 9, (0 : Fin 19) ∈ (eEquiv k : Set (Fin 19)) := fun k ↦ by
    change (0 : Fin 19) ∈ (ex3Edge k : Set (Fin 19))
    simp [ex3Edge]
  have hclique : ∀ e₁ ∈ ℱ, ∀ e₂ ∈ ℱ,
      ((e₁ : Set (Fin 19)) ∩ (e₂ : Set (Fin 19))).Nonempty := by
    rintro _ ⟨i, _, rfl⟩ _ ⟨j, _, rfl⟩
    exact ⟨0, h0_mem i, h0_mem j⟩
  have hcStar1 : cStarQuot ex3Hypergraph ex3Color ⟦1⟧ = ({0} : Set (Fin 9)) := by
    rw [cStarQuot_mk]
    change cStar (mkFinHypergraph ex3Edge)
      (id ∘ (mkFinEdgeEquiv ex3Edge ex3Edge_injective).symm) 1 = ({0} : Set (Fin 9))
    ext col
    rw [mem_cStar_mkFinHypergraph_iff]
    simp only [id_eq, Set.mem_singleton_iff]
    revert col; decide
  have himg : ex3Color '' ℱ = Set.univ \ cStarQuot ex3Hypergraph ex3Color ⟦1⟧ := by
    rw [hcStar1]; ext col
    simp only [ℱ, Set.mem_image, Set.mem_sdiff, Set.mem_univ, Set.mem_singleton_iff, true_and]
    constructor
    · rintro ⟨_, ⟨i, hi, rfl⟩, rfl⟩
      change (id ∘ (mkFinEdgeEquiv ex3Edge ex3Edge_injective).symm)
        (mkFinEdgeEquiv ex3Edge ex3Edge_injective i) ≠ 0
      rw [Function.comp_apply, id_eq, Equiv.symm_apply_apply]; exact hi
    · intro hcol
      refine ⟨eEquiv col, ⟨col, hcol, rfl⟩, ?_⟩
      change (id ∘ (mkFinEdgeEquiv ex3Edge ex3Edge_injective).symm)
        (mkFinEdgeEquiv ex3Edge ex3Edge_injective col) = col
      rw [Function.comp_apply, id_eq, Equiv.symm_apply_apply]
  have hcard : 3 ^ 2 - 3 + 1 < ℱ.ncard := by
    have hset : ({i : Fin 9 | i ≠ 0} : Set (Fin 9)) = Set.univ \ {0} := by ext i; simp
    dsimp only [ℱ]
    rw [Set.ncard_image_of_injective _ eEquiv.injective, hset,
      Set.ncard_sdiff_singleton_of_mem (Set.mem_univ 0), Set.ncard_univ, Nat.card_fin]
    omega
  exact ⟨hunif, hlin, hloop, hmin, hχ, 1, ℱ, Set.mem_univ 1, hclique, himg, hcard,
    chromaticIndex_le_twoSectionMaxDegree_add_one_of_clique_gt hunif hlin (by omega) hmin
      hclique himg hcard⟩

end CorollaryWitnesses

end Papers.arxiv_2510_07494

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Béla Csaba, "On the Ramsey–Turán Problem
   for 4-Cliques", arXiv:2503.00644, https://arxiv.org/abs/2503.00644, DOI:
   https://doi.org/10.1137/23m1619794. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.ExtremalGraphTheory.RamseyTuran
public import Papers.arxiv_2503_00644.EdgeBound
public import Papers.arxiv_2503_00644.PartitionCore

import Mathlib.Data.Nat.Choose.Cast

/-!
# Quantitative and Asymptotic Ramsey–Turán Bounds for 4-Cliques

This module completes the formalization of Béla Csaba, *"On the Ramsey–Turán problem for
4-cliques"* (`arXiv:2503.00644`), wiring the Step 1–4 bipartition `(csabaPartA G, csabaPartB G)`
into Step 5, proving Csaba's single-exponential `K₄` Ramsey–Turán theorem, deriving both
Lüders–Reiher's constant-`γ` theorem and Szemerédi's qualitative `K₄` Ramsey–Turán theorem under
standard Lean axioms, and verifying joint satisfiability of the main hypotheses on a non-complete
cocktail-party graph:

1. **Step 5 specialized to `(csabaPartA G, csabaPartB G)`**: independence of `I_A ∪ L_A` and
   internal isolation of `I_A`, edge monotonicity and `K₄`-freeness of
   `csabaModifiedGraph G (csabaPartA G) (csabaPartB G)`, both repaired low-degree induced edge
   bounds, and the concluding edge-count upper bound
   `#G.edgeFinset ≤ n² / 8 + (α(G) n - α(G)²) / 2` in the minimum-degree regime.
2. **Main `K₄` Ramsey–Turán theorem** (`csaba_k4_ramsey_turan`,
   `not_cliqueFree_four_of_csaba_bound`): for `n ≥ csabaN` and `α = α(G) / n ≤ csabaGamma`, every
   `n`-vertex graph with `#G.edgeFinset > (n² + n) / 8 + (α - α²) n² / 2` contains a `K₄`, with
   corollaries for `SimpleGraph.ramseyTuranNumber 4 n s`,
   `SimpleGraph.subgraphRamseyTuranNumber n (completeGraph (Fin 4)) m`, and
   `SimpleGraph.ramseyTuranDensity 4 α`.
3. **Constant-`γ` and qualitative Ramsey–Turán theorems**: `luders_reiher_k4_ramsey_turan` and
   `szemeredi_k4_ramsey_turan`, proved unconditionally under standard Lean axioms as corollaries of
   `csaba_k4_ramsey_turan`.
4. **Intended-domain joint non-vacuity witness** (`csabaCocktailPartyGraph`,
   `csaba_k4_ramsey_turan_cocktailParty_witness`): a non-complete graph (`G.indepNum = 2`) on
   `2 * ⌈csabaN⌉₊` vertices jointly satisfying all hypotheses of the main theorem and the minimal
   dense subgraph reduction.

## Main declarations

- `Papers.arxiv_2503_00644.isIndepSet_induce_csabaPart_high_union_mid`,
  `Papers.arxiv_2503_00644.degreeIn_csabaPart_eq_zero_of_mem_csabaHighDegPart`,
  `Papers.arxiv_2503_00644.card_edgeFinset_le_and_cliqueFree_csabaModifiedGraph_csabaPart`,
  `Papers.arxiv_2503_00644.card_edgeFinset_induce_csabaLowDegPart_csabaPart_le_modified_sq`,
  `Papers.arxiv_2503_00644.card_edgeFinset_induce_csabaLowDegPart_csabaPart_le_sub_highDeg_sq`,
  `Papers.arxiv_2503_00644.card_edgeFinset_le_of_minDegree_ge`.
- `Papers.arxiv_2503_00644.completeGraph_four_isContained_iff_not_cliqueFree`,
  `Papers.arxiv_2503_00644.not_cliqueFree_four_of_csaba_bound`,
  `Papers.arxiv_2503_00644.csaba_k4_ramsey_turan`,
  `Papers.arxiv_2503_00644.ramseyTuranNumber_four_le_csaba_bound`,
  `Papers.arxiv_2503_00644.subgraphRamseyTuranNumber_completeGraph_four_le_csaba_bound`,
  `Papers.arxiv_2503_00644.ramseyTuranDensity_four_le`.
- `Papers.arxiv_2503_00644.luders_reiher_k4_ramsey_turan`,
  `Papers.arxiv_2503_00644.szemeredi_k4_ramsey_turan`,
  `Papers.arxiv_2503_00644.szemeredi_k4_ramsey_turan_indepNum`,
  `Papers.arxiv_2503_00644.ramseyTuranNumber_four_lt_one_eighth_add`.
- `Papers.arxiv_2503_00644.csabaWitnessHalfCard`,
  `Papers.arxiv_2503_00644.csabaCocktailPartyGraph`,
  `Papers.arxiv_2503_00644.csaba_k4_ramsey_turan_cocktailParty_witness`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2503.00644`):
- `\label{elso}` (lines 113–115): `szemeredi_k4_ramsey_turan`,
  `szemeredi_k4_ramsey_turan_indepNum`, `ramseyTuranNumber_four_lt_one_eighth_add`.
- `\label{LRe}` (lines 140–144): `luders_reiher_k4_ramsey_turan`.
- `\label{fottetel}` (lines 159–163, 638–656): `csaba_k4_ramsey_turan`,
  `not_cliqueFree_four_of_csaba_bound`, `card_edgeFinset_le_of_minDegree_ge`,
  `ramseyTuranNumber_four_le_csaba_bound`,
  `subgraphRamseyTuranNumber_completeGraph_four_le_csaba_bound`,
  `ramseyTuranDensity_four_le`.
- `\label{fgetlen}` (lines 557–560, specialized to `(csabaPartA G, csabaPartB G)`):
  `isIndepSet_induce_csabaPart_high_union_mid`,
  `degreeIn_csabaPart_eq_zero_of_mem_csabaHighDegPart`.
- `\label{nincsK4}` (lines 593–595, specialized to `(csabaPartA G, csabaPartB G)`):
  `card_edgeFinset_le_and_cliqueFree_csabaModifiedGraph_csabaPart`.
- `\label{fuggmeret}` (lines 623–625, repaired on `(csabaPartA G, csabaPartB G)`):
  `card_edgeFinset_induce_csabaLowDegPart_csabaPart_le_modified_sq`,
  `card_edgeFinset_induce_csabaLowDegPart_csabaPart_le_sub_highDeg_sq`.

## Formalization Notes

See `Papers/arxiv_2503_00644/EdgeBound.lean` and `README.md#formalization-notes` regarding the
low-degree induced edge bound (`\label{fuggmeret}`, lines 623–632).
-/

public section

namespace Papers.arxiv_2503_00644

open Filter Finset SimpleGraph Topology

/-! ### 1. Step 5 Wired to the Step 4 Bipartition `(csabaPartA G, csabaPartB G)` -/

private lemma card_edgeFinset_eq_of_eq {W : Type*} [Fintype W] {H₁ H₂ : SimpleGraph W}
    [DecidableRel H₁.Adj] [DecidableRel H₂.Adj] (h : H₁ = H₂) :
    #H₁.edgeFinset = #H₂.edgeFinset := by
  subst h
  exact congrArg (fun inst : Fintype H₁.edgeSet ↦ (@edgeFinset W H₁ inst).card)
    (Subsingleton.elim _ _)

private lemma forty_six_mul_indepNum_le_card {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hN : Real.sqrt csabaN ≤ Fintype.card V)
    (hα : (G.indepNum : ℝ) / Fintype.card V ≤ Real.sqrt (2 * csabaGamma)) :
    (46 : ℝ) * G.indepNum ≤ Fintype.card V := by
  have hn_pos : (0 : ℝ) < Fintype.card V := by linarith [ten_thousand_lt_sqrt_csabaN.trans_le hN]
  have halp : (G.indepNum : ℝ) < csabaNu ^ 3 * Fintype.card V :=
    (div_lt_iff₀ hn_pos).mp (alpha_lt_csabaNu_cube_of_le_sqrt_two_mul_csabaGamma hα)
  rw [csabaNu_def] at halp
  linarith

private lemma twelve_mul_indepNum_le_csabaPart {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hcf : G.CliqueFree 4) (hN : Real.sqrt csabaN ≤ Fintype.card V)
    (hδ : (Fintype.card V : ℝ) / 4 ≤ G.minDegree)
    (hα : (G.indepNum : ℝ) / Fintype.card V ≤ Real.sqrt (2 * csabaGamma)) :
    (12 : ℝ) * G.indepNum ≤ #(csabaPartA G) ∧ (12 : ℝ) * G.indepNum ≤ #(csabaPartB G) := by
  obtain ⟨hAl, _, hBl, _⟩ := card_csabaPartA_and_csabaPartB_bounds hcf hN hδ hα
  have h46 := forty_six_mul_indepNum_le_card hN hα
  exact ⟨by linarith, by linarith⟩

/-- In the Step 4 bipartition `(csabaPartA G, csabaPartB G)` of any `K₄`-free finite graph `G`,
`I_A ∪ L_A` is independent in `G[A]` and `I_B ∪ L_B` is independent in `G[B]`. -/
theorem isIndepSet_induce_csabaPart_high_union_mid {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hcf : G.CliqueFree 4) :
    (G.induce (csabaPartA G : Set V)).IsIndepSet
        {x : (csabaPartA G : Set V) |
          x.1 ∈ csabaHighDegPart G (csabaPartA G) (csabaPartB G) ∨
            x.1 ∈ csabaMidDegPart G (csabaPartA G) (csabaPartB G)} ∧
      (G.induce (csabaPartB G : Set V)).IsIndepSet
        {y : (csabaPartB G : Set V) |
          y.1 ∈ csabaHighDegPart G (csabaPartB G) (csabaPartA G) ∨
            y.1 ∈ csabaMidDegPart G (csabaPartB G) (csabaPartA G)} :=
  ⟨isIndepSet_induce_csabaHighDegPart_union_csabaMidDegPart hcf (csabaPartA G) (csabaPartB G),
    isIndepSet_induce_csabaHighDegPart_union_csabaMidDegPart hcf (csabaPartB G) (csabaPartA G)⟩

/-- In the Step 4 bipartition `(csabaPartA G, csabaPartB G)`, vertices in `I_A` have zero neighbors
in `csabaPartA G` and vertices in `I_B` have zero neighbors in `csabaPartB G`. -/
theorem degreeIn_csabaPart_eq_zero_of_mem_csabaHighDegPart {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hcf : G.CliqueFree 4) (hN : Real.sqrt csabaN ≤ Fintype.card V)
    (hδ : (Fintype.card V : ℝ) / 4 ≤ G.minDegree)
    (hα : (G.indepNum : ℝ) / Fintype.card V ≤ Real.sqrt (2 * csabaGamma)) :
    (∀ v ∈ csabaHighDegPart G (csabaPartA G) (csabaPartB G), G.degreeIn (csabaPartA G) v = 0) ∧
      (∀ u ∈ csabaHighDegPart G (csabaPartB G) (csabaPartA G),
        G.degreeIn (csabaPartB G) u = 0) := by
  classical
  have hbip := isBipartition_csabaPartA_csabaPartB hcf hN hδ hα
  obtain ⟨hdegA, hdegB⟩ := degreeIn_csabaPartA_le_indepNum_and_csabaPartB hcf hN hδ hα
  obtain ⟨_, hAu, _, hBu⟩ := card_csabaPartA_and_csabaPartB_bounds hcf hN hδ hα
  exact ⟨degreeIn_eq_zero_of_mem_csabaHighDegPart hcf hbip hδ hdegA hBu,
    degreeIn_eq_zero_of_mem_csabaHighDegPart hcf hbip.symm hδ hdegB hAu⟩

/-- On the Step 4 bipartition `(csabaPartA G, csabaPartB G)`, the modified graph `G'` has at least
as many edges as `G` and remains `K₄`-free. -/
theorem card_edgeFinset_le_and_cliqueFree_csabaModifiedGraph_csabaPart
    {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hcf : G.CliqueFree 4) (hN : Real.sqrt csabaN ≤ Fintype.card V)
    (hδ : (Fintype.card V : ℝ) / 4 ≤ G.minDegree)
    (hα : (G.indepNum : ℝ) / Fintype.card V ≤ Real.sqrt (2 * csabaGamma)) :
    #G.edgeFinset ≤ #(csabaModifiedGraph G (csabaPartA G) (csabaPartB G)).edgeFinset ∧
      (csabaModifiedGraph G (csabaPartA G) (csabaPartB G)).CliqueFree 4 := by
  have hbip := isBipartition_csabaPartA_csabaPartB hcf hN hδ hα
  obtain ⟨hdegA, hdegB⟩ := degreeIn_csabaPartA_le_indepNum_and_csabaPartB hcf hN hδ hα
  obtain ⟨h12A, h12B⟩ := twelve_mul_indepNum_le_csabaPart hcf hN hδ hα
  obtain ⟨htriA, htriB⟩ := cliqueFree_three_induce_csabaPartA_and_csabaPartB hcf hN hδ hα
  obtain ⟨hisoA, hisoB⟩ := degreeIn_csabaPart_eq_zero_of_mem_csabaHighDegPart hcf hN hδ hα
  exact ⟨card_edgeFinset_le_csabaModifiedGraph hcf hbip hdegA hdegB h12A h12B,
    cliqueFree_four_csabaModifiedGraph hcf hbip htriA htriB hisoA hisoB⟩

/-- First repaired low-degree induced edge bound specialized to `(csabaPartA G, csabaPartB G)`
(using `(csabaModifiedGraph G (csabaPartA G) (csabaPartB G)).indepNum`). -/
theorem card_edgeFinset_induce_csabaLowDegPart_csabaPart_le_modified_sq
    {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hcf : G.CliqueFree 4) (hN : Real.sqrt csabaN ≤ Fintype.card V)
    (hδ : (Fintype.card V : ℝ) / 4 ≤ G.minDegree)
    (hα : (G.indepNum : ℝ) / Fintype.card V ≤ Real.sqrt (2 * csabaGamma)) :
    let G' := csabaModifiedGraph G (csabaPartA G) (csabaPartB G)
    #(G'.induce (csabaLowDegPart G (csabaPartA G) (csabaPartB G) : Set V)).edgeFinset ≤
        (G'.indepNum - (#(csabaHighDegPart G (csabaPartA G) (csabaPartB G)) +
          #(csabaMidDegPart G (csabaPartA G) (csabaPartB G)))) ^ 2 ∧
      #(G'.induce (csabaLowDegPart G (csabaPartB G) (csabaPartA G) : Set V)).edgeFinset ≤
        (G'.indepNum - (#(csabaHighDegPart G (csabaPartB G) (csabaPartA G)) +
          #(csabaMidDegPart G (csabaPartB G) (csabaPartA G)))) ^ 2 := by
  have hbip := isBipartition_csabaPartA_csabaPartB hcf hN hδ hα
  obtain ⟨hc35A, hc35B⟩ := isC3C5Free_induce_csabaPartA_and_csabaPartB hcf hN hδ hα
  obtain ⟨hisoA, hisoB⟩ := degreeIn_csabaPart_eq_zero_of_mem_csabaHighDegPart hcf hN hδ hα
  refine ⟨card_edgeFinset_induce_csabaLowDegPart_le_modified_indepNum_sq hbip hc35A hisoA, ?_⟩
  have hB := card_edgeFinset_induce_csabaLowDegPart_le_modified_indepNum_sq hbip.symm hc35B hisoB
  have hcomm := csabaModifiedGraph_comm G (csabaPartB G) (csabaPartA G)
  have heq_edges :
      #((csabaModifiedGraph G (csabaPartB G) (csabaPartA G)).induce
          (csabaLowDegPart G (csabaPartB G) (csabaPartA G) : Set V)).edgeFinset =
        #((csabaModifiedGraph G (csabaPartA G) (csabaPartB G)).induce
          (csabaLowDegPart G (csabaPartB G) (csabaPartA G) : Set V)).edgeFinset :=
    card_edgeFinset_eq_of_eq
      (congrArg (·.induce (csabaLowDegPart G (csabaPartB G) (csabaPartA G) : Set V)) hcomm)
  have heq_ind : (csabaModifiedGraph G (csabaPartB G) (csabaPartA G)).indepNum =
      (csabaModifiedGraph G (csabaPartA G) (csabaPartB G)).indepNum :=
    congrArg SimpleGraph.indepNum hcomm
  rw [← heq_edges, ← heq_ind]
  exact hB

/-- Second repaired low-degree induced edge bound specialized to `(csabaPartA G, csabaPartB G)`
(preserving `G.indepNum` and subtracting `#I_A`, respectively `#I_B`). -/
theorem card_edgeFinset_induce_csabaLowDegPart_csabaPart_le_sub_highDeg_sq
    {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hcf : G.CliqueFree 4) (hN : Real.sqrt csabaN ≤ Fintype.card V)
    (hδ : (Fintype.card V : ℝ) / 4 ≤ G.minDegree)
    (hα : (G.indepNum : ℝ) / Fintype.card V ≤ Real.sqrt (2 * csabaGamma)) :
    let G' := csabaModifiedGraph G (csabaPartA G) (csabaPartB G)
    #(G'.induce (csabaLowDegPart G (csabaPartA G) (csabaPartB G) : Set V)).edgeFinset ≤
        (G.indepNum - #(csabaHighDegPart G (csabaPartA G) (csabaPartB G))) ^ 2 ∧
      #(G'.induce (csabaLowDegPart G (csabaPartB G) (csabaPartA G) : Set V)).edgeFinset ≤
        (G.indepNum - #(csabaHighDegPart G (csabaPartB G) (csabaPartA G))) ^ 2 := by
  have hbip := isBipartition_csabaPartA_csabaPartB hcf hN hδ hα
  obtain ⟨hc35A, hc35B⟩ := isC3C5Free_induce_csabaPartA_and_csabaPartB hcf hN hδ hα
  obtain ⟨hisoA, hisoB⟩ := degreeIn_csabaPart_eq_zero_of_mem_csabaHighDegPart hcf hN hδ hα
  have hA : #((csabaModifiedGraph G (csabaPartA G) (csabaPartB G)).induce
        (csabaLowDegPart G (csabaPartA G) (csabaPartB G) : Set V)).edgeFinset ≤
      (G.indepNum - #(csabaHighDegPart G (csabaPartA G) (csabaPartB G))) ^ 2 := by
    rw [card_edgeFinset_induce_csabaLowDegPart_csabaModifiedGraph_eq hbip.1]
    exact card_edgeFinset_induce_csabaLowDegPart_le_sub_highDeg_sq hc35A hisoA
  have hB0 : #((csabaModifiedGraph G (csabaPartB G) (csabaPartA G)).induce
        (csabaLowDegPart G (csabaPartB G) (csabaPartA G) : Set V)).edgeFinset ≤
      (G.indepNum - #(csabaHighDegPart G (csabaPartB G) (csabaPartA G))) ^ 2 := by
    rw [card_edgeFinset_induce_csabaLowDegPart_csabaModifiedGraph_eq hbip.symm.1]
    exact card_edgeFinset_induce_csabaLowDegPart_le_sub_highDeg_sq hc35B hisoB
  refine ⟨hA, ?_⟩
  have heq := card_edgeFinset_eq_of_eq
    (congrArg (·.induce (csabaLowDegPart G (csabaPartB G) (csabaPartA G) : Set V))
      (csabaModifiedGraph_comm G (csabaPartA G) (csabaPartB G)))
  rwa [heq]

/-- **Section 3 concluding edge-count bound in the minimum-degree regime.** Every `K₄`-free graph
`G` on `n ≥ √csabaN` vertices with minimum degree `δ(G) ≥ n / 4` and independence ratio
`α(G) / n ≤ √(2 * csabaGamma)` satisfies
`#G.edgeFinset ≤ n² / 8 + (α(G) n - α(G)²) / 2 - (#(csabaPartA G) - n / 2)² / 2 ≤
n² / 8 + (α(G) n - α(G)²) / 2`. -/
theorem card_edgeFinset_le_of_minDegree_ge {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hcf : G.CliqueFree 4) (hN : Real.sqrt csabaN ≤ Fintype.card V)
    (hδ : (Fintype.card V : ℝ) / 4 ≤ G.minDegree)
    (hα : (G.indepNum : ℝ) / Fintype.card V ≤ Real.sqrt (2 * csabaGamma)) :
    (#G.edgeFinset : ℝ) ≤
        (Fintype.card V : ℝ) ^ 2 / 8 +
          ((G.indepNum : ℝ) * Fintype.card V - (G.indepNum : ℝ) ^ 2) / 2 -
          ((#(csabaPartA G) : ℝ) - (Fintype.card V : ℝ) / 2) ^ 2 / 2 ∧
      (#G.edgeFinset : ℝ) ≤
        (Fintype.card V : ℝ) ^ 2 / 8 +
          ((G.indepNum : ℝ) * Fintype.card V - (G.indepNum : ℝ) ^ 2) / 2 := by
  let _ : DecidableEq V := Classical.decEq V
  have hbip := isBipartition_csabaPartA_csabaPartB hcf hN hδ hα
  obtain ⟨hdegA, hdegB⟩ := degreeIn_csabaPartA_le_indepNum_and_csabaPartB hcf hN hδ hα
  obtain ⟨hA_lb, _, hB_lb, _⟩ := card_csabaPartA_and_csabaPartB_bounds hcf hN hδ hα
  obtain ⟨hc35A, hc35B⟩ := isC3C5Free_induce_csabaPartA_and_csabaPartB hcf hN hδ hα
  have h46 := forty_six_mul_indepNum_le_card hN hα
  have h1 := card_edgeFinset_le_of_step4_bipartition hcf hbip hδ hdegA hdegB hA_lb hB_lb
    hc35A hc35B h46
  have hsq : 0 ≤ ((#(csabaPartA G) : ℝ) - (Fintype.card V : ℝ) / 2) ^ 2 / 2 := by positivity
  exact ⟨h1, by linarith⟩

/-! ### 2. Main Ramsey–Turán Theorems for 4-Cliques -/

/-- A simple graph `G` contains a subgraph copy of `completeGraph (Fin 4)` if and only if `G` is
not `4`-clique-free. -/
theorem completeGraph_four_isContained_iff_not_cliqueFree {V : Type*} {G : SimpleGraph V} :
    completeGraph (Fin 4) ⊑ G ↔ ¬ G.CliqueFree 4 := by
  rw [cliqueFree_iff_isEmpty_copy_top_fin, completeGraph_eq_top, IsContained, not_isEmpty_iff]

/-- **Csaba's `K₄` Ramsey–Turán Theorem (`CliqueFree` form).** Let `ν = 1 / 500`,
`γ = exp(-10 log(1 / ν) / ν)`, and `N = exp(10 log(1 / ν) / ν)`. Every graph `G` on `n ≥ N`
vertices with `α = α(G) / n ≤ γ` and `#G.edgeFinset > (n² + n) / 8 + (α - α²) n² / 2` is not
`4`-clique-free. -/
theorem not_cliqueFree_four_of_csaba_bound {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj]
    (hN : csabaN ≤ Fintype.card V)
    (hα : (G.indepNum : ℝ) / Fintype.card V ≤ csabaGamma)
    (he : ((Fintype.card V : ℝ) ^ 2 + Fintype.card V) / 8 +
        ((G.indepNum : ℝ) / Fintype.card V -
          ((G.indepNum : ℝ) / Fintype.card V) ^ 2) *
          (Fintype.card V : ℝ) ^ 2 / 2 < #G.edgeFinset) :
    ¬ G.CliqueFree 4 := by
  intro hcf
  have h10k : (10000 : ℝ) < Fintype.card V :=
    ten_thousand_lt_sqrt_csabaN.trans_le (sqrt_csabaN_le_csabaN.trans hN)
  have hn4 : 4 ≤ Fintype.card V := by exact_mod_cast (by linarith : (4 : ℝ) ≤ Fintype.card V)
  by_cases hind2 : G.indepNum < 2
  · exact not_cliqueFree_four_of_indepNum_lt_two hn4 hind2 hcf
  · push Not at hind2
    have he' : csabaEdgeThreshold (Fintype.card V) ((G.indepNum : ℝ) / Fintype.card V)
        (Fintype.card V) < #G.edgeFinset := he
    have he_sub : csabaEdgeThreshold #(minDenseSubset G)
        (((minDenseSubgraph G).indepNum : ℝ) / #(minDenseSubset G)) #(minDenseSubset G) <
          #(minDenseSubgraph G).edgeFinset :=
      csabaEdgeThreshold_lt_card_edgeFinset_minDenseSubgraph he'
        (hα.trans csabaGamma_lt_one_half.le)
    have hδ_sub : (#(minDenseSubset G) : ℝ) / 4 ≤ ((minDenseSubgraph G).minDegree : ℝ) :=
      card_minDenseSubset_div_four_le_minDegree_minDenseSubgraph he'
    have hα_sub :
        ((minDenseSubgraph G).indepNum : ℝ) / #(minDenseSubset G) ≤
          Real.sqrt (2 * csabaGamma) :=
      indepRatio_minDenseSubgraph_le_sqrt_two_mul_csabaGamma he' hα
    have hN_sub : Real.sqrt csabaN ≤ #(minDenseSubset G) :=
      (sqrt_csabaN_lt_card_minDenseSubset he' hN hα hind2).le
    have hcf_sub : (minDenseSubgraph G).CliqueFree 4 := cliqueFree_minDenseSubgraph hcf
    have hcard_coe : Fintype.card (minDenseSubset G : Set V) = #(minDenseSubset G) :=
      Fintype.card_coe (minDenseSubset G)
    have hN1 : Real.sqrt csabaN ≤ Fintype.card (minDenseSubset G : Set V) := by
      rwa [hcard_coe]
    have hδ1 : (Fintype.card (minDenseSubset G : Set V) : ℝ) / 4 ≤
        (minDenseSubgraph G).minDegree := by
      rwa [hcard_coe]
    have hα1 : ((minDenseSubgraph G).indepNum : ℝ) /
        Fintype.card (minDenseSubset G : Set V) ≤ Real.sqrt (2 * csabaGamma) := by
      rwa [hcard_coe]
    have hupper := (card_edgeFinset_le_of_minDegree_ge hcf_sub hN1 hδ1 hα1).2
    rw [hcard_coe] at hupper
    set n₁ : ℝ := (#(minDenseSubset G) : ℝ)
    set a₁ : ℝ := ((minDenseSubgraph G).indepNum : ℝ)
    have hsqrt_pos : 0 < Real.sqrt csabaN := by linarith [ten_thousand_lt_sqrt_csabaN]
    have hn₁_pos : 0 < n₁ := lt_of_lt_of_le hsqrt_pos hN_sub
    have hrew : (a₁ / n₁ - (a₁ / n₁) ^ 2) * n₁ ^ 2 = a₁ * n₁ - a₁ ^ 2 := by field_simp
    rw [csabaEdgeThreshold_def] at he_sub
    linarith [hrew]

/-- **Csaba's Quantitative `K₄` Ramsey–Turán Theorem.** Set `ν = 1 / 500`,
`γ = exp(-10 log(1 / ν) / ν)`, and `N = exp(10 log(1 / ν) / ν)`. If `n ≥ N`, `G` is a simple graph
on `n` vertices with `α = α(G) / n ≤ γ`, and `#G.edgeFinset > (n² + n) / 8 + (α - α²) n² / 2`, then
`G` contains a `K₄` (`completeGraph (Fin 4) ⊑ G`). -/
theorem csaba_k4_ramsey_turan {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hN : csabaN ≤ Fintype.card V)
    (hα : (G.indepNum : ℝ) / Fintype.card V ≤ csabaGamma)
    (he : ((Fintype.card V : ℝ) ^ 2 + Fintype.card V) / 8 +
        ((G.indepNum : ℝ) / Fintype.card V -
          ((G.indepNum : ℝ) / Fintype.card V) ^ 2) *
          (Fintype.card V : ℝ) ^ 2 / 2 < #G.edgeFinset) :
    completeGraph (Fin 4) ⊑ G :=
  completeGraph_four_isContained_iff_not_cliqueFree.mpr
    (not_cliqueFree_four_of_csaba_bound G hN hα he)

private lemma sub_sq_mono_on_half {x y : ℝ} (hxy : x ≤ y) (hy : y ≤ 1 / 2) :
    x - x ^ 2 ≤ y - y ^ 2 := by
  have h : (y - y ^ 2) - (x - x ^ 2) = (y - x) * (1 - x - y) := by ring
  linarith [mul_nonneg (sub_nonneg.mpr hxy) (show 0 ≤ 1 - x - y by linarith)]

/-- Quantitative upper bound on the canonical clique Ramsey–Turán number
`SimpleGraph.ramseyTuranNumber 4 n s`: for `n ≥ csabaN` and `s / n ≤ csabaGamma`,
`ramseyTuranNumber 4 n s ≤ (n² + n) / 8 + ((s / n) - (s / n)²) n² / 2`. -/
theorem ramseyTuranNumber_four_le_csaba_bound {n s : ℕ} (hN : csabaN ≤ n)
    (hs : (s : ℝ) / n ≤ csabaGamma) :
    (ramseyTuranNumber 4 n s : ℝ) ≤
      ((n : ℝ) ^ 2 + n) / 8 + ((s : ℝ) / n - ((s : ℝ) / n) ^ 2) * (n : ℝ) ^ 2 / 2 := by
  set B : ℝ := ((n : ℝ) ^ 2 + n) / 8 + ((s : ℝ) / n - ((s : ℝ) / n) ^ 2) * (n : ℝ) ^ 2 / 2
  have hB_nonneg : 0 ≤ B := by
    have h0 : 0 ≤ (s : ℝ) / n := by positivity
    have h1 : (s : ℝ) / n ≤ 1 / 2 := hs.trans csabaGamma_lt_one_half.le
    have hsub : 0 ≤ (s : ℝ) / n - ((s : ℝ) / n) ^ 2 := by nlinarith
    dsimp only [B]; positivity
  have hle_floor : ramseyTuranNumber 4 n s ≤ ⌊B⌋₊ := by
    rw [← Fintype.card_fin n, ramseyTuranNumber_le_iff]
    intro G _ hcf hind
    refine Nat.le_floor ?_
    by_contra! hgt
    have hn_pos : (0 : ℝ) < n := csabaN_pos.trans_le hN
    have hind_div : (G.indepNum : ℝ) / n ≤ (s : ℝ) / n :=
      div_le_div_of_nonneg_right (Nat.cast_le.mpr hind) hn_pos.le
    have hmono := sub_sq_mono_on_half hind_div (hs.trans csabaGamma_lt_one_half.le)
    have hle_B : ((n : ℝ) ^ 2 + n) / 8 +
        ((G.indepNum : ℝ) / n - ((G.indepNum : ℝ) / n) ^ 2) * (n : ℝ) ^ 2 / 2 ≤ B := by
      dsimp only [B]
      nlinarith [mul_le_mul_of_nonneg_right hmono (show 0 ≤ (n : ℝ) ^ 2 / 2 by positivity)]
    have hN' : csabaN ≤ Fintype.card (Fin n) := by simpa using hN
    have hα' : (G.indepNum : ℝ) / Fintype.card (Fin n) ≤ csabaGamma := by
      simpa using hind_div.trans hs
    have he' : ((Fintype.card (Fin n) : ℝ) ^ 2 + Fintype.card (Fin n)) / 8 +
        ((G.indepNum : ℝ) / Fintype.card (Fin n) -
          ((G.indepNum : ℝ) / Fintype.card (Fin n)) ^ 2) *
          (Fintype.card (Fin n) : ℝ) ^ 2 / 2 < #G.edgeFinset := by
      simpa using hle_B.trans_lt hgt
    exact not_cliqueFree_four_of_csaba_bound G hN' hα' he' hcf
  exact (Nat.cast_le.mpr hle_floor).trans (Nat.floor_le hB_nonneg)

/-- Quantitative upper bound on `SimpleGraph.subgraphRamseyTuranNumber n (completeGraph (Fin 4)) m`:
for `n ≥ csabaN` and `m / n ≤ csabaGamma`,
`subgraphRamseyTuranNumber n (completeGraph (Fin 4)) m ≤ (n² + n) / 8 + ((m/n) - (m/n)²) n² / 2`.
-/
theorem subgraphRamseyTuranNumber_completeGraph_four_le_csaba_bound {n m : ℕ}
    (hN : csabaN ≤ n) (hm : (m : ℝ) / n ≤ csabaGamma) :
    (subgraphRamseyTuranNumber n (completeGraph (Fin 4)) m : ℝ) ≤
      ((n : ℝ) ^ 2 + n) / 8 + ((m : ℝ) / n - ((m : ℝ) / n) ^ 2) * (n : ℝ) ^ 2 / 2 := by
  rcases m with _ | s
  · rw [subgraphRamseyTuranNumber_zero]
    simp only [Nat.cast_zero, zero_div, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      sub_self, zero_mul]
    positivity
  · rw [subgraphRamseyTuranNumber_completeGraph_succ]
    have hn_pos : (0 : ℝ) < n := csabaN_pos.trans_le hN
    have hs_le : (s : ℝ) / n ≤ ((s + 1 : ℕ) : ℝ) / n :=
      div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.le_succ s)) hn_pos.le
    have hbase := ramseyTuranNumber_four_le_csaba_bound hN (hs_le.trans hm)
    have hmono := sub_sq_mono_on_half hs_le (hm.trans csabaGamma_lt_one_half.le)
    nlinarith [mul_le_mul_of_nonneg_right hmono (show 0 ≤ (n : ℝ) ^ 2 / 2 by positivity)]

/-- Asymptotic Ramsey–Turán density upper bound for `4`-cliques: for `0 ≤ α ≤ csabaGamma`,
`SimpleGraph.ramseyTuranDensity 4 α ≤ 1 / 4 + α - α ^ 2`. -/
theorem ramseyTuranDensity_four_le {α : ℝ} (hα0 : 0 ≤ α) (hα : α ≤ csabaGamma) :
    ramseyTuranDensity 4 α ≤ 1 / 4 + α - α ^ 2 := by
  have htend := tendsto_ramseyTuranDensity 4 α
  have hlim : Tendsto
      (fun n : ℕ ↦ (((n : ℝ) ^ 2 + n) / 8 + (α - α ^ 2) * (n : ℝ) ^ 2 / 2) /
        ((n : ℝ) * (n - 1) / 2))
      atTop (𝓝 (1 / 4 + α - α ^ 2)) := by
    have hrew : ∀ᶠ n : ℕ in atTop,
        (((n : ℝ) ^ 2 + n) / 8 + (α - α ^ 2) * (n : ℝ) ^ 2 / 2) /
          ((n : ℝ) * (n - 1) / 2) =
        (1 / 4 + α - α ^ 2) + (1 / 2 + α - α ^ 2) * ((n : ℝ) - 1)⁻¹ := by
      filter_upwards [Filter.eventually_ge_atTop 2] with n hn
      have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hn1_ne : (n : ℝ) - 1 ≠ 0 := by
        have : (2 : ℝ) ≤ n := by exact_mod_cast hn
        linarith
      field_simp
      ring
    rw [tendsto_congr' hrew]
    have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ) - 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp
        (tendsto_atTop_add_const_right atTop (-1 : ℝ) tendsto_natCast_atTop_atTop)
    simpa using tendsto_const_nhds.add (hinv.const_mul (1 / 2 + α - α ^ 2))
  refine le_of_tendsto_of_tendsto htend hlim ?_
  filter_upwards [Filter.eventually_ge_atTop (max ⌈csabaN⌉₊ 2)] with n hn
  have hN : csabaN ≤ n :=
    (Nat.le_ceil csabaN).trans (Nat.cast_le.mpr ((le_max_left _ _).trans hn))
  have hn2 : 2 ≤ n := (le_max_right _ _).trans hn
  have hn_pos : (0 : ℝ) < n := csabaN_pos.trans_le hN
  have hfl_div : (⌊α * n⌋₊ : ℝ) / n ≤ α :=
    (div_le_iff₀ hn_pos).mpr (Nat.floor_le (by positivity))
  have hrt := ramseyTuranNumber_four_le_csaba_bound hN (hfl_div.trans hα)
  have hmono := sub_sq_mono_on_half hfl_div (hα.trans csabaGamma_lt_one_half.le)
  have hnum : (ramseyTuranNumber 4 n ⌊α * n⌋₊ : ℝ) ≤
      ((n : ℝ) ^ 2 + n) / 8 + (α - α ^ 2) * (n : ℝ) ^ 2 / 2 := by
    nlinarith [mul_le_mul_of_nonneg_right hmono (show 0 ≤ (n : ℝ) ^ 2 / 2 by positivity)]
  rw [Nat.cast_choose_two ℝ]
  have hden : 0 ≤ (n : ℝ) * (n - 1) / 2 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn2
    nlinarith
  exact div_le_div_of_nonneg_right hnum hden

/-! ### 3. Constant-`γ` and Qualitative Ramsey–Turán Corollaries -/

section ClassicalCorollaries

universe u

/-- **Lüders–Reiher Constant-`γ` `K₄` Ramsey–Turán Theorem.** There exists a threshold
`0 < γ_star < 1 / 3` such that for every `0 < γ ≤ γ_star`, there exists `N₀ : ℕ` so that every
finite graph `G` on `n ≥ N₀` vertices with `#G.edgeFinset > (n² + n) / 8 + (γ - γ²) n² / 2` and
`α(G) ≤ γ n` contains a `K₄`. -/
theorem luders_reiher_k4_ramsey_turan :
    ∃ γ_star > (0 : ℝ), γ_star < 1 / 3 ∧
      ∀ ⦃γ : ℝ⦄, 0 < γ → γ ≤ γ_star →
        ∃ N₀ : ℕ, ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
          N₀ ≤ Fintype.card V →
          ((Fintype.card V : ℝ) ^ 2 + Fintype.card V) / 8 +
              (γ - γ ^ 2) * (Fintype.card V : ℝ) ^ 2 / 2 < #G.edgeFinset →
          (G.indepNum : ℝ) ≤ γ * Fintype.card V →
          completeGraph (Fin 4) ⊑ G := by
  refine ⟨csabaGamma, csabaGamma_pos, csabaGamma_lt_one_third, fun γ _ hγ_le ↦ ⟨⌈csabaN⌉₊, ?_⟩⟩
  intro V _ G _ hN₀ he hind
  have hN : csabaN ≤ Fintype.card V := (Nat.le_ceil csabaN).trans (Nat.cast_le.mpr hN₀)
  have hn_pos : (0 : ℝ) < Fintype.card V := csabaN_pos.trans_le hN
  have hα_le_γ : (G.indepNum : ℝ) / Fintype.card V ≤ γ := (div_le_iff₀ hn_pos).mpr hind
  have hmono := sub_sq_mono_on_half hα_le_γ (hγ_le.trans csabaGamma_lt_one_half.le)
  refine csaba_k4_ramsey_turan G hN (hα_le_γ.trans hγ_le) ?_
  have hmul := mul_le_mul_of_nonneg_right hmono
    (show 0 ≤ (Fintype.card V : ℝ) ^ 2 / 2 by positivity)
  linarith

/-- **Szemerédi's `K₄` Ramsey–Turán Theorem (`indepNum` form).** For every `η > 0` there exists
`α > 0` such that every nonempty finite graph `G` on `n` vertices having at least `(1 / 8 + η) n²`
edges either contains a `K₄` or satisfies `α n < G.indepNum`. -/
theorem szemeredi_k4_ramsey_turan_indepNum {η : ℝ} (hη : 0 < η) :
    ∃ α > (0 : ℝ), ∀ {V : Type u} [Fintype V] [Nonempty V] (G : SimpleGraph V)
      [DecidableRel G.Adj],
      (1 / 8 + η) * (Fintype.card V : ℝ) ^ 2 ≤ #G.edgeFinset →
      completeGraph (Fin 4) ⊑ G ∨ α * Fintype.card V < G.indepNum := by
  let N_η : ℝ := max csabaN (1 / η)
  have hNη_pos : 0 < N_η := lt_max_of_lt_left csabaN_pos
  let α : ℝ := min csabaGamma (min (1 / (2 * N_η)) η)
  have hα_pos : 0 < α := lt_min csabaGamma_pos (lt_min (by positivity) hη)
  refine ⟨α, hα_pos, ?_⟩
  intro V _ hne G _ he
  by_cases hlt : (Fintype.card V : ℝ) < N_η
  · right
    obtain ⟨v₀⟩ := hne
    have hsing : G.IsIndepSet (({v₀} : Finset V) : Set V) := by simp
    have h1 : (1 : ℝ) ≤ G.indepNum := by exact_mod_cast (by simpa using hsing.card_le_indepNum)
    have hα_ub : α ≤ 1 / (2 * N_η) := (min_le_right _ _).trans (min_le_left _ _)
    have hcard_nn : (0 : ℝ) ≤ Fintype.card V := Nat.cast_nonneg _
    have hmul : α * Fintype.card V < (1 / (2 * N_η)) * N_η :=
      calc α * Fintype.card V ≤ (1 / (2 * N_η)) * Fintype.card V :=
            mul_le_mul_of_nonneg_right hα_ub hcard_nn
        _ < (1 / (2 * N_η)) * N_η := mul_lt_mul_of_pos_left hlt (by positivity)
    have hhalf : (1 / (2 * N_η)) * N_η = 1 / 2 := by
      have : N_η ≠ 0 := hNη_pos.ne'
      field_simp
    linarith
  · push Not at hlt
    by_cases hind : α * Fintype.card V < G.indepNum
    · exact Or.inr hind
    · left
      push Not at hind
      have hN : csabaN ≤ Fintype.card V := (le_max_left _ _).trans hlt
      have hinv : 1 / η ≤ Fintype.card V := (le_max_right _ _).trans hlt
      have hn_pos : (0 : ℝ) < Fintype.card V := csabaN_pos.trans_le hN
      have hα_G_le_α : (G.indepNum : ℝ) / Fintype.card V ≤ α := (div_le_iff₀ hn_pos).mpr hind
      have hα_le_γ : α ≤ csabaGamma := min_le_left _ _
      have hα_le_η : α ≤ η := (min_le_right _ _).trans (min_le_right _ _)
      refine csaba_k4_ramsey_turan G hN (hα_G_le_α.trans hα_le_γ) ?_
      have h1_le : 1 ≤ (Fintype.card V : ℝ) * η := (div_le_iff₀ hη).mp hinv
      have hn_le : (Fintype.card V : ℝ) ≤ η * (Fintype.card V : ℝ) ^ 2 := by nlinarith
      set r : ℝ := (G.indepNum : ℝ) / Fintype.card V
      have hr_nn : 0 ≤ r := by positivity
      have hr_sub : r - r ^ 2 ≤ η := by nlinarith [sq_nonneg r, hα_G_le_α.trans hα_le_η]
      have hterm2 : (r - r ^ 2) * (Fintype.card V : ℝ) ^ 2 / 2 ≤
          η * (Fintype.card V : ℝ) ^ 2 / 2 :=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right hr_sub (sq_nonneg _)) (by norm_num)
      have hpos_ηn2 : 0 < η * (Fintype.card V : ℝ) ^ 2 := by positivity
      linarith

/-- **Szemerédi's `K₄` Ramsey–Turán Theorem.** For every `η > 0` there exists `α > 0` such that
every nonempty finite graph `G` on `n` vertices having at least `(1 / 8 + η) n²` edges contains
either a `K₄` or an independent set larger than `α n`. -/
theorem szemeredi_k4_ramsey_turan {η : ℝ} (hη : 0 < η) :
    ∃ α > (0 : ℝ), ∀ {V : Type u} [Fintype V] [Nonempty V] (G : SimpleGraph V)
      [DecidableRel G.Adj],
      (1 / 8 + η) * (Fintype.card V : ℝ) ^ 2 ≤ #G.edgeFinset →
      completeGraph (Fin 4) ⊑ G ∨
        ∃ S : Finset V, G.IsIndepSet (S : Set V) ∧ α * Fintype.card V < #S := by
  obtain ⟨α, hα_pos, hmain⟩ := szemeredi_k4_ramsey_turan_indepNum.{u} hη
  refine ⟨α, hα_pos, ?_⟩
  intro V _ _ G _ he
  refine (hmain G he).imp_right fun hind ↦ ?_
  obtain ⟨S, hS_ind, hS_card⟩ := G.exists_isNIndepSet_indepNum
  exact ⟨S, hS_ind, hS_card.symm ▸ hind⟩

end ClassicalCorollaries

/-- Quantitative `ramseyTuranNumber` form of Szemerédi's `K₄` Ramsey–Turán theorem: for every
`η > 0` there exists `α > 0` such that for all `n ≥ 1`,
`ramseyTuranNumber 4 n ⌊α * n⌋₊ < (1 / 8 + η) n²`. -/
theorem ramseyTuranNumber_four_lt_one_eighth_add {η : ℝ} (hη : 0 < η) :
    ∃ α > (0 : ℝ), ∀ ⦃n : ℕ⦄, 1 ≤ n →
      (ramseyTuranNumber 4 n ⌊α * n⌋₊ : ℝ) < (1 / 8 + η) * (n : ℝ) ^ 2 := by
  obtain ⟨α, hα_pos, hmain⟩ := szemeredi_k4_ramsey_turan_indepNum.{0} hη
  refine ⟨α, hα_pos, fun n hn ↦ ?_⟩
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  by_cases hex : ∃ G : SimpleGraph (Fin n), G.CliqueFree 4 ∧ G.indepNum ≤ ⌊α * n⌋₊
  · obtain ⟨G₀, hcf₀, hind₀⟩ := hex
    obtain ⟨G, _, hext⟩ :=
      (exists_isRamseyTuranExtremal_iff_exists (V := Fin n)).mpr ⟨G₀, hcf₀, hind₀⟩
    obtain ⟨hcf, hind, hcard⟩ := isRamseyTuranExtremal_iff.mp hext
    rw [Fintype.card_fin] at hcard
    rw [← hcard]
    by_contra! hge
    rcases hmain G (by simpa using hge) with hk4 | hgt
    · exact completeGraph_four_isContained_iff_not_cliqueFree.mp hk4 hcf
    · rw [Fintype.card_fin] at hgt
      have hle : (G.indepNum : ℝ) ≤ α * n :=
        (Nat.cast_le.mpr hind).trans (Nat.floor_le (by positivity))
      linarith
  · rw [ramseyTuranNumber_eq_zero_of_not_exists hex, Nat.cast_zero]
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
    positivity

/-! ### 4. Intended-Domain Joint Non-Vacuity Witness -/

/-- Half the vertex count (`⌈csabaN⌉₊`) of the cocktail-party non-vacuity witness graph. -/
noncomputable def csabaWitnessHalfCard : ℕ := ⌈csabaN⌉₊

theorem csabaWitnessHalfCard_def : csabaWitnessHalfCard = ⌈csabaN⌉₊ := by rfl

/-- The cocktail-party graph on `Fin (2 * csabaWitnessHalfCard)`: two vertices `u, v` are adjacent
iff `u.val / 2 ≠ v.val / 2` (a complete graph minus a perfect matching). -/
def csabaCocktailPartyGraph : SimpleGraph (Fin (2 * csabaWitnessHalfCard)) where
  Adj u v := u.val / 2 ≠ v.val / 2
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ h rfl⟩

/-- Decidability of adjacency in `csabaCocktailPartyGraph`. -/
instance instDecidableRelCsabaCocktailPartyGraphAdj :
    DecidableRel csabaCocktailPartyGraph.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (u.val / 2 ≠ v.val / 2))

@[simp]
theorem csabaCocktailPartyGraph_adj (u v : Fin (2 * csabaWitnessHalfCard)) :
    csabaCocktailPartyGraph.Adj u v ↔ u.val / 2 ≠ v.val / 2 := Iff.rfl

private lemma ten_thousand_lt_csabaWitnessHalfCard : 10000 < csabaWitnessHalfCard := by
  have h1 : (10000 : ℝ) < csabaWitnessHalfCard :=
    (ten_thousand_lt_sqrt_csabaN.trans_le sqrt_csabaN_le_csabaN).trans_le
      (by rw [csabaWitnessHalfCard_def]; exact Nat.le_ceil csabaN)
  exact_mod_cast h1

private lemma indepNum_csabaCocktailPartyGraph : csabaCocktailPartyGraph.indepNum = 2 := by
  have hm : 1 ≤ csabaWitnessHalfCard := by linarith [ten_thousand_lt_csabaWitnessHalfCard]
  apply le_antisymm
  · obtain ⟨S, hS_ind, hS_card⟩ := csabaCocktailPartyGraph.exists_isNIndepSet_indepNum
    rw [← hS_card]
    rcases S.eq_empty_or_nonempty with rfl | ⟨u, hu⟩
    · simp
    · have hlt_m : u.val / 2 < csabaWitnessHalfCard := by omega
      let a : Fin (2 * csabaWitnessHalfCard) := ⟨2 * (u.val / 2), by omega⟩
      let b : Fin (2 * csabaWitnessHalfCard) := ⟨2 * (u.val / 2) + 1, by omega⟩
      have hsub : S ⊆ {a, b} := by
        intro v hv
        have hq : v.val / 2 = u.val / 2 := by
          by_cases hvu : v = u
          · rw [hvu]
          · have hna : ¬ csabaCocktailPartyGraph.Adj v u := hS_ind hv hu hvu
            simpa [csabaCocktailPartyGraph_adj] using hna
        have hv_eq : v.val = 2 * (u.val / 2) ∨ v.val = 2 * (u.val / 2) + 1 := by omega
        simp only [Finset.mem_insert, Finset.mem_singleton]
        rcases hv_eq with h0 | h1
        · exact Or.inl (Fin.ext h0)
        · exact Or.inr (Fin.ext h1)
      exact (Finset.card_le_card hsub).trans Finset.card_le_two
  · let u₀ : Fin (2 * csabaWitnessHalfCard) := ⟨0, by omega⟩
    let u₁ : Fin (2 * csabaWitnessHalfCard) := ⟨1, by omega⟩
    have hne : u₀ ≠ u₁ := fun h ↦ by
      have := congrArg Fin.val h
      simp [u₀, u₁] at this
    have hind : csabaCocktailPartyGraph.IsIndepSet (({u₀, u₁} : Finset _) : Set _) := by
      intro x hx y hy hxy
      simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
        simp [csabaCocktailPartyGraph_adj, u₀, u₁] at hxy ⊢
    simpa [Finset.card_pair hne] using hind.card_le_indepNum

private lemma degree_csabaCocktailPartyGraph (u : Fin (2 * csabaWitnessHalfCard)) :
    csabaCocktailPartyGraph.degree u = 2 * csabaWitnessHalfCard - 2 := by
  have hlt_m : u.val / 2 < csabaWitnessHalfCard := by omega
  let a : Fin (2 * csabaWitnessHalfCard) := ⟨2 * (u.val / 2), by omega⟩
  let b : Fin (2 * csabaWitnessHalfCard) := ⟨2 * (u.val / 2) + 1, by omega⟩
  have hab : a ≠ b := by
    intro h
    have := congrArg Fin.val h
    dsimp only [a, b] at this
    omega
  have hcompl : csabaCocktailPartyGraph.neighborFinset u = Finset.univ \ {a, b} := by
    ext v
    simp only [mem_neighborFinset, csabaCocktailPartyGraph_adj, Finset.mem_sdiff, Finset.mem_univ,
      true_and, Finset.mem_insert, Finset.mem_singleton, not_or]
    refine ⟨fun hne ↦ ⟨fun hva ↦ hne ?_, fun hvb ↦ hne ?_⟩, fun ⟨hva, hvb⟩ hq ↦ ?_⟩
    · rw [hva]; dsimp only [a]; omega
    · rw [hvb]; dsimp only [b]; omega
    · have hv_eq : v.val = 2 * (u.val / 2) ∨ v.val = 2 * (u.val / 2) + 1 := by omega
      rcases hv_eq with h0 | h1
      · exact hva (Fin.ext h0)
      · exact hvb (Fin.ext h1)
  rw [← card_neighborFinset_eq_degree, hcompl,
    Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
    Finset.card_pair hab]

/-- **Joint non-vacuity of Csaba's `K₄` Ramsey–Turán theorem on a non-complete graph.** The
cocktail-party graph `G = csabaCocktailPartyGraph` on `n = 2 * ⌈csabaN⌉₊` vertices is non-complete
(`G ≠ ⊤`, `G.indepNum = 2`) and jointly satisfies `csabaN ≤ n`, `α(G) / n ≤ csabaGamma`,
`#G.edgeFinset > (n² + n) / 8 + (α - α²) n² / 2`, `#(minDenseSubset G) > √csabaN`,
`δ(minDenseSubgraph G) ≥ #(minDenseSubset G) / 4`, and `completeGraph (Fin 4) ⊑ G`. -/
theorem csaba_k4_ramsey_turan_cocktailParty_witness :
    let G := csabaCocktailPartyGraph
    let n := Fintype.card (Fin (2 * csabaWitnessHalfCard))
    G ≠ ⊤ ∧ G.indepNum = 2 ∧
      csabaN ≤ n ∧
      (G.indepNum : ℝ) / n ≤ csabaGamma ∧
      ((n : ℝ) ^ 2 + n) / 8 +
          ((G.indepNum : ℝ) / n - ((G.indepNum : ℝ) / n) ^ 2) * (n : ℝ) ^ 2 / 2 <
        #G.edgeFinset ∧
      Real.sqrt csabaN < #(minDenseSubset G) ∧
      (#(minDenseSubset G) : ℝ) / 4 ≤ (minDenseSubgraph G).minDegree ∧
      completeGraph (Fin 4) ⊑ G := by
  dsimp only
  have hm10k : 10000 < csabaWitnessHalfCard := ten_thousand_lt_csabaWitnessHalfCard
  have hm_ge : csabaN ≤ csabaWitnessHalfCard := by
    rw [csabaWitnessHalfCard_def]
    exact Nat.le_ceil csabaN
  have hcard : Fintype.card (Fin (2 * csabaWitnessHalfCard)) = 2 * csabaWitnessHalfCard :=
    Fintype.card_fin (2 * csabaWitnessHalfCard)
  have hne_top : csabaCocktailPartyGraph ≠ ⊤ := by
    intro htop
    let u₀ : Fin (2 * csabaWitnessHalfCard) := ⟨0, by omega⟩
    let u₁ : Fin (2 * csabaWitnessHalfCard) := ⟨1, by omega⟩
    have hne : u₀ ≠ u₁ := fun h ↦ by
      have := congrArg Fin.val h
      simp [u₀, u₁] at this
    have hadj : csabaCocktailPartyGraph.Adj u₀ u₁ := by
      rw [htop]
      exact hne
    simp [csabaCocktailPartyGraph_adj, u₀, u₁] at hadj
  have hind : csabaCocktailPartyGraph.indepNum = 2 := indepNum_csabaCocktailPartyGraph
  have hN : csabaN ≤ Fintype.card (Fin (2 * csabaWitnessHalfCard)) := by
    rw [hcard, Nat.cast_mul, Nat.cast_ofNat]
    linarith [csabaN_pos]
  have hα : (csabaCocktailPartyGraph.indepNum : ℝ) /
      Fintype.card (Fin (2 * csabaWitnessHalfCard)) ≤ csabaGamma := by
    rw [hind, hcard, Nat.cast_ofNat, Nat.cast_mul, Nat.cast_ofNat]
    have hm_pos : (0 : ℝ) < csabaWitnessHalfCard := csabaN_pos.trans_le hm_ge
    have hdiv : (2 : ℝ) / (2 * (csabaWitnessHalfCard : ℝ)) = (csabaWitnessHalfCard : ℝ)⁻¹ := by
      field_simp
    rw [hdiv, csabaGamma_eq_inv_csabaN]
    exact inv_anti₀ csabaN_pos hm_ge
  have hedges_nat :
      2 * #csabaCocktailPartyGraph.edgeFinset =
        (2 * csabaWitnessHalfCard) * (2 * csabaWitnessHalfCard - 2) := by
    rw [← csabaCocktailPartyGraph.sum_degrees_eq_twice_card_edges]
    simp_rw [degree_csabaCocktailPartyGraph]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have hedges_real : (#csabaCocktailPartyGraph.edgeFinset : ℝ) =
      2 * (csabaWitnessHalfCard : ℝ) ^ 2 - 2 * csabaWitnessHalfCard := by
    have hr : (2 * (#csabaCocktailPartyGraph.edgeFinset : ℝ)) =
        ((2 * csabaWitnessHalfCard : ℕ) : ℝ) * ((2 * csabaWitnessHalfCard - 2 : ℕ) : ℝ) := by
      exact_mod_cast hedges_nat
    rw [Nat.cast_sub (by omega : 2 ≤ 2 * csabaWitnessHalfCard)] at hr
    push_cast at hr
    linarith
  have he : ((Fintype.card (Fin (2 * csabaWitnessHalfCard)) : ℝ) ^ 2 +
        Fintype.card (Fin (2 * csabaWitnessHalfCard))) / 8 +
      ((csabaCocktailPartyGraph.indepNum : ℝ) / Fintype.card (Fin (2 * csabaWitnessHalfCard)) -
        ((csabaCocktailPartyGraph.indepNum : ℝ) /
          Fintype.card (Fin (2 * csabaWitnessHalfCard))) ^ 2) *
        (Fintype.card (Fin (2 * csabaWitnessHalfCard)) : ℝ) ^ 2 / 2 <
      #csabaCocktailPartyGraph.edgeFinset := by
    rw [hedges_real, hind, hcard, Nat.cast_ofNat, Nat.cast_mul, Nat.cast_ofNat]
    have hm_real : (10000 : ℝ) < csabaWitnessHalfCard := by exact_mod_cast hm10k
    have hm_ne : (csabaWitnessHalfCard : ℝ) ≠ 0 := by linarith
    have hterm : ((2 : ℝ) / (2 * csabaWitnessHalfCard) -
          ((2 : ℝ) / (2 * csabaWitnessHalfCard)) ^ 2) *
        (2 * (csabaWitnessHalfCard : ℝ)) ^ 2 / 2 =
        2 * csabaWitnessHalfCard - 2 := by field_simp
    nlinarith
  have he_thresh : csabaEdgeThreshold (Fintype.card (Fin (2 * csabaWitnessHalfCard)))
      ((csabaCocktailPartyGraph.indepNum : ℝ) / Fintype.card (Fin (2 * csabaWitnessHalfCard)))
      (Fintype.card (Fin (2 * csabaWitnessHalfCard))) <
        #csabaCocktailPartyGraph.edgeFinset := he
  exact ⟨hne_top, hind, hN, hα, he,
    sqrt_csabaN_lt_card_minDenseSubset he_thresh hN hα (by omega),
    card_minDenseSubset_div_four_le_minDegree_minDenseSubgraph he_thresh,
    csaba_k4_ramsey_turan csabaCocktailPartyGraph hN hα he⟩

end Papers.arxiv_2503_00644


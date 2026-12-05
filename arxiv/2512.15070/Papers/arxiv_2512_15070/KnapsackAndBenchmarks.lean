module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander While, Chen Chen, "QUBO
   Formulations for MIP Symmetry Detection", arXiv:2512.15070 (v1),
   https://arxiv.org/abs/2512.15070v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_15070.BipartiteGraph
public import Papers.arxiv_2512_15070.FullReducedQubo
public import Papers.arxiv_2512_15070.RefinedQubo
public import Papers.arxiv_2512_15070.DecomposedQubo
public import Papers.arxiv_2512_15070.SymmetricQuboMatrix
public import Papers.arxiv_2512_15070.ZephyrTopology
public import Mathlib.Data.Sym.Card

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Knapsack Symmetry Example, Decomposition Benchmarks, and Table 1 Embeddings

Formalization of the `MaxDecomp` variable-count invariant, target Zephyr grid selection for
reduced QUBOs, the 7-variable pure-integer knapsack MIP example and Figure 3 exclusion masks,
deterministic verification of all eight benchmark rows in Appendix Table 1, and compiled source
discrepancy witnesses. All results are proved under standard Lean axioms.

## Main declarations

- **Maximum decomposition size and target Zephyr grid**:
  `Papers.arxiv_2512_15070.MipProblem.qMaxDecomp`,
  `Papers.arxiv_2512_15070.MipProblem.qDecomp_le_qMaxDecomp`,
  `Papers.arxiv_2512_15070.MipProblem.qMaxDecomp_le_qReduced`,
  `Papers.arxiv_2512_15070.MipProblem.qReduced_eq_qFull_iff`,
  `Papers.arxiv_2512_15070.MipProblem.zephyrTargetGrid`,
  `Papers.arxiv_2512_15070.MipProblem.hasCliqueMinor_zephyrTargetGrid`.
- **Knapsack MIP example, Figure 3 masks, symmetry group, and QUBO evaluations**:
  `Papers.arxiv_2512_15070.knapsackMip`,
  `Papers.arxiv_2512_15070.isFeasible_knapsackMip_zero`,
  `Papers.arxiv_2512_15070.isFeasible_knapsackMip_one`,
  `Papers.arxiv_2512_15070.knapsackMip_rVar`,
  `Papers.arxiv_2512_15070.knapsackColRefinedRVar`,
  `Papers.arxiv_2512_15070.knapsackColRefined_counts`,
  `Papers.arxiv_2512_15070.knapsackColRefinedPiSet_eq`,
  `Papers.arxiv_2512_15070.knapsackColRefinedPiSet_eq_piVarSetRefined`,
  `Papers.arxiv_2512_15070.piDecompSet_knapsackMip_three_eq`,
  `Papers.arxiv_2512_15070.card_piDecompSet_knapsackMip_three`,
  `Papers.arxiv_2512_15070.card_compl_piDecompSet_knapsackMip_three`,
  `Papers.arxiv_2512_15070.qDecomp_knapsackMip_three`,
  `Papers.arxiv_2512_15070.qMaxDecomp_knapsackMip`,
  `Papers.arxiv_2512_15070.knapsackMip_zephyrTargetGrid_witness`,
  `Papers.arxiv_2512_15070.isFormulationSymmetry_knapsackMip_iff`,
  `Papers.arxiv_2512_15070.knapsackSymmEquiv`,
  `Papers.arxiv_2512_15070.card_formulationSymmetrySubgroup_knapsackMip`,
  `Papers.arxiv_2512_15070.knapsackMip_varOrbit`,
  `Papers.arxiv_2512_15070.knapsackMip_qubo_swap01_and_swap34`,
  `Papers.arxiv_2512_15070.knapsackMip_refined_qubo_swap01`,
  `Papers.arxiv_2512_15070.knapsackMip_nontrivial_quboPlus_and_minSol`.
- **Appendix Table 1 deterministic verification**:
  `Papers.arxiv_2512_15070.TableOneRow`, `Papers.arxiv_2512_15070.tableOneRows`,
  `Papers.arxiv_2512_15070.tableOneRows_verified`,
  `Papers.arxiv_2512_15070.tableOneRows_mean_proportion_approx`,
  `Papers.arxiv_2512_15070.MipProblem.card_sym2_reducedQuboIdx`,
  `Papers.arxiv_2512_15070.MipProblem.card_sym2_reducedQuboMatrix_nonzero_le`,
  `Papers.arxiv_2512_15070.tableOneRows_numTerms_sym2_bound`.
- **Compiled source discrepancy witnesses**:
  `Papers.arxiv_2512_15070.knapsackMip_dim_ne`,
  `Papers.arxiv_2512_15070.knapsackMip_swapped_nu_mu_subscripts_ne`,
  `Papers.arxiv_2512_15070.exists_decompQuboPlus_selfFilter_mismatch`,
  `Papers.arxiv_2512_15070.knapsack_qFull_qReduced_ratio_mismatch`,
  `Papers.arxiv_2512_15070.knapsackMip_qDecomp_mismatch`,
  `Papers.arxiv_2512_15070.zephyr_target_grid_formula_mismatch`,
  `Papers.arxiv_2512_15070.knapsackMip_rVar_zero_eq_three_not_two`.

## Source correspondence

Formalizes Section 3.1 (`\label{sec:example}`, lines 331–360),
Section 3.2 (`MaxDecomp`, lines 367–380), Section 3.3 (target Zephyr grid $Z_g$, line 393, and
mean heuristic qubit proportion, line 395), and Appendix Table 1 (`\label{tab:dwave-embeddings}`,
lines 416–435) of `00ipco.tex` (`arXiv:2512.15070v1`), together with genuine-carrier witnesses for
compiled source discrepancies.

## Formalization notes

- Section 1 (`00ipco.tex`, line 58): matrix dimension $m \times n$ vs. "$n \times m$"
  (`knapsackMip_dim_ne`).
- Section 2.2 (`00ipco.tex`, line 182): swapped summation/argument indices in $\nu$ and $\mu$
  (`knapsackMip_swapped_nu_mu_subscripts_ne`).
- Section 2.3 (`00ipco.tex`, line 323): self-filtered constraint column sum
  $\sum_{i \in r(i)} \sigma_{i i'} = 1$ vs. $\sum_{i \in r(i')} \sigma_{i i'} = 1$
  (`exists_decompQuboPlus_selfFilter_mismatch`).
- Section 3.1 (`00ipco.tex`, lines 342–344, 359): unrefined vs. column-coefficient-refined
  reasonable classes $r(1), r(2), r(3)$ (`knapsackMip_rVar_zero_eq_three_not_two`), inverted
  ratio $q_{\mathrm{Full}} / q_{\mathrm{Reduced}} = 0.32$
  (`knapsack_qFull_qReduced_ratio_mismatch`), and $q_{\mathrm{Decomp}}$ on $\Pi_4$ reported as $13$
  rather than $13 + \mu = 14$ (`knapsackMip_qDecomp_mismatch`).
- Section 3.3 (`00ipco.tex`, line 393): target Zephyr grid written $g = (\mu + \mu + 8)/16$
  rather than $\lceil (\nu + \mu + 8) / 16 \rceil$ (`zephyr_target_grid_formula_mismatch`).
-/

public section

namespace Papers.arxiv_2512_15070

open SimpleGraph
open scoped Matrix
open PaperLib

/-! ### 1. `MaxDecomp` size bounds and target Zephyr grid selection -/

namespace MipProblem

variable {m n : ℕ} (P : MipProblem m n)

/-- Maximum decomposed QUBO variable count `MaxDecomp` across all variable classes `j : Fin n`,
defaulting to `P.mu` when `n = 0`. -/
noncomputable def qMaxDecomp : ℕ :=
  if h : 0 < n then Finset.univ.sup' ⟨⟨0, h⟩, Finset.mem_univ _⟩ (fun j ↦ P.qDecomp j) else P.mu

lemma qMaxDecomp_def :
    P.qMaxDecomp =
      if h : 0 < n then
        Finset.univ.sup' ⟨⟨0, h⟩, Finset.mem_univ _⟩ (fun j ↦ P.qDecomp j)
      else P.mu := by rfl

/-- Every single-class decomposition size `P.qDecomp j` is bounded above by `P.qMaxDecomp`. -/
theorem qDecomp_le_qMaxDecomp (j : Fin n) : P.qDecomp j ≤ P.qMaxDecomp := by
  rw [P.qMaxDecomp_def]
  split_ifs with hn
  · exact Finset.le_sup' (fun k ↦ P.qDecomp k) (Finset.mem_univ j)
  · exact absurd (Nat.zero_lt_of_lt j.2) hn

/-- Lower bound `n + m ≤ P.qMaxDecomp`. -/
theorem le_qMaxDecomp : n + m ≤ P.qMaxDecomp := by
  by_cases hn : 0 < n
  · exact (P.le_qDecomp ⟨0, hn⟩).trans (P.qDecomp_le_qMaxDecomp ⟨0, hn⟩)
  · have hn0 : n = 0 := Nat.eq_zero_of_not_pos hn
    subst hn0
    rw [P.qMaxDecomp_def, zero_add]
    simp [P.le_mu]

/-- Upper bound `P.qMaxDecomp ≤ P.qReduced` comparing `MaxDecomp` and Reduced QUBO sizes. -/
theorem qMaxDecomp_le_qReduced : P.qMaxDecomp ≤ P.qReduced := by
  rw [P.qMaxDecomp_def]
  split_ifs with hn
  · exact Finset.sup'_le _ _ fun j _ ↦ P.qDecomp_le_qReduced j
  · rw [P.qReduced_def]
    omega

/-- Upper bound `P.qMaxDecomp ≤ qFull m n` comparing `MaxDecomp` and Full QUBO sizes. -/
theorem qMaxDecomp_le_qFull : P.qMaxDecomp ≤ qFull m n :=
  P.qMaxDecomp_le_qReduced.trans P.qReduced_le_qFull

/-- Extremal characterization: `P.qReduced = qFull m n` if and only if all variables share a
single reasonable class and all constraints share a single reasonable class. -/
theorem qReduced_eq_qFull_iff :
    P.qReduced = qFull m n ↔
      (∀ j : Fin n, P.rVar j = Finset.univ) ∧ ∀ i : Fin m, P.rCon i = Finset.univ := by
  rw [P.qReduced_def, qFull_def, sq, sq]
  have hnu := P.nu_le_sq
  have hmu := P.mu_le_sq
  have hVar : P.nu = n * n ↔ ∀ j : Fin n, P.rVar j = Finset.univ := by
    rw [P.nu_def]
    have hsum : (∑ _ : Fin n, n) = n * n := by simp
    rw [← hsum, Finset.sum_eq_sum_iff_of_le (fun j _ ↦ P.card_rVar_le j)]
    simp only [Finset.mem_univ, forall_true_left]
    exact forall_congr' fun j ↦
      ⟨fun h ↦ Finset.eq_univ_of_card (P.rVar j) (by simpa using h), fun h ↦ by simp [h]⟩
  have hCon : P.mu = m * m ↔ ∀ i : Fin m, P.rCon i = Finset.univ := by
    rw [P.mu_def]
    have hle : ∀ i : Fin m, (P.rCon i).card ≤ m := fun i ↦ by simpa using (P.rCon i).card_le_univ
    have hsum : (∑ _ : Fin m, m) = m * m := by simp
    rw [← hsum, Finset.sum_eq_sum_iff_of_le (fun i _ ↦ hle i)]
    simp only [Finset.mem_univ, forall_true_left]
    exact forall_congr' fun i ↦
      ⟨fun h ↦ Finset.eq_univ_of_card (P.rCon i) (by simpa using h), fun h ↦ by simp [h]⟩
  rw [← hVar, ← hCon]
  omega

/-- Target Zephyr grid parameter `g = ⌈(qReduced + 8) / 16⌉` capable of embedding `K_{ν + μ}`. -/
noncomputable def zephyrTargetGrid : ℕ :=
  Nat.ceil (((P.qReduced : ℝ) + 8) / 16)

lemma zephyrTargetGrid_def :
    P.zephyrTargetGrid = Nat.ceil (((P.qReduced : ℝ) + 8) / 16) := by rfl

/-- The target Zephyr graph `Z_{P.zephyrTargetGrid}` admits `K_{P.qReduced}` as a clique minor. -/
theorem hasCliqueMinor_zephyrTargetGrid :
    (zephyrGraph P.zephyrTargetGrid 4).HasCliqueMinor P.qReduced := by
  have hgrid : 1 ≤ P.zephyrTargetGrid ∧ P.qReduced + 8 ≤ 16 * P.zephyrTargetGrid := by
    rw [← natCeil_zephyrGrid_le_iff, ← P.zephyrTargetGrid_def]
  have hcap : (P.qReduced + 8 : ℝ) ^ 2 / 8 + P.qReduced + 8 ≤
      (Fintype.card (ZephyrVertex P.zephyrTargetGrid 4) : ℝ) := by
    rw [card_zephyrVertex_four]
    push_cast
    exact (zephyrQubitBound_iff P.qReduced P.zephyrTargetGrid).mpr hgrid
  rw [hasCliqueMinor_iff]
  exact ⟨fun v ↦ zephyrBranchSet P.zephyrTargetGrid v.1,
    isMinorModel_of_qubit_bound (⊤ : SimpleGraph (Fin P.qReduced)) hcap⟩

end MipProblem

/-! ### 2. Pure-integer 7-variable knapsack MIP example and Figure 3 masks -/

/-- The 1-constraint, 7-variable pure-integer knapsack MIP
`max {x₁ + x₂ + x₃ + 2 x₄ + 2 x₅ + 2 x₆ + 3 x₇ : x₁ + x₂ + 2 x₃ + x₄ + x₅ + x₆ + x₇ ≤ 100,
x ∈ ℤ⁷}`. -/
def knapsackMip : MipProblem 1 7 where
  numInt := 7
  numInt_le := le_rfl
  obj := ![1, 1, 1, 2, 2, 2, 3]
  coeff := Matrix.of ![![1, 1, 2, 1, 1, 1, 1]]
  rhs := ![100]

lemma knapsackMip_def :
    knapsackMip =
      { numInt := 7
        numInt_le := le_rfl
        obj := ![1, 1, 1, 2, 2, 2, 3]
        coeff := Matrix.of ![![1, 1, 2, 1, 1, 1, 1]]
        rhs := ![100] } := by rfl

@[simp, grind =]
lemma knapsackMip_numInt : knapsackMip.numInt = 7 := by rfl

/-- Evaluating `knapsackMip.coeff *ᵥ 1` at the unique constraint gives `8`. -/
theorem knapsackMip_mulVec_one : (knapsackMip.coeff *ᵥ 1) 0 = 8 := by
  norm_num [knapsackMip_def, Matrix.mulVec, dotProduct, Fin.sum_univ_seven]

/-- The zero vector `0 : Fin 7 → ℝ` is feasible for `knapsackMip`. -/
theorem isFeasible_knapsackMip_zero : knapsackMip.IsFeasible 0 := by
  rw [knapsackMip.isFeasible_iff, knapsackMip.mem_feasibleSet_iff]
  refine ⟨fun i ↦ ?_, fun j _ ↦ ⟨0, by simp⟩⟩
  fin_cases i
  norm_num [knapsackMip_def, Matrix.mulVec, dotProduct, Fin.sum_univ_seven]

/-- The all-ones vector `1 : Fin 7 → ℝ` is feasible for `knapsackMip` (`8 ≤ 100`). -/
theorem isFeasible_knapsackMip_one : knapsackMip.IsFeasible 1 := by
  rw [knapsackMip.isFeasible_iff, knapsackMip.mem_feasibleSet_iff]
  refine ⟨fun i ↦ ?_, fun j _ ↦ ⟨1, by simp⟩⟩
  have hi : i = 0 := Subsingleton.elim i 0
  subst hi
  rw [knapsackMip_mulVec_one]
  norm_num [knapsackMip_def]

/-- Nonemptiness of `knapsackMip.feasibleSet`. -/
theorem knapsackMip_feasibleSet_nonempty : knapsackMip.feasibleSet.Nonempty :=
  ⟨1, knapsackMip.isFeasible_iff.mp isFeasible_knapsackMip_one⟩

/-- Every variable of `knapsackMip` appears with nonzero coefficient in the unique constraint. -/
theorem varSupportCard_knapsackMip (j : Fin 7) : knapsackMip.varSupportCard j = 1 := by
  rw [knapsackMip.varSupportCard_def, Finset.card_eq_one]
  refine ⟨0, ?_⟩
  ext i
  have hi : i = 0 := Subsingleton.elim i 0
  subst hi
  fin_cases j <;> simp [knapsackMip_def]

/-- Base reasonable variable classes `knapsackMip.rVar j` (integrality domain and objective
coefficient) and constraint class `knapsackMip.rCon 0` on `knapsackMip`. -/
theorem knapsackMip_rVar :
    knapsackMip.rVar 0 = {0, 1, 2} ∧ knapsackMip.rVar 1 = {0, 1, 2} ∧
    knapsackMip.rVar 2 = {0, 1, 2} ∧ knapsackMip.rVar 3 = {3, 4, 5} ∧
    knapsackMip.rVar 4 = {3, 4, 5} ∧ knapsackMip.rVar 5 = {3, 4, 5} ∧
    knapsackMip.rVar 6 = {6} ∧ knapsackMip.rCon 0 = {0} := by
  have hr0 : knapsackMip.rVar 0 = {0, 1, 2} := by
    ext k; rw [knapsackMip.mem_rVar_iff]; fin_cases k <;> simp [knapsackMip_def]
  have hr3 : knapsackMip.rVar 3 = {3, 4, 5} := by
    ext k; rw [knapsackMip.mem_rVar_iff]; fin_cases k <;> simp [knapsackMip_def]
  have hr6 : knapsackMip.rVar 6 = {6} := by
    ext k; rw [knapsackMip.mem_rVar_iff]; fin_cases k <;> simp [knapsackMip_def]
  have hc0 : knapsackMip.rCon 0 = {0} := by ext i; fin_cases i; simp [knapsackMip.mem_rCon_iff]
  refine ⟨hr0, ?_, ?_, hr3, ?_, ?_, hr6, hc0⟩
  · exact (knapsackMip.rVar_eq_of_mem (j := 0) (j' := 1) (by rw [hr0]; decide)).trans hr0
  · exact (knapsackMip.rVar_eq_of_mem (j := 0) (j' := 2) (by rw [hr0]; decide)).trans hr0
  · exact (knapsackMip.rVar_eq_of_mem (j := 3) (j' := 4) (by rw [hr3]; decide)).trans hr3
  · exact (knapsackMip.rVar_eq_of_mem (j := 3) (j' := 5) (by rw [hr3]; decide)).trans hr3

/-- Full QUBO variable count `qFull 1 7 = 50` for `knapsackMip`. -/
theorem qFull_knapsackMip : qFull 1 7 = 50 := by norm_num

/-- Unrefined `ν = 19`, `μ = 1`, `qReduced = 20`, and excluded `π`-entry count `30` on
`knapsackMip`. -/
theorem knapsackMip_base_counts :
    knapsackMip.nu = 19 ∧ knapsackMip.mu = 1 ∧
    knapsackMip.qReduced = 20 ∧ (knapsackMip.piVarSetᶜ).card = 30 := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, hc0⟩ := knapsackMip_rVar
  have hnu : knapsackMip.nu = 19 := by
    rw [knapsackMip.nu_def, Fin.sum_univ_seven, h0, h1, h2, h3, h4, h5, h6]; decide
  have hmu : knapsackMip.mu = 1 := by rw [knapsackMip.mu_def, Fin.sum_univ_one, hc0]; decide
  have hq : knapsackMip.qReduced = 20 := by rw [knapsackMip.qReduced_def, hnu, hmu]
  have hcompl : (knapsackMip.piVarSetᶜ).card = 30 := by
    rw [Finset.card_compl, knapsackMip.card_piVarSet, hnu]; norm_num
  exact ⟨hnu, hmu, hq, hcompl⟩

/-- Column-coefficient-refined reasonable variable classes `rVarRefined (coeff 0)` on
`knapsackMip`, separating `x₃` (`coeff 0 2 = 2`) from `{x₁, x₂}` (`coeff 0 j = 1`). -/
noncomputable def knapsackColRefinedRVar (j : Fin 7) : Finset (Fin 7) :=
  knapsackMip.rVarRefined (fun k ↦ knapsackMip.coeff 0 k) j

lemma knapsackColRefinedRVar_def (j : Fin 7) :
    knapsackColRefinedRVar j = knapsackMip.rVarRefined (fun k ↦ knapsackMip.coeff 0 k) j := by rfl

@[simp, grind =]
lemma mem_knapsackColRefinedRVar_iff {j k : Fin 7} :
    k ∈ knapsackColRefinedRVar j ↔
      knapsackMip.obj k = knapsackMip.obj j ∧
        knapsackMip.coeff 0 k = knapsackMip.coeff 0 j := by
  rw [knapsackColRefinedRVar_def, knapsackMip.mem_rVarRefined_iff,
    knapsackMip.varClassKey_apply, knapsackMip.varClassKey_apply,
    varSupportCard_knapsackMip, varSupportCard_knapsackMip]
  simp

/-- Column-refined variable pair set `Π` on `knapsackMip` consisting of pairs `(j, j')` with
`j' ∈ knapsackColRefinedRVar j`. -/
noncomputable def knapsackColRefinedPiSet : Finset (Fin 7 × Fin 7) :=
  @Finset.filter (Fin 7 × Fin 7) (fun p ↦ p.2 ∈ knapsackColRefinedRVar p.1)
    (Classical.decPred _) Finset.univ

lemma knapsackColRefinedPiSet_def :
    knapsackColRefinedPiSet =
      @Finset.filter (Fin 7 × Fin 7) (fun p ↦ p.2 ∈ knapsackColRefinedRVar p.1)
        (Classical.decPred _) Finset.univ := by rfl

@[simp, grind =]
lemma mem_knapsackColRefinedPiSet_iff {p : Fin 7 × Fin 7} :
    p ∈ knapsackColRefinedPiSet ↔ p.2 ∈ knapsackColRefinedRVar p.1 := by
  simp [knapsackColRefinedPiSet]

/-- Exact column-refined reasonable variable classes `{0, 1}`, `{0, 1}`, `{2}`, `{3, 4, 5}`,
`{3, 4, 5}`, `{3, 4, 5}`, `{6}` of `knapsackMip`. -/
theorem knapsackColRefinedRVar_eq :
    knapsackColRefinedRVar 0 = {0, 1} ∧ knapsackColRefinedRVar 1 = {0, 1} ∧
    knapsackColRefinedRVar 2 = {2} ∧ knapsackColRefinedRVar 3 = {3, 4, 5} ∧
    knapsackColRefinedRVar 4 = {3, 4, 5} ∧ knapsackColRefinedRVar 5 = {3, 4, 5} ∧
    knapsackColRefinedRVar 6 = {6} := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (ext k; rw [mem_knapsackColRefinedRVar_iff]; fin_cases k <;> simp [knapsackMip_def])

/-- Column-refined variable counts on `knapsackMip`: `15` included `π` entries, `34` excluded `π`
entries (`49 - 15`), and `15 + μ = 16` total reduced variables. -/
theorem knapsackColRefined_counts :
    (∑ j : Fin 7, (knapsackColRefinedRVar j).card) = 15 ∧ knapsackColRefinedPiSet.card = 15 ∧
    (knapsackColRefinedPiSetᶜ).card = 34 ∧
    knapsackColRefinedPiSet.card + knapsackMip.mu = 16 := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6⟩ := knapsackColRefinedRVar_eq
  have hsum : (∑ j : Fin 7, (knapsackColRefinedRVar j).card) = 15 := by
    rw [Fin.sum_univ_seven, h0, h1, h2, h3, h4, h5, h6]; decide
  have hcard : knapsackColRefinedPiSet.card = 15 := by
    rw [← hsum, ← Finset.card_sigma Finset.univ knapsackColRefinedRVar]
    refine Finset.card_bij (fun p _ ↦ ⟨p.1, p.2⟩)
      (fun p hp ↦ Finset.mem_sigma.mpr ⟨Finset.mem_univ _, mem_knapsackColRefinedPiSet_iff.mp hp⟩)
      (fun a _ b _ hab ↦ Prod.ext (congr_arg Sigma.fst hab) (eq_of_heq (Sigma.ext_iff.mp hab).2))
      fun b hb ↦ ⟨(b.1, b.2), mem_knapsackColRefinedPiSet_iff.mpr (Finset.mem_sigma.mp hb).2, rfl⟩
  have hcompl : (knapsackColRefinedPiSetᶜ).card = 34 := by
    rw [Finset.card_compl, hcard]; norm_num
  exact ⟨hsum, hcard, hcompl, by rw [hcard, knapsackMip_base_counts.2.1]⟩

/-- Exact block-diagonal Figure 3 mask characterization of `knapsackColRefinedPiSet`:
`{0, 1} × {0, 1} ∪ {(2, 2)} ∪ {3, 4, 5} × {3, 4, 5} ∪ {(6, 6)}`. -/
theorem knapsackColRefinedPiSet_eq :
    knapsackColRefinedPiSet =
      ({0, 1} : Finset (Fin 7)) ×ˢ ({0, 1} : Finset (Fin 7)) ∪
        ({(2, 2)} : Finset (Fin 7 × Fin 7)) ∪
        ({3, 4, 5} : Finset (Fin 7)) ×ˢ ({3, 4, 5} : Finset (Fin 7)) ∪
        ({(6, 6)} : Finset (Fin 7 × Fin 7)) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6⟩ := knapsackColRefinedRVar_eq
  ext ⟨a, b⟩
  simp only [mem_knapsackColRefinedPiSet_iff, Finset.mem_union, Finset.mem_product,
    Finset.mem_singleton, Prod.mk.injEq]
  fin_cases a <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, h0, h1, h2, h3, h4, h5, h6] <;>
    fin_cases b <;> decide

/-- Equality between `knapsackColRefinedPiSet` and `knapsackMip.piVarSetRefined` under column
constraint-coefficient refinement `fun j ↦ knapsackMip.coeff 0 j`. -/
theorem knapsackColRefinedPiSet_eq_piVarSetRefined :
    knapsackColRefinedPiSet =
      knapsackMip.piVarSetRefined (fun j ↦ knapsackMip.coeff 0 j) := by
  ext p
  simp [knapsackColRefinedRVar_def]

/-- Exact Figure 3 mask characterization of `knapsackMip.piDecompSet 3` (`Π₄`):
`{3, 4, 5} × {3, 4, 5} ∪ {(0, 0), (1, 1), (2, 2), (6, 6)}`. -/
theorem piDecompSet_knapsackMip_three_eq :
    knapsackMip.piDecompSet 3 =
      ({3, 4, 5} : Finset (Fin 7)) ×ˢ ({3, 4, 5} : Finset (Fin 7)) ∪
        ({(0, 0), (1, 1), (2, 2), (6, 6)} : Finset (Fin 7 × Fin 7)) := by
  ext ⟨a, b⟩
  simp only [knapsackMip.mem_piDecompSet_iff, knapsackMip_rVar.2.2.2.1, Finset.mem_union,
    Finset.mem_product, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
  fin_cases a <;> fin_cases b <;> decide

/-- At `j = 3` (`x₄`, class `{3, 4, 5}`), `knapsackMip.piDecompSet 3` has `13` included `π`
entries. -/
theorem card_piDecompSet_knapsackMip_three : (knapsackMip.piDecompSet 3).card = 13 := by
  rw [knapsackMip.card_piDecompSet, knapsackMip_rVar.2.2.2.1]
  decide

/-- At `j = 3` (`x₄`), `(knapsackMip.piDecompSet 3)ᶜ` has `36` excluded `π` entries (`49 - 13`). -/
theorem card_compl_piDecompSet_knapsackMip_three :
    ((knapsackMip.piDecompSet 3)ᶜ).card = 36 := by
  rw [Finset.card_compl, card_piDecompSet_knapsackMip_three]
  norm_num

/-- Decomposed QUBO variable count `knapsackMip.qDecomp 3 = 14` (`13` in `Π₄` plus `μ = 1`). -/
theorem qDecomp_knapsackMip_three : knapsackMip.qDecomp 3 = 14 := by
  rw [knapsackMip.qDecomp_def, knapsackMip_rVar.2.2.2.1, knapsackMip_base_counts.2.1]
  decide

/-- Maximum decomposed QUBO size `knapsackMip.qMaxDecomp = 14`. -/
theorem qMaxDecomp_knapsackMip : knapsackMip.qMaxDecomp = 14 := by
  apply le_antisymm
  · rw [knapsackMip.qMaxDecomp_def]
    split_ifs with hpos
    · refine Finset.sup'_le _ _ fun j _ ↦ ?_
      obtain ⟨h0, h1, h2, h3, h4, h5, h6, _⟩ := knapsackMip_rVar
      rw [knapsackMip.qDecomp_def, knapsackMip_base_counts.2.1]
      fin_cases j <;> dsimp only <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
      · rw [h0]; decide
      · rw [h1]; decide
      · rw [h2]; decide
      · rw [h3]; decide
      · rw [h4]; decide
      · rw [h5]; decide
      · rw [h6]; decide
    · exact absurd (by decide : 0 < 7) hpos
  · exact qDecomp_knapsackMip_three ▸ knapsackMip.qDecomp_le_qMaxDecomp 3

/-- Concrete `MaxDecomp` and target Zephyr grid witness on `knapsackMip`:
`knapsackMip.qMaxDecomp = 14 ≤ 20 = knapsackMip.qReduced`, `knapsackMip.zephyrTargetGrid = 2`
(`160` qubits), and `Z_2` admits both `K_{20}` (`qReduced`) and `K_{14}` (`qMaxDecomp`) as clique
minors. -/
theorem knapsackMip_zephyrTargetGrid_witness :
    knapsackMip.qMaxDecomp = 14 ∧
    knapsackMip.qMaxDecomp ≤ knapsackMip.qReduced ∧
    knapsackMip.zephyrTargetGrid = 2 ∧
    Fintype.card (ZephyrVertex knapsackMip.zephyrTargetGrid 4) = 160 ∧
    (zephyrGraph knapsackMip.zephyrTargetGrid 4).HasCliqueMinor knapsackMip.qReduced ∧
    (zephyrGraph knapsackMip.zephyrTargetGrid 4).HasCliqueMinor knapsackMip.qMaxDecomp := by
  have hgrid : knapsackMip.zephyrTargetGrid = 2 := by
    rw [knapsackMip.zephyrTargetGrid_def, knapsackMip_base_counts.2.2.1,
      Nat.ceil_eq_iff (by decide)]
    norm_num
  have hcard : Fintype.card (ZephyrVertex knapsackMip.zephyrTargetGrid 4) = 160 := by
    rw [hgrid, card_zephyrVertex_four]
    norm_num
  have hcapMax : (knapsackMip.qMaxDecomp + 8 : ℝ) ^ 2 / 8 + knapsackMip.qMaxDecomp + 8 ≤
      (Fintype.card (ZephyrVertex knapsackMip.zephyrTargetGrid 4) : ℝ) := by
    rw [qMaxDecomp_knapsackMip, hcard]
    norm_num
  have hMinorMax :
      (zephyrGraph knapsackMip.zephyrTargetGrid 4).HasCliqueMinor knapsackMip.qMaxDecomp := by
    rw [hasCliqueMinor_iff]
    exact ⟨fun v ↦ zephyrBranchSet knapsackMip.zephyrTargetGrid v.1,
      isMinorModel_of_qubit_bound (⊤ : SimpleGraph (Fin knapsackMip.qMaxDecomp)) hcapMax⟩
  exact ⟨qMaxDecomp_knapsackMip, knapsackMip.qMaxDecomp_le_qReduced, hgrid, hcard,
    knapsackMip.hasCliqueMinor_zephyrTargetGrid, hMinorMax⟩

/-! ### 3. Formulation symmetry group `S₂ × S₃`, exact orbits, and QUBO evaluations -/

/-- Exact characterization of formulation symmetries of `knapsackMip`: permutations stabilizing
`{0, 1}`, fixing `2`, stabilizing `{3, 4, 5}`, and fixing `6`. -/
theorem isFormulationSymmetry_knapsackMip_iff (π : Equiv.Perm (Fin 7)) :
    knapsackMip.IsFormulationSymmetry π ↔
      (∀ j : Fin 7, j ∈ ({0, 1} : Finset (Fin 7)) → π j ∈ ({0, 1} : Finset (Fin 7))) ∧
        π 2 = 2 ∧
        (∀ j : Fin 7, j ∈ ({3, 4, 5} : Finset (Fin 7)) → π j ∈ ({3, 4, 5} : Finset (Fin 7))) ∧
        π 6 = 6 := by
  rw [knapsackMip.isFormulationSymmetry_iff]
  constructor
  · rintro ⟨σ, hPair⟩
    have hσ0 : σ 0 = 0 := Subsingleton.elim (σ 0) 0
    have hMem : ∀ j : Fin 7, π j ∈ knapsackColRefinedRVar j := fun j ↦ by
      rw [mem_knapsackColRefinedRVar_iff]
      rcases knapsackMip.isFormulationSymmetryPair_iff.mp hPair with ⟨_, hObj, _, hMat⟩
      exact ⟨congrFun hObj j, by
        have hm := hMat 0 j
        rwa [hσ0] at hm⟩
    obtain ⟨h0, h1, h2, h3, h4, h5, h6⟩ := knapsackColRefinedRVar_eq
    refine ⟨fun j hj ↦ ?_, Finset.mem_singleton.mp (h2 ▸ hMem 2),
      fun j hj ↦ ?_, Finset.mem_singleton.mp (h6 ▸ hMem 6)⟩
    · fin_cases j <;> simp at hj
      · simpa [h0] using hMem 0
      · simpa [h1] using hMem 1
    · fin_cases j <;> simp at hj
      · simpa [h3] using hMem 3
      · simpa [h4] using hMem 4
      · simpa [h5] using hMem 5
  · rintro ⟨h01, h2, h345, h6⟩
    have hBoth : ∀ j : Fin 7,
        knapsackMip.obj (π j) = knapsackMip.obj j ∧
          knapsackMip.coeff 0 (π j) = knapsackMip.coeff 0 j := fun j ↦ by
      fin_cases j <;> dsimp only <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
      · have hm := h01 0 (by decide)
        generalize π 0 = k at hm ⊢; fin_cases k <;> simp [knapsackMip_def] at hm ⊢
      · have hm := h01 1 (by decide)
        generalize π 1 = k at hm ⊢; fin_cases k <;> simp [knapsackMip_def] at hm ⊢
      · simp [h2, knapsackMip_def]
      · have hm := h345 3 (by decide)
        generalize π 3 = k at hm ⊢; fin_cases k <;> simp [knapsackMip_def] at hm ⊢
      · have hm := h345 4 (by decide)
        generalize π 4 = k at hm ⊢; fin_cases k <;> simp [knapsackMip_def] at hm ⊢
      · have hm := h345 5 (by decide)
        generalize π 5 = k at hm ⊢; fin_cases k <;> simp [knapsackMip_def] at hm ⊢
      · simp [h6, knapsackMip_def]
    refine ⟨1, knapsackMip.isFormulationSymmetryPair_iff.mpr
      ⟨fun j ↦ by simp [(π j).2, j.2], funext fun j ↦ (hBoth j).1, rfl, fun i j ↦ ?_⟩⟩
    have hi : i = 0 := Subsingleton.elim i 0
    subst hi
    exact (hBoth j).2

private def knapsackBlockTo : Fin 7 → (Fin 2 ⊕ Fin 3) ⊕ Fin 2
  | ⟨0, _⟩ => Sum.inl (Sum.inl 0)
  | ⟨1, _⟩ => Sum.inl (Sum.inl 1)
  | ⟨2, _⟩ => Sum.inr 0
  | ⟨3, _⟩ => Sum.inl (Sum.inr 0)
  | ⟨4, _⟩ => Sum.inl (Sum.inr 1)
  | ⟨5, _⟩ => Sum.inl (Sum.inr 2)
  | ⟨6, _⟩ => Sum.inr 1

private def knapsackBlockInv : (Fin 2 ⊕ Fin 3) ⊕ Fin 2 → Fin 7
  | Sum.inl (Sum.inl ⟨0, _⟩) => 0
  | Sum.inl (Sum.inl ⟨1, _⟩) => 1
  | Sum.inl (Sum.inr ⟨0, _⟩) => 3
  | Sum.inl (Sum.inr ⟨1, _⟩) => 4
  | Sum.inl (Sum.inr ⟨2, _⟩) => 5
  | Sum.inr ⟨0, _⟩ => 2
  | Sum.inr ⟨1, _⟩ => 6

private def knapsackBlockEquiv : Fin 7 ≃ (Fin 2 ⊕ Fin 3) ⊕ Fin 2 where
  toFun := knapsackBlockTo
  invFun := knapsackBlockInv
  left_inv j := by fin_cases j <;> rfl
  right_inv z := by
    rcases z with (a | b) | c
    · fin_cases a <;> rfl
    · fin_cases b <;> rfl
    · fin_cases c <;> rfl

private def embedKnapsackPerm (p : Equiv.Perm (Fin 2) × Equiv.Perm (Fin 3)) :
    Equiv.Perm (Fin 7) :=
  knapsackBlockEquiv.trans
    ((Equiv.sumCongr (Equiv.sumCongr p.1 p.2) (Equiv.refl (Fin 2))).trans
      knapsackBlockEquiv.symm)

private lemma isFormulationSymmetry_embedKnapsackPerm
    (p : Equiv.Perm (Fin 2) × Equiv.Perm (Fin 3)) :
    knapsackMip.IsFormulationSymmetry (embedKnapsackPerm p) := by
  rw [isFormulationSymmetry_knapsackMip_iff]
  refine ⟨fun j hj ↦ ?_, rfl, fun j hj ↦ ?_, rfl⟩
  · fin_cases j <;> simp at hj
    · change knapsackBlockInv (Sum.inl (Sum.inl (p.1 0))) ∈ ({0, 1} : Finset (Fin 7))
      generalize p.1 0 = a; fin_cases a <;> decide
    · change knapsackBlockInv (Sum.inl (Sum.inl (p.1 1))) ∈ ({0, 1} : Finset (Fin 7))
      generalize p.1 1 = a; fin_cases a <;> decide
  · fin_cases j <;> simp at hj
    · change knapsackBlockInv (Sum.inl (Sum.inr (p.2 0))) ∈ ({3, 4, 5} : Finset (Fin 7))
      generalize p.2 0 = b; fin_cases b <;> decide
    · change knapsackBlockInv (Sum.inl (Sum.inr (p.2 1))) ∈ ({3, 4, 5} : Finset (Fin 7))
      generalize p.2 1 = b; fin_cases b <;> decide
    · change knapsackBlockInv (Sum.inl (Sum.inr (p.2 2))) ∈ ({3, 4, 5} : Finset (Fin 7))
      generalize p.2 2 = b; fin_cases b <;> decide

private def proj01 (k : Fin 7) : Fin 2 :=
  if k = 0 then 0 else 1

private lemma embed01_proj01 {k : Fin 7} (hk : k ∈ ({0, 1} : Finset (Fin 7))) :
    (![(0 : Fin 7), 1] : Fin 2 → Fin 7) (proj01 k) = k := by
  fin_cases k <;> simp [proj01] at hk ⊢

private def extractPerm01 (g : knapsackMip.formulationSymmetrySubgroup) : Equiv.Perm (Fin 2) where
  toFun a := proj01 (g.1 (![(0 : Fin 7), 1] a))
  invFun a := proj01 ((g⁻¹).1 (![(0 : Fin 7), 1] a))
  left_inv a := by
    dsimp only
    have hg := (isFormulationSymmetry_knapsackMip_iff g.1).mp
      (knapsackMip.mem_formulationSymmetrySubgroup_iff.mp g.2)
    have hmem : (![(0 : Fin 7), 1] a) ∈ ({0, 1} : Finset (Fin 7)) := by fin_cases a <;> decide
    rw [embed01_proj01 (hg.1 _ hmem)]
    change proj01 (g.1.symm (g.1 _)) = a
    rw [g.1.symm_apply_apply]
    fin_cases a <;> rfl
  right_inv a := by
    dsimp only
    have hginv := (isFormulationSymmetry_knapsackMip_iff (g⁻¹).1).mp
      (knapsackMip.mem_formulationSymmetrySubgroup_iff.mp (g⁻¹).2)
    have hmem : (![(0 : Fin 7), 1] a) ∈ ({0, 1} : Finset (Fin 7)) := by fin_cases a <;> decide
    rw [embed01_proj01 (hginv.1 _ hmem)]
    change proj01 (g.1 (g.1.symm _)) = a
    rw [g.1.apply_symm_apply]
    fin_cases a <;> rfl

private def proj345 (k : Fin 7) : Fin 3 :=
  if k = 3 then 0 else if k = 4 then 1 else 2

private lemma embed345_proj345 {k : Fin 7} (hk : k ∈ ({3, 4, 5} : Finset (Fin 7))) :
    (![(3 : Fin 7), 4, 5] : Fin 3 → Fin 7) (proj345 k) = k := by
  fin_cases k <;> simp [proj345] at hk ⊢

private def extractPerm345 (g : knapsackMip.formulationSymmetrySubgroup) :
    Equiv.Perm (Fin 3) where
  toFun b := proj345 (g.1 (![(3 : Fin 7), 4, 5] b))
  invFun b := proj345 ((g⁻¹).1 (![(3 : Fin 7), 4, 5] b))
  left_inv b := by
    dsimp only
    have hg := (isFormulationSymmetry_knapsackMip_iff g.1).mp
      (knapsackMip.mem_formulationSymmetrySubgroup_iff.mp g.2)
    have hmem : (![(3 : Fin 7), 4, 5] b) ∈ ({3, 4, 5} : Finset (Fin 7)) := by
      fin_cases b <;> decide
    rw [embed345_proj345 (hg.2.2.1 _ hmem)]
    change proj345 (g.1.symm (g.1 _)) = b
    rw [g.1.symm_apply_apply]
    fin_cases b <;> rfl
  right_inv b := by
    dsimp only
    have hginv := (isFormulationSymmetry_knapsackMip_iff (g⁻¹).1).mp
      (knapsackMip.mem_formulationSymmetrySubgroup_iff.mp (g⁻¹).2)
    have hmem : (![(3 : Fin 7), 4, 5] b) ∈ ({3, 4, 5} : Finset (Fin 7)) := by
      fin_cases b <;> decide
    rw [embed345_proj345 (hginv.2.2.1 _ hmem)]
    change proj345 (g.1 (g.1.symm _)) = b
    rw [g.1.apply_symm_apply]
    fin_cases b <;> rfl

/-- Explicit group isomorphism `knapsackMip.formulationSymmetrySubgroup ≃* S₂ × S₃`. -/
def knapsackSymmEquiv :
    knapsackMip.formulationSymmetrySubgroup ≃* Equiv.Perm (Fin 2) × Equiv.Perm (Fin 3) :=
  MulEquiv.symm
    { toFun := fun p ↦
        ⟨embedKnapsackPerm p,
          knapsackMip.mem_formulationSymmetrySubgroup_iff.mpr
            (isFormulationSymmetry_embedKnapsackPerm p)⟩
      invFun := fun g ↦ (extractPerm01 g, extractPerm345 g)
      left_inv := fun ⟨α, β⟩ ↦ by
        dsimp only
        refine Prod.ext (Equiv.ext fun a ↦ ?_) (Equiv.ext fun b ↦ ?_)
        · fin_cases a <;> dsimp only [extractPerm01, Equiv.coe_fn_mk]
          · change proj01 (knapsackBlockInv (Sum.inl (Sum.inl (α 0)))) = α 0
            generalize α 0 = u; fin_cases u <;> rfl
          · change proj01 (knapsackBlockInv (Sum.inl (Sum.inl (α 1)))) = α 1
            generalize α 1 = u; fin_cases u <;> rfl
        · fin_cases b <;> dsimp only [extractPerm345, Equiv.coe_fn_mk]
          · change proj345 (knapsackBlockInv (Sum.inl (Sum.inr (β 0)))) = β 0
            generalize β 0 = v; fin_cases v <;> rfl
          · change proj345 (knapsackBlockInv (Sum.inl (Sum.inr (β 1)))) = β 1
            generalize β 1 = v; fin_cases v <;> rfl
          · change proj345 (knapsackBlockInv (Sum.inl (Sum.inr (β 2)))) = β 2
            generalize β 2 = v; fin_cases v <;> rfl
      right_inv := fun g ↦ by
        have hg := (isFormulationSymmetry_knapsackMip_iff g.1).mp
          (knapsackMip.mem_formulationSymmetrySubgroup_iff.mp g.2)
        apply Subtype.ext
        ext j
        dsimp only
        fin_cases j <;> dsimp only <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
        · have hm := hg.1 0 (by decide)
          change (knapsackBlockInv (Sum.inl (Sum.inl (proj01 (g.1 0))))).1 = (g.1 0).1
          generalize g.1 0 = k at hm ⊢; fin_cases k <;> simp [proj01, knapsackBlockInv] at hm ⊢
        · have hm := hg.1 1 (by decide)
          change (knapsackBlockInv (Sum.inl (Sum.inl (proj01 (g.1 1))))).1 = (g.1 1).1
          generalize g.1 1 = k at hm ⊢; fin_cases k <;> simp [proj01, knapsackBlockInv] at hm ⊢
        · exact congrArg Fin.val hg.2.1.symm
        · have hm := hg.2.2.1 3 (by decide)
          change (knapsackBlockInv (Sum.inl (Sum.inr (proj345 (g.1 3))))).1 = (g.1 3).1
          generalize g.1 3 = k at hm ⊢; fin_cases k <;> simp [proj345, knapsackBlockInv] at hm ⊢
        · have hm := hg.2.2.1 4 (by decide)
          change (knapsackBlockInv (Sum.inl (Sum.inr (proj345 (g.1 4))))).1 = (g.1 4).1
          generalize g.1 4 = k at hm ⊢; fin_cases k <;> simp [proj345, knapsackBlockInv] at hm ⊢
        · have hm := hg.2.2.1 5 (by decide)
          change (knapsackBlockInv (Sum.inl (Sum.inr (proj345 (g.1 5))))).1 = (g.1 5).1
          generalize g.1 5 = k at hm ⊢; fin_cases k <;> simp [proj345, knapsackBlockInv] at hm ⊢
        · exact congrArg Fin.val hg.2.2.2.symm
      map_mul' := fun p q ↦ by
        apply Subtype.ext
        ext j
        change (embedKnapsackPerm (p * q) j).1 = (embedKnapsackPerm p (embedKnapsackPerm q j)).1
        dsimp only [embedKnapsackPerm, Equiv.trans_apply]
        rw [knapsackBlockEquiv.apply_symm_apply]
        generalize knapsackBlockEquiv j = z
        rcases z with (a | b) | c <;> rfl }

/-- The formulation symmetry group of `knapsackMip` has exact cardinality `2! · 3! = 12`. -/
theorem card_formulationSymmetrySubgroup_knapsackMip :
    Nat.card knapsackMip.formulationSymmetrySubgroup = 12 := by
  rw [Nat.card_congr knapsackSymmEquiv.toEquiv, Nat.card_prod, Nat.card_perm, Nat.card_perm,
    Nat.card_fin, Nat.card_fin]
  norm_num

private lemma isFormulationSymmetry_swap01 :
    knapsackMip.IsFormulationSymmetry (Equiv.swap (0 : Fin 7) 1) := by
  rw [isFormulationSymmetry_knapsackMip_iff]
  refine ⟨fun j hj ↦ ?_, by decide, fun j hj ↦ ?_, by decide⟩
  · fin_cases j <;> simp at hj <;> decide
  · fin_cases j <;> simp at hj <;> decide

private lemma isFormulationSymmetry_swap34 :
    knapsackMip.IsFormulationSymmetry (Equiv.swap (3 : Fin 7) 4) := by
  rw [isFormulationSymmetry_knapsackMip_iff]
  refine ⟨fun j hj ↦ ?_, by decide, fun j hj ↦ ?_, by decide⟩
  · fin_cases j <;> simp at hj <;> decide
  · fin_cases j <;> simp at hj <;> decide

private lemma mem_varOrbit_of_mem_pair01 {j k : Fin 7}
    (hj : j ∈ ({0, 1} : Finset (Fin 7))) (hk : k ∈ ({0, 1} : Finset (Fin 7))) :
    k ∈ knapsackMip.varOrbit j := by
  rw [knapsackMip.mem_varOrbit_iff]
  refine ⟨Equiv.swap j k, (isFormulationSymmetry_knapsackMip_iff _).mpr ?_,
    Equiv.swap_apply_left j k⟩
  fin_cases j <;> simp at hj <;> fin_cases k <;> simp at hk <;>
    refine ⟨fun t ht ↦ ?_, by decide, fun t ht ↦ ?_, by decide⟩ <;>
    (fin_cases t <;> simp at ht <;> decide)

private lemma mem_varOrbit_of_mem_triple345 {j k : Fin 7}
    (hj : j ∈ ({3, 4, 5} : Finset (Fin 7))) (hk : k ∈ ({3, 4, 5} : Finset (Fin 7))) :
    k ∈ knapsackMip.varOrbit j := by
  rw [knapsackMip.mem_varOrbit_iff]
  refine ⟨Equiv.swap j k, (isFormulationSymmetry_knapsackMip_iff _).mpr ?_,
    Equiv.swap_apply_left j k⟩
  fin_cases j <;> simp at hj <;> fin_cases k <;> simp at hk <;>
    refine ⟨fun t ht ↦ ?_, by decide, fun t ht ↦ ?_, by decide⟩ <;>
    (fin_cases t <;> simp at ht <;> decide)

/-- Exact variable formulation-symmetry orbits `{0, 1}`, `{0, 1}`, `{2}`, `{3, 4, 5}`,
`{3, 4, 5}`, `{3, 4, 5}`, `{6}` of `knapsackMip`, matching `knapsackColRefinedRVar` and strictly
refining `knapsackMip.rVar 0 = {0, 1, 2}`. -/
theorem knapsackMip_varOrbit :
    knapsackMip.varOrbit 0 = {0, 1} ∧ knapsackMip.varOrbit 1 = {0, 1} ∧
    knapsackMip.varOrbit 2 = {2} ∧ knapsackMip.varOrbit 3 = {3, 4, 5} ∧
    knapsackMip.varOrbit 4 = {3, 4, 5} ∧ knapsackMip.varOrbit 5 = {3, 4, 5} ∧
    knapsackMip.varOrbit 6 = {6} ∧ knapsackMip.varOrbit 0 ⊂ knapsackMip.rVar 0 ∧
    ∀ j : Fin 7, knapsackMip.varOrbit j = knapsackColRefinedRVar j := by
  have hEq : ∀ j : Fin 7, knapsackMip.varOrbit j = knapsackColRefinedRVar j := fun j ↦ by
    apply Finset.Subset.antisymm
    · intro k hk
      obtain ⟨π, hSym, rfl⟩ := knapsackMip.mem_varOrbit_iff.mp hk
      obtain ⟨σ, hPair⟩ := knapsackMip.isFormulationSymmetry_iff.mp hSym
      have hσ0 : σ 0 = 0 := Subsingleton.elim (σ 0) 0
      rw [knapsackColRefinedRVar_def]
      exact hPair.mem_rVarRefined
        (fun t ↦ by
          simpa [hσ0] using (knapsackMip.isFormulationSymmetryPair_iff.mp hPair).2.2.2 0 t)
        j
    · intro k hk
      obtain ⟨hc0, hc1, hc2, hc3, hc4, hc5, hc6⟩ := knapsackColRefinedRVar_eq
      fin_cases j <;> dsimp only <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hk ⊢
      · exact mem_varOrbit_of_mem_pair01 (by decide) (hc0 ▸ hk)
      · exact mem_varOrbit_of_mem_pair01 (by decide) (hc1 ▸ hk)
      · exact (Finset.mem_singleton.mp (hc2 ▸ hk)) ▸ knapsackMip.self_mem_varOrbit 2
      · exact mem_varOrbit_of_mem_triple345 (by decide) (hc3 ▸ hk)
      · exact mem_varOrbit_of_mem_triple345 (by decide) (hc4 ▸ hk)
      · exact mem_varOrbit_of_mem_triple345 (by decide) (hc5 ▸ hk)
      · exact (Finset.mem_singleton.mp (hc6 ▸ hk)) ▸ knapsackMip.self_mem_varOrbit 6
  obtain ⟨hc0, hc1, hc2, hc3, hc4, hc5, hc6⟩ := knapsackColRefinedRVar_eq
  have horb0 : knapsackMip.varOrbit 0 = {0, 1} := (hEq 0).trans hc0
  have hssub : knapsackMip.varOrbit 0 ⊂ knapsackMip.rVar 0 := by
    rw [horb0, knapsackMip_rVar.1]; decide
  exact ⟨horb0, (hEq 1).trans hc1, (hEq 2).trans hc2, (hEq 3).trans hc3, (hEq 4).trans hc4,
    (hEq 5).trans hc5, (hEq 6).trans hc6, hssub, hEq⟩

/-- End-to-end Full, Reduced, and Decomposed QUBO evaluation on `knapsackMip`:
`πSwap01 = Equiv.swap 0 1` achieves zero energy in `hFull` and `hReduced`, has strictly positive
energy in `hDecomp 3` (and is dropped by every zero-energy solution over `Π₄`), whereas
`πSwap34 = Equiv.swap 3 4` achieves zero energy in `hDecomp 3`. -/
theorem knapsackMip_qubo_swap01_and_swap34 :
    let πSwap01 : Equiv.Perm (Fin 7) := Equiv.swap 0 1
    let πSwap34 : Equiv.Perm (Fin 7) := Equiv.swap 3 4
    knapsackMip.hFull (πSwap01.permMatrix ℝ) 1 = 0 ∧
    knapsackMip.hReduced (knapsackMip.restrictPiVar (πSwap01.permMatrix ℝ))
      (knapsackMip.restrictSigmaCon 1) = 0 ∧
    0 < knapsackMip.hDecomp 3 (knapsackMip.restrictPiDecomp 3 (πSwap01.permMatrix ℝ))
      (knapsackMip.restrictSigmaCon 1) ∧
    (¬ ∃ (πD : knapsackMip.piDecompSet 3 → ℝ) (σR : knapsackMip.sigmaConSet → ℝ),
        UnitCommitment.IsBinaryVec πD ∧ UnitCommitment.IsBinaryVec σR ∧
        knapsackMip.hDecomp 3 πD σR = 0 ∧
        knapsackMip.extendPiDecomp 3 πD = πSwap01.permMatrix ℝ) ∧
    knapsackMip.hDecomp 3 (knapsackMip.restrictPiDecomp 3 (πSwap34.permMatrix ℝ))
      (knapsackMip.restrictSigmaCon 1) = 0 := by
  dsimp only
  set πSwap01 : Equiv.Perm (Fin 7) := Equiv.swap 0 1
  set πSwap34 : Equiv.Perm (Fin 7) := Equiv.swap 3 4
  obtain ⟨σ₁, _, hFull01⟩ :=
    knapsackMip.prop_full_exists_hFull_eq_zero_of_isFormulationSymmetry
      isFormulationSymmetry_swap01
  have hσ₁ : σ₁ = 1 := Subsingleton.elim σ₁ 1
  subst hσ₁
  obtain ⟨σ₂, _, _, _, hRed01⟩ :=
    knapsackMip.cor_reduced_exists_hReduced_eq_zero_of_isFormulationSymmetry
      isFormulationSymmetry_swap01
  have hσ₂ : σ₂ = 1 := Subsingleton.elim σ₂ 1
  subst hσ₂
  have hFix34 : ∀ j' ∉ knapsackMip.rVar 3, πSwap34 j' = j' := by
    intro j' hj'
    rw [knapsackMip_rVar.2.2.2.1] at hj'
    fin_cases j' <;> simp at hj' <;> decide
  obtain ⟨σ₃, _, _, _, hDec34⟩ :=
    knapsackMip.prop_decomp_exists_hDecomp_eq_zero_of_isFormulationSymmetry
      isFormulationSymmetry_swap34 hFix34
  have hσ₃ : σ₃ = 1 := Subsingleton.elim σ₃ 1
  subst hσ₃
  have h0not : (0 : Fin 7) ∉ knapsackMip.rVar 3 := by
    rw [knapsackMip_rVar.2.2.2.1]
    decide
  have hPos01 : 0 < knapsackMip.hDecomp 3 (knapsackMip.restrictPiDecomp 3 (πSwap01.permMatrix ℝ))
      (knapsackMip.restrictSigmaCon 1) := by
    let πD := knapsackMip.restrictPiDecomp 3 (πSwap01.permMatrix ℝ)
    let σR := knapsackMip.restrictSigmaCon 1
    rw [knapsackMip.hDecomp_eq_hFull_add_hFixPenalty]
    have hFullNonneg : 0 ≤ knapsackMip.hFull (knapsackMip.extendPiDecomp 3 πD)
        (knapsackMip.extendSigmaCon σR) :=
      knapsackMip.hFull_nonneg_of_isBinary
        (knapsackMip.isBinaryMatrix_extendPiDecomp_iff.mpr
          (knapsackMip.isBinaryVec_restrictPiDecomp 3 (isBinaryMatrix_permMatrix πSwap01)))
        (knapsackMip.isBinaryMatrix_extendSigmaCon_iff.mpr
          (knapsackMip.isBinaryVec_restrictSigmaCon isBinaryMatrix_one))
    have hDiag00 : (0, 0) ∈ knapsackMip.piDecompSet 3 := knapsackMip.diag_mem_piDecompSet 3 0
    have hEntry00 : knapsackMip.extendPiDecomp 3 πD 0 0 = 0 := by
      simp [πD, hDiag00, πSwap01, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply,
        Equiv.toPEquiv_apply]
    have hTerm : (1 : ℝ) ≤ knapsackMip.hFixPenalty 3 (knapsackMip.extendPiDecomp 3 πD) := by
      rw [knapsackMip.hFixPenalty_def]
      have hmem0 : (0 : Fin 7) ∈ (knapsackMip.rVar 3)ᶜ := Finset.mem_compl.mpr h0not
      calc (1 : ℝ) = (1 - knapsackMip.extendPiDecomp 3 πD 0 0) ^ 2 := by rw [hEntry00]; norm_num
        _ ≤ ∑ j' ∈ (knapsackMip.rVar 3)ᶜ, (1 - knapsackMip.extendPiDecomp 3 πD j' j') ^ 2 :=
          Finset.single_le_sum
            (f := fun j' ↦ (1 - knapsackMip.extendPiDecomp 3 πD j' j') ^ 2)
            (fun _ _ ↦ sq_nonneg _) hmem0
    linarith
  have hDrop01 : ¬ ∃ (πD : knapsackMip.piDecompSet 3 → ℝ) (σR : knapsackMip.sigmaConSet → ℝ),
      UnitCommitment.IsBinaryVec πD ∧ UnitCommitment.IsBinaryVec σR ∧
      knapsackMip.hDecomp 3 πD σR = 0 ∧
      knapsackMip.extendPiDecomp 3 πD = πSwap01.permMatrix ℝ := by
    rintro ⟨πD, σR, hBinPi, hBinSig, hZero, hExt⟩
    obtain ⟨π₀, hExt₀, _, hFix₀⟩ :=
      knapsackMip.prop_decomp_isFormulationSymmetry_of_hDecomp_eq_zero hBinPi hBinSig hZero
    have hEqPerm : π₀ = πSwap01 := permMatrix_injective (hExt₀.symm.trans hExt)
    have h0fix : πSwap01 0 = 0 := hEqPerm ▸ hFix₀ 0 h0not
    exact absurd h0fix (by decide)
  rw [Matrix.permMatrix_one] at hFull01 hRed01 hDec34
  exact ⟨hFull01, hRed01, hPos01, hDrop01, hDec34⟩

/-- On `knapsackMip`, refining by column constraint coefficient `varAttr j = coeff 0 j` and
trivial constraint attribute `conAttr _ = ()` yields a `16`-variable Reduced QUBO excluding
`(0, 2)` on which `Equiv.swap 0 1` achieves zero objective and Refined QUBO-Plus optimality. -/
theorem knapsackMip_refined_qubo_swap01 :
    let varAttr : Fin 7 → ℝ := fun j ↦ knapsackMip.coeff 0 j
    let conAttr : Fin 1 → Unit := fun _ ↦ ()
    knapsackMip.qReducedRefined varAttr conAttr = 16 ∧
    ((0 : Fin 7), (2 : Fin 7)) ∉ knapsackMip.piVarSetRefined varAttr ∧
    knapsackMip.hReducedRefined varAttr conAttr
      (knapsackMip.restrictPiVarRefined varAttr ((Equiv.swap (0 : Fin 7) 1).permMatrix ℝ))
      (knapsackMip.restrictSigmaConRefined conAttr 1) = 0 ∧
    knapsackMip.IsReducedQuboPlusRefinedFeasible varAttr conAttr
      (knapsackMip.restrictPiVarRefined varAttr ((Equiv.swap (0 : Fin 7) 1).permMatrix ℝ))
      (knapsackMip.restrictSigmaConRefined conAttr 1) ∧
    knapsackMip.hReducedQuboPlusRefinedObj varAttr conAttr
      (knapsackMip.restrictPiVarRefined varAttr ((Equiv.swap (0 : Fin 7) 1).permMatrix ℝ))
      (knapsackMip.restrictSigmaConRefined conAttr 1) = 0 := by
  dsimp only
  let varAttr : Fin 7 → ℝ := fun j ↦ knapsackMip.coeff 0 j
  let conAttr : Fin 1 → Unit := fun _ ↦ ()
  let πSwap01 : Equiv.Perm (Fin 7) := Equiv.swap 0 1
  have hSigEq : knapsackMip.sigmaConSetRefined conAttr = Finset.univ := by
    ext ⟨i, i'⟩
    fin_cases i; fin_cases i'
    simp [knapsackMip.mem_sigmaConSetRefined_iff]
  have hSigCard : (knapsackMip.sigmaConSetRefined conAttr).card = 1 := by
    rw [hSigEq, Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
  have hq : knapsackMip.qReducedRefined varAttr conAttr = 16 := by
    rw [knapsackMip.qReducedRefined_def, ← knapsackColRefinedPiSet_eq_piVarSetRefined,
      knapsackColRefined_counts.2.1, hSigCard]
  have hNotMem : ((0 : Fin 7), (2 : Fin 7)) ∉ knapsackMip.piVarSetRefined varAttr := by
    rw [← knapsackColRefinedPiSet_eq_piVarSetRefined, mem_knapsackColRefinedPiSet_iff,
      knapsackColRefinedRVar_eq.1]
    decide
  have hVarAttr : ∀ (π₀ : Equiv.Perm (Fin 7)) (σ₀ : Equiv.Perm (Fin 1)),
      knapsackMip.IsFormulationSymmetryPair π₀ σ₀ → ∀ j, varAttr (π₀ j) = varAttr j := by
    intro π₀ σ₀ hPair j
    have hσ0 : σ₀ 0 = 0 := Subsingleton.elim (σ₀ 0) 0
    have hm := (knapsackMip.isFormulationSymmetryPair_iff.mp hPair).2.2.2 0 j
    rwa [hσ0] at hm
  have hConAttr : ∀ (π₀ : Equiv.Perm (Fin 7)) (σ₀ : Equiv.Perm (Fin 1)),
      knapsackMip.IsFormulationSymmetryPair π₀ σ₀ → ∀ i, conAttr (σ₀ i) = conAttr i :=
    fun _ _ _ _ ↦ rfl
  obtain ⟨σ₀, hPair, _, _, hRedRef⟩ :=
    knapsackMip.cor_reducedRefined_exists_eq_zero_of_isFormulationSymmetry
      hVarAttr hConAttr isFormulationSymmetry_swap01
  have hσ₀ : σ₀ = 1 := Subsingleton.elim σ₀ 1
  subst hσ₀
  rw [Matrix.permMatrix_one] at hRedRef
  have hOpt :
      knapsackMip.IsReducedQuboPlusRefinedFeasible varAttr conAttr
        (knapsackMip.restrictPiVarRefined varAttr (πSwap01.permMatrix ℝ))
        (knapsackMip.restrictSigmaConRefined conAttr 1) ∧
      knapsackMip.hReducedQuboPlusRefinedObj varAttr conAttr
        (knapsackMip.restrictPiVarRefined varAttr (πSwap01.permMatrix ℝ))
        (knapsackMip.restrictSigmaConRefined conAttr 1) = 0 := by
    refine (knapsackMip.isReducedQuboPlusRefined_opt_iff hVarAttr hConAttr).mpr
      ⟨πSwap01, 1, rfl, ?_, hPair⟩
    rw [Matrix.permMatrix_one]
  exact ⟨hq, hNotMem, hRedRef, hOpt.1, hOpt.2⟩

/-- Non-identity QUBO-Plus and `Optimization.Qubo.IsQUBOMinSol` optimality witnesses on
`knapsackMip`: `πSwap01 = Equiv.swap 0 1 ≠ 1` is globally optimal for Full QUBO-Plus, Reduced
QUBO-Plus, `knapsackMip.fullQuboMatrix`, and `knapsackMip.reducedQuboMatrix`, while
`πSwap34 = Equiv.swap 3 4 ≠ 1` is globally optimal for Decomposed QUBO-Plus at `j = 3` and
`knapsackMip.decompQuboMatrix 3`. -/
theorem knapsackMip_nontrivial_quboPlus_and_minSol :
    let πSwap01 : Equiv.Perm (Fin 7) := Equiv.swap 0 1
    let πSwap34 : Equiv.Perm (Fin 7) := Equiv.swap 3 4
    πSwap01 ≠ 1 ∧
    IsFullQuboPlusFeasible (πSwap01.permMatrix ℝ) (1 : Matrix (Fin 1) (Fin 1) ℝ) ∧
    knapsackMip.hFullQuboPlusObj (πSwap01.permMatrix ℝ) 1 = 0 ∧
    knapsackMip.IsReducedQuboPlusFeasible (knapsackMip.restrictPiVar (πSwap01.permMatrix ℝ))
      (knapsackMip.restrictSigmaCon 1) ∧
    knapsackMip.hReducedQuboPlusObj (knapsackMip.restrictPiVar (πSwap01.permMatrix ℝ))
      (knapsackMip.restrictSigmaCon 1) = 0 ∧
    Optimization.Qubo.IsQUBOMinSol knapsackMip.fullQuboMatrix 0 0
      (fullQuboVecEquiv.symm (πSwap01.permMatrix ℝ, 1)) ∧
    Optimization.Qubo.IsQUBOMinSol knapsackMip.reducedQuboMatrix 0 0
      (knapsackMip.reducedQuboVecEquiv.symm
        (knapsackMip.restrictPiVar (πSwap01.permMatrix ℝ), knapsackMip.restrictSigmaCon 1)) ∧
    πSwap34 ≠ 1 ∧
    knapsackMip.IsDecompQuboPlusFeasible 3 (knapsackMip.restrictPiDecomp 3 (πSwap34.permMatrix ℝ))
      (knapsackMip.restrictSigmaCon 1) ∧
    knapsackMip.hDecompQuboPlusObj 3 (knapsackMip.restrictPiDecomp 3 (πSwap34.permMatrix ℝ))
      (knapsackMip.restrictSigmaCon 1) = 0 ∧
    Optimization.Qubo.IsQUBOMinSol (knapsackMip.decompQuboMatrix 3) 0 0
      ((knapsackMip.decompQuboVecEquiv 3).symm
        (knapsackMip.restrictPiDecomp 3 (πSwap34.permMatrix ℝ),
          knapsackMip.restrictSigmaCon 1)) := by
  dsimp only
  set πSwap01 : Equiv.Perm (Fin 7) := Equiv.swap 0 1
  set πSwap34 : Equiv.Perm (Fin 7) := Equiv.swap 3 4
  have hNe01 : πSwap01 ≠ 1 := by
    intro h
    have h0 := DFunLike.congr_fun h 0
    revert h0
    decide
  have hNe34 : πSwap34 ≠ 1 := by
    intro h
    have h3 := DFunLike.congr_fun h 3
    revert h3
    decide
  obtain ⟨σ₁, hPair01, hExtPi01, hExtSig01, _⟩ :=
    knapsackMip.cor_reduced_exists_hReduced_eq_zero_of_isFormulationSymmetry
      isFormulationSymmetry_swap01
  have hσ₁ : σ₁ = 1 := Subsingleton.elim σ₁ 1
  subst hσ₁
  have hFullPlus :
      IsFullQuboPlusFeasible (πSwap01.permMatrix ℝ) 1 ∧
        knapsackMip.hFullQuboPlusObj (πSwap01.permMatrix ℝ) 1 = 0 :=
    knapsackMip.isFullQuboPlus_opt_iff.mpr
      ⟨πSwap01, 1, rfl, Matrix.permMatrix_one.symm, hPair01⟩
  have hRedPlus :
      knapsackMip.IsReducedQuboPlusFeasible (knapsackMip.restrictPiVar (πSwap01.permMatrix ℝ))
        (knapsackMip.restrictSigmaCon 1) ∧
      knapsackMip.hReducedQuboPlusObj (knapsackMip.restrictPiVar (πSwap01.permMatrix ℝ))
        (knapsackMip.restrictSigmaCon 1) = 0 := by
    refine knapsackMip.isReducedQuboPlus_opt_iff.mpr ⟨πSwap01, 1, hExtPi01, ?_, hPair01⟩
    simpa [Matrix.permMatrix_one] using hExtSig01
  have hFullMin :
      Optimization.Qubo.IsQUBOMinSol knapsackMip.fullQuboMatrix 0 0
        (fullQuboVecEquiv.symm (πSwap01.permMatrix ℝ, 1)) := by
    refine (knapsackMip.isQUBOMinSol_fullQuboMatrix_iff_exists_symm _).mpr
      ⟨πSwap01, 1, by simp, by simp [Matrix.permMatrix_one], hPair01⟩
  have hRedMin :
      Optimization.Qubo.IsQUBOMinSol knapsackMip.reducedQuboMatrix 0 0
        (knapsackMip.reducedQuboVecEquiv.symm
          (knapsackMip.restrictPiVar (πSwap01.permMatrix ℝ), knapsackMip.restrictSigmaCon 1)) := by
    refine (knapsackMip.isQUBOMinSol_reducedQuboMatrix_iff_exists_symm _).mpr
      ⟨πSwap01, 1, ?_, ?_, hPair01⟩
    · simpa using hExtPi01
    · simpa [Matrix.permMatrix_one] using hExtSig01
  have hFix34 : ∀ j' ∉ knapsackMip.rVar 3, πSwap34 j' = j' := by
    intro j' hj'
    rw [knapsackMip_rVar.2.2.2.1] at hj'
    fin_cases j' <;> simp at hj' <;> decide
  obtain ⟨σ₂, hPair34, hExtPi34, hExtSig34, _⟩ :=
    knapsackMip.prop_decomp_exists_hDecomp_eq_zero_of_isFormulationSymmetry
      isFormulationSymmetry_swap34 hFix34
  have hσ₂ : σ₂ = 1 := Subsingleton.elim σ₂ 1
  subst hσ₂
  have hDecPlus :
      knapsackMip.IsDecompQuboPlusFeasible 3 (knapsackMip.restrictPiDecomp 3 (πSwap34.permMatrix ℝ))
        (knapsackMip.restrictSigmaCon 1) ∧
      knapsackMip.hDecompQuboPlusObj 3 (knapsackMip.restrictPiDecomp 3 (πSwap34.permMatrix ℝ))
        (knapsackMip.restrictSigmaCon 1) = 0 := by
    refine knapsackMip.isDecompQuboPlus_opt_iff.mpr
      ⟨πSwap34, 1, hExtPi34, ?_, hPair34, hFix34⟩
    simpa [Matrix.permMatrix_one] using hExtSig34
  have hDecMin :
      Optimization.Qubo.IsQUBOMinSol (knapsackMip.decompQuboMatrix 3) 0 0
        ((knapsackMip.decompQuboVecEquiv 3).symm
          (knapsackMip.restrictPiDecomp 3 (πSwap34.permMatrix ℝ),
            knapsackMip.restrictSigmaCon 1)) := by
    refine (knapsackMip.isQUBOMinSol_decompQuboMatrix_iff_exists_symm 3 _).mpr
      ⟨πSwap34, 1, ?_, ?_, hPair34, hFix34⟩
    · simpa using hExtPi34
    · simpa [Matrix.permMatrix_one] using hExtSig34
  exact ⟨hNe01, hFullPlus.1, hFullPlus.2, hRedPlus.1, hRedPlus.2, hFullMin, hRedMin,
    hNe34, hDecPlus.1, hDecPlus.2, hDecMin⟩

/-! ### 4. Appendix Table 1 deterministic verification -/

/-- Benchmark record storing all 11 columns of Appendix Table 1: problem name, MIP dimensions
`(n, m)`, reasonable set counts `(nu, mu)`, reduced QUBO variable count `qRed`, Zephyr grid
parameter `g`, heuristic qubit count `qubitsHeur`, complete-graph qubit bound `qubitsK`, QUBO
term count `numTerms`, and rounded percentage `proportionPct`. -/
structure TableOneRow where
  /-- MIPLIB 2017 benchmark instance identifier. -/
  name : String
  /-- Number of MIP decision variables `n`. -/
  n : ℕ
  /-- Number of MIP linear constraints `m`. -/
  m : ℕ
  /-- Reasonable variable pair count `ν`. -/
  nu : ℕ
  /-- Reasonable constraint pair count `μ`. -/
  mu : ℕ
  /-- Reduced QUBO variable count `q_Reduced`. -/
  qRed : ℕ
  /-- Target Zephyr grid parameter `g`. -/
  g : ℕ
  /-- Physical qubits used by the heuristic embedding. -/
  qubitsHeur : ℕ
  /-- Physical qubit bound reported for `K_{ν + μ}`. -/
  qubitsK : ℕ
  /-- Number of nonzero QUBO terms (`# QUBO Terms`). -/
  numTerms : ℕ
  /-- Heuristic qubit percentage relative to `K_{ν + μ}` (`Proportion`). -/
  proportionPct : ℕ
  deriving DecidableEq, Repr

/-- The eight smallest MIPLIB 2017 Zephyr embedding benchmark instances. -/
def tableOneRows : List TableOneRow :=
  [ { name := "ej", n := 3, m := 1, nu := 5, mu := 1, qRed := 6, g := 1,
      qubitsHeur := 7, qubitsK := 39, numTerms := 18, proportionPct := 18 },
    { name := "flugpl", n := 18, m := 18, nu := 80, mu := 72, qRed := 152, g := 10,
      qubitsHeur := 2166, qubitsK := 3360, numTerms := 7066, proportionPct := 64 },
    { name := "flugplinf", n := 18, m := 19, nu := 80, mu := 73, qRed := 153, g := 11,
      qubitsHeur := 2517, qubitsK := 3402, numTerms := 7139, proportionPct := 74 },
    { name := "gen-ip016", n := 28, m := 24, nu := 28, mu := 24, qRed := 52, g := 4,
      qubitsHeur := 148, qubitsK := 510, numTerms := 706, proportionPct := 29 },
    { name := "gen-ip036", n := 29, m := 46, nu := 29, mu := 46, qRed := 75, g := 6,
      qubitsHeur := 334, qubitsK := 945, numTerms := 1516, proportionPct := 35 },
    { name := "gen-ip054", n := 30, m := 27, nu := 30, mu := 27, qRed := 57, g := 5,
      qubitsHeur := 180, qubitsK := 594, numTerms := 843, proportionPct := 30 },
    { name := "gen-ip021", n := 35, m := 28, nu := 35, mu := 28, qRed := 63, g := 5,
      qubitsHeur := 220, qubitsK := 702, numTerms := 1036, proportionPct := 31 },
    { name := "gen-ip002", n := 41, m := 24, nu := 41, mu := 24, qRed := 65, g := 5,
      qubitsHeur := 265, qubitsK := 740, numTerms := 1161, proportionPct := 36 } ]

lemma tableOneRows_def :
    tableOneRows =
      [ { name := "ej", n := 3, m := 1, nu := 5, mu := 1, qRed := 6, g := 1,
          qubitsHeur := 7, qubitsK := 39, numTerms := 18, proportionPct := 18 },
        { name := "flugpl", n := 18, m := 18, nu := 80, mu := 72, qRed := 152, g := 10,
          qubitsHeur := 2166, qubitsK := 3360, numTerms := 7066, proportionPct := 64 },
        { name := "flugplinf", n := 18, m := 19, nu := 80, mu := 73, qRed := 153, g := 11,
          qubitsHeur := 2517, qubitsK := 3402, numTerms := 7139, proportionPct := 74 },
        { name := "gen-ip016", n := 28, m := 24, nu := 28, mu := 24, qRed := 52, g := 4,
          qubitsHeur := 148, qubitsK := 510, numTerms := 706, proportionPct := 29 },
        { name := "gen-ip036", n := 29, m := 46, nu := 29, mu := 46, qRed := 75, g := 6,
          qubitsHeur := 334, qubitsK := 945, numTerms := 1516, proportionPct := 35 },
        { name := "gen-ip054", n := 30, m := 27, nu := 30, mu := 27, qRed := 57, g := 5,
          qubitsHeur := 180, qubitsK := 594, numTerms := 843, proportionPct := 30 },
        { name := "gen-ip021", n := 35, m := 28, nu := 35, mu := 28, qRed := 63, g := 5,
          qubitsHeur := 220, qubitsK := 702, numTerms := 1036, proportionPct := 31 },
        { name := "gen-ip002", n := 41, m := 24, nu := 41, mu := 24, qRed := 65, g := 5,
          qubitsHeur := 265, qubitsK := 740, numTerms := 1161, proportionPct := 36 } ] := by
  rfl

@[simp]
lemma length_tableOneRows : tableOneRows.length = 8 := by rfl

private def tableOneRowArithmeticOk (r : TableOneRow) : Bool :=
  decide
    (r.n ≤ r.nu ∧ r.nu ≤ r.n ^ 2 ∧ r.m ≤ r.mu ∧ r.mu ≤ r.m ^ 2 ∧
      r.qRed = r.nu + r.mu ∧
      (r.qRed + 23) / 16 = r.g ∧
      ((r.qRed + 8) * (r.qRed + 16) + 7) / 8 = r.qubitsK ∧
      r.qubitsHeur ≤ r.qubitsK ∧
      r.qubitsK ≤ 32 * r.g ^ 2 + 16 * r.g ∧
      r.numTerms ≤ r.qRed * (r.qRed + 1) / 2 ∧
      (200 * r.qubitsHeur + r.qubitsK) / (2 * r.qubitsK) = r.proportionPct)

/-- Verification of all deterministic variable-count bounds, ceiling grid and qubit formulas,
QUBO term-count upper bounds, rounded heuristic qubit percentages, and clique-minor guarantees
across every row in `tableOneRows`. -/
theorem tableOneRows_verified :
    ∀ r ∈ tableOneRows,
      r.n ≤ r.nu ∧ r.nu ≤ r.n ^ 2 ∧ r.m ≤ r.mu ∧ r.mu ≤ r.m ^ 2 ∧
      r.qRed = r.nu + r.mu ∧
      Nat.ceil (((r.qRed : ℝ) + 8) / 16) = r.g ∧
      Nat.ceil (((r.qRed : ℝ) + 8) ^ 2 / 8 + r.qRed + 8) = r.qubitsK ∧
      r.qubitsHeur ≤ r.qubitsK ∧
      r.qubitsK ≤ Fintype.card (ZephyrVertex r.g 4) ∧
      (zephyrGraph r.g 4).HasCliqueMinor r.qRed ∧
      IsMinor (⊤ : SimpleGraph (Fin r.qRed)) (zephyrGraph r.g 4) ∧
      r.numTerms ≤ r.qRed * (r.qRed + 1) / 2 ∧
      (200 * r.qubitsHeur + r.qubitsK) / (2 * r.qubitsK) = r.proportionPct := by
  have hall : ∀ r ∈ tableOneRows, tableOneRowArithmeticOk r = true := by
    decide
  intro r hr
  have hok : r.n ≤ r.nu ∧ r.nu ≤ r.n ^ 2 ∧ r.m ≤ r.mu ∧ r.mu ≤ r.m ^ 2 ∧
      r.qRed = r.nu + r.mu ∧ (r.qRed + 23) / 16 = r.g ∧
      ((r.qRed + 8) * (r.qRed + 16) + 7) / 8 = r.qubitsK ∧
      r.qubitsHeur ≤ r.qubitsK ∧ r.qubitsK ≤ 32 * r.g ^ 2 + 16 * r.g ∧
      r.numTerms ≤ r.qRed * (r.qRed + 1) / 2 ∧
      (200 * r.qubitsHeur + r.qubitsK) / (2 * r.qubitsK) = r.proportionPct := by
    simpa [tableOneRowArithmeticOk] using hall r hr
  rcases hok with ⟨hn1, hn2, hm1, hm2, hq, hg, hqub, hheur, hcard, hterms, hpct⟩
  have hceilG : Nat.ceil (((r.qRed : ℝ) + 8) / 16) = r.g :=
    (natCeil_zephyrGrid_eq_div r.qRed).trans hg
  have hceilK : Nat.ceil (((r.qRed : ℝ) + 8) ^ 2 / 8 + r.qRed + 8) = r.qubitsK := by
    rw [zephyrCompleteQubits_eq_natCeil, zephyrCompleteQubits_def]
    exact hqub
  have hcardZ : r.qubitsK ≤ Fintype.card (ZephyrVertex r.g 4) := by
    rwa [card_zephyrVertex_four]
  have hcap : (r.qRed + 8 : ℝ) ^ 2 / 8 + r.qRed + 8 ≤
      (Fintype.card (ZephyrVertex r.g 4) : ℝ) := by
    have hle1 : ((r.qRed : ℝ) + 8) ^ 2 / 8 + r.qRed + 8 ≤ (r.qubitsK : ℝ) := by
      rw [← hceilK]
      exact Nat.le_ceil _
    exact hle1.trans (by exact_mod_cast hcardZ)
  have hMinor : IsMinor (⊤ : SimpleGraph (Fin r.qRed)) (zephyrGraph r.g 4) :=
    isMinor_of_qubit_bound (⊤ : SimpleGraph (Fin r.qRed)) hcap
  have hClique : (zephyrGraph r.g 4).HasCliqueMinor r.qRed := by
    rw [hasCliqueMinor_iff]
    exact ⟨fun v ↦ zephyrBranchSet r.g v.1,
      isMinorModel_of_qubit_bound (⊤ : SimpleGraph (Fin r.qRed)) hcap⟩
  exact ⟨hn1, hn2, hm1, hm2, hq, hceilG, hceilK, hheur, hcardZ, hClique, hMinor, hterms, hpct⟩

/-- Section 3.3 (`00ipco.tex`, line 395) average heuristic qubit proportion across all eight
benchmark instances in `tableOneRows`: the mean ratio `(qubitsHeur : ℝ) / qubitsK` lies strictly
within `(0.3975, 0.3985)` (`|meanProp - 0.398| < 0.0005`), rounding to `39.8%`. -/
theorem tableOneRows_mean_proportion_approx :
    let meanProp : ℝ :=
      ((tableOneRows.map fun r ↦ (r.qubitsHeur : ℝ) / (r.qubitsK : ℝ)).sum) /
        (tableOneRows.length : ℝ)
    (0.3975 : ℝ) < meanProp ∧ meanProp < (0.3985 : ℝ) ∧ |meanProp - 0.398| < 0.0005 ∧
      Nat.floor (1000 * meanProp + 1 / 2) = 398 := by
  dsimp only
  let qMean : ℚ :=
    ((tableOneRows.map fun r ↦ (r.qubitsHeur : ℚ) / (r.qubitsK : ℚ)).sum) /
      (tableOneRows.length : ℚ)
  have hloQ : (3975 / 10000 : ℚ) < qMean := by
    norm_num [qMean, tableOneRows_def]
  have hhiQ : qMean < (3985 / 10000 : ℚ) := by
    norm_num [qMean, tableOneRows_def]
  have hcast :
      (qMean : ℝ) =
        ((tableOneRows.map fun r ↦ (r.qubitsHeur : ℝ) / (r.qubitsK : ℝ)).sum) /
          (tableOneRows.length : ℝ) := by
    simp only [qMean, tableOneRows_def, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      List.length_cons, List.length_nil]
    push_cast
    rfl
  have hlo : (0.3975 : ℝ) <
      ((tableOneRows.map fun r ↦ (r.qubitsHeur : ℝ) / (r.qubitsK : ℝ)).sum) /
        (tableOneRows.length : ℝ) := by
    rw [← hcast, show (0.3975 : ℝ) = ((3975 / 10000 : ℚ) : ℝ) by norm_num]
    exact Rat.cast_lt.mpr hloQ
  have hhi :
      ((tableOneRows.map fun r ↦ (r.qubitsHeur : ℝ) / (r.qubitsK : ℝ)).sum) /
        (tableOneRows.length : ℝ) < (0.3985 : ℝ) := by
    rw [← hcast, show (0.3985 : ℝ) = ((3985 / 10000 : ℚ) : ℝ) by norm_num]
    exact Rat.cast_lt.mpr hhiQ
  have habs :
      |((tableOneRows.map fun r ↦ (r.qubitsHeur : ℝ) / (r.qubitsK : ℝ)).sum) /
        (tableOneRows.length : ℝ) - 0.398| < 0.0005 :=
    abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩
  have hfloor :
      Nat.floor (1000 * (((tableOneRows.map fun r ↦
        (r.qubitsHeur : ℝ) / (r.qubitsK : ℝ)).sum) / (tableOneRows.length : ℝ)) + 1 / 2) =
        398 := by
    rw [Nat.floor_eq_iff (by positivity)]
    constructor <;> linarith
  exact ⟨hlo, hhi, habs, hfloor⟩

private lemma card_sym2_eq_mul_succ_div_two (α : Type*) [Fintype α] :
    Fintype.card (Sym2 α) = Fintype.card α * (Fintype.card α + 1) / 2 := by
  classical
  rw [Sym2.card, Nat.choose_two_right, Nat.add_sub_cancel, Nat.mul_comm]

/-- The number of unordered quadratic/diagonal monomial pairs `Sym2 P.ReducedQuboIdx` of the
symmetric Reduced QUBO matrix `P.reducedQuboMatrix` equals `P.qReduced * (P.qReduced + 1) / 2`.
-/
theorem MipProblem.card_sym2_reducedQuboIdx {m n : ℕ} (P : MipProblem m n) :
    Fintype.card (Sym2 P.ReducedQuboIdx) = P.qReduced * (P.qReduced + 1) / 2 := by
  rw [card_sym2_eq_mul_succ_div_two, P.card_reducedQuboIdx]

/-- For any MIP `P`, the number of unordered index pairs `s(a, b) : Sym2 P.ReducedQuboIdx`
supporting nonzero entries of the symmetric Reduced QUBO matrix `P.reducedQuboMatrix` is at most
`Fintype.card (Sym2 P.ReducedQuboIdx) = P.qReduced * (P.qReduced + 1) / 2`. -/
theorem MipProblem.card_sym2_reducedQuboMatrix_nonzero_le {m n : ℕ} (P : MipProblem m n) :
    (@Finset.filter (Sym2 P.ReducedQuboIdx)
      (Sym2.lift ⟨fun a b ↦ P.reducedQuboMatrix a b ≠ 0,
        fun a b ↦ by dsimp only; rw [P.isSymm_reducedQuboMatrix.apply]⟩)
      (Classical.decPred _) Finset.univ).card ≤
      P.qReduced * (P.qReduced + 1) / 2 := by
  rw [← P.card_sym2_reducedQuboIdx]
  exact @Finset.card_filter_le (Sym2 P.ReducedQuboIdx) Finset.univ _ (Classical.decPred _)

/-- Connection between Appendix Table 1's `# QUBO Terms` upper bound `r.numTerms ≤
r.qRed * (r.qRed + 1) / 2` and the symmetric QUBO unordered-monomial count: for every row
`r ∈ tableOneRows`, `r.numTerms ≤ Fintype.card (Sym2 (Fin r.qRed))`, and for any MIP `P` with
`P.qReduced = r.qRed`, `r.numTerms` is bounded by `Fintype.card (Sym2 P.ReducedQuboIdx)` (the
unordered monomial capacity of `P.reducedQuboMatrix`). -/
theorem tableOneRows_numTerms_sym2_bound :
    ∀ r ∈ tableOneRows,
      r.numTerms ≤ Fintype.card (Sym2 (Fin r.qRed)) ∧
      ∀ {m n : ℕ} (P : MipProblem m n), P.qReduced = r.qRed →
        r.numTerms ≤ Fintype.card (Sym2 P.ReducedQuboIdx) := by
  intro r hr
  have hle : r.numTerms ≤ r.qRed * (r.qRed + 1) / 2 :=
    (tableOneRows_verified r hr).2.2.2.2.2.2.2.2.2.2.2.1
  have hfin : Fintype.card (Sym2 (Fin r.qRed)) = r.qRed * (r.qRed + 1) / 2 := by
    rw [card_sym2_eq_mul_succ_div_two, Fintype.card_fin]
  refine ⟨hfin ▸ hle, fun P hq ↦ ?_⟩
  rw [P.card_sym2_reducedQuboIdx, hq]
  exact hle

/-! ### 5. Compiled source discrepancy witnesses -/

/-- On the 1-constraint, 7-variable `knapsackMip`, `1 ≠ 7`, `Fin 7 ≃ Fin 1` is empty, and the
`1 × 7` constraint matrix `knapsackMip.coeff` satisfies `(coeff *ᵥ 1) 0 = 8 ≤ rhs 0`. -/
theorem knapsackMip_dim_ne :
    (1 : ℕ) ≠ 7 ∧ IsEmpty (Fin 7 ≃ Fin 1) ∧
    (knapsackMip.coeff *ᵥ 1) 0 = 8 ∧ (knapsackMip.coeff *ᵥ 1) 0 ≤ knapsackMip.rhs 0 := by
  refine ⟨by decide, ⟨fun e ↦ ?_⟩, knapsackMip_mulVec_one, ?_⟩
  · have h := Fintype.card_congr e; norm_num at h
  · rw [knapsackMip_mulVec_one]; norm_num [knapsackMip_def]

/-- Swapping the summation and argument indices in `ν` and `μ` on `knapsackMip` yields
`∑ _ : Fin 7, |rCon 0| = 7 ≠ ν` and `∑ _ : Fin 1, |rVar 0| ≠ μ` (for both unrefined and
column-refined variable classes). -/
theorem knapsackMip_swapped_nu_mu_subscripts_ne :
    (∑ _j : Fin 7, (knapsackMip.rCon 0).card) = 7 ∧ 7 ≠ knapsackMip.nu ∧
    7 ≠ (∑ j : Fin 7, (knapsackColRefinedRVar j).card) ∧
    (∑ _i : Fin 1, (knapsackMip.rVar 0).card) ≠ knapsackMip.mu ∧
    (∑ _i : Fin 1, (knapsackColRefinedRVar 0).card) ≠ knapsackMip.mu := by
  have hc0 : (knapsackMip.rCon 0).card = 1 := by rw [knapsackMip_rVar.2.2.2.2.2.2.2]; decide
  have hr0 : (knapsackMip.rVar 0).card = 3 := by rw [knapsackMip_rVar.1]; decide
  have hcr0 : (knapsackColRefinedRVar 0).card = 2 := by rw [knapsackColRefinedRVar_eq.1]; decide
  refine ⟨by simp [hc0], ?_, ?_, ?_, ?_⟩
  · rw [knapsackMip_base_counts.1]; decide
  · rw [knapsackColRefined_counts.1]; decide
  · rw [Fin.sum_univ_one, hr0, knapsackMip_base_counts.2.1]; decide
  · rw [Fin.sum_univ_one, hcr0, knapsackMip_base_counts.2.1]; decide

private def selfFilterCounterexampleMip : MipProblem 2 1 where
  numInt := 1
  numInt_le := le_rfl
  obj := ![1]
  coeff := Matrix.of ![![1], ![1]]
  rhs := ![1, 2]

/-- On a feasible 2-constraint MIP with distinct right-hand sides `rhs = ![1, 2]`, the swap
permutation matrix `σ` satisfies `decompColSumSelfFilter σ i' = 1` for every `i'`, yet its
`Σ`-restricted column sum `∑ i ∈ P.rCon 1, σ i 1` is `0 ≠ 1` and `(0, 1) ∉ P.sigmaConSet`. -/
theorem exists_decompQuboPlus_selfFilter_mismatch :
    ∃ (P : MipProblem 2 1) (σ : Matrix (Fin 2) (Fin 2) ℝ),
      P.feasibleSet.Nonempty ∧ UnitCommitment.IsBinaryMatrix σ ∧
      (∀ i' : Fin 2, P.decompColSumSelfFilter σ i' = 1) ∧
      ∑ i ∈ P.rCon 1, σ i 1 = 0 ∧ (0, 1) ∉ P.sigmaConSet ∧ σ 0 1 = 1 := by
  let P := selfFilterCounterexampleMip
  let σ : Matrix (Fin 2) (Fin 2) ℝ := (Equiv.swap (0 : Fin 2) 1).permMatrix ℝ
  have hFeas : (![0] : Fin 1 → ℝ) ∈ P.feasibleSet := by
    rw [P.mem_feasibleSet_iff]
    refine ⟨fun i ↦ ?_, fun j _ ↦ ⟨0, by fin_cases j; simp⟩⟩
    fin_cases i <;> norm_num [P, selfFilterCounterexampleMip, Matrix.mulVec, dotProduct]
  have hr1 : P.rCon 1 = {1} := by
    ext i; rw [P.mem_rCon_iff]; fin_cases i <;> simp [P, selfFilterCounterexampleMip]
  have hColSelf : ∀ i' : Fin 2, P.decompColSumSelfFilter σ i' = 1 := fun i' ↦ by
    rw [P.decompColSumSelfFilter_eq_univ_sum]
    exact ((hBMatrix_eq_zero_iff σ).mp (hBMatrix_permMatrix (Equiv.swap 0 1))).2 i'
  have hNotMem : ((0 : Fin 2), (1 : Fin 2)) ∉ P.sigmaConSet := by
    rw [P.mem_sigmaConSet_iff, P.mem_rCon_iff]; norm_num [P, selfFilterCounterexampleMip]
  refine ⟨P, σ, ⟨![0], hFeas⟩, isBinaryMatrix_permMatrix _, hColSelf, ?_, hNotMem, ?_⟩
  · rw [hr1, Finset.sum_singleton]
    simp [σ, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply]
  · simp [σ, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply]

/-- The ratio `50 / 16` equals `3.125 ≠ 0.32`, whereas the inverted ratio `16 / 50` equals `0.32`.
-/
theorem knapsack_qFull_qReduced_ratio_mismatch :
    (50 : ℝ) / 16 = 3.125 ∧ (50 : ℝ) / 16 ≠ 0.32 ∧ (16 : ℝ) / 50 = 0.32 := by norm_num

/-- On `knapsackMip` at `j = 3` (`Π₄`), `|Π₄| = 3^2 + (7 - 3) = 13` (`26%` of `qFull 1 7 = 50`),
whereas including `μ = 1` gives `knapsackMip.qDecomp 3 = 14 ≠ 13` (`28%` of `50`). -/
theorem knapsackMip_qDecomp_mismatch :
    knapsackMip.qDecomp 3 = 14 ∧ knapsackMip.qDecomp 3 ≠ 13 ∧
    (knapsackMip.piDecompSet 3).card = 13 ∧
    ((knapsackMip.qDecomp 3 : ℝ) / (qFull 1 7 : ℝ)) = 0.28 ∧
    (((knapsackMip.piDecompSet 3).card : ℝ) / (qFull 1 7 : ℝ)) = 0.26 := by
  rw [qDecomp_knapsackMip_three, card_piDecompSet_knapsackMip_three, qFull_knapsackMip]; norm_num

/-- For `ν = 80, μ = 72`, `(72 + 72 + 8) / 16 = 9.5` is non-integral and strictly below
`10 = ⌈(80 + 72 + 8) / 16⌉`; for `ν = 80, μ = 73, qRed = 153`, even `⌈(73 + 73 + 8) / 16⌉ = 10`
yields clique capacity `16 · 10 - 8 = 152 < 153`, whereas `⌈(80 + 73 + 8) / 16⌉ = 11` yields
`16 · 11 - 8 = 168 ≥ 153`. -/
theorem zephyr_target_grid_formula_mismatch :
    ((72 : ℝ) + 72 + 8) / 16 = 9.5 ∧ (∀ k : ℤ, (k : ℝ) ≠ ((72 : ℝ) + 72 + 8) / 16) ∧
    ((72 : ℝ) + 72 + 8) / 16 < 10 ∧ Nat.ceil (((80 : ℝ) + 72 + 8) / 16) = 10 ∧
    Nat.ceil (((73 : ℝ) + 73 + 8) / 16) = 10 ∧ 16 * 10 - 8 < 153 ∧
    Nat.ceil (((80 : ℝ) + 73 + 8) / 16) = 11 ∧ 153 ≤ 16 * 11 - 8 := by
  have hnonint : ∀ k : ℤ, (k : ℝ) ≠ ((72 : ℝ) + 72 + 8) / 16 := fun k hk ↦ by
    have h2k : (2 * k : ℤ) = (19 : ℤ) := by exact_mod_cast (by linarith : (2 * (k : ℝ)) = 19)
    omega
  refine ⟨by norm_num, hnonint, by norm_num, ?_, ?_, by decide, ?_, by decide⟩
  · rw [Nat.ceil_eq_iff (by decide)]; norm_num
  · rw [Nat.ceil_eq_iff (by decide)]; norm_num
  · rw [Nat.ceil_eq_iff (by decide)]; norm_num

/-- Under both base `rVar` (domain + objective) and constraint-support-count refinement
(`varSupportCard j = 1` for all `j`), `knapsackMip` gives `rVar 0 = {0, 1, 2}` of cardinality `3`,
whereas refining by column weight `coeff 0 j` yields `{0, 1}` and `{2}`. -/
theorem knapsackMip_rVar_zero_eq_three_not_two :
    knapsackMip.rVar 0 = {0, 1, 2} ∧ (knapsackMip.rVar 0).card = 3 ∧
    (∀ j : Fin 7, knapsackMip.varSupportCard j = 1) ∧
    knapsackMip.rVarRefined (fun _ ↦ ()) 0 = {0, 1, 2} ∧
    knapsackMip.rVarRefined (fun j ↦ knapsackMip.coeff 0 j) 0 = {0, 1} ∧
    knapsackMip.rVarRefined (fun j ↦ knapsackMip.coeff 0 j) 2 = {2} := by
  have hrefUnit : knapsackMip.rVarRefined (fun _ ↦ ()) 0 = {0, 1, 2} := by
    ext k
    rw [knapsackMip.mem_rVarRefined_iff, knapsackMip.varClassKey_apply,
      knapsackMip.varClassKey_apply, varSupportCard_knapsackMip, varSupportCard_knapsackMip]
    fin_cases k <;> simp [knapsackMip_def]
  refine ⟨knapsackMip_rVar.1, ?_, varSupportCard_knapsackMip, hrefUnit,
    knapsackColRefinedRVar_eq.1, knapsackColRefinedRVar_eq.2.2.1⟩
  rw [knapsackMip_rVar.1]; decide

end Papers.arxiv_2512_15070
end

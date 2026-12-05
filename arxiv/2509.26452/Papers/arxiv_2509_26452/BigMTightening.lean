module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Evren M. Turan, Stefano Moret, André Bardow, "ORACLE: A rigorous metric and method to explore all
near-optimal designs for energy systems", arXiv:2509.26452 (2025-11-19),
https://arxiv.org/abs/2509.26452. Original paper copyright (c) 2025 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5,
see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Data.Set.Card
public import Papers.arxiv_2509_26452.FormulationDefs

import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.FinCases
import Papers.arxiv_2509_26452.BilevelKKT
import Papers.arxiv_2509_26452.NearOptimalSpace

/-!
# Big-$M$ Complementarity Linearization and Tightening Bounds

Formalization of the second half of Appendix B.2 of ORACLE:
1. Soundness and completeness of the repaired Fortuny-Amat–McCarl Big-$M$ complementarity
   linearization (`IsRepairedComplementarityBigM`), plus counterexamples showing that the literal
   source sign (`IsSourceBrokenComplementarityBigM`) admits strictly suboptimal lower-level points
   and overestimates `maxMinDist`.
2. Carathéodory support bounds (`1 ≤ card ≤ n_z + 1`) on `innerApprox` and active-constraint
   cardinality bounds (`1 ≤ card ≤ n_z`) for the $\ell_\infty$-norm inequalities.

## Main declarations

- **Part 1 (Big-$M$ complementarity and Erratum 2)**:
  `Papers.«arxiv-2509.26452».IsRepairedComplementarityBigM.mul_eq_zero`,
  `Papers.«arxiv-2509.26452».IsRepairedComplementarityBigM.mul_neg_eq_zero`,
  `Papers.«arxiv-2509.26452».exists_isRepairedComplementarityBigM_iff`,
  `Papers.«arxiv-2509.26452».StandardBilevelLP.lowerIneqSlack_nonneg_of_isLowerFeasible`,
  `Papers.«arxiv-2509.26452».StandardBilevelLP.isLowerKKT_iff_repairedBigM`,
  `Papers.«arxiv-2509.26452».StandardBilevelLP.isLowerOptimal_of_repairedBigM`,
  `Papers.«arxiv-2509.26452».isSourceBrokenComplementarityBigM_all_ones_of_nonpos`,
  `Papers.«arxiv-2509.26452».isSourceBrokenComplementarityBigM_ineq_vacuous`,
  `Papers.«arxiv-2509.26452».exists_strict_neg_comp_isSourceBrokenComplementarityBigM`,
  `Papers.«arxiv-2509.26452».step2SquareBilevelLP`,
  `Papers.«arxiv-2509.26452».erratum_bigM_broken_complementarity`.
- **Part 2 (Carathéodory and active norm constraints)**:
  `Papers.«arxiv-2509.26452».exists_caratheodory_weights_innerApprox`,
  `Papers.«arxiv-2509.26452».exists_caratheodory_bigM_indicators`,
  `Papers.«arxiv-2509.26452».norm_ineq_active_card_bounds`,
  `Papers.«arxiv-2509.26452».norm_ineq_active_card_of_eq`,
  `Papers.«arxiv-2509.26452».norm_active_indicators_sum_le_of_ne`,
  `Papers.«arxiv-2509.26452».exists_norm_active_indicators`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2509.26452`, 2025-11-19),
Appendix B.2 (`\label{subsec: max-min reformulations}`, lines 536–546):
- Big-$M$ complementarity reformulation: Part 1 (`IsRepairedComplementarityBigM.mul_eq_zero`,
  `exists_isRepairedComplementarityBigM_iff`, `isLowerKKT_iff_repairedBigM`,
  `erratum_bigM_broken_complementarity`).
- Carathéodory and $\ell_\infty$ active-constraint cardinality paragraph: Part 2
  (`exists_caratheodory_weights_innerApprox`, `norm_ineq_active_card_bounds`).

## Formalization notes

Documents the second Appendix B.2 sign discrepancy: the non-negated slack sign in the second Big-$M$
complementarity inequality (`negSlack ≤ M_P (1 - u)`), which holds vacuously for `negSlack ≤ 0`
and `0 ≤ M_P` (`isSourceBrokenComplementarityBigM_ineq_vacuous`) and admits spurious suboptimal
solutions exceeding `maxMinDist` (`erratum_bigM_broken_complementarity`). See
`README.md#formalization-notes`.
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2509_26452

/-! ### Part 1: Repaired Big-M Complementarity Linearization and Erratum 2 -/

section BigMComplementarity

/-- **Soundness of repaired Big-$M$ complementarity**: for any constants `M_D` and `M_P`,
`IsRepairedComplementarityBigM slack lam u M_D M_P` implies exact complementary slackness
`lam i * slack i = 0` at every index `i`. -/
theorem IsRepairedComplementarityBigM.mul_eq_zero {n_IL : ℕ}
    {slack lam u : Fin n_IL → ℝ} {M_D M_P : ℝ}
    (h : IsRepairedComplementarityBigM slack lam u M_D M_P) (i : Fin n_IL) :
    lam i * slack i = 0 := by
  rw [isRepairedComplementarityBigM_iff] at h
  rcases h with ⟨hu, hnonneg, hD, hP⟩
  rcases (Optimization.isBinary_iff (u i)).mp (hu i) with hui | hui
  · have hlam0 : lam i = 0 := by
      have hle := hD i
      rw [hui, zero_mul] at hle
      exact le_antisymm hle (hnonneg i).1
    rw [hlam0, zero_mul]
  · have hsl0 : slack i = 0 := by
      have hle := hP i
      rw [hui, sub_self, mul_zero] at hle
      exact le_antisymm hle (hnonneg i).2
    rw [hsl0, mul_zero]

/-- Complementarity against the negated slack `-slack i`, matching the KKT form
`λ_{L, i} (B_{L, i} y_L + C_{L, i} x_U - d_{L, i}) = 0`. -/
theorem IsRepairedComplementarityBigM.mul_neg_eq_zero {n_IL : ℕ}
    {slack lam u : Fin n_IL → ℝ} {M_D M_P : ℝ}
    (h : IsRepairedComplementarityBigM slack lam u M_D M_P) (i : Fin n_IL) :
    lam i * (-slack i) = 0 := by
  rw [mul_neg, h.mul_eq_zero i, neg_zero]

/-- **Completeness and equivalence of repaired Big-$M$ complementarity**: when `0 ≤ lam i ≤ M_D`
and `0 ≤ slack i ≤ M_P`, complementary slackness `∀ i, lam i * slack i = 0` holds if and only if
there exists a binary vector `u` satisfying `IsRepairedComplementarityBigM slack lam u M_D M_P`. -/
theorem exists_isRepairedComplementarityBigM_iff {n_IL : ℕ}
    {slack lam : Fin n_IL → ℝ} {M_D M_P : ℝ}
    (hlam0 : ∀ i, 0 ≤ lam i) (hsl0 : ∀ i, 0 ≤ slack i)
    (hlamM : ∀ i, lam i ≤ M_D) (hslM : ∀ i, slack i ≤ M_P) :
    (∀ i, lam i * slack i = 0) ↔
      ∃ u : Fin n_IL → ℝ, IsRepairedComplementarityBigM slack lam u M_D M_P := by
  classical
  refine ⟨fun hcs ↦ ?_, fun ⟨u, hu⟩ i ↦ hu.mul_eq_zero i⟩
  refine ⟨fun i ↦ if lam i = 0 then 0 else 1, ?_⟩
  rw [isRepairedComplementarityBigM_iff]
  refine ⟨fun i ↦ ?_, fun i ↦ ⟨hlam0 i, hsl0 i⟩, fun i ↦ ?_, fun i ↦ ?_⟩
  · split_ifs
    · exact Optimization.isBinary_zero
    · exact Optimization.isBinary_one
  · split_ifs with hzero
    · rw [hzero, zero_mul]
    · rw [one_mul]
      exact hlamM i
  · split_ifs with hzero
    · rw [sub_zero, mul_one]
      exact hslM i
    · rw [sub_self, mul_zero]
      exact ((mul_eq_zero.mp (hcs i)).resolve_left hzero).le

/-- Every lower-level feasible `(xU, yL)` has nonnegative inequality slack
`B.lowerIneqSlack xU yL`. -/
theorem StandardBilevelLP.lowerIneqSlack_nonneg_of_isLowerFeasible
    {n_xU n_yL n_IU n_IL n_EL : ℕ} (B : StandardBilevelLP n_xU n_yL n_IU n_IL n_EL)
    {xU : Fin n_xU → ℝ} {yL : Fin n_yL → ℝ} (hfeas : B.IsLowerFeasible xU yL) (i : Fin n_IL) :
    0 ≤ B.lowerIneqSlack xU yL i := by
  rw [StandardBilevelLP.lowerIneqSlack_apply, sub_nonneg]
  exact ((StandardBilevelLP.isLowerFeasible_iff B).mp hfeas).1 i

/-- **Bridge between `IsLowerKKT` and repaired Big-$M$ complementarity**: under valid primal and
dual upper bounds `B.lowerIneqSlack xU yL i ≤ M_P` and `lamL i ≤ M_D`,
`B.IsLowerKKT xU yL lamL etaL` is equivalent to lower-level feasibility, stationarity, and
existence of a binary vector `u` satisfying
`IsRepairedComplementarityBigM (B.lowerIneqSlack xU yL) lamL u M_D M_P`. -/
theorem StandardBilevelLP.isLowerKKT_iff_repairedBigM
    {n_xU n_yL n_IU n_IL n_EL : ℕ} (B : StandardBilevelLP n_xU n_yL n_IU n_IL n_EL)
    {xU : Fin n_xU → ℝ} {yL : Fin n_yL → ℝ} {lamL : Fin n_IL → ℝ} {etaL : Fin n_EL → ℝ}
    {M_D M_P : ℝ} (hM_D : ∀ i, lamL i ≤ M_D) (hM_P : ∀ i, B.lowerIneqSlack xU yL i ≤ M_P) :
    B.IsLowerKKT xU yL lamL etaL ↔
      B.IsLowerFeasible xU yL ∧
        B.lowerCost + B.lowerIneqMatYᵀ *ᵥ lamL + B.lowerEqMatᵀ *ᵥ etaL = 0 ∧
        ∃ u : Fin n_IL → ℝ,
          IsRepairedComplementarityBigM (B.lowerIneqSlack xU yL) lamL u M_D M_P := by
  rw [StandardBilevelLP.isLowerKKT_iff]
  have hneg_slack :
      ∀ i, (B.lowerIneqMatY *ᵥ yL + B.lowerIneqMatX *ᵥ xU - B.lowerIneqRhs) i =
        -(B.lowerIneqSlack xU yL i) := by
    intro i
    rw [StandardBilevelLP.lowerIneqSlack_apply]
    simp only [Pi.sub_apply]
    ring
  constructor
  · rintro ⟨hfeas, hstat, hlam0, hcs⟩
    refine ⟨hfeas, hstat, ?_⟩
    rw [← exists_isRepairedComplementarityBigM_iff hlam0
      (B.lowerIneqSlack_nonneg_of_isLowerFeasible hfeas) hM_D hM_P]
    intro i
    have hi := hcs i
    rw [hneg_slack i, mul_neg, neg_eq_zero] at hi
    exact hi
  · rintro ⟨hfeas, hstat, u, hbigm⟩
    have hlam0 : ∀ i, 0 ≤ lamL i := fun i ↦
      ((isRepairedComplementarityBigM_iff.mp hbigm).2.1 i).1
    refine ⟨hfeas, hstat, hlam0, fun i ↦ ?_⟩
    rw [hneg_slack i]
    exact hbigm.mul_neg_eq_zero i

/-- Unconditional soundness of repaired Big-$M$ KKT conditions: any `(xU, yL, lamL, etaL, u)`
satisfying lower-level feasibility, stationarity, and `IsRepairedComplementarityBigM` (for any
`M_D, M_P`) certifies `B.IsLowerOptimal xU yL`. -/
theorem StandardBilevelLP.isLowerOptimal_of_repairedBigM
    {n_xU n_yL n_IU n_IL n_EL : ℕ} (B : StandardBilevelLP n_xU n_yL n_IU n_IL n_EL)
    {xU : Fin n_xU → ℝ} {yL : Fin n_yL → ℝ} {lamL : Fin n_IL → ℝ} {etaL : Fin n_EL → ℝ}
    {u : Fin n_IL → ℝ} {M_D M_P : ℝ}
    (hfeas : B.IsLowerFeasible xU yL)
    (hstat : B.lowerCost + B.lowerIneqMatYᵀ *ᵥ lamL + B.lowerEqMatᵀ *ᵥ etaL = 0)
    (hbigm : IsRepairedComplementarityBigM (B.lowerIneqSlack xU yL) lamL u M_D M_P) :
    B.IsLowerOptimal xU yL := by
  have hlam0 : ∀ i, 0 ≤ lamL i := fun i ↦
    ((isRepairedComplementarityBigM_iff.mp hbigm).2.1 i).1
  have hkkt : B.IsLowerKKT xU yL lamL etaL := by
    rw [StandardBilevelLP.isLowerKKT_iff]
    refine ⟨hfeas, hstat, hlam0, fun i ↦ ?_⟩
    have hneg_slack :
        (B.lowerIneqMatY *ᵥ yL + B.lowerIneqMatX *ᵥ xU - B.lowerIneqRhs) i =
          -(B.lowerIneqSlack xU yL i) := by
      rw [StandardBilevelLP.lowerIneqSlack_apply]
      simp only [Pi.sub_apply]
      ring
    rw [hneg_slack]
    exact hbigm.mul_neg_eq_zero i
  exact hkkt.isLowerOptimal

/-- **Erratum 2 (general flaw)**: choosing `u = fun _ ↦ 1` satisfies
`IsSourceBrokenComplementarityBigM negSlack lam u M_D M_P` whenever `negSlack ≤ 0` and
`0 ≤ lam ≤ M_D`, regardless of whether complementary slackness holds. -/
theorem isSourceBrokenComplementarityBigM_all_ones_of_nonpos {n_IL : ℕ}
    {negSlack lam : Fin n_IL → ℝ} {M_D M_P : ℝ}
    (hsl : ∀ i, negSlack i ≤ 0) (hlam0 : ∀ i, 0 ≤ lam i) (hlamM : ∀ i, lam i ≤ M_D) :
    IsSourceBrokenComplementarityBigM negSlack lam (fun _ ↦ 1) M_D M_P := by
  rw [isSourceBrokenComplementarityBigM_iff]
  refine ⟨fun _ ↦ Optimization.isBinary_one, fun i ↦ ⟨hlam0 i, hsl i⟩, fun i ↦ ?_, fun i ↦ ?_⟩
  · simpa using hlamM i
  · simpa using hsl i

/-- **Erratum 2 (vacuity for all binary vectors)**: when `0 ≤ M_P` and `negSlack ≤ 0`, the second
inequality `negSlack i ≤ M_P * (1 - u i)` of `IsSourceBrokenComplementarityBigM` holds vacuously
for *every* binary vector `u`. -/
theorem isSourceBrokenComplementarityBigM_ineq_vacuous {n_IL : ℕ}
    {negSlack u : Fin n_IL → ℝ} {M_P : ℝ}
    (hMP : 0 ≤ M_P) (hsl : ∀ i, negSlack i ≤ 0) (hu : ∀ i, Optimization.IsBinary (u i))
    (i : Fin n_IL) :
    negSlack i ≤ M_P * (1 - u i) :=
  (hsl i).trans (mul_nonneg hMP (sub_nonneg.mpr (hu i).le_one))

/-- **Erratum 2 (strictly negative complementarity product)**: when `[NeZero n_IL]`, `0 < M_D`,
and `0 ≤ M_P`, `IsSourceBrokenComplementarityBigM` admits vectors with `0 < lam i` and
`negSlack i < 0` simultaneously, violating complementarity `∀ i, lam i * negSlack i = 0`. -/
theorem exists_strict_neg_comp_isSourceBrokenComplementarityBigM {n_IL : ℕ} [NeZero n_IL]
    {M_D M_P : ℝ} (hMD : 0 < M_D) (hMP : 0 ≤ M_P) :
    ∃ negSlack lam u : Fin n_IL → ℝ,
      IsSourceBrokenComplementarityBigM negSlack lam u M_D M_P ∧
      (∀ i, lam i * negSlack i < 0) ∧
      ¬ ∀ i, lam i * negSlack i = 0 := by
  let negSlack : Fin n_IL → ℝ := fun _ ↦ -1
  let lam : Fin n_IL → ℝ := fun _ ↦ M_D
  let u : Fin n_IL → ℝ := fun _ ↦ 1
  have hlt : M_D * (-1) < 0 := by linarith
  refine ⟨negSlack, lam, u, ?_, fun _ ↦ hlt, fun hall ↦ hlt.ne (hall 0)⟩
  rw [isSourceBrokenComplementarityBigM_iff]
  refine ⟨fun _ ↦ Optimization.isBinary_one, fun _ ↦ ⟨hMD.le, by norm_num [negSlack]⟩,
    fun _ ↦ by simp [lam, u], fun i ↦
      isSourceBrokenComplementarityBigM_ineq_vacuous hMP (fun _ ↦ by norm_num [negSlack])
        (fun _ ↦ Optimization.isBinary_one) i⟩

/-- Concrete `StandardBilevelLP` encoding Step 2 on the square `O = [0, 2] × [0, 2]` with single
known interior point `pts 0 = ![1, 1]`. Decision variables are `xU = zO ∈ ℝ²` and
`yL = (t, zI_0, zI_1, λ_0) ∈ ℝ⁴`. -/
def step2SquareBilevelLP : StandardBilevelLP 2 4 4 5 3 where
  upperMat := Matrix.of fun i j ↦
    if i = 0 ∧ j = 0 then -1
    else if i = 1 ∧ j = 0 then 1
    else if i = 2 ∧ j = 1 then -1
    else if i = 3 ∧ j = 1 then 1
    else 0
  upperRhs := fun i ↦ if i = 1 ∨ i = 3 then 2 else 0
  lowerCost := fun j ↦ if j = 0 then 1 else 0
  lowerIneqMatY := Matrix.of fun i j ↦
    if j = 0 ∧ i ≠ 4 then -1
    else if (i = 0 ∧ j = 1) ∨ (i = 2 ∧ j = 2) ∨ (i = 4 ∧ j = 3) then -1
    else if (i = 1 ∧ j = 1) ∨ (i = 3 ∧ j = 2) then 1
    else 0
  lowerIneqMatX := Matrix.of fun i j ↦
    if (i = 0 ∧ j = 0) ∨ (i = 2 ∧ j = 1) then 1
    else if (i = 1 ∧ j = 0) ∨ (i = 3 ∧ j = 1) then -1
    else 0
  lowerIneqRhs := 0
  lowerEqMat := Matrix.of fun i j ↦
    if (i = 0 ∧ j = 3) ∨ (i = 1 ∧ j = 1) ∨ (i = 2 ∧ j = 2) then 1
    else if (i = 1 ∧ j = 3) ∨ (i = 2 ∧ j = 3) then -1
    else 0
  lowerEqRhs := fun i ↦ if i = 0 then 1 else 0

private lemma step2SquareBilevelLP_isUpperFeasible_iff (zO : Fin 2 → ℝ) :
    step2SquareBilevelLP.IsUpperFeasible zO ↔
      zO ∈ Set.pi Set.univ (fun _ : Fin 2 ↦ Set.Icc (0 : ℝ) 2) := by
  rw [StandardBilevelLP.isUpperFeasible_iff]
  simp only [Set.mem_pi, Set.mem_univ, Set.mem_Icc, forall_true_left, Fin.forall_fin_two]
  constructor
  · intro h
    have h0 := h 0
    have h1 := h 1
    have h2 := h 2
    have h3 := h 3
    simp only [step2SquareBilevelLP, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Matrix.of_apply] at h0 h1 h2 h3
    norm_num at h0 h1 h2 h3
    exact ⟨⟨by linarith, h1⟩, ⟨by linarith, h3⟩⟩
  · rintro ⟨⟨hz00, hz02⟩, ⟨hz10, hz12⟩⟩ i
    fin_cases i <;>
      simp [step2SquareBilevelLP, Matrix.mulVec, dotProduct] <;>
      linarith

private lemma step2SquareBilevelLP_isLowerFeasible_iff (zO : Fin 2 → ℝ) (yL : Fin 4 → ℝ) :
    step2SquareBilevelLP.IsLowerFeasible zO yL ↔
      lowerLevelFeasible (fun _ : Fin 1 ↦ ![1, 1]) zO (yL 0) ![yL 1, yL 2] ![yL 3] := by
  rw [StandardBilevelLP.isLowerFeasible_iff, lowerLevelFeasible_iff]
  constructor
  · rintro ⟨hineq, heq⟩
    have he0 := congrFun heq 0
    have he1 := congrFun heq 1
    have he2 := congrFun heq 2
    simp only [step2SquareBilevelLP, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
      Matrix.of_apply] at he0 he1 he2
    norm_num at he0 he1 he2
    have hi0 := hineq 0
    have hi1 := hineq 1
    have hi2 := hineq 2
    have hi3 := hineq 3
    have hi4 := hineq 4
    simp only [step2SquareBilevelLP, Pi.add_apply, Pi.zero_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_four, Fin.sum_univ_two, Matrix.of_apply] at hi0 hi1 hi2 hi3 hi4
    norm_num at hi0 hi1 hi2 hi3 hi4
    refine ⟨fun i ↦ by fin_cases i; simp only [Matrix.cons_val_fin_one]; linarith,
      by simp [he0], ?_, fun j ↦ ?_⟩
    · ext k
      fin_cases k <;> simp <;> linarith
    · fin_cases j <;> simp <;> constructor <;> linarith
  · rintro ⟨hlam0, hsum, hcomb, hbox⟩
    have hlam_eq : yL 3 = 1 := by
      simpa [Fin.sum_univ_one] using hsum
    have hzI0 : yL 1 = 1 := by
      have h0 := congrFun hcomb 0
      simpa [Fin.sum_univ_one, hlam_eq] using h0.symm
    have hzI1 : yL 2 = 1 := by
      have h1 := congrFun hcomb 1
      simpa [Fin.sum_univ_one, hlam_eq] using h1.symm
    have hb0 := hbox 0
    have hb1 := hbox 1
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one] at hb0 hb1
    refine ⟨fun i ↦ ?_, funext fun k ↦ ?_⟩
    · fin_cases i <;>
        simp [step2SquareBilevelLP, Matrix.mulVec, dotProduct, Fin.sum_univ_four] <;>
        linarith [hlam0 0]
    · fin_cases k <;>
        simp [step2SquareBilevelLP, Matrix.mulVec, dotProduct, Fin.sum_univ_four] <;>
        linarith

/-- **Erratum 2 counterexample**: on `step2SquareBilevelLP` encoding Step 2 on `O = [0, 2] × [0, 2]`
with interior point `pts 0 = ![1, 1]`, the true `maxMinDist` is `1` (attained by every
bilevel-optimal pair with `lowerCost ⬝ᵥ yL ≤ 1`). Yet replacing exact complementarity with
`IsSourceBrokenComplementarityBigM` admits `(xU, yL) = (![1, 1], ![2, 1, 1, 1])` with dual
multipliers `(![1, 0, 0, 0, 0], ![1, 1, 0])` and `u = ![1, 0, 0, 0, 0]` for all `1 ≤ M_D` and
`0 ≤ M_P`, violating complementary slackness, violating `IsLowerOptimal`, and giving
`lowerCost ⬝ᵥ yL = 2 > 1 = maxMinDist (innerApprox pts) O`. -/
theorem erratum_bigM_broken_complementarity {M_D M_P : ℝ} (hMD : 1 ≤ M_D) (hMP : 0 ≤ M_P) :
    let O : Set (Fin 2 → ℝ) := Set.pi Set.univ (fun _ : Fin 2 ↦ Set.Icc (0 : ℝ) 2)
    let pts : Fin 1 → (Fin 2 → ℝ) := fun _ ↦ ![1, 1]
    let xU : Fin 2 → ℝ := ![1, 1]
    let yL : Fin 4 → ℝ := ![2, 1, 1, 1]
    let lamL : Fin 5 → ℝ := ![1, 0, 0, 0, 0]
    let etaL : Fin 3 → ℝ := ![1, 1, 0]
    let u : Fin 5 → ℝ := ![1, 0, 0, 0, 0]
    let negSlack :=
      step2SquareBilevelLP.lowerIneqMatY *ᵥ yL +
        step2SquareBilevelLP.lowerIneqMatX *ᵥ xU - step2SquareBilevelLP.lowerIneqRhs
    maxMinDist (innerApprox pts) O = 1 ∧
      step2SquareBilevelLP.IsBilevelOptimal ![2, 2] ![1, 1, 1, 1] ∧
      (∀ zO yL', step2SquareBilevelLP.IsBilevelFeasible zO yL' →
        step2SquareBilevelLP.lowerCost ⬝ᵥ yL' ≤ 1) ∧
      step2SquareBilevelLP.IsUpperFeasible xU ∧
      step2SquareBilevelLP.IsLowerFeasible xU yL ∧
      step2SquareBilevelLP.lowerCost + step2SquareBilevelLP.lowerIneqMatYᵀ *ᵥ lamL +
        step2SquareBilevelLP.lowerEqMatᵀ *ᵥ etaL = 0 ∧
      IsSourceBrokenComplementarityBigM negSlack lamL u M_D M_P ∧
      lamL 0 * negSlack 0 ≠ 0 ∧
      ¬ step2SquareBilevelLP.IsLowerOptimal xU yL ∧
      maxMinDist (innerApprox pts) O < step2SquareBilevelLP.lowerCost ⬝ᵥ yL ∧
      -(step2SquareBilevelLP.lowerCost ⬝ᵥ yL) < -maxMinDist (innerApprox pts) O := by
  intro O pts xU yL lamL etaL u negSlack
  have hmax_min : maxMinDist (innerApprox pts) O = 1 :=
    erratum_bilevel_pinfty_missing_minus.2.2.2.2.2.1
  have hcost_eq : ∀ y : Fin 4 → ℝ, step2SquareBilevelLP.lowerCost ⬝ᵥ y = y 0 := by
    intro y
    simp [step2SquareBilevelLP, dotProduct]
  have hfeas_bound : ∀ zO yL', step2SquareBilevelLP.IsBilevelFeasible zO yL' →
      step2SquareBilevelLP.lowerCost ⬝ᵥ yL' ≤ 1 := by
    rintro zO yL' ⟨hzO, hopt⟩
    rw [step2SquareBilevelLP_isUpperFeasible_iff] at hzO
    have hlow1 : lowerLevelFeasible pts zO 1 ![1, 1] ![1] := by
      rw [lowerLevelFeasible_iff]
      refine ⟨fun i ↦ by fin_cases i; norm_num, by simp, by simp [pts], fun j ↦ ?_⟩
      have h0 := hzO 0 (Set.mem_univ 0)
      have h1 := hzO 1 (Set.mem_univ 1)
      rw [Set.mem_Icc] at h0 h1
      fin_cases j <;> simp <;> constructor <;> linarith
    have hle := hopt.2 ![1, 1, 1, 1]
      ((step2SquareBilevelLP_isLowerFeasible_iff zO ![1, 1, 1, 1]).mpr hlow1)
    rw [hcost_eq, hcost_eq] at hle
    rw [hcost_eq]
    simpa using hle
  have hopt_true : step2SquareBilevelLP.IsBilevelOptimal ![2, 2] ![1, 1, 1, 1] := by
    rw [StandardBilevelLP.isBilevelOptimal_iff]
    have hfeas_opt : step2SquareBilevelLP.IsBilevelFeasible ![2, 2] ![1, 1, 1, 1] := by
      rw [StandardBilevelLP.isBilevelFeasible_iff, step2SquareBilevelLP_isUpperFeasible_iff,
        StandardBilevelLP.isLowerOptimal_iff, step2SquareBilevelLP_isLowerFeasible_iff]
      refine ⟨fun j _ ↦ by fin_cases j <;> simp, ?_, ?_⟩
      · rw [lowerLevelFeasible_iff]
        refine ⟨fun i ↦ by fin_cases i; norm_num, by simp, by simp, fun j ↦ ?_⟩
        fin_cases j <;> simp <;> norm_num
      · intro yL' hfeas'
        rw [step2SquareBilevelLP_isLowerFeasible_iff] at hfeas'
        rw [lowerLevelFeasible_iff] at hfeas'
        have hzI0 : yL' 1 = 1 := by
          have h0 := congrFun hfeas'.2.2.1 0
          have hsum : yL' 3 = 1 := by simpa [Fin.sum_univ_one] using hfeas'.2.1
          simpa [Fin.sum_univ_one, hsum] using h0.symm
        have hb0 := (hfeas'.2.2.2 0).2
        simp only [Fin.isValue, Matrix.cons_val_zero, hzI0] at hb0
        rw [hcost_eq, hcost_eq]
        simp only [Matrix.cons_val_zero]
        linarith
    refine ⟨hfeas_opt, fun xU' yL' hfeas' ↦ ?_⟩
    have hle := hfeas_bound xU' yL' hfeas'
    rw [hcost_eq]
    simpa using neg_le_neg hle
  have hxU_feas : step2SquareBilevelLP.IsUpperFeasible xU := by
    rw [step2SquareBilevelLP_isUpperFeasible_iff]
    intro j _
    fin_cases j <;> simp [xU]
  have hyL_feas : step2SquareBilevelLP.IsLowerFeasible xU yL := by
    rw [step2SquareBilevelLP_isLowerFeasible_iff, lowerLevelFeasible_iff]
    refine ⟨fun i ↦ by fin_cases i; norm_num [yL], by simp [yL], by simp [yL], fun j ↦ ?_⟩
    fin_cases j <;> simp [xU, yL]
  have hstat : step2SquareBilevelLP.lowerCost + step2SquareBilevelLP.lowerIneqMatYᵀ *ᵥ lamL +
      step2SquareBilevelLP.lowerEqMatᵀ *ᵥ etaL = 0 := by
    ext k
    fin_cases k <;>
      simp only [Pi.add_apply, Pi.zero_apply, Matrix.mulVec, Matrix.transpose_apply, dotProduct,
        Fin.sum_univ_five, Fin.sum_univ_three, step2SquareBilevelLP, lamL, etaL,
        Matrix.of_apply] <;>
      norm_num
  have hnegSlack_val : negSlack = ![-2, -2, -2, -2, -1] := by
    ext i
    fin_cases i <;>
      simp only [negSlack, step2SquareBilevelLP, xU, yL, Pi.sub_apply, Pi.add_apply,
        Pi.zero_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_four, Fin.sum_univ_two,
        Matrix.of_apply] <;>
      norm_num
  have hbroken : IsSourceBrokenComplementarityBigM negSlack lamL u M_D M_P := by
    rw [isSourceBrokenComplementarityBigM_iff, hnegSlack_val]
    refine ⟨fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_⟩
    · fin_cases i <;> simp [u]
    · fin_cases i <;> simp [lamL]
    · fin_cases i <;> simp [lamL, u]; linarith
    · fin_cases i <;> simp [u] <;> linarith
  have hcomp_fail : lamL 0 * negSlack 0 ≠ 0 := by
    rw [hnegSlack_val]
    simp [lamL]
  have hnot_opt : ¬ step2SquareBilevelLP.IsLowerOptimal xU yL := by
    intro hopt
    have hlow1 : step2SquareBilevelLP.IsLowerFeasible xU ![0, 1, 1, 1] := by
      rw [step2SquareBilevelLP_isLowerFeasible_iff, lowerLevelFeasible_iff]
      refine ⟨fun i ↦ by fin_cases i; norm_num, by simp, by simp, fun j ↦ ?_⟩
      fin_cases j <;> simp [xU]
    have hle := hopt.2 ![0, 1, 1, 1] hlow1
    rw [hcost_eq, hcost_eq] at hle
    norm_num [yL] at hle
  have hgt : maxMinDist (innerApprox pts) O < step2SquareBilevelLP.lowerCost ⬝ᵥ yL := by
    rw [hmax_min, hcost_eq]
    norm_num [yL]
  refine ⟨hmax_min, hopt_true, hfeas_bound, hxU_feas, hyL_feas, hstat, hbroken, hcomp_fail,
    hnot_opt, hgt, neg_lt_neg hgt⟩

end BigMComplementarity

/-! ### Part 2: Carathéodory and Active-Constraint Tightening Bounds -/

section TighteningBounds

/-- **Carathéodory's theorem on `innerApprox`**: every `zI ∈ innerApprox pts` in `ℝ^{n_z}` can be
represented as a convex combination of points in `pts` whose positive-weight support has cardinality
between `1` and `n_z + 1`. -/
theorem exists_caratheodory_weights_innerApprox {m n_z : ℕ}
    {pts : Fin m → (Fin n_z → ℝ)} {zI : Fin n_z → ℝ} (hz : zI ∈ innerApprox pts) :
    ∃ lam : Fin m → ℝ,
      (∀ i, 0 ≤ lam i) ∧ ∑ i, lam i = 1 ∧ ∑ i, lam i • pts i = zI ∧
        1 ≤ Set.ncard {i : Fin m | lam i ≠ 0} ∧
        Set.ncard {i : Fin m | lam i ≠ 0} ≤ n_z + 1 := by
  classical
  rw [innerApprox_eq_convexHull_range] at hz
  obtain ⟨ι, _, z, w, hrange, hind, hwpos, hwsum, hzsum⟩ := eq_pos_convex_span_of_mem_convexHull hz
  have hmem : ∀ k : ι, ∃ i : Fin m, pts i = z k := fun k ↦
    Set.mem_range.mp (hrange ⟨k, rfl⟩)
  let idx : ι → Fin m := fun k ↦ Classical.choose (hmem k)
  have hidx_eq : ∀ k, pts (idx k) = z k := fun k ↦ Classical.choose_spec (hmem k)
  have hidx_inj : Function.Injective idx := by
    intro k₁ k₂ h
    apply hind.injective
    rw [← hidx_eq k₁, ← hidx_eq k₂, h]
  have hι_ne : Nonempty ι := by
    by_contra hne
    rw [not_nonempty_iff] at hne
    simp at hwsum
  have hcard_pos : 1 ≤ Fintype.card ι := Fintype.card_pos
  have hcard_le : Fintype.card ι ≤ n_z + 1 := by
    calc
      Fintype.card ι ≤ Module.finrank ℝ (vectorSpan ℝ (Set.range z)) + 1 :=
        hind.card_le_finrank_succ
      _ ≤ Module.finrank ℝ (Fin n_z → ℝ) + 1 :=
        Nat.add_le_add_right (Submodule.finrank_le _) 1
      _ = n_z + 1 := by rw [Module.finrank_fin_fun]
  let lam : Fin m → ℝ := fun i ↦ ∑ k : ι, if idx k = i then w k else 0
  have hlam0 : ∀ i, 0 ≤ lam i := fun i ↦
    Finset.sum_nonneg fun k _ ↦ by split_ifs <;> [exact (hwpos k).le; exact le_rfl]
  have hlam_sum : ∑ i : Fin m, lam i = 1 := by
    calc
      ∑ i : Fin m, lam i = ∑ k : ι, ∑ i : Fin m, (if idx k = i then w k else 0) :=
        Finset.sum_comm
      _ = ∑ k : ι, w k := by simp
      _ = 1 := hwsum
  have hlam_comb : ∑ i : Fin m, lam i • pts i = zI := by
    calc
      ∑ i : Fin m, lam i • pts i
          = ∑ i : Fin m, ∑ k : ι, (if idx k = i then w k else 0) • pts i := by
            simp only [lam, Finset.sum_smul]
      _ = ∑ k : ι, ∑ i : Fin m, (if idx k = i then w k • pts i else 0) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
            split_ifs <;> simp
      _ = ∑ k : ι, w k • pts (idx k) := by simp
      _ = ∑ k : ι, w k • z k := by simp only [hidx_eq]
      _ = zI := hzsum
  have hsupp : {i : Fin m | lam i ≠ 0} = Set.range idx := by
    ext i
    rw [Set.mem_ofPred_eq, Set.mem_range]
    constructor
    · intro hne
      by_contra hnot
      apply hne
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      split_ifs with hik
      · exact absurd ⟨k, hik⟩ hnot
      · rfl
    · rintro ⟨k₀, rfl⟩
      have hlam_k₀ : lam (idx k₀) = w k₀ := by
        simp only [lam]
        rw [Finset.sum_eq_single k₀]
        · simp
        · intro k _ hk
          split_ifs with h
          · exact absurd (hidx_inj h) hk
          · rfl
        · intro hk₀
          exact absurd (Finset.mem_univ k₀) hk₀
      rw [hlam_k₀]
      exact (hwpos k₀).ne'
  have hncard : Set.ncard {i : Fin m | lam i ≠ 0} = Fintype.card ι := by
    rw [hsupp, Set.ncard_range_of_injective hidx_inj, Nat.card_eq_fintype_card]
  exact ⟨lam, hlam0, hlam_sum, hlam_comb, hncard ▸ hcard_pos, hncard ▸ hcard_le⟩

/-- Big-$M$ binary indicator tightening from Carathéodory's theorem: every `zI ∈ innerApprox pts`
admits convex-combination weights `lam` and binary activity indicators `u` satisfying `lam i ≤ u i`
and `1 ≤ ∑ i, u i ≤ n_z + 1`. -/
theorem exists_caratheodory_bigM_indicators {m n_z : ℕ}
    {pts : Fin m → (Fin n_z → ℝ)} {zI : Fin n_z → ℝ} (hz : zI ∈ innerApprox pts) :
    ∃ lam u : Fin m → ℝ,
      (∀ i, 0 ≤ lam i) ∧ ∑ i, lam i = 1 ∧ ∑ i, lam i • pts i = zI ∧
      (∀ i, Optimization.IsBinary (u i)) ∧
      (∀ i, lam i ≤ u i) ∧
      (1 : ℝ) ≤ ∑ i, u i ∧ ∑ i, u i ≤ (n_z : ℝ) + 1 := by
  classical
  obtain ⟨lam, hlam0, hlam_sum, hlam_comb, hcard1, hcard_le⟩ :=
    exists_caratheodory_weights_innerApprox hz
  let u : Fin m → ℝ := fun i ↦ if lam i = 0 then 0 else 1
  have hu_bin : ∀ i, Optimization.IsBinary (u i) := fun i ↦ by
    dsimp [u]
    split_ifs
    · exact Optimization.isBinary_zero
    · exact Optimization.isBinary_one
  have hlam_le_one : ∀ i, lam i ≤ 1 := fun i ↦ by
    calc
      lam i ≤ ∑ j : Fin m, lam j :=
        Finset.single_le_sum (fun j _ ↦ hlam0 j) (Finset.mem_univ i)
      _ = 1 := hlam_sum
  have hlam_le_u : ∀ i, lam i ≤ u i := fun i ↦ by
    dsimp [u]
    split_ifs with hz_eq
    · rw [hz_eq]
    · exact hlam_le_one i
  let s : Finset (Fin m) := Finset.univ.filter (fun i ↦ lam i ≠ 0)
  have hs_coe : (s : Set (Fin m)) = {i : Fin m | lam i ≠ 0} := by
    ext i
    simp [s]
  have hs_card : s.card = Set.ncard {i : Fin m | lam i ≠ 0} := by
    rw [← hs_coe, Set.ncard_coe_finset]
  have hu_sum : ∑ i : Fin m, u i = (s.card : ℝ) := by
    have hu_eq : ∀ i, u i = if lam i ≠ 0 then (1 : ℝ) else 0 := fun i ↦ by
      dsimp [u]
      split_ifs <;> simp_all
    simp_rw [hu_eq, Finset.sum_boole]
    simp [s]
  refine ⟨lam, u, hlam0, hlam_sum, hlam_comb, hu_bin, hlam_le_u, ?_, ?_⟩
  · rw [hu_sum, hs_card]
    exact_mod_cast hcard1
  · rw [hu_sum, hs_card]
    exact_mod_cast hcard_le

/-- **Active $\ell_\infty$-norm constraint cardinality bounds (`zO ≠ zI`)**: in positive dimension
`[NeZero n_z]`, whenever `zO ≠ zI` (so `0 < ‖zO - zI‖`), between `1` and `n_z` of the `2 * n_z`
signed coordinate inequalities `zO j - zI j ≤ ‖zO - zI‖` and `-(zO j - zI j) ≤ ‖zO - zI‖` are
active simultaneously. -/
theorem norm_ineq_active_card_bounds {n_z : ℕ} [NeZero n_z]
    {zO zI : Fin n_z → ℝ} (hne : zO ≠ zI) :
    1 ≤ {s : Fin n_z ⊕ Fin n_z |
      Sum.elim (fun j ↦ zO j - zI j) (fun j ↦ -(zO j - zI j)) s = ‖zO - zI‖}.ncard ∧
    {s : Fin n_z ⊕ Fin n_z |
      Sum.elim (fun j ↦ zO j - zI j) (fun j ↦ -(zO j - zI j)) s = ‖zO - zI‖}.ncard ≤ n_z := by
  classical
  let act : Set (Fin n_z ⊕ Fin n_z) :=
    {s : Fin n_z ⊕ Fin n_z |
      Sum.elim (fun j ↦ zO j - zI j) (fun j ↦ -(zO j - zI j)) s = ‖zO - zI‖}
  have : Nonempty (Fin n_z) := Fin.pos_iff_nonempty.mp (NeZero.pos n_z)
  have hnorm_pos : 0 < ‖zO - zI‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  obtain ⟨j₀, hj₀⟩ := (IsGreatest.pi_norm (zO - zI)).1
  have hj₀_abs : |zO j₀ - zI j₀| = ‖zO - zI‖ := by
    simpa [Pi.sub_apply, Real.norm_eq_abs] using hj₀
  have hne_act : act.Nonempty := by
    rcases abs_choice (zO j₀ - zI j₀) with hpos | hneg
    · exact ⟨.inl j₀, by simpa [act, hpos] using hj₀_abs⟩
    · exact ⟨.inr j₀, by simpa [act, hneg] using hj₀_abs⟩
  have h1 : 1 ≤ act.ncard := (Set.ncard_pos (Set.toFinite act)).mpr hne_act
  have hinj : Set.InjOn (Sum.elim id id) act := by
    intro s₁ hs₁ s₂ hs₂ hEq
    rcases s₁ with j₁ | j₁ <;> rcases s₂ with j₂ | j₂
    · simp only [Sum.elim_inl, id_eq] at hEq
      rw [hEq]
    · simp only [Sum.elim_inl, Sum.elim_inr, id_eq] at hEq
      subst hEq
      have h1_eq : zO j₁ - zI j₁ = ‖zO - zI‖ := by simpa [act] using hs₁
      have h2_eq : -(zO j₁ - zI j₁) = ‖zO - zI‖ := by simpa [act] using hs₂
      linarith
    · simp only [Sum.elim_inr, Sum.elim_inl, id_eq] at hEq
      subst hEq
      have h1_eq : -(zO j₁ - zI j₁) = ‖zO - zI‖ := by simpa [act] using hs₁
      have h2_eq : zO j₁ - zI j₁ = ‖zO - zI‖ := by simpa [act] using hs₂
      linarith
    · simp only [Sum.elim_inr, id_eq] at hEq
      rw [hEq]
  have hle : act.ncard ≤ n_z := by
    calc
      act.ncard = ((Sum.elim id id) '' act).ncard := hinj.ncard_image.symm
      _ ≤ Nat.card (Fin n_z) := Set.ncard_le_card _
      _ = n_z := by simp
  exact ⟨h1, hle⟩

/-- **Zero-distance edge case (`zO = zI`)**: when `zO = zI`, `‖zO - zI‖ = 0` and all `2 * n_z`
signed norm inequalities are active (`0 = 0`), giving cardinality `2 * n_z`. -/
theorem norm_ineq_active_card_of_eq {n_z : ℕ} (z : Fin n_z → ℝ) :
    ‖z - z‖ = 0 ∧
      {s : Fin n_z ⊕ Fin n_z |
        Sum.elim (fun j ↦ z j - z j) (fun j ↦ -(z j - z j)) s = ‖z - z‖}.ncard = 2 * n_z := by
  have hzero : ‖z - z‖ = 0 := by simp
  have huniv :
      {s : Fin n_z ⊕ Fin n_z |
        Sum.elim (fun j ↦ z j - z j) (fun j ↦ -(z j - z j)) s = ‖z - z‖} = Set.univ := by
    ext s
    rcases s with j | j <;> simp
  rw [huniv, Set.ncard_univ, Nat.card_sum, Nat.card_fin]
  exact ⟨hzero, by ring⟩

/-- When `zO ≠ zI`, binary complementarity indicators `(uPos, uNeg)` with `uPos j = 1` forcing
`zO j - zI j = ‖zO - zI‖` and `uNeg j = 1` forcing `-(zO j - zI j) = ‖zO - zI‖` automatically
satisfy `uPos j + uNeg j ≤ 1` and `∑ j, (uPos j + uNeg j) ≤ n_z`. -/
theorem norm_active_indicators_sum_le_of_ne {n_z : ℕ} {zO zI : Fin n_z → ℝ}
    (hne : zO ≠ zI) {uPos uNeg : Fin n_z → ℝ}
    (huPos : ∀ j, Optimization.IsBinary (uPos j))
    (huNeg : ∀ j, Optimization.IsBinary (uNeg j))
    (hactPos : ∀ j, uPos j = 1 → zO j - zI j = ‖zO - zI‖)
    (hactNeg : ∀ j, uNeg j = 1 → -(zO j - zI j) = ‖zO - zI‖) :
    (∀ j, uPos j + uNeg j ≤ 1) ∧ ∑ j, (uPos j + uNeg j) ≤ (n_z : ℝ) := by
  have hnorm_pos : 0 < ‖zO - zI‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have hle1 : ∀ j, uPos j + uNeg j ≤ 1 := fun j ↦ by
    rcases (Optimization.isBinary_iff (uPos j)).mp (huPos j) with hp | hp <;>
      rcases (Optimization.isBinary_iff (uNeg j)).mp (huNeg j) with hn | hn
    · linarith
    · linarith
    · linarith
    · have hp_eq := hactPos j hp
      have hn_eq := hactNeg j hn
      linarith
  have hsum : ∑ j : Fin n_z, (uPos j + uNeg j) ≤ (n_z : ℝ) := by
    calc
      ∑ j : Fin n_z, (uPos j + uNeg j) ≤ ∑ _j : Fin n_z, (1 : ℝ) :=
        Finset.sum_le_sum fun j _ ↦ hle1 j
      _ = (n_z : ℝ) := by simp
  exact ⟨hle1, hsum⟩

/-- For any `zO, zI` in positive dimension `[NeZero n_z]` (including `zO = zI`), there exist binary
active-constraint indicators `(uPos, uNeg)` with `uPos j + uNeg j ≤ 1` and
`1 ≤ ∑ j, (uPos j + uNeg j) ≤ n_z`. -/
theorem exists_norm_active_indicators {n_z : ℕ} [NeZero n_z]
    (zO zI : Fin n_z → ℝ) :
    ∃ uPos uNeg : Fin n_z → ℝ,
      (∀ j, Optimization.IsBinary (uPos j) ∧ Optimization.IsBinary (uNeg j)) ∧
      (∀ j, uPos j = 1 → zO j - zI j = ‖zO - zI‖) ∧
      (∀ j, uNeg j = 1 → -(zO j - zI j) = ‖zO - zI‖) ∧
      (∀ j, uPos j + uNeg j ≤ 1) ∧
      (1 : ℝ) ≤ ∑ j, (uPos j + uNeg j) ∧
      ∑ j, (uPos j + uNeg j) ≤ (n_z : ℝ) := by
  classical
  have : Nonempty (Fin n_z) := Fin.pos_iff_nonempty.mp (NeZero.pos n_z)
  obtain ⟨j₀, hj₀⟩ := (IsGreatest.pi_norm (zO - zI)).1
  have hj₀_abs : |zO j₀ - zI j₀| = ‖zO - zI‖ := by
    simpa [Pi.sub_apply, Real.norm_eq_abs] using hj₀
  have hle_nz : (1 : ℝ) ≤ (n_z : ℝ) := by
    exact_mod_cast Nat.succ_le_of_lt (NeZero.pos n_z)
  rcases abs_choice (zO j₀ - zI j₀) with hpos | hneg
  · refine ⟨fun j ↦ if j = j₀ then 1 else 0, fun _ ↦ 0, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro j
      dsimp only
      split_ifs
      · exact ⟨Optimization.isBinary_one, Optimization.isBinary_zero⟩
      · exact ⟨Optimization.isBinary_zero, Optimization.isBinary_zero⟩
    · intro j hj
      dsimp only at hj
      split_ifs at hj with hjj₀
      · subst hjj₀
        linarith
      · norm_num at hj
    · intro j hj
      norm_num at hj
    · intro j
      dsimp only
      split_ifs <;> norm_num
    · simp
    · simpa using hle_nz
  · refine ⟨fun _ ↦ 0, fun j ↦ if j = j₀ then 1 else 0, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro j
      dsimp only
      split_ifs
      · exact ⟨Optimization.isBinary_zero, Optimization.isBinary_one⟩
      · exact ⟨Optimization.isBinary_zero, Optimization.isBinary_zero⟩
    · intro j hj
      norm_num at hj
    · intro j hj
      dsimp only at hj
      split_ifs at hj with hjj₀
      · subst hjj₀
        linarith
      · norm_num at hj
    · intro j
      dsimp only
      split_ifs <;> norm_num
    · simp
    · simpa using hle_nz

end TighteningBounds

end Papers.arxiv_2509_26452

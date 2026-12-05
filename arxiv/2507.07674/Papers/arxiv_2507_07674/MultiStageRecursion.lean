module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Barsha Shaw and Md Abu Talhamainuddin Ansary,
"An Adaptive Order Caputo Fractional Gradient Descent Method for Multi-objective Optimization
Problems", arXiv:2507.07674 (v1), https://arxiv.org/abs/2507.07674. Original paper copyright (c)
2025 Barsha Shaw and Md Abu Talhamainuddin Ansary, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2507_07674.LinearConvergence

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.Linarith

/-!
# Resolvent Lipschitz Stability and Multi-Stage Recursion (`arxiv-2507.07674`)

This module formalizes the resolvent Lipschitz stability of the Tikhonov solution path and the
recursive stage error bounds in Theorem 4.2 (`\label{thm6}`) from Section 4 of Barsha Shaw and
Md Abu Talhamainuddin Ansary, *An Adaptive Order Caputo Fractional Gradient Descent Method for
Multi-objective Optimization Problems* (`arXiv:2507.07674v1`):

- **Resolvent Lipschitz stability**: `tikhonovSol_sub_tikhonovSol`, `norm_tikhonovSol_sub_le`,
  and `norm_tikhonovSol_sub_zero_le` establishing uniform Lipschitz stability of
  `γ ↦ tikhonovSol A b lam γ c` for `0 ≤ γ`.
- **Multi-stage recursion**: `multiStageSeq`, `stageRate`,
  `norm_multiStageSeq_succ_sub_tikhonovSol_le`, `thm6_stage_error_bound` (0-based stage index),
  and `thm6_stage_error_bound_oneBased` (1-based stage index).

## Main declarations

- `Papers.arxiv_2507_07674.tikhonovSol_sub_tikhonovSol`,
  `Papers.arxiv_2507_07674.norm_tikhonovSol_sub_le`,
  `Papers.arxiv_2507_07674.norm_tikhonovSol_sub_zero_le`,
  `Papers.arxiv_2507_07674.multiStageSeq`,
  `Papers.arxiv_2507_07674.stageRate`,
  `Papers.arxiv_2507_07674.norm_multiStageSeq_succ_sub_tikhonovSol_le`,
  `Papers.arxiv_2507_07674.thm6_stage_error_bound`,
  `Papers.arxiv_2507_07674.thm6_stage_error_bound_oneBased`.

## Source correspondence

Anchored to `AOCFGD.tex` (`arXiv:2507.07674v1`, Section 4,
Theorem 4.2, `\label{thm6}`, lines 380–472):

- Resolvent Lipschitz stability: `tikhonovSol_sub_tikhonovSol`, `norm_tikhonovSol_sub_le`,
  `norm_tikhonovSol_sub_zero_le`.
- Multi-stage sequence and recursive error bounds: `multiStageSeq`, `stageRate`,
  `norm_multiStageSeq_succ_sub_tikhonovSol_le`, `thm6_stage_error_bound`,
  `thm6_stage_error_bound_oneBased`.

-/

@[expose] public section

namespace Papers.arxiv_2507_07674

open Filter Matrix Topology
open scoped Matrix RealInnerProductSpace Matrix.Norms.L2Operator

/-! ### Private algebraic helpers -/

section Helpers

private lemma toEuclideanLin_mul {d k m : Type*} [Fintype k] [DecidableEq k]
    [Fintype m] [DecidableEq m]
    (A : Matrix d k ℝ) (B : Matrix k m ℝ) (x : EuclideanSpace ℝ m) :
    (A * B).toEuclideanLin x = A.toEuclideanLin (B.toEuclideanLin x) := by
  rw [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, LinearMap.comp_apply]

private lemma norm_toEuclideanLin_le_opNorm {d : Type*} [Fintype d] [DecidableEq d]
    (M : Matrix d d ℝ) (x : EuclideanSpace ℝ d) :
    ‖M.toEuclideanLin x‖ ≤ ‖M‖ * ‖x‖ := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM, ← Matrix.coe_toEuclideanCLM_eq_toEuclideanLin]
  exact (Matrix.toEuclideanCLM (𝕜 := ℝ) M).le_opNorm x

end Helpers

/-! ### Resolvent Lipschitz stability and multi-stage recursion (`\label{thm6}`) -/

section MultiStageRecursion

variable {d ι : Type*} [Fintype d] [DecidableEq d] [Fintype ι] [Nonempty d]

omit [Nonempty d] in
/-- Exact resolvent difference formula for `tikhonovSol` as `γ` varies. -/
theorem tikhonovSol_sub_tikhonovSol {A : ι → Matrix d d ℝ} (b : ι → EuclideanSpace ℝ d)
    {lam : ι → ℝ} {γ γ' : ℝ}
    (hT : (weightedTikhonovMatrix A lam γ).PosDef)
    (hT' : (weightedTikhonovMatrix A lam γ').PosDef)
    (c : EuclideanSpace ℝ d) :
    tikhonovSol A b lam γ' c - tikhonovSol A b lam γ c =
      (γ' - γ) • (weightedTikhonovMatrix A lam γ')⁻¹.toEuclideanLin
        ((weightedDiagMatrix A lam).toEuclideanLin
          ((weightedTikhonovMatrix A lam γ)⁻¹.toEuclideanLin
            (∑ j, lam j • (b j + (A j).toEuclideanLin c)))) := by
  let r : EuclideanSpace ℝ d := ∑ j, lam j • (b j + (A j).toEuclideanLin c)
  have hdiff : weightedTikhonovMatrix A lam γ - weightedTikhonovMatrix A lam γ' =
      (γ - γ') • weightedDiagMatrix A lam := by
    rw [weightedTikhonovMatrix_eq_add, weightedTikhonovMatrix_eq_add, add_sub_add_left_eq_sub,
      ← sub_smul]
  have hinv := Matrix.inv_sub_inv_eq hT.isUnit hT'.isUnit
  rw [hdiff] at hinv
  rw [tikhonovSol_def, tikhonovSol_def,
    show (c - (weightedTikhonovMatrix A lam γ')⁻¹.toEuclideanLin r) -
      (c - (weightedTikhonovMatrix A lam γ)⁻¹.toEuclideanLin r) =
      -((weightedTikhonovMatrix A lam γ')⁻¹.toEuclideanLin r -
        (weightedTikhonovMatrix A lam γ)⁻¹.toEuclideanLin r) by abel]
  have hact : ((weightedTikhonovMatrix A lam γ')⁻¹ -
      (weightedTikhonovMatrix A lam γ)⁻¹).toEuclideanLin r =
      (γ - γ') • (weightedTikhonovMatrix A lam γ')⁻¹.toEuclideanLin
        ((weightedDiagMatrix A lam).toEuclideanLin
          ((weightedTikhonovMatrix A lam γ)⁻¹.toEuclideanLin r)) := by
    rw [hinv, Matrix.mul_smul, Matrix.smul_mul, map_smul, LinearMap.smul_apply,
      toEuclideanLin_mul, toEuclideanLin_mul]
  have hsub : (weightedTikhonovMatrix A lam γ')⁻¹.toEuclideanLin r -
      (weightedTikhonovMatrix A lam γ)⁻¹.toEuclideanLin r =
      ((weightedTikhonovMatrix A lam γ')⁻¹ -
        (weightedTikhonovMatrix A lam γ)⁻¹).toEuclideanLin r := by
    rw [map_sub, LinearMap.sub_apply]
  rw [hsub, hact, ← neg_smul, neg_sub]

/-- **Automatic uniform Lipschitz stability of the Tikhonov path**: whenever
`M := weightedGramMatrix A lam` is positive definite, `∀ j, 0 ≤ lam j`, and `∀ j i, 0 ≤ A j i i`,
for all `0 ≤ γ` and `0 ≤ γ'`,
`‖tikhonovSol A b lam γ' c - tikhonovSol A b lam γ c‖ ≤ C * |γ' - γ|`
with
`C = (M.minEigenvalue⁻¹) ^ 2 * ‖weightedDiagMatrix A lam‖ * ‖∑ j, lam j • (b j + A j c)‖`. -/
theorem norm_tikhonovSol_sub_le {A : ι → Matrix d d ℝ} (b : ι → EuclideanSpace ℝ d)
    {lam : ι → ℝ} (hM : (weightedGramMatrix A lam).PosDef) (hlam : ∀ j, 0 ≤ lam j)
    (hdiag : ∀ j i, 0 ≤ A j i i) (c : EuclideanSpace ℝ d) {γ γ' : ℝ} (hγ : 0 ≤ γ)
    (hγ' : 0 ≤ γ') :
    let C := (hM.isHermitian.minEigenvalue⁻¹) ^ 2 * ‖weightedDiagMatrix A lam‖ *
      ‖∑ j, lam j • (b j + (A j).toEuclideanLin c)‖
    ‖tikhonovSol A b lam γ' c - tikhonovSol A b lam γ c‖ ≤ C * |γ' - γ| := by
  intro C
  let hT := posDef_weightedTikhonovMatrix hM hγ hlam hdiag
  let hT' := posDef_weightedTikhonovMatrix hM hγ' hlam hdiag
  let r : EuclideanSpace ℝ d := ∑ j, lam j • (b j + (A j).toEuclideanLin c)
  rw [tikhonovSol_sub_tikhonovSol b hT hT' c, norm_smul, Real.norm_eq_abs]
  have hb1 : hT'.isHermitian.minEigenvalue⁻¹ ≤ hM.isHermitian.minEigenvalue⁻¹ :=
    inv_anti₀ hM.minEigenvalue_pos
      (minEigenvalue_weightedGramMatrix_le_weightedTikhonovMatrix hM hγ' hlam hdiag)
  have hb2 : hT.isHermitian.minEigenvalue⁻¹ ≤ hM.isHermitian.minEigenvalue⁻¹ :=
    inv_anti₀ hM.minEigenvalue_pos
      (minEigenvalue_weightedGramMatrix_le_weightedTikhonovMatrix hM hγ hlam hdiag)
  have h1 := (hT'.norm_toEuclideanLin_inv_le
      ((weightedDiagMatrix A lam).toEuclideanLin
        ((weightedTikhonovMatrix A lam γ)⁻¹.toEuclideanLin r))).trans
    (mul_le_mul_of_nonneg_right hb1 (norm_nonneg _))
  have h2 := norm_toEuclideanLin_le_opNorm (weightedDiagMatrix A lam)
    ((weightedTikhonovMatrix A lam γ)⁻¹.toEuclideanLin r)
  have h3 := (hT.norm_toEuclideanLin_inv_le r).trans
    (mul_le_mul_of_nonneg_right hb2 (norm_nonneg _))
  have hμ_nn : 0 ≤ hM.isHermitian.minEigenvalue⁻¹ := inv_nonneg.mpr hM.minEigenvalue_pos.le
  have hD_nn : 0 ≤ ‖weightedDiagMatrix A lam‖ := norm_nonneg _
  have hbound : ‖(weightedTikhonovMatrix A lam γ')⁻¹.toEuclideanLin
      ((weightedDiagMatrix A lam).toEuclideanLin
        ((weightedTikhonovMatrix A lam γ)⁻¹.toEuclideanLin r))‖ ≤ C := by
    calc ‖(weightedTikhonovMatrix A lam γ')⁻¹.toEuclideanLin
            ((weightedDiagMatrix A lam).toEuclideanLin
              ((weightedTikhonovMatrix A lam γ)⁻¹.toEuclideanLin r))‖
        ≤ hM.isHermitian.minEigenvalue⁻¹ *
            ‖(weightedDiagMatrix A lam).toEuclideanLin
              ((weightedTikhonovMatrix A lam γ)⁻¹.toEuclideanLin r)‖ := h1
      _ ≤ hM.isHermitian.minEigenvalue⁻¹ * (‖weightedDiagMatrix A lam‖ *
            ‖(weightedTikhonovMatrix A lam γ)⁻¹.toEuclideanLin r‖) :=
          mul_le_mul_of_nonneg_left h2 hμ_nn
      _ ≤ hM.isHermitian.minEigenvalue⁻¹ * (‖weightedDiagMatrix A lam‖ *
            (hM.isHermitian.minEigenvalue⁻¹ * ‖r‖)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 hD_nn) hμ_nn
      _ = C := by simp only [C, r]; ring
  calc |γ' - γ| * ‖(weightedTikhonovMatrix A lam γ')⁻¹.toEuclideanLin _‖
      ≤ |γ' - γ| * C := mul_le_mul_of_nonneg_left hbound (abs_nonneg _)
    _ = C * |γ' - γ| := mul_comm _ _

/-- Distance bound from `tikhonovSol A b lam γ c` to the unregularized solution
`tikhonovSol A b lam 0 c` for `0 ≤ γ`. -/
theorem norm_tikhonovSol_sub_zero_le {A : ι → Matrix d d ℝ} (b : ι → EuclideanSpace ℝ d)
    {lam : ι → ℝ} (hM : (weightedGramMatrix A lam).PosDef) (hlam : ∀ j, 0 ≤ lam j)
    (hdiag : ∀ j i, 0 ≤ A j i i) (c : EuclideanSpace ℝ d) {γ : ℝ} (hγ : 0 ≤ γ) :
    let C := (hM.isHermitian.minEigenvalue⁻¹) ^ 2 * ‖weightedDiagMatrix A lam‖ *
      ‖∑ j, lam j • (b j + (A j).toEuclideanLin c)‖
    ‖tikhonovSol A b lam γ c - tikhonovSol A b lam 0 c‖ ≤ C * |γ| := by
  simpa only [sub_zero] using norm_tikhonovSol_sub_le b hM hlam hdiag c le_rfl hγ

/-- Multi-stage AOCFGD sequence: stage `s` starts from `multiStageSeq ... s` and performs
`k s` steps of `fixedWeightStep` using Tikhonov parameter `γ s` and step factor `η s`,
returning `multiStageSeq ... (s + 1)`. -/
noncomputable def multiStageSeq (A : ι → Matrix d d ℝ) (b : ι → EuclideanSpace ℝ d)
    (lam : ι → ℝ) (γ η : ℕ → ℝ) (k : ℕ → ℕ) (c x₀ : EuclideanSpace ℝ d) :
    ℕ → EuclideanSpace ℝ d
  | 0 => x₀
  | s + 1 =>
    let x := multiStageSeq A b lam γ η k c x₀ s
    let M := weightedTikhonovMatrix A lam (γ s)
    let := Classical.propDecidable M.PosDef
    let σmax := if hT : M.PosDef then hT.isHermitian.maxEigenvalue else 1
    (fixedWeightStep A b lam (γ s) c (η s) σmax)^[k s] x

/-- Definitional base equation `multiStageSeq ... 0 = x₀`. -/
@[simp, grind =]
theorem multiStageSeq_zero (A : ι → Matrix d d ℝ) (b : ι → EuclideanSpace ℝ d)
    (lam : ι → ℝ) (γ η : ℕ → ℝ) (k : ℕ → ℕ) (c x₀ : EuclideanSpace ℝ d) :
    multiStageSeq A b lam γ η k c x₀ 0 = x₀ := rfl

/-- Definitional step equation for `multiStageSeq` when the stage Hessian is positive definite. -/
theorem multiStageSeq_succ_of_posDef {A : ι → Matrix d d ℝ} (b : ι → EuclideanSpace ℝ d)
    {lam : ι → ℝ} {γ η : ℕ → ℝ} {k : ℕ → ℕ} {c x₀ : EuclideanSpace ℝ d} {s : ℕ}
    (hT : (weightedTikhonovMatrix A lam (γ s)).PosDef) :
    multiStageSeq A b lam γ η k c x₀ (s + 1) =
      (fixedWeightStep A b lam (γ s) c (η s) hT.isHermitian.maxEigenvalue)^[k s]
        (multiStageSeq A b lam γ η k c x₀ s) := by
  dsimp only [multiStageSeq]
  split_ifs
  rfl

/-- Stage contraction factor `(max (1 - η / κ) (η - 1)) ^ m` for a positive-definite stage
Hessian `M`. -/
noncomputable def stageRate (M : Matrix d d ℝ) (hM : M.PosDef) (η : ℝ) (m : ℕ) : ℝ :=
  (max (1 - η / matrixCond M hM) (η - 1)) ^ m

/-- Definitional equality for `stageRate`. -/
theorem stageRate_def (M : Matrix d d ℝ) (hM : M.PosDef) (η : ℝ) (m : ℕ) :
    stageRate M hM η m = (max (1 - η / matrixCond M hM) (η - 1)) ^ m := rfl

/-- One-stage norm contraction along `multiStageSeq` when `η s ∈ (0, 2)`. -/
theorem norm_multiStageSeq_succ_sub_tikhonovSol_le {A : ι → Matrix d d ℝ}
    (b : ι → EuclideanSpace ℝ d) {lam : ι → ℝ} {γ η : ℕ → ℝ} {k : ℕ → ℕ}
    {c x₀ : EuclideanSpace ℝ d} {s : ℕ}
    (hT : (weightedTikhonovMatrix A lam (γ s)).PosDef)
    (hη₀ : 0 < η s) (hη₂ : η s < 2) :
    ‖multiStageSeq A b lam γ η k c x₀ (s + 1) - tikhonovSol A b lam (γ s) c‖ ≤
      stageRate (weightedTikhonovMatrix A lam (γ s)) hT (η s) (k s) *
        ‖multiStageSeq A b lam γ η k c x₀ s - tikhonovSol A b lam (γ s) c‖ := by
  rw [multiStageSeq_succ_of_posDef b hT, stageRate_def]
  have hsq := thm5_tikhonov_contraction_sq b hT c hη₀ hη₂
    (multiStageSeq A b lam γ η k c x₀ s) (k s)
  have hrnn : 0 ≤ (max (1 - η s / matrixCond (weightedTikhonovMatrix A lam (γ s)) hT)
      (η s - 1)) ^ k s :=
    pow_nonneg (norm_sub_stepsize_toEuclideanLin_le hT hη₀ hη₂ 0).2.1 _
  have hsq' : ‖(fixedWeightStep A b lam (γ s) c (η s) hT.isHermitian.maxEigenvalue)^[k s]
        (multiStageSeq A b lam γ η k c x₀ s) - tikhonovSol A b lam (γ s) c‖ ^ 2 ≤
      ((max (1 - η s / matrixCond (weightedTikhonovMatrix A lam (γ s)) hT) (η s - 1)) ^ k s *
        ‖multiStageSeq A b lam γ η k c x₀ s - tikhonovSol A b lam (γ s) c‖) ^ 2 := by
    simpa only [mul_pow, ← pow_mul, mul_comm (k s) 2] using hsq
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hrnn (norm_nonneg _))).mp hsq'

private lemma abstract_stage_recursion {E : Type*} [NormedAddCommGroup E]
    (x z : ℕ → E) (R e : ℕ → ℝ) (hR : ∀ s, 0 ≤ R s)
    (hstep : ∀ s, ‖x (s + 1) - z s‖ ≤ R s * ‖x s - z s‖)
    (herr : ∀ s, ‖z s - z (s + 1)‖ ≤ e s) (s : ℕ) :
    ‖x (s + 1) - z s‖ ≤ (∏ l ∈ Finset.range (s + 1), R l) * ‖x 0 - z 0‖ +
      ∑ i ∈ Finset.range s, (∏ l ∈ Finset.Ico (i + 1) (s + 1), R l) * e i := by
  induction s with
  | zero =>
    rw [Finset.range_zero, Finset.sum_empty, add_zero, Finset.prod_range_one]
    exact hstep 0
  | succ s ih =>
    have htri : ‖x (s + 1) - z (s + 1)‖ ≤ ‖x (s + 1) - z s‖ + e s := by
      calc ‖x (s + 1) - z (s + 1)‖ = ‖(x (s + 1) - z s) + (z s - z (s + 1))‖ := by
              congr 1; abel
        _ ≤ ‖x (s + 1) - z s‖ + ‖z s - z (s + 1)‖ := norm_add_le _ _
        _ ≤ ‖x (s + 1) - z s‖ + e s := add_le_add le_rfl (herr s)
    have hs1 : ‖x (s + 2) - z (s + 1)‖ ≤ R (s + 1) * (‖x (s + 1) - z s‖ + e s) :=
      (hstep (s + 1)).trans (mul_le_mul_of_nonneg_left htri (hR (s + 1)))
    have hmul := mul_le_mul_of_nonneg_left ih (hR (s + 1))
    have hhead : R (s + 1) * ((∏ l ∈ Finset.range (s + 1), R l) * ‖x 0 - z 0‖) =
        (∏ l ∈ Finset.range (s + 2), R l) * ‖x 0 - z 0‖ := by
      rw [Finset.prod_range_succ (fun l ↦ R l) (s + 1)]
      ring
    have hsum_eq :
        R (s + 1) * (∑ i ∈ Finset.range s, (∏ l ∈ Finset.Ico (i + 1) (s + 1), R l) * e i) +
          R (s + 1) * e s =
        ∑ i ∈ Finset.range (s + 1), (∏ l ∈ Finset.Ico (i + 1) (s + 2), R l) * e i := by
      rw [Finset.mul_sum, Finset.sum_range_succ]
      congr 1
      · refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hi_lt : i < s := Finset.mem_range.mp hi
        have hico : Finset.Ico (i + 1) (s + 2) = insert (s + 1) (Finset.Ico (i + 1) (s + 1)) := by
          ext m
          simp only [Finset.mem_Ico, Finset.mem_insert]
          omega
        rw [hico, Finset.prod_insert (by simp)]
        ring
      · have hico : Finset.Ico (s + 1) (s + 2) = {s + 1} := by
          ext m
          simp only [Finset.mem_Ico, Finset.mem_singleton]
          omega
        rw [hico, Finset.prod_singleton]
    linarith

/-- **Zero-based multi-stage Tikhonov error bound**: after `s + 1` stages
(`multiStageSeq ... (s + 1)`), with `C` the Tikhonov Lipschitz constant and `R l = stageRate ...`,
`‖x_{s+1} - x*‖ ≤ (∏ l ∈ range (s + 1), R l) * ‖x₀ - x*_{γ₀}‖ +
C * (∑ i ∈ range s, (∏ l ∈ Ico (i + 1) (s + 1), R l) * |γ i - γ (i + 1)| + |γ s|)`. -/
theorem thm6_stage_error_bound {A : ι → Matrix d d ℝ} (b : ι → EuclideanSpace ℝ d)
    {lam : ι → ℝ} (hM : (weightedGramMatrix A lam).PosDef) (hlam : ∀ j, 0 ≤ lam j)
    (hdiag : ∀ j i, 0 ≤ A j i i) {γ η : ℕ → ℝ} (hγ : ∀ s, 0 ≤ γ s)
    (hη₀ : ∀ s, 0 < η s) (hη₂ : ∀ s, η s < 2) (k : ℕ → ℕ)
    (c x₀ : EuclideanSpace ℝ d) (s : ℕ) :
    let R : ℕ → ℝ := fun l ↦
      stageRate (weightedTikhonovMatrix A lam (γ l))
        (posDef_weightedTikhonovMatrix hM (hγ l) hlam hdiag) (η l) (k l)
    let C : ℝ := (hM.isHermitian.minEigenvalue⁻¹) ^ 2 * ‖weightedDiagMatrix A lam‖ *
      ‖∑ j, lam j • (b j + (A j).toEuclideanLin c)‖
    ‖multiStageSeq A b lam γ η k c x₀ (s + 1) - tikhonovSol A b lam 0 c‖ ≤
      (∏ l ∈ Finset.range (s + 1), R l) * ‖x₀ - tikhonovSol A b lam (γ 0) c‖ +
        C * ((∑ i ∈ Finset.range s,
            (∏ l ∈ Finset.Ico (i + 1) (s + 1), R l) * |γ i - γ (i + 1)|) + |γ s|) := by
  intro R C
  have hR_nn : ∀ l, 0 ≤ R l := fun l ↦
    pow_nonneg (norm_sub_stepsize_toEuclideanLin_le
      (posDef_weightedTikhonovMatrix hM (hγ l) hlam hdiag) (hη₀ l) (hη₂ l) 0).2.1 _
  have hrec := abstract_stage_recursion
    (multiStageSeq A b lam γ η k c x₀)
    (fun l ↦ tikhonovSol A b lam (γ l) c)
    R (fun l ↦ C * |γ l - γ (l + 1)|) hR_nn
    (fun l ↦ norm_multiStageSeq_succ_sub_tikhonovSol_le b
      (posDef_weightedTikhonovMatrix hM (hγ l) hlam hdiag) (hη₀ l) (hη₂ l))
    (fun l ↦ by
      rw [norm_sub_rev]
      simpa only [C, abs_sub_comm] using
        norm_tikhonovSol_sub_le b hM hlam hdiag c (hγ l) (hγ (l + 1)))
    s
  have hzero : ‖tikhonovSol A b lam (γ s) c - tikhonovSol A b lam 0 c‖ ≤ C * |γ s| :=
    norm_tikhonovSol_sub_zero_le b hM hlam hdiag c (hγ s)
  have htri : ‖multiStageSeq A b lam γ η k c x₀ (s + 1) - tikhonovSol A b lam 0 c‖ ≤
      ‖multiStageSeq A b lam γ η k c x₀ (s + 1) - tikhonovSol A b lam (γ s) c‖ +
        ‖tikhonovSol A b lam (γ s) c - tikhonovSol A b lam 0 c‖ := by
    calc ‖multiStageSeq A b lam γ η k c x₀ (s + 1) - tikhonovSol A b lam 0 c‖
        = ‖(multiStageSeq A b lam γ η k c x₀ (s + 1) - tikhonovSol A b lam (γ s) c) +
            (tikhonovSol A b lam (γ s) c - tikhonovSol A b lam 0 c)‖ := by congr 1; abel
      _ ≤ _ := norm_add_le _ _
  have hfactor : (∑ i ∈ Finset.range s,
        (∏ l ∈ Finset.Ico (i + 1) (s + 1), R l) * (C * |γ i - γ (i + 1)|)) + C * |γ s| =
      C * ((∑ i ∈ Finset.range s,
        (∏ l ∈ Finset.Ico (i + 1) (s + 1), R l) * |γ i - γ (i + 1)|) + |γ s|) := by
    rw [mul_add, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  calc ‖multiStageSeq A b lam γ η k c x₀ (s + 1) - tikhonovSol A b lam 0 c‖
      ≤ ‖multiStageSeq A b lam γ η k c x₀ (s + 1) - tikhonovSol A b lam (γ s) c‖ +
          ‖tikhonovSol A b lam (γ s) c - tikhonovSol A b lam 0 c‖ := htri
    _ ≤ ((∏ l ∈ Finset.range (s + 1), R l) * ‖x₀ - tikhonovSol A b lam (γ 0) c‖ +
          ∑ i ∈ Finset.range s,
            (∏ l ∈ Finset.Ico (i + 1) (s + 1), R l) * (C * |γ i - γ (i + 1)|)) +
          C * |γ s| := add_le_add hrec hzero
    _ = _ := by rw [add_assoc, hfactor]

/-- **One-based multi-stage Tikhonov error bound**: for 1-based stage count `s ≥ 1`
(viewing stage `j` as `(j - 1)` in 0-based indexing), the product
`∏ l ∈ range s, R₁ (s - l)` includes `R₁ s` and each sum term uses `|γ₁ (s - i) - γ₁ (s - i + 1)|`.
-/
theorem thm6_stage_error_bound_oneBased {A : ι → Matrix d d ℝ} (b : ι → EuclideanSpace ℝ d)
    {lam : ι → ℝ} (hM : (weightedGramMatrix A lam).PosDef) (hlam : ∀ j, 0 ≤ lam j)
    (hdiag : ∀ j i, 0 ≤ A j i i) {γ₁ η₁ : ℕ → ℝ} (hγ : ∀ s, 0 ≤ γ₁ s)
    (hη₀ : ∀ s, 0 < η₁ s) (hη₂ : ∀ s, η₁ s < 2) (k₁ : ℕ → ℕ)
    (c x₀ : EuclideanSpace ℝ d) {s : ℕ} (hs : 1 ≤ s) :
    let R₁ : ℕ → ℝ := fun j ↦
      stageRate (weightedTikhonovMatrix A lam (γ₁ j))
        (posDef_weightedTikhonovMatrix hM (hγ j) hlam hdiag) (η₁ j) (k₁ j)
    let C : ℝ := (hM.isHermitian.minEigenvalue⁻¹) ^ 2 * ‖weightedDiagMatrix A lam‖ *
      ‖∑ j, lam j • (b j + (A j).toEuclideanLin c)‖
    ‖multiStageSeq A b lam (fun j ↦ γ₁ (j + 1)) (fun j ↦ η₁ (j + 1))
        (fun j ↦ k₁ (j + 1)) c x₀ s - tikhonovSol A b lam 0 c‖ ≤
      (∏ l ∈ Finset.range s, R₁ (s - l)) * ‖x₀ - tikhonovSol A b lam (γ₁ 1) c‖ +
        C * ((∑ i ∈ Finset.Ico 1 s,
            (∏ l ∈ Finset.range i, R₁ (s - l)) * |γ₁ (s - i) - γ₁ (s - i + 1)|) + |γ₁ s|) := by
  intro R₁ C
  rcases Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hs) with ⟨m, rfl⟩
  rw [Nat.succ_eq_add_one]
  have hbase := thm6_stage_error_bound b hM hlam hdiag
    (fun j ↦ hγ (j + 1)) (fun j ↦ hη₀ (j + 1)) (fun j ↦ hη₂ (j + 1))
    (fun j ↦ k₁ (j + 1)) c x₀ m
  have hprod_main : (∏ l ∈ Finset.range (m + 1), R₁ (l + 1)) =
      ∏ l ∈ Finset.range (m + 1), R₁ (m + 1 - l) := by
    refine Finset.prod_bij (fun l _ ↦ m - l)
      (fun l hl ↦ by simp only [Finset.mem_range] at hl ⊢; omega)
      (fun a ha b hb h ↦ by simp only [Finset.mem_range] at ha hb; omega)
      (fun b hb ↦ ⟨m - b, by simp only [Finset.mem_range] at hb ⊢; omega, by
        simp only [Finset.mem_range] at hb; omega⟩)
      (fun l hl ↦ by simp only [Finset.mem_range] at hl; congr 1; omega)
  have hsum_main :
      (∑ i ∈ Finset.range m, (∏ l ∈ Finset.Ico (i + 1) (m + 1), R₁ (l + 1)) *
          |γ₁ (i + 1) - γ₁ (i + 2)|) =
        ∑ i ∈ Finset.Ico 1 (m + 1),
          (∏ l ∈ Finset.range i, R₁ (m + 1 - l)) * |γ₁ (m + 1 - i) - γ₁ (m + 1 - i + 1)| := by
    refine Finset.sum_bij (fun j _ ↦ m - j)
      (fun j hj ↦ by simp only [Finset.mem_range, Finset.mem_Ico] at hj ⊢; omega)
      (fun a ha b hb h ↦ by simp only [Finset.mem_range] at ha hb; omega)
      (fun b hb ↦ ⟨m - b, by simp only [Finset.mem_Ico, Finset.mem_range] at hb ⊢; omega, by
        simp only [Finset.mem_Ico] at hb; omega⟩)
      (fun j hj ↦ ?_)
    have hj_lt : j < m := Finset.mem_range.mp hj
    have h1 : j + 1 = m + 1 - (m - j) := by omega
    have h2 : j + 2 = m + 1 - (m - j) + 1 := by omega
    have hprod_i : (∏ l ∈ Finset.Ico (j + 1) (m + 1), R₁ (l + 1)) =
        ∏ l ∈ Finset.range (m - j), R₁ (m + 1 - l) := by
      refine Finset.prod_bij (fun l _ ↦ m - l)
        (fun l hl ↦ by simp only [Finset.mem_Ico, Finset.mem_range] at hl ⊢; omega)
        (fun a ha b hb h ↦ by simp only [Finset.mem_Ico] at ha hb; omega)
        (fun b hb ↦ ⟨m - b, by simp only [Finset.mem_range, Finset.mem_Ico] at hb ⊢; omega, by
          simp only [Finset.mem_range] at hb; omega⟩)
        (fun l hl ↦ by simp only [Finset.mem_Ico] at hl; congr 1; omega)
    rw [hprod_i, h1, h2]
  change _ ≤ (∏ l ∈ Finset.range (m + 1), R₁ (l + 1)) *
        ‖x₀ - tikhonovSol A b lam (γ₁ (0 + 1)) c‖ +
      C * ((∑ i ∈ Finset.range m,
        (∏ l ∈ Finset.Ico (i + 1) (m + 1), R₁ (l + 1)) * |γ₁ (i + 1) - γ₁ (i + 2)|) +
        |γ₁ (m + 1)|) at hbase
  rw [hprod_main, hsum_main] at hbase
  exact hbase

end MultiStageRecursion

end Papers.arxiv_2507_07674

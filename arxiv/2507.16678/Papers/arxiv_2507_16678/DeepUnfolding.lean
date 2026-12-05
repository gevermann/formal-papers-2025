/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giovanni S. Alberti, Damiana Lazzaro,
   Serena Morigi, Luca Ratti, Matteo Santacesaria, "Deep Unfolding Network for Nonlinear
   Multi-Frequency Electrical Impedance Tomography", arXiv:2507.16678,
   https://arxiv.org/abs/2507.16678, DOI: https://doi.org/10.1016/j.jcp.2026.115293. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquares
public import PaperLib.Optimization.FirstOrder.Adam
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_2507_16678.EntropyDuality
public import Papers.arxiv_2507_16678.FrequencyDifference
public import Papers.arxiv_2507_16678.GraphUNet

/-!
# Deep Unfolding Network (`mf-Net`) and Reconstruction Metrics for Multi-Frequency EIT

Formalization of Section 4 (`mf-Net` proximal unfolding, row-softmax simplex projection, single
iterative block, stacked `K`-block unrolled network, empirical MSE training loss, and ADAM
optimization) and Section 5 (relative conductivity and tissue-fraction error metrics and a
complete 2D unit-disk `mf-Net` instantiation) of Alberti, Lazzaro, Morigi, Ratti, and
Santacesaria, *Deep Unfolding Network for Nonlinear Multi-Frequency Electrical Impedance
Tomography* (`arXiv:2507.16678`, `arxiv_submission.tex`) under
standard Lean axioms.

## Main declarations

* **Row-softmax properties & learned proximal denoiser**: `rowSoftmax_uniformFrac`,
  `exists_mem_fracSet_rowSoftmax_ne`, `exists_rowSoftmax_idem_ne`, `continuous_rowSoftmax`,
  `lipschitzWith_one_rowSoftmax`, `lipschitzWith_one_rowSoftmax_elementwise`,
  `guNetSimplexDenoiserEval`, `guNetSimplexDenoiser`, `guNetSimplexDenoiser_mem_fracSetInterior`,
  `continuous_guNetSimplexDenoiser`, `lipschitz_guNetSimplexDenoiser`.
* **Gauss–Newton metric & single `mf-Net` block**: `vecFrac`, `vecMeas`,
  `cemFullJacobianMatrix_mulVec_vecFrac`, `augmentedJacobian`, `gnMetricMatrix`,
  `alg2MetricMatrix`, `augmentedJacobian_transpose_mul_self`,
  `alg2MetricMatrix_eq_gnMetricMatrix_two_mul`, `alg2MetricMatrix_ne_gnMetricMatrix`,
  `gnMetricMatrix_posDef`, `gnMetricMatrix_isUnit`, `mfNetGradVec`, `mfNetGradStep`,
  `mfNetBlockEval`, `mfNetBlock`, `mfNetBlockEval_mem_fracSetInterior`,
  `mfNetBlock_mem_fracSetInterior`.
* **Stacked `K`-block unrolled `mf-Net` & joint continuity**: `mfNetUnroll`, `mfNetUnrollShared`,
  `mfNetUnroll_mem_fracSetInterior`, `mfNetUnroll_mem_fracSet`, `continuous_cemMfNetUnroll`,
  `continuous_cemMfNetUnroll_on_fracSet`.
* **Empirical training loss & ADAM optimization**: `mfNetEmpiricalLoss`,
  `mfNetEmpiricalLoss_nonneg`, `mfNetEmpiricalLoss_eq_zero_iff`,
  `continuous_mfNetEmpiricalLoss`, `mfNetAdamParams`, `mfNetAdamTrain`.
* **Reconstruction relative error metrics & stability**: `vecL2Norm`, `relConductivityError`,
  `relFractionError`, `meanTissueRelError`, `relConductivityError_nonneg`,
  `relFractionError_nonneg`, `relFractionError_eq_zero_iff`, `meanTissueRelError_nonneg`,
  `meanTissueRelError_eq_zero_iff`, `discreteConductivity_col_dist_le`,
  `relConductivityError_le_mul_frobenius`.
* **Concrete 2D unit-disk + graph `mf-Net` witness**: `halfDiskGraph`, `halfDiskAdj`,
  `diskGUNet2`, `diskGUNet2_nontrivial`, `diskMfNetUnroll`,
  `diskMfNetUnroll_mem_fracSetInterior`, `continuous_diskMfNetUnroll`.

## Source correspondence

Formalization of `arxiv_submission.tex` (`arXiv:2507.16678`):
* Section 4.1 (lines 545–554): `rowSoftmax_uniformFrac`, `exists_mem_fracSet_rowSoftmax_ne`,
  `exists_rowSoftmax_idem_ne`, `continuous_rowSoftmax`, `lipschitzWith_one_rowSoftmax`,
  `guNetSimplexDenoiser`.
* Section 4.1, Fig. 1, & Algorithm 2 (`\label{alg:alg2}`, lines 501–506, 555–563, 595–609):
  `gnMetricMatrix`, `alg2MetricMatrix`, `mfNetGradVec`, `mfNetGradStep`, `mfNetBlockEval`,
  `mfNetBlock`, `mfNetUnroll`, `mfNetUnrollShared`, `continuous_cemMfNetUnroll`.
* Section 4.1 & Section 5.1 (lines 558–562, 629): `mfNetEmpiricalLoss`, `mfNetAdamParams`,
  `mfNetAdamTrain`.
* Section 5 & Section 5.4 (lines 619–622, 1020–1022): `relConductivityError`,
  `relFractionError`, `meanTissueRelError`, `discreteConductivity_col_dist_le`,
  `relConductivityError_le_mul_frobenius`.

## Formalization Notes

* Algorithm 2 (`\label{alg:alg2}`, line 602) writes
  $H_{k-1} = J_{r_\alpha}(F^{(k-1)})^T J_{r_\alpha}(F^{(k-1)}) + \alpha I$, whereas Eq. (14)
  (line 387) defines $H_k = J_{r_\alpha}(F^{(k)})^T J_{r_\alpha}(F^{(k)}) = J_\Phi(F^{(k)})^T
  J_\Phi(F^{(k)}) + \alpha I$ because $r_\alpha(F) = [r(F); \sqrt{\alpha}(F - \hat{F})]$ already
  includes the $\sqrt{\alpha} I$ block. Adding a second $+\alpha I$ in line 602 produces
  $J_\Phi^T J_\Phi + 2\alpha I \neq J_\Phi^T J_\Phi + \alpha I$ whenever $\alpha \ne 0$
  (`alg2MetricMatrix_eq_gnMetricMatrix_two_mul`, `alg2MetricMatrix_ne_gnMetricMatrix`).
-/

@[expose] public section
noncomputable section

namespace Papers.arxiv_2507_16678

open Bornology Filter MeasureTheory Metric Set TauCeti TauCeti.PDE TopologicalSpace
open scoped BigOperators ContDiff ENNReal InnerProductSpace Matrix NNReal

/-! ### 1. Row-Softmax Non-Idempotence, Lipschitz Continuity, and Learned Proximal Denoiser -/

section RowSoftmaxProperties

private lemma finset_univ_pos {T : ℕ} (hT : 0 < T) : (Finset.univ : Finset (Fin T)).Nonempty :=
  ⟨⟨0, hT⟩, Finset.mem_univ _⟩

/-- On the uniform barycenter matrix `uniformFrac N T`, `rowSoftmax` acts as a fixed point
when `0 < T`. -/
theorem rowSoftmax_uniformFrac (N : ℕ) {T : ℕ} (hT : 0 < T) :
    rowSoftmax (uniformFrac N T) = uniformFrac N T := by
  ext n j; simp only [rowSoftmax_apply, uniformFrac_apply]
  exact (Finset.softmax_const (finset_univ_pos hT) (T : ℝ)⁻¹ j).trans (by simp)

/-- **Non-projection of `rowSoftmax` on the probability simplex**: whenever `0 < N` and `2 ≤ T`,
there exists a feasible fraction matrix `F ∈ fracSet N T` such that `rowSoftmax F ≠ F` (since
`rowSoftmax` maps into the strict relative interior `fracSetInterior N T`, whereas corner
matrices have zero entries). -/
theorem exists_mem_fracSet_rowSoftmax_ne {N T : ℕ} (hN : 0 < N) (hT : 2 ≤ T) :
    ∃ F ∈ fracSet N T, rowSoftmax F ≠ F := by
  let c : Fin N → Fin T := fun _ ↦ ⟨0, by omega⟩
  refine ⟨cornerFrac N T c, cornerFrac_mem_fracSet N T c, fun heq ↦ ?_⟩
  have hpos : 0 < rowSoftmax (cornerFrac N T c) ⟨0, hN⟩ ⟨1, by omega⟩ :=
    (rowSoftmax_mem_fracSetInterior (by omega) (cornerFrac N T c)).1 ⟨0, hN⟩ ⟨1, by omega⟩
  have hzero : cornerFrac N T c ⟨0, hN⟩ ⟨1, by omega⟩ = 0 := by simp [cornerFrac_apply, c]
  linarith [congrArg (fun M : Matrix (Fin N) (Fin T) ℝ ↦ M ⟨0, hN⟩ ⟨1, by omega⟩) heq]

/-- **Non-idempotence of `rowSoftmax`**: whenever `0 < N` and `2 ≤ T`, there exists a matrix
`X : Matrix (Fin N) (Fin T) ℝ` with `rowSoftmax (rowSoftmax X) ≠ rowSoftmax X`. -/
theorem exists_rowSoftmax_idem_ne {N T : ℕ} (hN : 0 < N) (hT : 2 ≤ T) :
    ∃ X : Matrix (Fin N) (Fin T) ℝ, rowSoftmax (rowSoftmax X) ≠ rowSoftmax X := by
  have hT_pos : 0 < T := by omega
  have hne := finset_univ_pos hT_pos
  let n0 : Fin N := ⟨0, hN⟩; let j0 : Fin T := ⟨0, by omega⟩; let j1 : Fin T := ⟨1, by omega⟩
  let X : Matrix (Fin N) (Fin T) ℝ := Matrix.of fun _ j ↦ if j = j0 then (2 : ℝ) else 0
  refine ⟨X, fun heq ↦ ?_⟩
  have hlog : Real.log (rowSoftmax (rowSoftmax X) n0 j0) -
      Real.log (rowSoftmax (rowSoftmax X) n0 j1) =
      rowSoftmax X n0 j0 - rowSoftmax X n0 j1 := by
    simp only [rowSoftmax_apply, Finset.log_softmax hne]; ring
  have hlog_eq : Real.log (rowSoftmax X n0 j0) - Real.log (rowSoftmax X n0 j1) =
      rowSoftmax X n0 j0 - rowSoftmax X n0 j1 := by
    have h0 : rowSoftmax (rowSoftmax X) n0 j0 = rowSoftmax X n0 j0 :=
      congrArg (fun M : Matrix (Fin N) (Fin T) ℝ ↦ M n0 j0) heq
    have h1 : rowSoftmax (rowSoftmax X) n0 j1 = rowSoftmax X n0 j1 :=
      congrArg (fun M : Matrix (Fin N) (Fin T) ℝ ↦ M n0 j1) heq
    rwa [h0, h1] at hlog
  have hlog_X : Real.log (rowSoftmax X n0 j0) - Real.log (rowSoftmax X n0 j1) = 2 := by
    have hj10 : j1 ≠ j0 := fun h ↦ by have hv := congrArg Fin.val h; simp [j0, j1] at hv
    simp only [rowSoftmax_apply, Finset.log_softmax hne, X, Matrix.of_apply, ↓reduceIte, hj10]
    ring
  have hmem := rowSoftmax_mem_fracSet hT_pos X
  have hle1 : rowSoftmax X n0 j0 ≤ 1 := fracSet_le_one hmem n0 j0
  have hnn : 0 ≤ rowSoftmax X n0 j1 := hmem.1 n0 j1
  linarith

/-- Continuity of `rowSoftmax` on `Matrix (Fin N) (Fin T) ℝ` for all `N, T : ℕ`. -/
@[fun_prop]
theorem continuous_rowSoftmax {N T : ℕ} : Continuous (rowSoftmax (N := N) (T := T)) := by
  by_cases hT : T = 0
  · subst hT
    exact continuous_matrix fun _ j ↦ Fin.elim0 j
  · have hne := finset_univ_pos (Nat.pos_of_ne_zero hT)
    refine continuous_matrix fun n j ↦ ?_
    simp only [rowSoftmax_apply, Finset.softmax_apply]
    have hnum : Continuous fun X : Matrix (Fin N) (Fin T) ℝ ↦ Real.exp (X n j) :=
      Real.continuous_exp.comp (continuous_id.matrix_elem n j)
    have hden : Continuous fun X : Matrix (Fin N) (Fin T) ℝ ↦
        ∑ k : Fin T, Real.exp (X n k) :=
      continuous_finsetSum _ fun k _ ↦ Real.continuous_exp.comp (continuous_id.matrix_elem n k)
    exact hnum.div hden fun X ↦ (Finset.sum_exp_pos hne (X n)).ne'

private lemma row_softmax_dist_sq_le {T : ℕ} (hT : 0 < T) (x y : Fin T → ℝ) :
    ∑ j : Fin T, (Finset.univ.softmax x j - Finset.univ.softmax y j) ^ 2 ≤
      ∑ j : Fin T, (x j - y j) ^ 2 := by
  have hne := finset_univ_pos hT
  set p := Finset.univ.softmax x
  set q := Finset.univ.softmax y
  have hp_pos : ∀ j, 0 < p j := fun j ↦ Finset.softmax_pos hne x j
  have hq_pos : ∀ j, 0 < q j := fun j ↦ Finset.softmax_pos hne y j
  have hp_sum : ∑ j : Fin T, p j = 1 := Finset.sum_softmax hne x
  have hq_sum : ∑ j : Fin T, q j = 1 := Finset.sum_softmax hne y
  have hinner : ∑ j : Fin T, (p j - q j) * (x j - y j) =
      ∑ j : Fin T, (p j - q j) * Real.log (p j / q j) := by
    have hsub : ∀ j : Fin T, Real.log (p j / q j) = (x j - y j) -
        (Finset.univ.logSumExp x - Finset.univ.logSumExp y) := fun j ↦ by
      rw [Real.log_div (hp_pos j).ne' (hq_pos j).ne', Finset.log_softmax hne x j,
        Finset.log_softmax hne y j]
      ring
    simp_rw [hsub, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, sub_mul,
      Finset.sum_sub_distrib, hp_sum, hq_sum, sub_self, zero_mul, sub_zero]
  have hterm : ∀ j : Fin T, (p j - q j) ^ 2 ≤ (p j - q j) * Real.log (p j / q j) := fun j ↦ by
    have hlog := mul_le_mul_of_nonneg_left
      (sub_one_mul_log_ge_two_mul_sq_div (div_pos (hp_pos j) (hq_pos j))) (hq_pos j).le
    have hsum_pos : 0 < p j + q j := add_pos (hp_pos j) (hq_pos j)
    have hsum_le : p j + q j ≤ 2 := by
      have hp1 : p j ≤ 1 := Finset.softmax_le_one x (Finset.mem_univ j)
      have hq1 : q j ≤ 1 := Finset.softmax_le_one y (Finset.mem_univ j)
      linarith
    have hL : q j * (2 * (p j / q j - 1) ^ 2 / (p j / q j + 1)) =
        2 * (p j - q j) ^ 2 / (p j + q j) := by
      field_simp [(hq_pos j).ne', hsum_pos.ne']
    have hR : q j * ((p j / q j - 1) * Real.log (p j / q j)) =
        (p j - q j) * Real.log (p j / q j) := by
      field_simp [(hq_pos j).ne']
    have hle_div : (p j - q j) ^ 2 ≤ 2 * (p j - q j) ^ 2 / (p j + q j) := by
      rw [le_div_iff₀ hsum_pos]
      nlinarith [sq_nonneg (p j - q j)]
    linarith
  have hsq_le_inner : ∑ j : Fin T, (p j - q j) ^ 2 ≤
      ∑ j : Fin T, (p j - q j) * (x j - y j) :=
    (Finset.sum_le_sum fun j _ ↦ hterm j).trans_eq hinner.symm
  have hcs : (∑ j : Fin T, (p j - q j) * (x j - y j)) ^ 2 ≤
      (∑ j : Fin T, (p j - q j) ^ 2) * (∑ j : Fin T, (x j - y j) ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ p j - q j) (fun j ↦ x j - y j)
  rcases eq_or_lt_of_le (Finset.sum_nonneg fun j _ ↦ sq_nonneg (p j - q j)) with hzero | hpos
  · rw [← hzero]
    exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  · have hsq_le : (∑ j : Fin T, (p j - q j) ^ 2) ^ 2 ≤
        (∑ j : Fin T, (p j - q j) ^ 2) * (∑ j : Fin T, (x j - y j) ^ 2) :=
      (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hsq_le_inner 2).trans hcs
    rw [sq] at hsq_le
    exact le_of_mul_le_mul_left hsq_le hpos

section RowSoftmaxLipschitz
open scoped Matrix.Norms.Frobenius

/-- **Frobenius `1`-Lipschitz continuity of `rowSoftmax`**:
`‖rowSoftmax X - rowSoftmax Y‖_F ≤ ‖X - Y‖_F` for all `X, Y : Matrix (Fin N) (Fin T) ℝ`. -/
theorem lipschitzWith_one_rowSoftmax {N T : ℕ} :
    LipschitzWith 1 (rowSoftmax (N := N) (T := T)) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro X Y
  simp only [NNReal.coe_one, one_mul, dist_eq_norm]
  by_cases hT : T = 0
  · subst hT
    have heq : rowSoftmax X = rowSoftmax Y := by ext _ j; exact Fin.elim0 j
    simp [heq]
  · have hT_pos : 0 < T := Nat.pos_of_ne_zero hT
    have hsq : ‖rowSoftmax X - rowSoftmax Y‖ ^ 2 ≤ ‖X - Y‖ ^ 2 := by
      rw [Matrix.frobenius_norm_def, Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow,
        ← Real.sqrt_eq_rpow,
        Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity),
        Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)]
      simp only [Real.norm_eq_abs, Real.rpow_two, sq_abs, Matrix.sub_apply, rowSoftmax_apply]
      exact Finset.sum_le_sum fun n _ ↦ row_softmax_dist_sq_le hT_pos (X n) (Y n)
    exact (abs_le_of_sq_le_sq' hsq (norm_nonneg _)).2

end RowSoftmaxLipschitz

section RowSoftmaxElementwise
open scoped Matrix.Norms.Elementwise

/-- **Elementwise sup-norm `1`-Lipschitz continuity of `rowSoftmax`**:
`‖rowSoftmax X - rowSoftmax Y‖_∞ ≤ ‖X - Y‖_∞`. -/
theorem lipschitzWith_one_rowSoftmax_elementwise {N T : ℕ} :
    LipschitzWith 1 (rowSoftmax (N := N) (T := T)) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro X Y
  simp only [NNReal.coe_one, one_mul, dist_eq_norm]
  refine (Matrix.norm_le_iff (norm_nonneg _)).mpr fun n j ↦ ?_
  by_cases hT : T = 0
  · subst hT; exact Fin.elim0 j
  · have hT_pos : 0 < T := Nat.pos_of_ne_zero hT
    have hne := finset_univ_pos hT_pos
    let M : ℝ := ‖X - Y‖
    have hM_entry : ∀ k : Fin T, |X n k - Y n k| ≤ M := fun k ↦
      Real.norm_eq_abs ((X - Y) n k) ▸ Matrix.norm_apply_le_norm (X - Y)
    let u : ℝ → Fin T → ℝ := fun t k ↦ Y n k + t * (X n k - Y n k)
    let g : ℝ → ℝ := fun t ↦ Finset.univ.softmax (u t) j
    have hg0 : g 0 = rowSoftmax Y n j := by simp [g, u, rowSoftmax_apply]
    have hg1 : g 1 = rowSoftmax X n j := by simp [g, u, rowSoftmax_apply]
    have hderiv : ∀ t : ℝ, HasDerivAt g
        (g t * ((X n j - Y n j) - ∑ k : Fin T, Finset.univ.softmax (u t) k * (X n k - Y n k)))
        t := fun t ↦ by
      have hu : ∀ k : Fin T, HasDerivAt (fun s ↦ u s k) (X n k - Y n k) t := fun k ↦ by
        simpa [u] using ((hasDerivAt_id t).mul_const (X n k - Y n k)).const_add (Y n k)
      have hexp : ∀ k : Fin T,
          HasDerivAt (fun s ↦ Real.exp (u s k)) (Real.exp (u t k) * (X n k - Y n k)) t :=
        fun k ↦ (hu k).exp
      have hsum : HasDerivAt (fun s ↦ ∑ k : Fin T, Real.exp (u s k))
          (∑ k : Fin T, Real.exp (u t k) * (X n k - Y n k)) t :=
        HasDerivAt.fun_sum fun k _ ↦ hexp k
      set S : ℝ := ∑ k : Fin T, Real.exp (u t k)
      have hden_ne : S ≠ 0 := (Finset.sum_exp_pos hne (u t)).ne'
      have hquot := (hexp j).div hsum hden_ne
      refine hquot.congr_deriv ?_
      simp only [g, Finset.softmax_apply]
      calc (Real.exp (u t j) * (X n j - Y n j) * S -
              Real.exp (u t j) * ∑ k : Fin T, Real.exp (u t k) * (X n k - Y n k)) / S ^ 2
          = (Real.exp (u t j) / S) *
              ((X n j - Y n j) - (∑ k : Fin T, Real.exp (u t k) * (X n k - Y n k)) / S) := by
            field_simp [hden_ne]
        _ = (Real.exp (u t j) / S) *
              ((X n j - Y n j) - ∑ k : Fin T, (Real.exp (u t k) / S) * (X n k - Y n k)) := by
            rw [Finset.sum_div]
            congr 2
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            ring
    have hbound : ∀ t ∈ Icc (0 : ℝ) 1,
        ‖g t * ((X n j - Y n j) - ∑ k : Fin T, Finset.univ.softmax (u t) k * (X n k - Y n k))‖ ≤
          M := fun t _ ↦ by
      rw [Real.norm_eq_abs, abs_mul]
      have hp_nn : 0 ≤ g t := Finset.softmax_nonneg Finset.univ (u t) j
      have hp_le : g t ≤ 1 := Finset.softmax_le_one (u t) (Finset.mem_univ j)
      have hsum_w : ∑ k : Fin T, Finset.univ.softmax (u t) k = 1 :=
        Finset.sum_softmax hne (u t)
      have hdiff_eq : (X n j - Y n j) - ∑ k : Fin T, Finset.univ.softmax (u t) k * (X n k - Y n k) =
          ∑ k ∈ Finset.univ.erase j,
            Finset.univ.softmax (u t) k * ((X n j - Y n j) - (X n k - Y n k)) := by
        have h1 : (X n j - Y n j) = ∑ k : Fin T, Finset.univ.softmax (u t) k * (X n j - Y n j) := by
          rw [← Finset.sum_mul, hsum_w, one_mul]
        conv_lhs => rw [h1]
        rw [← Finset.sum_sub_distrib, ← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
        simp [mul_sub]
      have herase_sum : ∑ k ∈ Finset.univ.erase j, Finset.univ.softmax (u t) k = 1 - g t := by
        have hsplit := Finset.add_sum_erase Finset.univ (fun k ↦ Finset.univ.softmax (u t) k)
          (Finset.mem_univ j)
        dsimp only [g]
        linarith
      have hinner_abs :
          |(X n j - Y n j) - ∑ k : Fin T, Finset.univ.softmax (u t) k * (X n k - Y n k)| ≤
            (1 - g t) * (2 * M) := by
        rw [hdiff_eq]
        calc |∑ k ∈ Finset.univ.erase j,
                Finset.univ.softmax (u t) k * ((X n j - Y n j) - (X n k - Y n k))|
            ≤ ∑ k ∈ Finset.univ.erase j,
                |Finset.univ.softmax (u t) k * ((X n j - Y n j) - (X n k - Y n k))| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ k ∈ Finset.univ.erase j, Finset.univ.softmax (u t) k * (2 * M) :=
              Finset.sum_le_sum fun k _ ↦ by
                rw [abs_mul, abs_of_nonneg (Finset.softmax_nonneg Finset.univ (u t) k)]
                have hjk : |(X n j - Y n j) - (X n k - Y n k)| ≤ 2 * M := by
                  calc |(X n j - Y n j) - (X n k - Y n k)|
                      ≤ |X n j - Y n j| + |X n k - Y n k| := abs_sub _ _
                    _ ≤ M + M := add_le_add (hM_entry j) (hM_entry k)
                    _ = 2 * M := by ring
                exact mul_le_mul_of_nonneg_left hjk (Finset.softmax_nonneg Finset.univ (u t) k)
          _ = (1 - g t) * (2 * M) := by rw [← Finset.sum_mul, herase_sum]
      have hquad : g t * (1 - g t) ≤ 1 / 4 := by nlinarith [sq_nonneg (g t - 1 / 2)]
      have hM_nn : 0 ≤ M := norm_nonneg _
      calc |g t| * |(X n j - Y n j) - ∑ k : Fin T, Finset.univ.softmax (u t) k * (X n k - Y n k)|
          = g t *
              |(X n j - Y n j) - ∑ k : Fin T, Finset.univ.softmax (u t) k * (X n k - Y n k)| := by
            rw [abs_of_nonneg hp_nn]
        _ ≤ g t * ((1 - g t) * (2 * M)) := mul_le_mul_of_nonneg_left hinner_abs hp_nn
        _ = (g t * (1 - g t)) * (2 * M) := by ring
        _ ≤ (1 / 4) * (2 * M) := mul_le_mul_of_nonneg_right hquad (by positivity)
        _ ≤ M := by linarith
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun t _ ↦ (hderiv t).hasDerivWithinAt) hbound (convex_Icc 0 1)
      (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
    simpa [hg1, hg0] using hmvt

end RowSoftmaxElementwise

/-- Weight-parametrized learned proximal denoiser `rowSoftmax (guNetEval G θEnc θDec z)`. -/
def guNetSimplexDenoiserEval {N T nBottleneck hF : ℕ} (G : GUNet N T nBottleneck hF)
    (θEnc : G.encoder.Weights) (θDec : G.decoder.Weights) (z : Matrix (Fin N) (Fin T) ℝ) :
    Matrix (Fin N) (Fin T) ℝ :=
  rowSoftmax (guNetEval G θEnc θDec z)

lemma guNetSimplexDenoiserEval_def {N T nBottleneck hF : ℕ} (G : GUNet N T nBottleneck hF)
    (θEnc : G.encoder.Weights) (θDec : G.decoder.Weights) (z : Matrix (Fin N) (Fin T) ℝ) :
    guNetSimplexDenoiserEval G θEnc θDec z = rowSoftmax (guNetEval G θEnc θDec z) := rfl

/-- Learned proximal denoiser `rowSoftmax (G.eval z)` at the stored `GU-Net` weights. -/
def guNetSimplexDenoiser {N T nBottleneck hF : ℕ} (G : GUNet N T nBottleneck hF)
    (z : Matrix (Fin N) (Fin T) ℝ) : Matrix (Fin N) (Fin T) ℝ :=
  rowSoftmax (G.eval z)

lemma guNetSimplexDenoiser_def {N T nBottleneck hF : ℕ} (G : GUNet N T nBottleneck hF)
    (z : Matrix (Fin N) (Fin T) ℝ) : guNetSimplexDenoiser G z = rowSoftmax (G.eval z) := rfl

@[simp, grind =]
lemma guNetSimplexDenoiserEval_weights {N T nBottleneck hF : ℕ} (G : GUNet N T nBottleneck hF)
    (z : Matrix (Fin N) (Fin T) ℝ) :
    guNetSimplexDenoiserEval G G.encoder.weights G.decoder.weights z =
      guNetSimplexDenoiser G z := rfl

/-- For `0 < T`, the learned proximal denoiser always maps into `fracSetInterior N T`. -/
theorem guNetSimplexDenoiser_mem_fracSetInterior {N T nBottleneck hF : ℕ} (hT : 0 < T)
    (G : GUNet N T nBottleneck hF) (z : Matrix (Fin N) (Fin T) ℝ) :
    guNetSimplexDenoiser G z ∈ fracSetInterior N T :=
  rowSoftmax_mem_fracSetInterior hT (G.eval z)

/-- Continuity of `guNetSimplexDenoiser G` whenever all pooling/unpooling operators in `G` are
continuous. -/
theorem continuous_guNetSimplexDenoiser {N T nBottleneck hF : ℕ} (G : GUNet N T nBottleneck hF)
    (hEnc : G.encoder.PoolContinuous) (hDec : G.decoder.PoolContinuous) :
    Continuous (guNetSimplexDenoiser G) :=
  continuous_rowSoftmax.comp (continuous_guNet G hEnc hDec)

section DenoiserLipschitz
open scoped Matrix.Norms.Frobenius

/-- Frobenius Lipschitz continuity of `guNetSimplexDenoiser G` whenever all pooling/unpooling
operators in `G` are Lipschitz. -/
theorem lipschitz_guNetSimplexDenoiser {N T nBottleneck hF : ℕ} (G : GUNet N T nBottleneck hF)
    (hEnc : G.encoder.PoolLipschitz) (hDec : G.decoder.PoolLipschitz) :
    ∃ K : ℝ≥0, LipschitzWith K (guNetSimplexDenoiser G) := by
  obtain ⟨K, hK⟩ := lipschitz_guNet G hEnc hDec
  exact ⟨1 * K, lipschitzWith_one_rowSoftmax.comp hK⟩

end DenoiserLipschitz

end RowSoftmaxProperties

/-! ### 2. Vectorization Bridges, Gauss–Newton Metric, and Single `mf-Net` Block -/

section SingleBlock

/-- Column-stacked linear equivalence `Matrix (Fin N) (Fin T) ℝ ≃ₗ[ℝ] (Fin (T * N) → ℝ)`
matching the column ordering `(j, n) ↦ finProdFinEquiv (j, n)` of `cemFullJacobianMatrix`. -/
def vecFrac (N T : ℕ) : Matrix (Fin N) (Fin T) ℝ ≃ₗ[ℝ] (Fin (T * N) → ℝ) where
  toFun F col := F (finProdFinEquiv.symm col).2 (finProdFinEquiv.symm col).1
  invFun v := Matrix.of fun n j ↦ v (finProdFinEquiv (j, n))
  left_inv F := by
    ext n j
    simp only [Matrix.of_apply, finProdFinEquiv.symm_apply_apply]
  right_inv v := by
    ext col
    simp only [Matrix.of_apply, Prod.mk.eta, finProdFinEquiv.apply_symm_apply]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma vecFrac_def (N T : ℕ) (F : Matrix (Fin N) (Fin T) ℝ) :
    vecFrac N T F = fun col ↦ F (finProdFinEquiv.symm col).2 (finProdFinEquiv.symm col).1 := rfl

@[simp, grind =]
lemma vecFrac_apply (N T : ℕ) (F : Matrix (Fin N) (Fin T) ℝ) (j : Fin T) (n : Fin N) :
    vecFrac N T F (finProdFinEquiv (j, n)) = F n j := by
  simp only [vecFrac_def, finProdFinEquiv.symm_apply_apply]

@[simp, grind =]
lemma vecFrac_symm_apply (N T : ℕ) (v : Fin (T * N) → ℝ) (n : Fin N) (j : Fin T) :
    (vecFrac N T).symm v n j = v (finProdFinEquiv (j, n)) := rfl

/-- Flattened measurement vector equivalence
`(Fin M → Fin H → Fin Q → ℝ) ≃ₗ[ℝ] (Fin (M * (H * Q)) → ℝ)`. -/
def vecMeas (M H Q : ℕ) : (Fin M → Fin H → Fin Q → ℝ) ≃ₗ[ℝ] (Fin (M * (H * Q)) → ℝ) where
  toFun y row :=
    let ir := finProdFinEquiv.symm row
    let hp := finProdFinEquiv.symm ir.2
    y ir.1 hp.1 hp.2
  invFun v i h p := v (finProdFinEquiv (i, finProdFinEquiv (h, p)))
  left_inv y := by
    ext i h p
    dsimp only
    simp only [finProdFinEquiv.symm_apply_apply]
  right_inv v := by
    ext row
    dsimp only
    simp only [Prod.mk.eta, finProdFinEquiv.apply_symm_apply]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma vecMeas_def (M H Q : ℕ) (y : Fin M → Fin H → Fin Q → ℝ) :
    vecMeas M H Q y = fun row ↦
      let ir := finProdFinEquiv.symm row
      let hp := finProdFinEquiv.symm ir.2
      y ir.1 hp.1 hp.2 := rfl

@[simp, grind =]
lemma vecMeas_apply (M H Q : ℕ) (y : Fin M → Fin H → Fin Q → ℝ) (i : Fin M) (h : Fin H)
    (p : Fin Q) : vecMeas M H Q y (finProdFinEquiv (i, finProdFinEquiv (h, p))) = y i h p := by
  simp only [vecMeas_def, finProdFinEquiv.symm_apply_apply]

@[simp, grind =]
lemma vecMeas_symm_apply (M H Q : ℕ) (v : Fin (M * (H * Q)) → ℝ) (i : Fin M) (h : Fin H)
    (p : Fin Q) : (vecMeas M H Q).symm v i h p = v (finProdFinEquiv (i, finProdFinEquiv (h, p))) :=
  rfl

/-- `vecFrac N T` is an isometry between `matInner` and Euclidean `dotProduct`. -/
theorem dotProduct_vecFrac (N T : ℕ) (A B : Matrix (Fin N) (Fin T) ℝ) :
    dotProduct (vecFrac N T A) (vecFrac N T B) = matInner A B := by
  simp only [dotProduct, matInner_apply]
  rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type, Finset.sum_comm]
  exact Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun j _ ↦ by simp

/-- Action of `cemFullJacobianMatrix` on `vecFrac N T δF` reproduces the flattened Fréchet
derivative `cemDiffForwardMapFlatFDeriv` applied to `matrixEquivCols N T δF`. -/
theorem cemFullJacobianMatrix_mulVec_vecFrac {d P N T M H : ℕ} (hd : 0 < d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (E : ElectrodeFamily (Ω : Set (EuclideanSpace ℝ (Fin d))) P)
    {part : Fin N → Set (EuclideanSpace ℝ (Fin d))}
    (hpart : IsMeasurablePartition (Ω : Set (EuclideanSpace ℝ (Fin d))) part)
    (W : Submodule ℝ (W1p volume Ω 2)) (hW : IsClosed (W : Set (W1p volume Ω 2)))
    (z : Fin P → ℝ) (I : Fin H → Fin P → ℝ) (E_mat : Matrix (Fin T) (Fin M) ℝ)
    (ε₀ : Fin T → ℝ) (hP : 1 ≤ P) (F δF : Matrix (Fin N) (Fin T) ℝ) :
    cemFullJacobianMatrix hd hΩ E hpart W hW z I E_mat ε₀ hP (matrixEquivCols N T F) *ᵥ
        vecFrac N T δF =
      vecMeas M H (P - 1)
        (cemDiffForwardMapFlatFDeriv hd hΩ E hpart W hW z I E_mat ε₀ hP
          (matrixEquivCols N T F) (matrixEquivCols N T δF)) := by
  ext row
  obtain ⟨⟨i, r⟩, rfl⟩ := finProdFinEquiv.surjective row
  obtain ⟨⟨h, p⟩, rfl⟩ := finProdFinEquiv.surjective r
  simp only [Matrix.mulVec, dotProduct, vecMeas_apply]
  rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
  simp only [cemFullJacobianMatrix_apply, vecFrac_apply, cemDiffBlockJacobianMatrix_apply,
    Equiv.symm_apply_apply]
  have hdecomp : matrixEquivCols N T δF = ∑ j : Fin T, Pi.single j (fun n ↦ δF n j) := by
    ext j n
    rw [Finset.sum_apply, Finset.sum_apply, Finset.sum_eq_single j] <;> simp_all
  have hsingle_sum : ∀ j : Fin T,
      (Pi.single j (fun n : Fin N ↦ δF n j) : Fin T → Fin N → ℝ) =
        ∑ n : Fin N, δF n j • Pi.single j (Pi.single n (1 : ℝ)) := fun j ↦ by
    ext j' n'
    rw [Finset.sum_apply, Finset.sum_apply, Finset.sum_eq_single n']
    · by_cases hj : j' = j
      · subst hj; simp
      · simp [hj]
    · intro b _ hb
      by_cases hj : j' = j
      · subst hj; simp [Ne.symm hb]
      · simp [hj]
    · intro hn'; exact absurd (Finset.mem_univ n') hn'
  conv_rhs =>
    rw [hdecomp, map_sum, Finset.sum_apply, Finset.sum_apply, Finset.sum_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  conv_rhs =>
    rw [hsingle_sum j, map_sum, Finset.sum_apply, Finset.sum_apply, Finset.sum_apply]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  simp only [map_smul, Pi.smul_apply, smul_eq_mul, mul_comm]

/-- Augmented residual Jacobian `J_{r_α} = [J_Φ; √α I]` (`\eqref{eq:falpha_GN}`). -/
def augmentedJacobian {d_meas d_param : ℕ}
    (J : Matrix (Fin d_meas) (Fin d_param) ℝ) (α : ℝ) :
    Matrix (Fin d_meas ⊕ Fin d_param) (Fin d_param) ℝ :=
  Matrix.fromRows J (Real.sqrt α • 1)

lemma augmentedJacobian_def {d_meas d_param : ℕ}
    (J : Matrix (Fin d_meas) (Fin d_param) ℝ) (α : ℝ) :
    augmentedJacobian J α = Matrix.fromRows J (Real.sqrt α • 1) := rfl

/-- Gauss–Newton regularized metric matrix `H = Jᵀ * J + α • 1` (`\eqref{eq:hessian}`). -/
def gnMetricMatrix {d_meas d_param : ℕ}
    (J : Matrix (Fin d_meas) (Fin d_param) ℝ) (α : ℝ) :
    Matrix (Fin d_param) (Fin d_param) ℝ :=
  Jᵀ * J + α • 1

lemma gnMetricMatrix_def {d_meas d_param : ℕ}
    (J : Matrix (Fin d_meas) (Fin d_param) ℝ) (α : ℝ) :
    gnMetricMatrix J α = Jᵀ * J + α • 1 := rfl

/-- Metric update expression `J_{r_α}ᵀ * J_{r_α} + α • 1` written in Algorithm 2. -/
def alg2MetricMatrix {d_meas d_param : ℕ}
    (J : Matrix (Fin d_meas) (Fin d_param) ℝ) (α : ℝ) :
    Matrix (Fin d_param) (Fin d_param) ℝ :=
  (augmentedJacobian J α)ᵀ * augmentedJacobian J α + α • 1

lemma alg2MetricMatrix_def {d_meas d_param : ℕ}
    (J : Matrix (Fin d_meas) (Fin d_param) ℝ) (α : ℝ) :
    alg2MetricMatrix J α = (augmentedJacobian J α)ᵀ * augmentedJacobian J α + α • 1 := rfl

/-- For `0 ≤ α`, `J_{r_α}ᵀ * J_{r_α} = Jᵀ * J + α • 1 = gnMetricMatrix J α`. -/
theorem augmentedJacobian_transpose_mul_self {d_meas d_param : ℕ}
    (J : Matrix (Fin d_meas) (Fin d_param) ℝ) {α : ℝ} (hα : 0 ≤ α) :
    (augmentedJacobian J α)ᵀ * augmentedJacobian J α = gnMetricMatrix J α := by
  ext i k
  simp only [augmentedJacobian_def, gnMetricMatrix_def, Matrix.mul_apply, Matrix.transpose_apply,
    Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Fintype.sum_sum_type,
    Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr]
  congr 1
  rw [Finset.sum_eq_single i]
  · by_cases hik : i = k
    · subst hik
      simp only [↓reduceIte, mul_one]
      exact Real.mul_self_sqrt hα
    · simp [hik]
  · intro b _ hb
    simp [hb]
  · intro hi; exact absurd (Finset.mem_univ i) hi

/-- When `0 ≤ α`, the Algorithm 2 metric expression equals `Jᵀ * J + (2 * α) • 1`. -/
theorem alg2MetricMatrix_eq_gnMetricMatrix_two_mul {d_meas d_param : ℕ}
    (J : Matrix (Fin d_meas) (Fin d_param) ℝ) {α : ℝ} (hα : 0 ≤ α) :
    alg2MetricMatrix J α = gnMetricMatrix J (2 * α) := by
  rw [alg2MetricMatrix_def, augmentedJacobian_transpose_mul_self J hα, gnMetricMatrix_def,
    gnMetricMatrix_def, add_assoc, two_mul, add_smul]

/-- **Source discrepancy witness**: for `0 < α` and `0 < d_param`, `alg2MetricMatrix J α` and
`gnMetricMatrix J α` differ by `α • 1 ≠ 0` (`alg2MetricMatrix J α ≠ gnMetricMatrix J α`). -/
theorem alg2MetricMatrix_ne_gnMetricMatrix {d_meas d_param : ℕ} (hd : 0 < d_param)
    (J : Matrix (Fin d_meas) (Fin d_param) ℝ) {α : ℝ} (hα : 0 < α) :
    alg2MetricMatrix J α ≠ gnMetricMatrix J α := by
  intro heq
  have h00 := congrArg (fun M : Matrix (Fin d_param) (Fin d_param) ℝ ↦ M ⟨0, hd⟩ ⟨0, hd⟩) heq
  rw [alg2MetricMatrix_eq_gnMetricMatrix_two_mul J hα.le] at h00
  simp only [gnMetricMatrix_def, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
    ↓reduceIte, smul_eq_mul, mul_one] at h00
  linarith

/-- For every `α > 0`, `gnMetricMatrix J α = Jᵀ * J + α • 1` is symmetric positive definite. -/
theorem gnMetricMatrix_posDef {d_meas d_param : ℕ}
    (J : Matrix (Fin d_meas) (Fin d_param) ℝ) {α : ℝ} (hα : 0 < α) :
    (gnMetricMatrix J α).PosDef := by
  simpa [gnMetricMatrix_def] using Matrix.posDef_conjTranspose_mul_self_add_smul_one J hα

/-- For every `α > 0`, `gnMetricMatrix J α` is a unit (invertible). -/
theorem gnMetricMatrix_isUnit {d_meas d_param : ℕ}
    (J : Matrix (Fin d_meas) (Fin d_param) ℝ) {α : ℝ} (hα : 0 < α) :
    IsUnit (gnMetricMatrix J α) := by
  simpa [gnMetricMatrix_def] using Matrix.isUnit_conjTranspose_mul_self_add_smul_one J hα

/-- For every `α > 0`, `alg2MetricMatrix J α` is also symmetric positive definite. -/
theorem alg2MetricMatrix_posDef {d_meas d_param : ℕ}
    (J : Matrix (Fin d_meas) (Fin d_param) ℝ) {α : ℝ} (hα : 0 < α) :
    (alg2MetricMatrix J α).PosDef := by
  rw [alg2MetricMatrix_eq_gnMetricMatrix_two_mul J hα.le]
  exact gnMetricMatrix_posDef J (by linarith)

/-- Stacked Gauss–Newton objective gradient vector
`∇f_α(F) = J_Φ(F)ᵀ (Φ_flat(F) - y) + α (F - F_hat)` in `Fin (T * N) → ℝ`. -/
def mfNetGradVec {N T M H Q : ℕ}
    (Φ_flat : (Fin T → Fin N → ℝ) → (Fin M → Fin H → Fin Q → ℝ))
    (J_Φ : (Fin T → Fin N → ℝ) → Matrix (Fin (M * (H * Q))) (Fin (T * N)) ℝ)
    (y : Fin M → Fin H → Fin Q → ℝ) (α : ℝ) (F_hat F : Matrix (Fin N) (Fin T) ℝ) :
    Fin (T * N) → ℝ :=
  let rVec : Fin (M * (H * Q)) → ℝ :=
    vecMeas M H Q (Φ_flat (matrixEquivCols N T F)) - vecMeas M H Q y
  (J_Φ (matrixEquivCols N T F))ᵀ *ᵥ rVec + α • vecFrac N T (F - F_hat)

lemma mfNetGradVec_def {N T M H Q : ℕ}
    (Φ_flat : (Fin T → Fin N → ℝ) → (Fin M → Fin H → Fin Q → ℝ))
    (J_Φ : (Fin T → Fin N → ℝ) → Matrix (Fin (M * (H * Q))) (Fin (T * N)) ℝ)
    (y : Fin M → Fin H → Fin Q → ℝ) (α : ℝ) (F_hat F : Matrix (Fin N) (Fin T) ℝ) :
    mfNetGradVec Φ_flat J_Φ y α F_hat F =
      (J_Φ (matrixEquivCols N T F))ᵀ *ᵥ
        (vecMeas M H Q (Φ_flat (matrixEquivCols N T F)) - vecMeas M H Q y) +
        α • vecFrac N T (F - F_hat) := rfl

/-- Regularized Gauss–Newton gradient-descent step
`z^{(k)} = F^{(k-1)} - β H_{k-1}^{-1} ∇f_α(F^{(k-1)})` (`\eqref{eq:PRGN_1}`). -/
def mfNetGradStep {N T M H Q : ℕ}
    (Φ_flat : (Fin T → Fin N → ℝ) → (Fin M → Fin H → Fin Q → ℝ))
    (J_Φ : (Fin T → Fin N → ℝ) → Matrix (Fin (M * (H * Q))) (Fin (T * N)) ℝ)
    (y : Fin M → Fin H → Fin Q → ℝ) (α β : ℝ) (F_hat F_prev : Matrix (Fin N) (Fin T) ℝ) :
    Matrix (Fin N) (Fin T) ℝ :=
  let Hmat := gnMetricMatrix (J_Φ (matrixEquivCols N T F_prev)) α
  let grad := mfNetGradVec Φ_flat J_Φ y α F_hat F_prev
  F_prev - β • (vecFrac N T).symm (Hmat⁻¹ *ᵥ grad)

lemma mfNetGradStep_def {N T M H Q : ℕ}
    (Φ_flat : (Fin T → Fin N → ℝ) → (Fin M → Fin H → Fin Q → ℝ))
    (J_Φ : (Fin T → Fin N → ℝ) → Matrix (Fin (M * (H * Q))) (Fin (T * N)) ℝ)
    (y : Fin M → Fin H → Fin Q → ℝ) (α β : ℝ) (F_hat F_prev : Matrix (Fin N) (Fin T) ℝ) :
    mfNetGradStep Φ_flat J_Φ y α β F_hat F_prev =
      F_prev - β • (vecFrac N T).symm
        ((gnMetricMatrix (J_Φ (matrixEquivCols N T F_prev)) α)⁻¹ *ᵥ
          mfNetGradVec Φ_flat J_Φ y α F_hat F_prev) := rfl

/-- With step size `β = 0`, `mfNetGradStep` leaves `F_prev` unchanged. -/
@[simp]
theorem mfNetGradStep_zero_beta {N T M H Q : ℕ}
    (Φ_flat : (Fin T → Fin N → ℝ) → (Fin M → Fin H → Fin Q → ℝ))
    (J_Φ : (Fin T → Fin N → ℝ) → Matrix (Fin (M * (H * Q))) (Fin (T * N)) ℝ)
    (y : Fin M → Fin H → Fin Q → ℝ) (α : ℝ) (F_hat F_prev : Matrix (Fin N) (Fin T) ℝ) :
    mfNetGradStep Φ_flat J_Φ y α 0 F_hat F_prev = F_prev := by
  simp [mfNetGradStep_def]

/-- At a noiseless data-consistent reference `F_prev = F_hat` with `y = Φ_flat(F_hat)`,
`mfNetGradStep` is a fixed point (`z^{(k)} = F_hat`). -/
theorem mfNetGradStep_fixed_at_exact_data {N T M H Q : ℕ}
    (Φ_flat : (Fin T → Fin N → ℝ) → (Fin M → Fin H → Fin Q → ℝ))
    (J_Φ : (Fin T → Fin N → ℝ) → Matrix (Fin (M * (H * Q))) (Fin (T * N)) ℝ)
    (α β : ℝ) (F_hat : Matrix (Fin N) (Fin T) ℝ) :
    mfNetGradStep Φ_flat J_Φ (Φ_flat (matrixEquivCols N T F_hat)) α β F_hat F_hat = F_hat := by
  simp [mfNetGradStep_def, mfNetGradVec_def]

/-- Weight-parametrized single `mf-Net` iterative block:
`F^{(k)} = rowSoftmax (guNetEval G θEnc θDec (mfNetGradStep ... F^{(k-1)}))`. -/
def mfNetBlockEval {N T nBottleneck hF M H Q : ℕ}
    (Φ_flat : (Fin T → Fin N → ℝ) → (Fin M → Fin H → Fin Q → ℝ))
    (J_Φ : (Fin T → Fin N → ℝ) → Matrix (Fin (M * (H * Q))) (Fin (T * N)) ℝ)
    (G : GUNet N T nBottleneck hF) (θEnc : G.encoder.Weights) (θDec : G.decoder.Weights)
    (y : Fin M → Fin H → Fin Q → ℝ) (α β : ℝ) (F_hat F_prev : Matrix (Fin N) (Fin T) ℝ) :
    Matrix (Fin N) (Fin T) ℝ :=
  guNetSimplexDenoiserEval G θEnc θDec (mfNetGradStep Φ_flat J_Φ y α β F_hat F_prev)

lemma mfNetBlockEval_def {N T nBottleneck hF M H Q : ℕ}
    (Φ_flat : (Fin T → Fin N → ℝ) → (Fin M → Fin H → Fin Q → ℝ))
    (J_Φ : (Fin T → Fin N → ℝ) → Matrix (Fin (M * (H * Q))) (Fin (T * N)) ℝ)
    (G : GUNet N T nBottleneck hF) (θEnc : G.encoder.Weights) (θDec : G.decoder.Weights)
    (y : Fin M → Fin H → Fin Q → ℝ) (α β : ℝ) (F_hat F_prev : Matrix (Fin N) (Fin T) ℝ) :
    mfNetBlockEval Φ_flat J_Φ G θEnc θDec y α β F_hat F_prev =
      rowSoftmax (guNetEval G θEnc θDec (mfNetGradStep Φ_flat J_Φ y α β F_hat F_prev)) := rfl

/-- Single `mf-Net` iterative block evaluated at the stored `GU-Net` weights. -/
def mfNetBlock {N T nBottleneck hF M H Q : ℕ}
    (Φ_flat : (Fin T → Fin N → ℝ) → (Fin M → Fin H → Fin Q → ℝ))
    (J_Φ : (Fin T → Fin N → ℝ) → Matrix (Fin (M * (H * Q))) (Fin (T * N)) ℝ)
    (G : GUNet N T nBottleneck hF) (y : Fin M → Fin H → Fin Q → ℝ) (α β : ℝ)
    (F_hat F_prev : Matrix (Fin N) (Fin T) ℝ) : Matrix (Fin N) (Fin T) ℝ :=
  guNetSimplexDenoiser G (mfNetGradStep Φ_flat J_Φ y α β F_hat F_prev)

lemma mfNetBlock_def {N T nBottleneck hF M H Q : ℕ}
    (Φ_flat : (Fin T → Fin N → ℝ) → (Fin M → Fin H → Fin Q → ℝ))
    (J_Φ : (Fin T → Fin N → ℝ) → Matrix (Fin (M * (H * Q))) (Fin (T * N)) ℝ)
    (G : GUNet N T nBottleneck hF) (y : Fin M → Fin H → Fin Q → ℝ) (α β : ℝ)
    (F_hat F_prev : Matrix (Fin N) (Fin T) ℝ) :
    mfNetBlock Φ_flat J_Φ G y α β F_hat F_prev =
      rowSoftmax (G.eval (mfNetGradStep Φ_flat J_Φ y α β F_hat F_prev)) := rfl

@[simp, grind =]
lemma mfNetBlockEval_weights {N T nBottleneck hF M H Q : ℕ}
    (Φ_flat : (Fin T → Fin N → ℝ) → (Fin M → Fin H → Fin Q → ℝ))
    (J_Φ : (Fin T → Fin N → ℝ) → Matrix (Fin (M * (H * Q))) (Fin (T * N)) ℝ)
    (G : GUNet N T nBottleneck hF) (y : Fin M → Fin H → Fin Q → ℝ) (α β : ℝ)
    (F_hat F_prev : Matrix (Fin N) (Fin T) ℝ) :
    mfNetBlockEval Φ_flat J_Φ G G.encoder.weights G.decoder.weights y α β F_hat F_prev =
      mfNetBlock Φ_flat J_Φ G y α β F_hat F_prev := rfl

/-- **Physical plausibility / simplex-interior guarantee for a single `mf-Net` block**:
for `0 < T` and arbitrary measurements `y`, parameters `α, β`, weights `(θEnc, θDec)`, reference
`F_hat`, and previous iterate `F_prev`, the block output lies in `fracSetInterior N T`. -/
theorem mfNetBlockEval_mem_fracSetInterior {N T nBottleneck hF M H Q : ℕ} (hT : 0 < T)
    (Φ_flat : (Fin T → Fin N → ℝ) → (Fin M → Fin H → Fin Q → ℝ))
    (J_Φ : (Fin T → Fin N → ℝ) → Matrix (Fin (M * (H * Q))) (Fin (T * N)) ℝ)
    (G : GUNet N T nBottleneck hF) (θEnc : G.encoder.Weights) (θDec : G.decoder.Weights)
    (y : Fin M → Fin H → Fin Q → ℝ) (α β : ℝ) (F_hat F_prev : Matrix (Fin N) (Fin T) ℝ) :
    mfNetBlockEval Φ_flat J_Φ G θEnc θDec y α β F_hat F_prev ∈ fracSetInterior N T :=
  rowSoftmax_mem_fracSetInterior hT _

/-- Stored-weight single `mf-Net` block output always lies in `fracSetInterior N T` (`0 < T`). -/
theorem mfNetBlock_mem_fracSetInterior {N T nBottleneck hF M H Q : ℕ} (hT : 0 < T)
    (Φ_flat : (Fin T → Fin N → ℝ) → (Fin M → Fin H → Fin Q → ℝ))
    (J_Φ : (Fin T → Fin N → ℝ) → Matrix (Fin (M * (H * Q))) (Fin (T * N)) ℝ)
    (G : GUNet N T nBottleneck hF) (y : Fin M → Fin H → Fin Q → ℝ) (α β : ℝ)
    (F_hat F_prev : Matrix (Fin N) (Fin T) ℝ) :
    mfNetBlock Φ_flat J_Φ G y α β F_hat F_prev ∈ fracSetInterior N T :=
  mfNetBlockEval_mem_fracSetInterior hT Φ_flat J_Φ G _ _ y α β F_hat F_prev

end SingleBlock

/-! ### 3. Stacked `K`-Block Unrolled `mf-Net` and Joint Continuity on the CEM Forward Model -/

section UnrolledNetwork

/-- Stacked `K_blocks`-block unrolled `mf-Net` (`Fig. 1`) with untied per-block `GU-Net` weights
`Θ : Fin K_blocks → G.encoder.Weights × G.decoder.Weights` applied sequentially from `F₀`. -/
def mfNetUnroll {N T nBottleneck hF M H Q : ℕ}
    (Φ_flat : (Fin T → Fin N → ℝ) → (Fin M → Fin H → Fin Q → ℝ))
    (J_Φ : (Fin T → Fin N → ℝ) → Matrix (Fin (M * (H * Q))) (Fin (T * N)) ℝ)
    (G : GUNet N T nBottleneck hF) (y : Fin M → Fin H → Fin Q → ℝ) (α β : ℝ)
    (F_hat : Matrix (Fin N) (Fin T) ℝ) :
    {K_blocks : ℕ} → (Fin K_blocks → G.encoder.Weights × G.decoder.Weights) →
      Matrix (Fin N) (Fin T) ℝ → Matrix (Fin N) (Fin T) ℝ
  | 0, _, F₀ => F₀
  | K + 1, Θ, F₀ =>
      let F_prev := mfNetUnroll Φ_flat J_Φ G y α β F_hat (fun k ↦ Θ k.castSucc) F₀
      mfNetBlockEval Φ_flat J_Φ G (Θ (Fin.last K)).1 (Θ (Fin.last K)).2 y α β F_hat F_prev

@[simp]
lemma mfNetUnroll_zero {N T nBottleneck hF M H Q : ℕ}
    (Φ_flat : (Fin T → Fin N → ℝ) → (Fin M → Fin H → Fin Q → ℝ))
    (J_Φ : (Fin T → Fin N → ℝ) → Matrix (Fin (M * (H * Q))) (Fin (T * N)) ℝ)
    (G : GUNet N T nBottleneck hF) (y : Fin M → Fin H → Fin Q → ℝ) (α β : ℝ)
    (F_hat : Matrix (Fin N) (Fin T) ℝ)
    (Θ : Fin 0 → G.encoder.Weights × G.decoder.Weights) (F₀ : Matrix (Fin N) (Fin T) ℝ) :
    mfNetUnroll Φ_flat J_Φ G y α β F_hat Θ F₀ = F₀ := rfl

@[simp]
lemma mfNetUnroll_succ {N T nBottleneck hF M H Q K : ℕ}
    (Φ_flat : (Fin T → Fin N → ℝ) → (Fin M → Fin H → Fin Q → ℝ))
    (J_Φ : (Fin T → Fin N → ℝ) → Matrix (Fin (M * (H * Q))) (Fin (T * N)) ℝ)
    (G : GUNet N T nBottleneck hF) (y : Fin M → Fin H → Fin Q → ℝ) (α β : ℝ)
    (F_hat : Matrix (Fin N) (Fin T) ℝ)
    (Θ : Fin (K + 1) → G.encoder.Weights × G.decoder.Weights) (F₀ : Matrix (Fin N) (Fin T) ℝ) :
    mfNetUnroll Φ_flat J_Φ G y α β F_hat Θ F₀ =
      mfNetBlockEval Φ_flat J_Φ G (Θ (Fin.last K)).1 (Θ (Fin.last K)).2 y α β F_hat
        (mfNetUnroll Φ_flat J_Φ G y α β F_hat (fun k ↦ Θ k.castSucc) F₀) := rfl

/-- Head-step recurrence `Iter 1` followed by `K` remaining blocks. -/
theorem mfNetUnroll_succ_first {N T nBottleneck hF M H Q K : ℕ}
    (Φ_flat : (Fin T → Fin N → ℝ) → (Fin M → Fin H → Fin Q → ℝ))
    (J_Φ : (Fin T → Fin N → ℝ) → Matrix (Fin (M * (H * Q))) (Fin (T * N)) ℝ)
    (G : GUNet N T nBottleneck hF) (y : Fin M → Fin H → Fin Q → ℝ) (α β : ℝ)
    (F_hat : Matrix (Fin N) (Fin T) ℝ)
    (Θ : Fin (K + 1) → G.encoder.Weights × G.decoder.Weights) (F₀ : Matrix (Fin N) (Fin T) ℝ) :
    mfNetUnroll Φ_flat J_Φ G y α β F_hat Θ F₀ =
      mfNetUnroll Φ_flat J_Φ G y α β F_hat (fun k ↦ Θ k.succ)
        (mfNetBlockEval Φ_flat J_Φ G (Θ 0).1 (Θ 0).2 y α β F_hat F₀) := by
  induction K generalizing F₀ with
  | zero => rfl
  | succ K ih => rw [mfNetUnroll_succ, ih (Θ := fun k ↦ Θ k.castSucc)]; rfl

/-- Weight-tied `K_blocks`-block unrolled `mf-Net` sharing `(θEnc, θDec)` across every block. -/
def mfNetUnrollShared {N T nBottleneck hF M H Q : ℕ}
    (Φ_flat : (Fin T → Fin N → ℝ) → (Fin M → Fin H → Fin Q → ℝ))
    (J_Φ : (Fin T → Fin N → ℝ) → Matrix (Fin (M * (H * Q))) (Fin (T * N)) ℝ)
    (G : GUNet N T nBottleneck hF) (y : Fin M → Fin H → Fin Q → ℝ) (α β : ℝ)
    (F_hat : Matrix (Fin N) (Fin T) ℝ) (K_blocks : ℕ)
    (θEnc : G.encoder.Weights) (θDec : G.decoder.Weights) (F₀ : Matrix (Fin N) (Fin T) ℝ) :
    Matrix (Fin N) (Fin T) ℝ :=
  mfNetUnroll Φ_flat J_Φ G y α β F_hat (fun _ : Fin K_blocks ↦ (θEnc, θDec)) F₀

theorem mfNetUnrollShared_eq_iterate {N T nBottleneck hF M H Q : ℕ}
    (Φ_flat : (Fin T → Fin N → ℝ) → (Fin M → Fin H → Fin Q → ℝ))
    (J_Φ : (Fin T → Fin N → ℝ) → Matrix (Fin (M * (H * Q))) (Fin (T * N)) ℝ)
    (G : GUNet N T nBottleneck hF) (y : Fin M → Fin H → Fin Q → ℝ) (α β : ℝ)
    (F_hat : Matrix (Fin N) (Fin T) ℝ) (K_blocks : ℕ)
    (θEnc : G.encoder.Weights) (θDec : G.decoder.Weights) (F₀ : Matrix (Fin N) (Fin T) ℝ) :
    mfNetUnrollShared Φ_flat J_Φ G y α β F_hat K_blocks θEnc θDec F₀ =
      (mfNetBlockEval Φ_flat J_Φ G θEnc θDec y α β F_hat)^[K_blocks] F₀ := by
  induction K_blocks with
  | zero => rfl
  | succ K ih =>
      rw [mfNetUnrollShared, mfNetUnroll_succ, Function.iterate_succ_apply', ← ih,
        mfNetUnrollShared]

/-- **Physical plausibility of unrolled `mf-Net` (`1 ≤ K_blocks`)**: for `0 < T` and `1 ≤ K_blocks`,
`mfNetUnroll` maps **any** initialization `F₀` (including noisy initializations outside `Γ`)
strictly into `fracSetInterior N T`. -/
theorem mfNetUnroll_mem_fracSetInterior {N T nBottleneck hF M H Q K_blocks : ℕ}
    (hK : 1 ≤ K_blocks) (hT : 0 < T)
    (Φ_flat : (Fin T → Fin N → ℝ) → (Fin M → Fin H → Fin Q → ℝ))
    (J_Φ : (Fin T → Fin N → ℝ) → Matrix (Fin (M * (H * Q))) (Fin (T * N)) ℝ)
    (G : GUNet N T nBottleneck hF) (y : Fin M → Fin H → Fin Q → ℝ) (α β : ℝ)
    (F_hat : Matrix (Fin N) (Fin T) ℝ) (Θ : Fin K_blocks → G.encoder.Weights × G.decoder.Weights)
    (F₀ : Matrix (Fin N) (Fin T) ℝ) :
    mfNetUnroll Φ_flat J_Φ G y α β F_hat Θ F₀ ∈ fracSetInterior N T := by
  obtain ⟨K, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : K_blocks ≠ 0)
  rw [mfNetUnroll_succ]
  exact mfNetBlockEval_mem_fracSetInterior hT Φ_flat J_Φ G _ _ y α β F_hat _

/-- For every `K_blocks ≥ 0`, if `F₀ ∈ fracSet N T` and `0 < T`, then `mfNetUnroll ... F₀` lies
in `fracSet N T` (including `K_blocks = 0`). -/
theorem mfNetUnroll_mem_fracSet {N T nBottleneck hF M H Q K_blocks : ℕ} (hT : 0 < T)
    (Φ_flat : (Fin T → Fin N → ℝ) → (Fin M → Fin H → Fin Q → ℝ))
    (J_Φ : (Fin T → Fin N → ℝ) → Matrix (Fin (M * (H * Q))) (Fin (T * N)) ℝ)
    (G : GUNet N T nBottleneck hF) (y : Fin M → Fin H → Fin Q → ℝ) (α β : ℝ)
    (F_hat : Matrix (Fin N) (Fin T) ℝ) (Θ : Fin K_blocks → G.encoder.Weights × G.decoder.Weights)
    {F₀ : Matrix (Fin N) (Fin T) ℝ} (hF₀ : F₀ ∈ fracSet N T) :
    mfNetUnroll Φ_flat J_Φ G y α β F_hat Θ F₀ ∈ fracSet N T := by
  rcases Nat.eq_zero_or_pos K_blocks with rfl | hK
  · simpa using hF₀
  · exact fracSetInterior_subset_fracSet N T
      (mfNetUnroll_mem_fracSetInterior hK hT Φ_flat J_Φ G y α β F_hat Θ F₀)

section CEMContinuity

variable {d P N T M H : ℕ} (hd : 0 < d) {Ω : Opens (EuclideanSpace ℝ (Fin d))}
  (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
  (E : ElectrodeFamily (Ω : Set (EuclideanSpace ℝ (Fin d))) P)
  {part : Fin N → Set (EuclideanSpace ℝ (Fin d))}
  (hpart : IsMeasurablePartition (Ω : Set (EuclideanSpace ℝ (Fin d))) part)
  (W : Submodule ℝ (W1p volume Ω 2)) (hW : IsClosed (W : Set (W1p volume Ω 2)))
  (z : Fin P → ℝ) (I : Fin H → Fin P → ℝ) (E_mat : Matrix (Fin T) (Fin M) ℝ)
  (ε₀ : Fin T → ℝ) (hP : 1 ≤ P)
  (hconn : IsPreconnected (Ω : Set (EuclideanSpace ℝ (Fin d))))
  (hz : ∀ p, 0 < z p)

private lemma isOpen_posConductivityCone (N T M : ℕ)
    (E_mat : Matrix (Fin T) (Fin M) ℝ) (ε₀ : Fin T → ℝ) :
    IsOpen (posConductivityCone N T M E_mat ε₀) := by
  have h1 : IsOpen {F : Fin T → Fin N → ℝ |
      ∀ i n, 0 < ((matrixEquivCols N T).symm F *ᵥ (fun j ↦ E_mat j i)) n} := by
    simp only [Set.ofPred_forall]
    refine isOpen_iInter_of_finite fun i ↦ isOpen_iInter_of_finite fun n ↦
      isOpen_lt continuous_const ?_
    change Continuous fun F : Fin T → Fin N → ℝ ↦ ∑ j : Fin T, F j n * E_mat j i
    fun_prop
  have h2 : IsOpen {F : Fin T → Fin N → ℝ |
      ∀ n, 0 < ((matrixEquivCols N T).symm F *ᵥ ε₀) n} := by
    simp only [Set.ofPred_forall]
    refine isOpen_iInter_of_finite fun n ↦ isOpen_lt continuous_const ?_
    change Continuous fun F : Fin T → Fin N → ℝ ↦ ∑ j : Fin T, F j n * ε₀ j
    fun_prop
  exact h1.inter h2

private lemma continuous_matrixEquivCols (N T : ℕ) :
    Continuous (matrixEquivCols N T : Matrix (Fin N) (Fin T) ℝ → Fin T → Fin N → ℝ) :=
  continuous_pi fun j ↦ continuous_pi fun n ↦ continuous_id.matrix_elem n j

private lemma contDiffAt_cemDiffForwardMapFlat
    (hconn : IsPreconnected (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hz : ∀ p, 0 < z p) {f₀ : Fin T → Fin N → ℝ}
    (hf₀ : f₀ ∈ posConductivityCone N T M E_mat ε₀) :
    ContDiffAt ℝ ∞ (cemDiffForwardMapFlat hd hΩ E hpart W hW z I E_mat ε₀ hP) f₀ := by
  rw [contDiffAt_pi]
  intro i
  have hi := (contDiffAt_pi.mp
    (contDiffAt_cemDiffForwardMap hd hΩ E hpart W hW z I E_mat ε₀ hP hconn hz hf₀)) i
  exact (flattenElectrodeL P H hP).contDiff.contDiffAt.comp f₀ hi

private lemma continuousAt_cemDiffForwardMapFlatFDeriv
    (hconn : IsPreconnected (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hz : ∀ p, 0 < z p) {f₀ : Fin T → Fin N → ℝ}
    (hf₀ : f₀ ∈ posConductivityCone N T M E_mat ε₀) :
    ContinuousAt (cemDiffForwardMapFlatFDeriv hd hΩ E hpart W hW z I E_mat ε₀ hP) f₀ := by
  have hcd := contDiffAt_cemDiffForwardMapFlat hd hΩ E hpart W hW z I E_mat ε₀ hP hconn hz hf₀
  have hcont_fd : ContinuousAt
      (fderiv ℝ (cemDiffForwardMapFlat hd hΩ E hpart W hW z I E_mat ε₀ hP)) f₀ :=
    hcd.continuousAt_fderiv (by simp)
  have hev : fderiv ℝ (cemDiffForwardMapFlat hd hΩ E hpart W hW z I E_mat ε₀ hP) =ᶠ[nhds f₀]
      cemDiffForwardMapFlatFDeriv hd hΩ E hpart W hW z I E_mat ε₀ hP := by
    filter_upwards [(isOpen_posConductivityCone N T M E_mat ε₀).mem_nhds hf₀] with f hf
    exact (hasFDerivAt_cemDiffForwardMapFlat hd hΩ E hpart W hW z I E_mat ε₀ hP hconn hz
      hf).fderiv
  exact (continuousAt_congr hev).mp hcont_fd

private lemma continuousAt_cemFullJacobianMatrix
    (hconn : IsPreconnected (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hz : ∀ p, 0 < z p) {f₀ : Fin T → Fin N → ℝ}
    (hf₀ : f₀ ∈ posConductivityCone N T M E_mat ε₀) :
    ContinuousAt (cemFullJacobianMatrix hd hΩ E hpart W hW z I E_mat ε₀ hP) f₀ := by
  have hfd := continuousAt_cemDiffForwardMapFlatFDeriv
    hd hΩ E hpart W hW z I E_mat ε₀ hP hconn hz hf₀
  refine continuousAt_pi.mpr fun row ↦ continuousAt_pi.mpr fun col ↦ ?_
  obtain ⟨⟨i, r⟩, rfl⟩ := finProdFinEquiv.surjective row
  obtain ⟨⟨j, n⟩, rfl⟩ := finProdFinEquiv.surjective col
  simp_rw [cemFullJacobianMatrix_apply, cemDiffBlockJacobianMatrix_apply]
  let hp := finProdFinEquiv.symm r
  let v : Fin T → Fin N → ℝ := Pi.single j (Pi.single n 1)
  have happ : ContinuousAt
      (fun f : Fin T → Fin N → ℝ ↦
        cemDiffForwardMapFlatFDeriv hd hΩ E hpart W hW z I E_mat ε₀ hP f v) f₀ :=
    (ContinuousLinearMap.apply ℝ _ v).continuous.continuousAt.comp hfd
  exact (continuous_apply hp.2).continuousAt.comp
    ((continuous_apply hp.1).continuousAt.comp ((continuous_apply i).continuousAt.comp happ))

private lemma continuousAt_cemMfNetBlockEval
    (hconn : IsPreconnected (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hz : ∀ p, 0 < z p) {nBottleneck hF : ℕ}
    (G : GUNet N T nBottleneck hF)
    (hEnc : G.encoder.PoolContinuous) (hDec : G.decoder.PoolContinuous)
    {α : ℝ} (hα : 0 < α) (β : ℝ) (F_hat : Matrix (Fin N) (Fin T) ℝ)
    {y₀ : Fin M → Fin H → Fin (P - 1) → ℝ} {F₀ : Matrix (Fin N) (Fin T) ℝ}
    (hF₀ : matrixEquivCols N T F₀ ∈ posConductivityCone N T M E_mat ε₀)
    (w₀ : G.encoder.Weights × G.decoder.Weights) :
    ContinuousAt
      (fun p : (Fin M → Fin H → Fin (P - 1) → ℝ) × Matrix (Fin N) (Fin T) ℝ ×
          (G.encoder.Weights × G.decoder.Weights) ↦
        mfNetBlockEval (cemDiffForwardMapFlat hd hΩ E hpart W hW z I E_mat ε₀ hP)
          (cemFullJacobianMatrix hd hΩ E hpart W hW z I E_mat ε₀ hP)
          G p.2.2.1 p.2.2.2 p.1 α β F_hat p.2.1)
      (y₀, F₀, w₀) := by
  let Φ_flat := cemDiffForwardMapFlat hd hΩ E hpart W hW z I E_mat ε₀ hP
  let J_Φ := cemFullJacobianMatrix hd hΩ E hpart W hW z I E_mat ε₀ hP
  have hcol_cont : ContinuousAt
      (fun p : (Fin M → Fin H → Fin (P - 1) → ℝ) × Matrix (Fin N) (Fin T) ℝ ×
          (G.encoder.Weights × G.decoder.Weights) ↦ matrixEquivCols N T p.2.1) (y₀, F₀, w₀) :=
    (continuous_matrixEquivCols N T).continuousAt.comp
      (continuous_fst.comp continuous_snd).continuousAt
  have hΦ_cont : ContinuousAt
      (fun p : (Fin M → Fin H → Fin (P - 1) → ℝ) × Matrix (Fin N) (Fin T) ℝ ×
          (G.encoder.Weights × G.decoder.Weights) ↦ Φ_flat (matrixEquivCols N T p.2.1))
      (y₀, F₀, w₀) :=
    ContinuousAt.comp (g := Φ_flat)
      (contDiffAt_cemDiffForwardMapFlat hd hΩ E hpart W hW z I E_mat ε₀ hP hconn hz
        hF₀).continuousAt hcol_cont
  have hJ_cont : ContinuousAt
      (fun p : (Fin M → Fin H → Fin (P - 1) → ℝ) × Matrix (Fin N) (Fin T) ℝ ×
          (G.encoder.Weights × G.decoder.Weights) ↦ J_Φ (matrixEquivCols N T p.2.1))
      (y₀, F₀, w₀) :=
    ContinuousAt.comp (g := J_Φ)
      (continuousAt_cemFullJacobianMatrix hd hΩ E hpart W hW z I E_mat ε₀ hP hconn hz hF₀)
      hcol_cont
  have hJT_cont : ContinuousAt
      (fun p : (Fin M → Fin H → Fin (P - 1) → ℝ) × Matrix (Fin N) (Fin T) ℝ ×
          (G.encoder.Weights × G.decoder.Weights) ↦
        (J_Φ (matrixEquivCols N T p.2.1))ᵀ) (y₀, F₀, w₀) :=
    ContinuousAt.comp (g := Matrix.transpose)
      (continuous_id.matrix_transpose.continuousAt) hJ_cont
  have hH_cont : ContinuousAt
      (fun p : (Fin M → Fin H → Fin (P - 1) → ℝ) × Matrix (Fin N) (Fin T) ℝ ×
          (G.encoder.Weights × G.decoder.Weights) ↦
        gnMetricMatrix (J_Φ (matrixEquivCols N T p.2.1)) α) (y₀, F₀, w₀) :=
    (ContinuousAt.comp (g := fun q : Matrix _ _ ℝ × Matrix _ _ ℝ ↦ q.1 * q.2)
      (continuous_fst.matrix_mul continuous_snd).continuousAt
      (hJT_cont.prodMk hJ_cont)).add continuousAt_const
  have hH_inv_cont : ContinuousAt
      (fun p : (Fin M → Fin H → Fin (P - 1) → ℝ) × Matrix (Fin N) (Fin T) ℝ ×
          (G.encoder.Weights × G.decoder.Weights) ↦
        (gnMetricMatrix (J_Φ (matrixEquivCols N T p.2.1)) α)⁻¹) (y₀, F₀, w₀) := by
    have hinv_det : ContinuousAt Ring.inverse
        (gnMetricMatrix (J_Φ (matrixEquivCols N T F₀)) α).det := by
      rw [Ring.inverse_eq_inv']
      exact continuousAt_inv₀ (gnMetricMatrix_posDef _ hα).det_pos.ne'
    exact ContinuousAt.comp (g := Inv.inv) (continuousAt_matrix_inv _ hinv_det) hH_cont
  have hr_cont : ContinuousAt
      (fun p : (Fin M → Fin H → Fin (P - 1) → ℝ) × Matrix (Fin N) (Fin T) ℝ ×
          (G.encoder.Weights × G.decoder.Weights) ↦
        vecMeas M H (P - 1) (Φ_flat (matrixEquivCols N T p.2.1)) -
          vecMeas M H (P - 1) p.1) (y₀, F₀, w₀) := by
    refine ContinuousAt.sub (continuousAt_pi.mpr fun row ↦ ?_) (continuousAt_pi.mpr fun row ↦ ?_)
    · let ir := finProdFinEquiv.symm row
      let hp := finProdFinEquiv.symm ir.2
      exact (continuous_apply hp.2).continuousAt.comp
        ((continuous_apply hp.1).continuousAt.comp
          ((continuous_apply ir.1).continuousAt.comp hΦ_cont))
    · let ir := finProdFinEquiv.symm row
      let hp := finProdFinEquiv.symm ir.2
      exact (continuous_apply hp.2).continuousAt.comp
        ((continuous_apply hp.1).continuousAt.comp
          ((continuous_apply ir.1).continuousAt.comp continuous_fst.continuousAt))
  have hgrad_cont : ContinuousAt
      (fun p : (Fin M → Fin H → Fin (P - 1) → ℝ) × Matrix (Fin N) (Fin T) ℝ ×
          (G.encoder.Weights × G.decoder.Weights) ↦
        mfNetGradVec Φ_flat J_Φ p.1 α F_hat p.2.1) (y₀, F₀, w₀) := by
    refine ContinuousAt.add ?_ ?_
    · refine continuousAt_pi.mpr fun i ↦
        (continuous_finsetSum (Finset.univ : Finset (Fin (M * (H * (P - 1))))) fun k _ ↦
          continuous_apply k).continuousAt.comp (continuousAt_pi.mpr fun k ↦ ?_)
      have hJT_ik : ContinuousAt
          (fun p : (Fin M → Fin H → Fin (P - 1) → ℝ) × Matrix (Fin N) (Fin T) ℝ ×
              (G.encoder.Weights × G.decoder.Weights) ↦
            (J_Φ (matrixEquivCols N T p.2.1))ᵀ i k) (y₀, F₀, w₀) :=
        (continuous_apply k).continuousAt.comp ((continuous_apply i).continuousAt.comp hJT_cont)
      exact hJT_ik.mul ((continuous_apply k).continuousAt.comp hr_cont)
    · refine continuousAt_pi.mpr fun col ↦ ContinuousAt.const_smul ?_ α
      let jn := finProdFinEquiv.symm col
      have hF_jn : ContinuousAt
          (fun p : (Fin M → Fin H → Fin (P - 1) → ℝ) × Matrix (Fin N) (Fin T) ℝ ×
              (G.encoder.Weights × G.decoder.Weights) ↦ p.2.1 jn.2 jn.1) (y₀, F₀, w₀) :=
        (continuous_apply jn.1).continuousAt.comp
          ((continuous_apply jn.2).continuousAt.comp
            (continuous_fst.comp continuous_snd).continuousAt)
      exact hF_jn.sub continuousAt_const
  have hz_cont : ContinuousAt
      (fun p : (Fin M → Fin H → Fin (P - 1) → ℝ) × Matrix (Fin N) (Fin T) ℝ ×
          (G.encoder.Weights × G.decoder.Weights) ↦
        mfNetGradStep Φ_flat J_Φ p.1 α β F_hat p.2.1) (y₀, F₀, w₀) := by
    refine (continuous_fst.comp continuous_snd).continuousAt.sub (ContinuousAt.const_smul ?_ β)
    refine continuousAt_pi.mpr fun n ↦ continuousAt_pi.mpr fun j ↦ ?_
    let col := finProdFinEquiv (j, n)
    refine (continuous_finsetSum (Finset.univ : Finset (Fin (T * N))) fun k _ ↦
      continuous_apply k).continuousAt.comp (continuousAt_pi.mpr fun k ↦ ?_)
    have hH_ck : ContinuousAt
        (fun p : (Fin M → Fin H → Fin (P - 1) → ℝ) × Matrix (Fin N) (Fin T) ℝ ×
            (G.encoder.Weights × G.decoder.Weights) ↦
          (gnMetricMatrix (J_Φ (matrixEquivCols N T p.2.1)) α)⁻¹ col k) (y₀, F₀, w₀) :=
      (continuous_apply k).continuousAt.comp ((continuous_apply col).continuousAt.comp hH_inv_cont)
    exact hH_ck.mul ((continuous_apply k).continuousAt.comp hgrad_cont)
  have hgu_cont : ContinuousAt
      (fun p : (Fin M → Fin H → Fin (P - 1) → ℝ) × Matrix (Fin N) (Fin T) ℝ ×
          (G.encoder.Weights × G.decoder.Weights) ↦
        guNetEval G p.2.2.1 p.2.2.2 (mfNetGradStep Φ_flat J_Φ p.1 α β F_hat p.2.1))
      (y₀, F₀, w₀) :=
    (continuous_guNetEval G hEnc hDec).continuousAt.comp
      (hz_cont.prodMk (continuous_snd.comp continuous_snd).continuousAt)
  exact continuous_rowSoftmax.continuousAt.comp hgu_cont

/-- **Joint continuity of the CEM-coupled `K`-block `mf-Net`** in `(y, F₀, Θ)` whenever `α > 0`,
`0 < T`, tissue spectra `E_mat, ε₀ > 0`, `matrixEquivCols N T F₀ ∈ posConductivityCone`, and `G`
has continuous pooling/unpooling operators (`PoolContinuous`). -/
theorem continuous_cemMfNetUnroll {nBottleneck hF K_blocks : ℕ} (hT : 0 < T)
    (hconn : IsPreconnected (Ω : Set (EuclideanSpace ℝ (Fin d)))) (hz : ∀ p, 0 < z p)
    (hE : ∀ j i, 0 < E_mat j i) (hε₀ : ∀ j, 0 < ε₀ j)
    (G : GUNet N T nBottleneck hF)
    (hEnc : G.encoder.PoolContinuous) (hDec : G.decoder.PoolContinuous)
    {α : ℝ} (hα : 0 < α) (β : ℝ) (F_hat : Matrix (Fin N) (Fin T) ℝ)
    (y₀ : Fin M → Fin H → Fin (P - 1) → ℝ) {F₀ : Matrix (Fin N) (Fin T) ℝ}
    (hF₀ : matrixEquivCols N T F₀ ∈ posConductivityCone N T M E_mat ε₀)
    (Θ₀ : Fin K_blocks → G.encoder.Weights × G.decoder.Weights) :
    ContinuousAt
      (fun p : (Fin M → Fin H → Fin (P - 1) → ℝ) × Matrix (Fin N) (Fin T) ℝ ×
          (Fin K_blocks → G.encoder.Weights × G.decoder.Weights) ↦
        mfNetUnroll (cemDiffForwardMapFlat hd hΩ E hpart W hW z I E_mat ε₀ hP)
          (cemFullJacobianMatrix hd hΩ E hpart W hW z I E_mat ε₀ hP)
          G p.1 α β F_hat p.2.2 p.2.1)
      (y₀, F₀, Θ₀) := by
  let Φ_flat := cemDiffForwardMapFlat hd hΩ E hpart W hW z I E_mat ε₀ hP
  let J_Φ := cemFullJacobianMatrix hd hΩ E hpart W hW z I E_mat ε₀ hP
  induction K_blocks with
  | zero => exact (continuous_fst.comp continuous_snd).continuousAt
  | succ K ih =>
      have ih' := ih (fun k ↦ Θ₀ (Fin.castSucc k))
      have hprev_cont : ContinuousAt
          (fun p : (Fin M → Fin H → Fin (P - 1) → ℝ) × Matrix (Fin N) (Fin T) ℝ ×
              (Fin (K + 1) → G.encoder.Weights × G.decoder.Weights) ↦
            mfNetUnroll Φ_flat J_Φ G p.1 α β F_hat (fun k ↦ p.2.2 (Fin.castSucc k)) p.2.1)
          (y₀, F₀, Θ₀) :=
        ContinuousAt.comp
          (g := fun q : (Fin M → Fin H → Fin (P - 1) → ℝ) × Matrix (Fin N) (Fin T) ℝ ×
              (Fin K → G.encoder.Weights × G.decoder.Weights) ↦
            mfNetUnroll Φ_flat J_Φ G q.1 α β F_hat q.2.2 q.2.1)
          (f := fun p : (Fin M → Fin H → Fin (P - 1) → ℝ) × Matrix (Fin N) (Fin T) ℝ ×
              (Fin (K + 1) → G.encoder.Weights × G.decoder.Weights) ↦
            (p.1, p.2.1, fun k ↦ p.2.2 (Fin.castSucc k)))
          ih'
          (continuous_fst.prodMk ((continuous_fst.comp continuous_snd).prodMk
            (continuous_pi fun k ↦ (continuous_apply (Fin.castSucc k)).comp
              (continuous_snd.comp continuous_snd)))).continuousAt
      have hprev_cone :
          matrixEquivCols N T (mfNetUnroll Φ_flat J_Φ G y₀ α β F_hat (fun k ↦ Θ₀ k.castSucc) F₀) ∈
            posConductivityCone N T M E_mat ε₀ := by
        rcases Nat.eq_zero_or_pos K with rfl | hK_pos
        · exact hF₀
        · have hmem := fracSetInterior_subset_fracSet N T
            (mfNetUnroll_mem_fracSetInterior hK_pos hT Φ_flat J_Φ G y₀ α β F_hat
              (fun k ↦ Θ₀ k.castSucc) F₀)
          exact mem_posConductivityCone_of_mem_fracSet hT hE hε₀ (by simpa using hmem)
      have hlast_cont : ContinuousAt
          (fun p : (Fin M → Fin H → Fin (P - 1) → ℝ) × Matrix (Fin N) (Fin T) ℝ ×
              (Fin (K + 1) → G.encoder.Weights × G.decoder.Weights) ↦
            p.2.2 (Fin.last K)) (y₀, F₀, Θ₀) :=
        ((continuous_apply (Fin.last K)).comp (continuous_snd.comp continuous_snd)).continuousAt
      exact ContinuousAt.comp
        (g := fun q : (Fin M → Fin H → Fin (P - 1) → ℝ) × Matrix (Fin N) (Fin T) ℝ ×
            (G.encoder.Weights × G.decoder.Weights) ↦
          mfNetBlockEval Φ_flat J_Φ G q.2.2.1 q.2.2.2 q.1 α β F_hat q.2.1)
        (f := fun p : (Fin M → Fin H → Fin (P - 1) → ℝ) × Matrix (Fin N) (Fin T) ℝ ×
            (Fin (K + 1) → G.encoder.Weights × G.decoder.Weights) ↦
          (p.1, mfNetUnroll Φ_flat J_Φ G p.1 α β F_hat (fun k ↦ p.2.2 (Fin.castSucc k)) p.2.1,
            p.2.2 (Fin.last K)))
        (continuousAt_cemMfNetBlockEval hd hΩ E hpart W hW z I E_mat ε₀ hP hconn hz G hEnc hDec
          hα β F_hat hprev_cone (Θ₀ (Fin.last K)))
        (continuous_fst.continuousAt.prodMk (hprev_cont.prodMk hlast_cont))

/-- Joint continuity corollary on the feasible fraction simplex `F₀ ∈ fracSet N T`. -/
theorem continuous_cemMfNetUnroll_on_fracSet {nBottleneck hF K_blocks : ℕ} (hT : 0 < T)
    (hconn : IsPreconnected (Ω : Set (EuclideanSpace ℝ (Fin d)))) (hz : ∀ p, 0 < z p)
    (hE : ∀ j i, 0 < E_mat j i) (hε₀ : ∀ j, 0 < ε₀ j)
    (G : GUNet N T nBottleneck hF)
    (hEnc : G.encoder.PoolContinuous) (hDec : G.decoder.PoolContinuous)
    {α : ℝ} (hα : 0 < α) (β : ℝ) (F_hat : Matrix (Fin N) (Fin T) ℝ)
    (y₀ : Fin M → Fin H → Fin (P - 1) → ℝ) {F₀ : Matrix (Fin N) (Fin T) ℝ}
    (hF₀ : F₀ ∈ fracSet N T) (Θ₀ : Fin K_blocks → G.encoder.Weights × G.decoder.Weights) :
    ContinuousAt
      (fun p : (Fin M → Fin H → Fin (P - 1) → ℝ) × Matrix (Fin N) (Fin T) ℝ ×
          (Fin K_blocks → G.encoder.Weights × G.decoder.Weights) ↦
        mfNetUnroll (cemDiffForwardMapFlat hd hΩ E hpart W hW z I E_mat ε₀ hP)
          (cemFullJacobianMatrix hd hΩ E hpart W hW z I E_mat ε₀ hP)
          G p.1 α β F_hat p.2.2 p.2.1)
      (y₀, F₀, Θ₀) :=
  continuous_cemMfNetUnroll hd hΩ E hpart W hW z I E_mat ε₀ hP hT hconn hz hE hε₀ G hEnc hDec
    hα β F_hat y₀
    (mem_posConductivityCone_of_mem_fracSet hT hE hε₀ (by simpa using hF₀)) Θ₀

end CEMContinuity

end UnrolledNetwork

/-! ### 4. Empirical Training Loss and ADAM Parameter Rollout -/

section TrainingLossAndAdam

/-- Empirical MSE training loss `\mathcal{L}(\Theta) = \frac{1}{N_s} \sum_{s=1}^{N_s}
\|F_\Theta^*(y_s) - F_s^\dagger\|_F^2` over `N_s` supervised training samples. -/
def mfNetEmpiricalLoss {W_space Y_space : Type*} {N T N_s : ℕ}
    (F_star : W_space → Y_space → Matrix (Fin N) (Fin T) ℝ)
    (y_samples : Fin N_s → Y_space) (F_true : Fin N_s → Matrix (Fin N) (Fin T) ℝ)
    (Θ : W_space) : ℝ :=
  (N_s : ℝ)⁻¹ * ∑ s : Fin N_s,
    matInner (F_star Θ (y_samples s) - F_true s) (F_star Θ (y_samples s) - F_true s)

lemma mfNetEmpiricalLoss_def {W_space Y_space : Type*} {N T N_s : ℕ}
    (F_star : W_space → Y_space → Matrix (Fin N) (Fin T) ℝ)
    (y_samples : Fin N_s → Y_space) (F_true : Fin N_s → Matrix (Fin N) (Fin T) ℝ)
    (Θ : W_space) :
    mfNetEmpiricalLoss F_star y_samples F_true Θ =
      (N_s : ℝ)⁻¹ * ∑ s : Fin N_s,
        matInner (F_star Θ (y_samples s) - F_true s) (F_star Θ (y_samples s) - F_true s) := rfl

private lemma matInner_self_nonneg {N T : ℕ} (A : Matrix (Fin N) (Fin T) ℝ) : 0 ≤ matInner A A :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _

private lemma matInner_self_eq_zero_iff {N T : ℕ} (A : Matrix (Fin N) (Fin T) ℝ) :
    matInner A A = 0 ↔ A = 0 := by
  refine ⟨fun h ↦ Matrix.ext fun n j ↦ ?_, by rintro rfl; simp [matInner_apply]⟩
  have hrow := (Finset.sum_eq_zero_iff_of_nonneg
    (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _)).mp
    (matInner_apply A A ▸ h) n (Finset.mem_univ n)
  exact mul_self_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg
    (fun _ _ ↦ mul_self_nonneg _)).mp hrow j (Finset.mem_univ j))

/-- Nonnegativity of `mfNetEmpiricalLoss` for any sample count and parameter tuple `Θ`. -/
theorem mfNetEmpiricalLoss_nonneg {W_space Y_space : Type*} {N T N_s : ℕ}
    (F_star : W_space → Y_space → Matrix (Fin N) (Fin T) ℝ)
    (y_samples : Fin N_s → Y_space) (F_true : Fin N_s → Matrix (Fin N) (Fin T) ℝ)
    (Θ : W_space) : 0 ≤ mfNetEmpiricalLoss F_star y_samples F_true Θ :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N_s))
    (Finset.sum_nonneg fun _ _ ↦ matInner_self_nonneg _)

/-- For `0 < N_s`, `mfNetEmpiricalLoss = 0` iff `F_star Θ (y_samples s) = F_true s` on every
training sample `s`. -/
theorem mfNetEmpiricalLoss_eq_zero_iff {W_space Y_space : Type*} {N T N_s : ℕ}
    (hNs : 0 < N_s) (F_star : W_space → Y_space → Matrix (Fin N) (Fin T) ℝ)
    (y_samples : Fin N_s → Y_space) (F_true : Fin N_s → Matrix (Fin N) (Fin T) ℝ)
    (Θ : W_space) :
    mfNetEmpiricalLoss F_star y_samples F_true Θ = 0 ↔
      ∀ s : Fin N_s, F_star Θ (y_samples s) = F_true s := by
  have hNs_ne : ((N_s : ℝ)⁻¹) ≠ 0 := inv_ne_zero (Nat.cast_pos.mpr hNs).ne'
  rw [mfNetEmpiricalLoss_def, mul_eq_zero, or_iff_right hNs_ne,
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ matInner_self_nonneg _)]
  simp only [Finset.mem_univ, true_implies, matInner_self_eq_zero_iff, sub_eq_zero]

/-- Continuity of `mfNetEmpiricalLoss` in the network weights `Θ` whenever each sample prediction
`Θ ↦ F_star Θ (y_samples s)` is continuous. -/
theorem continuous_mfNetEmpiricalLoss {W_space Y_space : Type*} [TopologicalSpace W_space]
    {N T N_s : ℕ} (F_star : W_space → Y_space → Matrix (Fin N) (Fin T) ℝ)
    (y_samples : Fin N_s → Y_space) (F_true : Fin N_s → Matrix (Fin N) (Fin T) ℝ)
    (hF : ∀ s : Fin N_s, Continuous (fun Θ ↦ F_star Θ (y_samples s))) :
    Continuous (mfNetEmpiricalLoss F_star y_samples F_true) := by
  refine continuous_const.mul (continuous_finsetSum _ fun s _ ↦ ?_)
  change Continuous fun Θ : W_space ↦ ∑ n : Fin N, ∑ j : Fin T,
    (F_star Θ (y_samples s) n j - F_true s n j) * (F_star Θ (y_samples s) n j - F_true s n j)
  refine continuous_finsetSum _ fun n _ ↦ continuous_finsetSum _ fun j _ ↦ ?_
  have helem : Continuous fun Θ : W_space ↦ F_star Θ (y_samples s) n j :=
    (continuous_apply j).comp ((continuous_apply n).comp (hF s))
  exact (helem.sub continuous_const).mul (helem.sub continuous_const)

/-- ADAM optimizer hyperparameters used for training `mf-Net` (`lr = 10⁻³ = 1/1000`, matching
`Optimization.adamDefaultParams`). -/
def mfNetAdamParams : Optimization.AdamParams := Optimization.adamDefaultParams

lemma mfNetAdamParams_def : mfNetAdamParams = Optimization.adamDefaultParams := rfl

theorem mfNetAdamParams_lr : mfNetAdamParams.lr = 1 / 1000 := Optimization.adamDefaultParams_lr

theorem mfNetAdamParams_isAdmissible : mfNetAdamParams.IsAdmissible :=
  Optimization.adamDefaultParams_isAdmissible

/-- `n`-step ADAM training rollout on flattened parameter coordinates `ι → ℝ` using
`Optimization.adamRollout` and `mfNetAdamParams`. -/
def mfNetAdamTrain {ι : Type*} (grad : ℕ → (ι → ℝ) → (ι → ℝ)) (n : ℕ) (θ₀ : ι → ℝ) :
    Optimization.AdamState ι :=
  Optimization.adamRollout mfNetAdamParams grad n (Optimization.AdamState.init θ₀)

lemma mfNetAdamTrain_def {ι : Type*} (grad : ℕ → (ι → ℝ) → (ι → ℝ)) (n : ℕ) (θ₀ : ι → ℝ) :
    mfNetAdamTrain grad n θ₀ =
      Optimization.adamRollout mfNetAdamParams grad n (Optimization.AdamState.init θ₀) := rfl

@[simp]
theorem mfNetAdamTrain_step {ι : Type*} (grad : ℕ → (ι → ℝ) → (ι → ℝ)) (n : ℕ) (θ₀ : ι → ℝ) :
    (mfNetAdamTrain grad n θ₀).step = n := by
  simp [mfNetAdamTrain_def]

theorem mfNetAdamTrain_secondMoment_nonneg {ι : Type*} (grad : ℕ → (ι → ℝ) → (ι → ℝ))
    (n : ℕ) (θ₀ : ι → ℝ) (i : ι) : 0 ≤ (mfNetAdamTrain grad n θ₀).secondMoment i :=
  Optimization.adamRollout_init_secondMoment_nonneg mfNetAdamParams grad n θ₀ i
    mfNetAdamParams_isAdmissible.beta2_nonneg mfNetAdamParams_isAdmissible.beta2_lt_one.le

theorem mfNetAdamTrain_one_sub_le_lr {ι : Type*} (grad : ℕ → (ι → ℝ) → (ι → ℝ))
    (θ₀ : ι → ℝ) (i : ι) : |(mfNetAdamTrain grad 1 θ₀).params i - θ₀ i| ≤ 1 / 1000 := by
  have hlt := Optimization.abs_adamStep_init_params_sub_lt
    (cfg := mfNetAdamParams) θ₀ (grad 0 θ₀) i mfNetAdamParams_isAdmissible
  rw [mfNetAdamParams_lr] at hlt
  simpa [mfNetAdamTrain_def, Optimization.adamRollout_succ, Optimization.adamRollout_zero]
    using hlt.le

end TrainingLossAndAdam

/-! ### 5. Reconstruction Relative Error Metrics and Multi-Frequency Stability -/

section ReconstructionMetrics

/-- Discrete Euclidean `ℓ²` vector norm `‖v‖₂ = ‖WithLp.toLp 2 v‖` on `Fin N → ℝ`. -/
def vecL2Norm {N : ℕ} (v : Fin N → ℝ) : ℝ := ‖WithLp.toLp 2 v‖

lemma vecL2Norm_def {N : ℕ} (v : Fin N → ℝ) : vecL2Norm v = ‖WithLp.toLp 2 v‖ := rfl

theorem vecL2Norm_nonneg {N : ℕ} (v : Fin N → ℝ) : 0 ≤ vecL2Norm v := norm_nonneg _

theorem vecL2Norm_sq {N : ℕ} (v : Fin N → ℝ) : vecL2Norm v ^ 2 = ∑ n : Fin N, v n ^ 2 := by
  rw [vecL2Norm_def, PiLp.norm_sq_eq_of_L2]
  simp [Real.norm_eq_abs, sq_abs]

@[simp]
theorem vecL2Norm_eq_zero_iff {N : ℕ} {v : Fin N → ℝ} : vecL2Norm v = 0 ↔ v = 0 := by
  rw [vecL2Norm_def, norm_eq_zero]
  refine ⟨fun h ↦ funext fun n ↦ congrArg (fun u : EuclideanSpace ℝ (Fin N) ↦ u n) h, ?_⟩
  rintro rfl
  rfl

/-- Relative `L²` conductivity reconstruction error at frequency index `i : Fin M`:
`Err_{σ_i} = ‖σ_rec(ω_i) - σ_gt(ω_i)‖₂ / ‖σ_gt(ω_i)‖₂`. -/
def relConductivityError {N M : ℕ} (σ_rec σ_gt : Matrix (Fin N) (Fin M) ℝ) (i : Fin M) : ℝ :=
  vecL2Norm (fun n ↦ σ_rec n i - σ_gt n i) / vecL2Norm (fun n ↦ σ_gt n i)

lemma relConductivityError_def {N M : ℕ} (σ_rec σ_gt : Matrix (Fin N) (Fin M) ℝ) (i : Fin M) :
    relConductivityError σ_rec σ_gt i =
      vecL2Norm (fun n ↦ σ_rec n i - σ_gt n i) / vecL2Norm (fun n ↦ σ_gt n i) := rfl

/-- Relative `L²` tissue-fraction reconstruction error for tissue `j : Fin T`:
`Err_{f_j} = ‖f_{rec, j} - f_{gt, j}‖₂ / ‖f_{gt, j}‖₂`. -/
def relFractionError {N T : ℕ} (F_rec F_gt : Matrix (Fin N) (Fin T) ℝ) (j : Fin T) : ℝ :=
  vecL2Norm (fun n ↦ F_rec n j - F_gt n j) / vecL2Norm (fun n ↦ F_gt n j)

lemma relFractionError_def {N T : ℕ} (F_rec F_gt : Matrix (Fin N) (Fin T) ℝ) (j : Fin T) :
    relFractionError F_rec F_gt j =
      vecL2Norm (fun n ↦ F_rec n j - F_gt n j) / vecL2Norm (fun n ↦ F_gt n j) := rfl

/-- Dataset- and tissue-averaged relative fraction error
`\overline{Err}_F^K = \frac{1}{T} \sum_{j=1}^T \left(\frac{1}{N_s} \sum_{s=1}^{N_s}
Err_{f_j}(F_{rec, s}, F_{gt, s})\right)`. -/
def meanTissueRelError {N T N_s : ℕ} (F_rec F_gt : Fin N_s → Matrix (Fin N) (Fin T) ℝ) : ℝ :=
  (T : ℝ)⁻¹ * ∑ j : Fin T, (N_s : ℝ)⁻¹ * ∑ s : Fin N_s, relFractionError (F_rec s) (F_gt s) j

lemma meanTissueRelError_def {N T N_s : ℕ} (F_rec F_gt : Fin N_s → Matrix (Fin N) (Fin T) ℝ) :
    meanTissueRelError F_rec F_gt =
      (T : ℝ)⁻¹ * ∑ j : Fin T,
        (N_s : ℝ)⁻¹ * ∑ s : Fin N_s, relFractionError (F_rec s) (F_gt s) j := rfl

/-- Nonnegativity of `relConductivityError`. -/
theorem relConductivityError_nonneg {N M : ℕ} (σ_rec σ_gt : Matrix (Fin N) (Fin M) ℝ) (i : Fin M) :
    0 ≤ relConductivityError σ_rec σ_gt i :=
  div_nonneg (vecL2Norm_nonneg _) (vecL2Norm_nonneg _)

/-- Nonnegativity of `relFractionError`. -/
theorem relFractionError_nonneg {N T : ℕ} (F_rec F_gt : Matrix (Fin N) (Fin T) ℝ) (j : Fin T) :
    0 ≤ relFractionError F_rec F_gt j :=
  div_nonneg (vecL2Norm_nonneg _) (vecL2Norm_nonneg _)

/-- When column `j` of `F_gt` is nonzero, `relFractionError F_rec F_gt j = 0` iff column `j` of
`F_rec` equals column `j` of `F_gt`. -/
theorem relFractionError_eq_zero_iff {N T : ℕ} {F_rec F_gt : Matrix (Fin N) (Fin T) ℝ}
    {j : Fin T} (hgt : (fun n ↦ F_gt n j) ≠ 0) :
    relFractionError F_rec F_gt j = 0 ↔ ∀ n : Fin N, F_rec n j = F_gt n j := by
  have hden : vecL2Norm (fun n ↦ F_gt n j) ≠ 0 := mt vecL2Norm_eq_zero_iff.mp hgt
  rw [relFractionError_def, div_eq_zero_iff, or_iff_left hden, vecL2Norm_eq_zero_iff]
  simp only [funext_iff, Pi.zero_apply, sub_eq_zero]

/-- Nonnegativity of `meanTissueRelError`. -/
theorem meanTissueRelError_nonneg {N T N_s : ℕ}
    (F_rec F_gt : Fin N_s → Matrix (Fin N) (Fin T) ℝ) :
    0 ≤ meanTissueRelError F_rec F_gt :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg T))
    (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N_s))
      (Finset.sum_nonneg fun _ _ ↦ relFractionError_nonneg _ _ _))

/-- When `0 < T`, `0 < N_s`, and every ground-truth tissue column is nonzero,
`meanTissueRelError F_rec F_gt = 0` iff `F_rec s = F_gt s` on every sample `s`. -/
theorem meanTissueRelError_eq_zero_iff {N T N_s : ℕ} (hT : 0 < T) (hNs : 0 < N_s)
    {F_rec F_gt : Fin N_s → Matrix (Fin N) (Fin T) ℝ}
    (hgt : ∀ (s : Fin N_s) (j : Fin T), (fun n ↦ F_gt s n j) ≠ 0) :
    meanTissueRelError F_rec F_gt = 0 ↔ ∀ s : Fin N_s, F_rec s = F_gt s := by
  have hT_ne : ((T : ℝ)⁻¹) ≠ 0 := inv_ne_zero (Nat.cast_pos.mpr hT).ne'
  have hNs_ne : ((N_s : ℝ)⁻¹) ≠ 0 := inv_ne_zero (Nat.cast_pos.mpr hNs).ne'
  rw [meanTissueRelError_def, mul_eq_zero, or_iff_right hT_ne,
    Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N_s))
      (Finset.sum_nonneg fun _ _ ↦ relFractionError_nonneg _ _ _))]
  simp only [Finset.mem_univ, true_implies, mul_eq_zero, or_iff_right hNs_ne,
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ relFractionError_nonneg _ _ _)]
  rw [forall_comm]
  refine forall_congr' fun s ↦ ?_
  refine ⟨fun h ↦ Matrix.ext fun n j ↦ (relFractionError_eq_zero_iff (hgt s j)).mp (h j) n,
    fun h j ↦ (relFractionError_eq_zero_iff (hgt s j)).mpr fun n ↦ by simp [h]⟩

section ConductivityStability
open scoped Matrix.Norms.Frobenius

/-- **Lipschitz stability of reconstructed conductivity**: at any frequency `i : Fin M`,
`‖σ_F(ω_i) - σ_{F†}(ω_i)‖₂ ≤ ‖ε_i‖₂ * ‖F - F†‖_F`. -/
theorem discreteConductivity_col_dist_le {N T M : ℕ}
    (F_rec F_gt : Matrix (Fin N) (Fin T) ℝ) (E : Matrix (Fin T) (Fin M) ℝ) (i : Fin M) :
    vecL2Norm (fun n ↦ discreteConductivity F_rec E n i - discreteConductivity F_gt E n i) ≤
      vecL2Norm (fun j ↦ E j i) * ‖F_rec - F_gt‖ := by
  have hsq : vecL2Norm (fun n ↦ discreteConductivity F_rec E n i -
      discreteConductivity F_gt E n i) ^ 2 ≤
      (vecL2Norm (fun j ↦ E j i) * ‖F_rec - F_gt‖) ^ 2 := by
    rw [vecL2Norm_sq, mul_pow, vecL2Norm_sq, Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow,
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)]
    simp only [discreteConductivity_apply, Real.norm_eq_abs, Real.rpow_two, sq_abs,
      Matrix.sub_apply]
    have hrow : ∀ n : Fin N,
        (∑ j : Fin T, F_rec n j * E j i - ∑ j : Fin T, F_gt n j * E j i) ^ 2 ≤
          (∑ j : Fin T, E j i ^ 2) * (∑ j : Fin T, (F_rec n j - F_gt n j) ^ 2) := fun n ↦ by
      rw [← Finset.sum_sub_distrib]
      have hsub : ∑ j : Fin T, (F_rec n j * E j i - F_gt n j * E j i) =
          ∑ j : Fin T, E j i * (F_rec n j - F_gt n j) :=
        Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hsub]
      exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ E j i)
        (fun j ↦ F_rec n j - F_gt n j)
    calc ∑ n : Fin N, (∑ j : Fin T, F_rec n j * E j i - ∑ j : Fin T, F_gt n j * E j i) ^ 2
        ≤ ∑ n : Fin N, (∑ j : Fin T, E j i ^ 2) * (∑ j : Fin T, (F_rec n j - F_gt n j) ^ 2) :=
          Finset.sum_le_sum fun n _ ↦ hrow n
      _ = (∑ j : Fin T, E j i ^ 2) * ∑ n : Fin N, ∑ j : Fin T, (F_rec n j - F_gt n j) ^ 2 :=
          (Finset.mul_sum _ _ _).symm
  exact (abs_le_of_sq_le_sq' hsq (mul_nonneg (vecL2Norm_nonneg _) (norm_nonneg _))).2

/-- Relative conductivity error stability bound in terms of Frobenius fraction error:
`Err_{σ_i}(F_rec * E, F_gt * E) ≤ (‖ε_i‖₂ / ‖σ_{F†}(ω_i)‖₂) * ‖F_rec - F_gt‖_F`. -/
theorem relConductivityError_le_mul_frobenius {N T M : ℕ}
    (F_rec F_gt : Matrix (Fin N) (Fin T) ℝ) (E : Matrix (Fin T) (Fin M) ℝ) (i : Fin M) :
    relConductivityError (discreteConductivity F_rec E) (discreteConductivity F_gt E) i ≤
      (vecL2Norm (fun j ↦ E j i) / vecL2Norm (fun n ↦ discreteConductivity F_gt E n i)) *
        ‖F_rec - F_gt‖ := by
  rw [relConductivityError_def, div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right
    (discreteConductivity_col_dist_le F_rec F_gt E i) (vecL2Norm_nonneg _)

end ConductivityStability

end ReconstructionMetrics

/-! ### 6. Concrete End-to-End 2D Unit-Disk + Graph `mf-Net` Witness -/

section ConcreteUnitDiskMfNet

/-- Complete 2-vertex partition graph on `Fin 2` modeling the two half-disks in `halfDiskPart`. -/
abbrev halfDiskGraph : SimpleGraph (Fin 2) := ⊤

/-- Adjacency matrix with unit self-loops `A = A(K_2) + I_2` on the `N = 2` half-disk graph. -/
def halfDiskAdj : Matrix (Fin 2) (Fin 2) ℝ := graphAdjWithSelfLoops halfDiskGraph

/-- Vertex selection embedding `Fin 1 ↪ Fin 2` for the `2 → 1` graph pooling layer. -/
def diskSel2to1 : Fin 1 ↪ Fin 2 := ⟨fun _ ↦ 0, fun a b _ ↦ Subsingleton.elim a b⟩

/-- Encoder graph convolution weight matrix on the 2-vertex half-disk graph. -/
def diskEncWeight : Matrix (Fin 3) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i.1 = j.1 then 1 else (1 / 4 : ℝ)

/-- Decoder graph convolution weight matrix on the 2-vertex half-disk graph. -/
def diskDecWeight : Matrix (Fin 2) (Fin 3) ℝ := Matrix.of fun i j ↦ if i.1 = j.1 then 1 else 1 / 4

/-- Encoder `GU-Net` layer `2 → 1` on the half-disk partition graph. -/
def diskEncLayer : GUNetLayer 2 1 3 2 :=
  ⟨gPoolSelect diskSel2to1, graphAdjWithSelfLoops (⊤ : SimpleGraph (Fin 1)), diskEncWeight⟩

/-- Decoder `GU-Net` layer `1 → 2` on the half-disk partition graph. -/
def diskDecLayer : GUNetLayer 1 2 2 3 := ⟨gUnpoolEmbed diskSel2to1, halfDiskAdj, diskDecWeight⟩

/-- Concrete depth `P = 1` (`D = 2`) encoder–decoder `GU-Net` on the `N = 2` half-disk partition
graph (`2 → 1 → 2` vertices, `n_c = 3` tissues, `h_f = 2` hidden features). -/
def diskGUNet2 : GUNet 2 3 1 2 :=
  ⟨1, Nat.one_pos, GUNetChain.single diskEncLayer, rfl, GUNetChain.single diskDecLayer, rfl⟩

private lemma diskGUNet2_poolContinuous :
    diskGUNet2.encoder.PoolContinuous ∧ diskGUNet2.decoder.PoolContinuous :=
  ⟨.single (continuous_gPoolSelect diskSel2to1), .single (continuous_gUnpoolEmbed diskSel2to1)⟩

/-- End-to-end CEM-coupled `K_blocks`-block `mf-Net` instantiated on the 2D unit disk
`unitDisk2DOpen`, antipodal boundary electrodes `diskElectrodes2`, half-disk partition
`halfDiskPart`, finite element space `diskFEM2`, `Overlap` tissue spectra `overlapSpectraMatrix`,
reference spectrum `overlapRefSpectrum`, reference fraction `volumeFractionMat halfDiskPart
halfDiskSubpart`, and graph denoiser `diskGUNet2`. -/
def diskMfNetUnroll (z : Fin 2 → ℝ) (y : Fin 2 → Fin 1 → Fin 1 → ℝ) (α β : ℝ)
    (K_blocks : ℕ)
    (Θ : Fin K_blocks → diskGUNet2.encoder.Weights × diskGUNet2.decoder.Weights)
    (F₀ : Matrix (Fin 2) (Fin 3) ℝ) : Matrix (Fin 2) (Fin 3) ℝ :=
  mfNetUnroll
    (cemDiffForwardMapFlat zero_lt_two isBoundedLipschitzDomain_unitDisk2D diskElectrodes2
      isMeasurablePartition_halfDiskPart diskFEM2 isClosed_diskFEM2 z diskCurrent0
      overlapSpectraMatrix overlapRefSpectrum (by omega))
    (cemFullJacobianMatrix zero_lt_two isBoundedLipschitzDomain_unitDisk2D diskElectrodes2
      isMeasurablePartition_halfDiskPart diskFEM2 isClosed_diskFEM2 z diskCurrent0
      overlapSpectraMatrix overlapRefSpectrum (by omega))
    diskGUNet2 y α β (volumeFractionMat halfDiskPart halfDiskSubpart) Θ F₀

lemma diskMfNetUnroll_def (z : Fin 2 → ℝ) (y : Fin 2 → Fin 1 → Fin 1 → ℝ) (α β : ℝ) (K_blocks : ℕ)
    (Θ : Fin K_blocks → diskGUNet2.encoder.Weights × diskGUNet2.decoder.Weights)
    (F₀ : Matrix (Fin 2) (Fin 3) ℝ) :
    diskMfNetUnroll z y α β K_blocks Θ F₀ =
      mfNetUnroll
        (cemDiffForwardMapFlat zero_lt_two isBoundedLipschitzDomain_unitDisk2D diskElectrodes2
          isMeasurablePartition_halfDiskPart diskFEM2 isClosed_diskFEM2 z diskCurrent0
          overlapSpectraMatrix overlapRefSpectrum (by omega))
        (cemFullJacobianMatrix zero_lt_two isBoundedLipschitzDomain_unitDisk2D diskElectrodes2
          isMeasurablePartition_halfDiskPart diskFEM2 isClosed_diskFEM2 z diskCurrent0
          overlapSpectraMatrix overlapRefSpectrum (by omega))
        diskGUNet2 y α β (volumeFractionMat halfDiskPart halfDiskSubpart) Θ F₀ := rfl

/-- For every `1 ≤ K_blocks` and arbitrary initialization `F₀`, the 2D unit-disk `mf-Net`
reconstruction `diskMfNetUnroll` belongs to `fracSetInterior 2 3`. -/
theorem diskMfNetUnroll_mem_fracSetInterior (z : Fin 2 → ℝ) (y : Fin 2 → Fin 1 → Fin 1 → ℝ)
    (α β : ℝ) {K_blocks : ℕ} (hK : 1 ≤ K_blocks)
    (Θ : Fin K_blocks → diskGUNet2.encoder.Weights × diskGUNet2.decoder.Weights)
    (F₀ : Matrix (Fin 2) (Fin 3) ℝ) :
    diskMfNetUnroll z y α β K_blocks Θ F₀ ∈ fracSetInterior 2 3 :=
  mfNetUnroll_mem_fracSetInterior hK (by omega) _ _ diskGUNet2 y α β _ Θ F₀

/-- Joint continuity of `diskMfNetUnroll` in `(y, F₀, Θ)` at the half-disk volume-fraction
initialization for any positive contact impedances `z`, regularization `α > 0`, step size `β`,
and block depth `K_blocks`. -/
theorem continuous_diskMfNetUnroll {z : Fin 2 → ℝ} (hz : ∀ p, 0 < z p) {α : ℝ} (hα : 0 < α)
    (β : ℝ) (K_blocks : ℕ) (y₀ : Fin 2 → Fin 1 → Fin 1 → ℝ)
    (Θ₀ : Fin K_blocks → diskGUNet2.encoder.Weights × diskGUNet2.decoder.Weights) :
    ContinuousAt
      (fun p : (Fin 2 → Fin 1 → Fin 1 → ℝ) × Matrix (Fin 2) (Fin 3) ℝ ×
          (Fin K_blocks → diskGUNet2.encoder.Weights × diskGUNet2.decoder.Weights) ↦
        diskMfNetUnroll z p.1 α β K_blocks p.2.2 p.2.1)
      (y₀, volumeFractionMat halfDiskPart halfDiskSubpart, Θ₀) :=
  continuous_cemMfNetUnroll_on_fracSet zero_lt_two isBoundedLipschitzDomain_unitDisk2D
    diskElectrodes2 isMeasurablePartition_halfDiskPart diskFEM2 isClosed_diskFEM2 z diskCurrent0
    overlapSpectraMatrix overlapRefSpectrum (by omega) (by omega) isPreconnected_unitDisk2D hz
    overlapSpectraMatrix_pos overlapRefSpectrum_pos diskGUNet2
    diskGUNet2_poolContinuous.1 diskGUNet2_poolContinuous.2 hα β
    (volumeFractionMat halfDiskPart halfDiskSubpart) y₀
    volumeFractionMat_halfDisk_mem_fracSet Θ₀

end ConcreteUnitDiskMfNet

end Papers.arxiv_2507_16678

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

public import Papers.arxiv_2507_07674.MultiStageConvergence

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Counterexamples for Theorem 4.2 Statement Discrepancies (`arxiv-2507.07674`)

This module provides compiling Lean 4 counterexamples documenting the statement discrepancies in
Theorem 4.2 (`\label{thm6}`, lines 380–484) of Barsha Shaw and Md Abu Talhamainuddin Ansary,
*An Adaptive Order Caputo Fractional Gradient Descent Method for Multi-objective Optimization
Problems* (`arXiv:2507.07674v1`):

- `thm6_literal_Rs_gt_one_counterexample`: refutes `R_s = |1 + η_s / k_s|^{k_s / 2} < ρ ^ k_s`
  for any `ρ ∈ [0, 1)`.
- `thm6_dropped_sup_diff_counterexample`: demonstrates that omitting `sup_m |γ_m - γ_{m+1}|`
  from the finite-stage geometric-series bound `C * ρ ^ k / (1 - ρ ^ k)` fails when `γ` exhibits
  a large initial jump (`γ₀ = γ₁ = 10`, `γ_s = 0` for `s ≥ 2`).

## Main declarations

- `Papers.arxiv_2507_07674.thm6_literal_Rs_gt_one_counterexample`,
  `Papers.arxiv_2507_07674.thm6_dropped_sup_diff_counterexample`.

## Source correspondence

Anchored to `AOCFGD.tex` (`arXiv:2507.07674v1`, Section 4,
Theorem 4.2, `\label{thm6}`, lines 380–389 and 473–478):

- Stage factor `R_s` (lines 383, 473): `thm6_literal_Rs_gt_one_counterexample`.
- Finite-stage geometric-series bound (line 477): `thm6_dropped_sup_diff_counterexample`.

-/

@[expose] public section

namespace Papers.arxiv_2507_07674

open Matrix
open scoped Matrix RealInnerProductSpace Matrix.Norms.L2Operator

section Helpers

private lemma maxEigenvalue_congr {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {A B : Matrix n n ℝ} (h : A = B) (hA : A.IsHermitian) (hB : B.IsHermitian) :
    hA.maxEigenvalue = hB.maxEigenvalue := by
  subst h; rfl

private lemma smul_one_eigenvalues_fin_one (a : ℝ)
    (hH : (a • (1 : Matrix (Fin 1) (Fin 1) ℝ)).IsHermitian) :
    hH.minEigenvalue = a ∧ hH.maxEigenvalue = a := by
  have heig : ∀ i : Fin 1, hH.eigenvalues i = a := by
    intro i
    have hi : i = 0 := Subsingleton.elim i 0
    subst hi
    rw [hH.eigenvalues_eq 0, RCLike.re_to_real, star_trivial]
    have hu : ‖hH.eigenvectorBasis 0‖ = 1 := hH.eigenvectorBasis.norm_eq_one 0
    have hdot : (hH.eigenvectorBasis 0).ofLp ⬝ᵥ
        (a • (1 : Matrix (Fin 1) (Fin 1) ℝ)) *ᵥ (hH.eigenvectorBasis 0).ofLp =
        a * ‖hH.eigenvectorBasis 0‖ ^ 2 := by
      rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, Matrix.one_mulVec,
        ← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    rw [hdot, hu, one_pow, mul_one]
  refine ⟨?_, ?_⟩
  · obtain ⟨i, hi⟩ := hH.isLeast_range_eigenvalues_minEigenvalue.1
    rw [← hi, heig i]
  · obtain ⟨i, hi⟩ := hH.isGreatest_range_eigenvalues_maxEigenvalue.1
    rw [← hi, heig i]

end Helpers

/-! ### Theorem 4.2 Compiling Counterexamples -/

section Theorem42Counterexamples

/-- **Counterexample to `R_s = |1 + η_s / k_s|^{k_s / 2} < ρ ^ k_s`**:
for `η_s = 1`, `κ_s = 1`, `k_s = 2`, `|1 + 1 / 1| ^ (2 / 2) = 2 > 1`, contradicting `< ρ ^ 2`
for any `ρ ∈ [0, 1)`. -/
theorem thm6_literal_Rs_gt_one_counterexample :
    ∀ ρ ∈ Set.Ico (0 : ℝ) 1,
      ¬ (|1 + (1 : ℝ) / 1| ^ ((2 : ℝ) / 2) < ρ ^ (2 : ℕ)) := by
  intro ρ hρ hlt
  have h1 : |1 + (1 : ℝ) / 1| ^ ((2 : ℝ) / 2) = 2 := by norm_num
  have h2 : ρ ^ (2 : ℕ) < 1 := pow_lt_one₀ hρ.1 hρ.2 (by decide)
  linarith

/-- **Counterexample to finite-stage geometric bound without `sup_m |γ_m - γ_{m+1}|`**:
with `M = I₁`, `η = 3 / 4`, `κ = 1`, `ρ = 1 / 4`, `k = 1`, `c = 0`, `b = -1` (`x* = 1`),
taking `γ₀ = γ₁ = 10`, `γ_s = 0` (`s ≥ 2`), and `x₀ = 1 / 11 = x*_{10}` yields
`‖x_2 - x*‖ = 10 / 11 > 1 / 3 = C * ρ ^ 1 / (1 - ρ ^ 1)`. -/
theorem thm6_dropped_sup_diff_counterexample :
    let A : Fin 1 → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 1
    let b : Fin 1 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ WithLp.toLp 2 ![-1]
    let lam : Fin 1 → ℝ := fun _ ↦ 1
    let γ : ℕ → ℝ := fun s ↦ if s ≤ 1 then 10 else 0
    let η : ℕ → ℝ := fun _ ↦ 3 / 4
    let c : EuclideanSpace ℝ (Fin 1) := 0
    let x₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1 / 11]
    ∃ hM : (weightedGramMatrix A lam).PosDef,
      let C := (hM.isHermitian.minEigenvalue⁻¹) ^ 2 * ‖weightedDiagMatrix A lam‖ *
        ‖∑ j, lam j • (b j + (A j).toEuclideanLin c)‖
      let ρ : ℝ := 1 / 4
      (∀ l m, stageRate (weightedTikhonovMatrix A lam (γ l))
        (posDef_weightedTikhonovMatrix hM (by dsimp [γ]; split_ifs <;> norm_num)
          (fun _ ↦ zero_le_one) (fun _ _ ↦ by dsimp [A]; simp))
        (η l) m ≤ ρ ^ m) ∧
      C * (ρ ^ 1 / (1 - ρ ^ 1)) <
        ‖multiStageSeq A b lam γ η (fun _ ↦ 1) c x₀ 2 - tikhonovSol A b lam 0 c‖ := by
  intro A b lam γ η c x₀
  have hgram : weightedGramMatrix A lam = 1 := by
    rw [weightedGramMatrix_def, Finset.univ_unique, Finset.sum_singleton, one_smul]
  have hdiagM : weightedDiagMatrix A lam = 1 := by
    rw [weightedDiagMatrix_def, Finset.univ_unique, Finset.sum_singleton, one_smul]
    ext i j; fin_cases i; fin_cases j; simp [A]
  have hM : (weightedGramMatrix A lam).PosDef := by rw [hgram]; exact Matrix.PosDef.one
  have hminM : hM.isHermitian.minEigenvalue = 1 := by
    rw [hM.isHermitian.minEigenvalue_congr hgram Matrix.isHermitian_one,
      Matrix.IsHermitian.minEigenvalue_one]
  have hγ_nn : ∀ s, 0 ≤ γ s := fun s ↦ by dsimp [γ]; split_ifs <;> norm_num
  have hdiag_nn : ∀ j i, 0 ≤ A j i i := fun _ _ ↦ by dsimp [A]; simp
  have hRate : ∀ l m, stageRate (weightedTikhonovMatrix A lam (γ l))
      (posDef_weightedTikhonovMatrix hM (hγ_nn l)
        (fun _ ↦ zero_le_one) hdiag_nn) (η l) m ≤ (1 / 4 : ℝ) ^ m := by
    intro l m
    have hmat_l : weightedTikhonovMatrix A lam (γ l) =
        (1 + γ l) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
      rw [weightedTikhonovMatrix_eq_add, hgram, hdiagM, add_smul, one_smul]
    have hT_l := posDef_weightedTikhonovMatrix hM (hγ_nn l) (fun _ ↦ zero_le_one) hdiag_nn
    have hH1 : ((1 + γ l) • (1 : Matrix (Fin 1) (Fin 1) ℝ)).IsHermitian :=
      Matrix.isHermitian_one.smul (isSelfAdjoint_iff.mpr rfl)
    have hspec := smul_one_eigenvalues_fin_one (1 + γ l) hH1
    have hmin_l : hT_l.isHermitian.minEigenvalue = 1 + γ l := by
      rw [hT_l.isHermitian.minEigenvalue_congr hmat_l hH1, hspec.1]
    have hmax_l : hT_l.isHermitian.maxEigenvalue = 1 + γ l := by
      rw [maxEigenvalue_congr hmat_l hT_l.isHermitian hH1, hspec.2]
    have hcond_l : matrixCond (weightedTikhonovMatrix A lam (γ l)) hT_l = 1 := by
      rw [matrixCond_def, hmax_l, hmin_l, div_self (by linarith [hγ_nn l])]
    rw [stageRate_def, hcond_l]
    have hmax_val : max (1 - η l / 1) (η l - 1) = 1 / 4 := by
      dsimp [η]; norm_num
    rw [hmax_val]
  have hT0 := posDef_weightedTikhonovMatrix hM (hγ_nn 0) (fun _ ↦ zero_le_one) hdiag_nn
  have hT1 := posDef_weightedTikhonovMatrix hM (hγ_nn 1) (fun _ ↦ zero_le_one) hdiag_nn
  have hmat10 : ∀ l ≤ 1, weightedTikhonovMatrix A lam (γ l) = (11 : ℝ) • 1 := by
    intro l hl
    rw [weightedTikhonovMatrix_eq_add, hgram, hdiagM]
    have hγl : γ l = 10 := by dsimp [γ]; simp [hl]
    rw [hγl, show (11 : ℝ) = 1 + 10 by norm_num, add_smul, one_smul]
  have hmax_10 : ∀ (l : ℕ) (hl : l ≤ 1)
      (hTl : (weightedTikhonovMatrix A lam (γ l)).PosDef),
      hTl.isHermitian.maxEigenvalue = 11 := by
    intro l hl hTl
    have hH11 : ((11 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)).IsHermitian :=
      Matrix.isHermitian_one.smul (isSelfAdjoint_iff.mpr rfl)
    rw [maxEigenvalue_congr (hmat10 l hl) hTl.isHermitian hH11,
      (smul_one_eigenvalues_fin_one 11 hH11).2]
  have hstep_fix : ∀ (l : ℕ) (hl : l ≤ 1)
      (hTl : (weightedTikhonovMatrix A lam (γ l)).PosDef),
      fixedWeightStep A b lam (γ l) c (η l) hTl.isHermitian.maxEigenvalue x₀ = x₀ := by
    intro l hl hTl
    rw [fixedWeightStep_def, hmax_10 l hl hTl]
    have hγl : γ l = 10 := by dsimp [γ]; simp [hl]
    rw [hγl]
    ext i; fin_cases i
    rw [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, Finset.univ_unique, Finset.sum_singleton,
      one_smul, PiLp.add_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    simp only [A, b, c, x₀, η, Matrix.toEuclideanLin, Matrix.toLpLin_apply, sub_zero,
      Matrix.diag_one, Matrix.one_mulVec]
    simp; norm_num
  have hx1 : multiStageSeq A b lam γ η (fun _ ↦ 1) c x₀ 1 = x₀ := by
    rw [multiStageSeq_succ_of_posDef b hT0, Function.iterate_one]
    exact hstep_fix 0 (by omega) hT0
  have hx2 : multiStageSeq A b lam γ η (fun _ ↦ 1) c x₀ 2 = x₀ := by
    rw [multiStageSeq_succ_of_posDef b hT1, Function.iterate_one, hx1]
    exact hstep_fix 1 (by omega) hT1
  have hsol0 : tikhonovSol A b lam 0 c = WithLp.toLp 2 ![1] := by
    have hinv : (weightedTikhonovMatrix A lam 0)⁻¹ = 1 := by
      rw [weightedTikhonovMatrix_eq_add, hgram, zero_smul, add_zero]
      exact Matrix.inv_eq_right_inv (Matrix.one_mul _)
    rw [tikhonovSol_def, hinv]
    ext i; fin_cases i
    simp [A, b, c, lam, Matrix.toEuclideanLin]
  have hnorm_diff : ‖multiStageSeq A b lam γ η (fun _ ↦ 1) c x₀ 2 - tikhonovSol A b lam 0 c‖ =
      10 / 11 := by
    rw [hx2, hsol0]
    have hvec : x₀ - WithLp.toLp 2 ![(1 : ℝ)] = WithLp.toLp 2 ![(-10 / 11 : ℝ)] := by
      ext i; fin_cases i; simp [x₀]; norm_num
    rw [hvec, ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 10 / 11)]
    have hsq : ‖(WithLp.toLp 2 ![(-10 / 11 : ℝ)] : EuclideanSpace ℝ (Fin 1))‖ ^ 2 =
        (10 / 11) ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
        dotProduct, Fin.sum_univ_one]
      simp; norm_num
    rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
  have hC_val : (hM.isHermitian.minEigenvalue⁻¹) ^ 2 * ‖weightedDiagMatrix A lam‖ *
      ‖∑ j, lam j • (b j + (A j).toEuclideanLin c)‖ = 1 := by
    have h1 : ‖weightedDiagMatrix A lam‖ = 1 := by
      rw [hdiagM, ← Matrix.diagonal_one, Matrix.l2_opNorm_diagonal]
      rw [Pi.norm_def]; simp
    have h2 : ‖∑ j, lam j • (b j + (A j).toEuclideanLin c)‖ = 1 := by
      rw [Finset.univ_unique, Finset.sum_singleton, one_smul]
      have hvec : b 0 + (A 0).toEuclideanLin c = WithLp.toLp 2 ![(-1 : ℝ)] := by
        ext i; fin_cases i; simp [A, b, c, Matrix.toEuclideanLin]
      rw [hvec]
      have hsq : ‖(WithLp.toLp 2 ![(-1 : ℝ)] : EuclideanSpace ℝ (Fin 1))‖ ^ 2 = 1 ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
          dotProduct, Fin.sum_univ_one]
        simp
      nlinarith [norm_nonneg (WithLp.toLp 2 ![(-1 : ℝ)] : EuclideanSpace ℝ (Fin 1))]
    rw [hminM, h1, h2]
    norm_num
  refine ⟨hM, hRate, ?_⟩
  rw [hnorm_diff, hC_val]
  norm_num

end Theorem42Counterexamples

end Papers.arxiv_2507_07674

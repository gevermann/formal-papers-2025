module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jemima M. Tabeart, Selime Gürol, John W.
   Pearson, Anthony T. Weaver, "Block Alpha-Circulant Preconditioners for All-at-Once
   Diffusion-Based Covariance Operators", arXiv:2506.03947, https://arxiv.org/abs/2506.03947.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_03947.KroneckerDFT

import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Counterexamples for Source Discrepancies in `arXiv:2506.03947`

Constructs concrete, non-degenerate finite-dimensional counterexamples (satisfying the standing
assumptions of `arXiv:2506.03947`, with even $\ell > 2$, non-scalar SPD $A \in \mathbb{R}^{2
\times 2}$, and $0 < \alpha < \mu_{\min}(A)^\ell$) documenting five mathematical discrepancies in
the compiled preprint `Resubmission.tex`:

1. `erratum_remark1_counterexample`: missing $\mu_{\min}(A) \ge 1$ assumption in Remark 1
   (`Resubmission.tex`, Section 2.1).
2. `erratum_kronecker_dft_swap_counterexample`: swapped unitary factors $U$ and $U^*$ in the
   Kronecker–DFT factorizations of $C_\alpha$, $\mathcal{P}_\alpha$, and $\mathcal{P}_\alpha^{-1}$
   (`eq:palpha`, `eq:Paform`, Section 2.2).
3. `erratum_lemma2_imag_sign_counterexample`: imaginary-part sign of eigenvalues of
   $B_j = A - \lambda_j I_N$ in Lemma 2 (`lem:evals`, Section 3).
4. `erratum_thm4_proof_radicand_identity`: algebraic radicand discrepancy in the proof of
   Theorem 4 (Section 3.2), paired with the repaired identity.
5. `erratum_saddle_lowerHalf_counterexample` and `erratum_saddle_lowerHalf_singular_precond`:
   indefiniteness of $\Phi = \Im(\lambda_j) I_N$, spectral escape outside $[-1, -1/\sqrt{2}] \cup
   [1/\sqrt{2}, 1]$, and singular block-diagonal preconditioner $\mathcal{P}_D$ for lower-half-plane
   roots $\Im(\lambda_j) < 0$ (`eq:saddlesystem`, Section 4).

See `README.md#formalization-notes` for full mathematical context and repaired statements.
-/

namespace Papers.arxiv_2506_03947

open Matrix Polynomial
open scoped Matrix Kronecker

public section

section Helpers

private lemma diagonal_fin2_posDef {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (Matrix.diagonal ![a, b]).PosDef := by
  rw [Matrix.posDef_diagonal_iff]
  intro i
  fin_cases i <;> simpa

private lemma diagonal_fin2_minEigenvalue {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    (diagonal_fin2_posDef ha (lt_of_lt_of_le ha hab)).isHermitian.isSymm.minEigenvalue = a := by
  have hA := diagonal_fin2_posDef ha (lt_of_lt_of_le ha hab)
  apply le_antisymm
  · have hv : (![1, 0] : Fin 2 → ℝ) ≠ 0 := by
      intro h0
      have hval := congrFun h0 0
      simp at hval
    have heig : Matrix.diagonal ![a, b] *ᵥ ![1, 0] = a • ![1, 0] := by
      ext i
      fin_cases i <;> simp [Matrix.mulVec_diagonal]
    exact (hA.isHermitian.isSymm.eigenvalue_mem_Icc_of_mulVec_eq_smul hv heig).1
  · refine hA.isHermitian.isSymm.le_minEigenvalue_of_forall_dotProduct_le fun c ↦ ?_
    simp only [dotProduct, Matrix.mulVec_diagonal, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    nlinarith [sq_nonneg (c 0), sq_nonneg (c 1)]

private lemma mem_spectrum_diagonal_fin2_zero {K : Type*} [Field K] (a b : K) :
    a ∈ spectrum K (Matrix.diagonal ![a, b]) := by
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Matrix.charpoly_diagonal, Polynomial.IsRoot.def,
    Polynomial.eval_prod, Fin.prod_univ_two]
  simp

private lemma mem_spectrum_of_mulVec_eq_smul {m : Type*} [Fintype m] [DecidableEq m]
    {M : Matrix m m ℝ} {lam : ℝ} {v : m → ℝ} (hv : v ≠ 0) (heig : M *ᵥ v = lam • v) :
    lam ∈ spectrum ℝ M := by
  have hker : (lam • (1 : Matrix m m ℝ) - M) *ᵥ v = 0 := by
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, heig, sub_self]
  have hdet0 : (lam • (1 : Matrix m m ℝ) - M).det = 0 :=
    Matrix.exists_mulVec_eq_zero_iff.mp ⟨v, hv, hker⟩
  rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, Matrix.isUnit_iff_isUnit_det,
    isUnit_iff_ne_zero, not_not]
  exact hdet0

private lemma scaledRoot_four_one_one :
    scaledRoot 4 1 ⟨1, by decide⟩ = Complex.I := by
  rw [scaledRoot_def, Real.one_rpow, Complex.ofReal_one, one_mul]
  have harg : (2 : ℂ) * Real.pi * Complex.I * ((1 : ℕ) : ℂ) / ((4 : ℕ) : ℂ) =
      (Real.pi : ℂ) / 2 * Complex.I := by
    push_cast
    ring
  rw [harg, Complex.exp_pi_div_two_mul_I]

private lemma scaledRoot_four_one_three :
    scaledRoot 4 1 ⟨3, by decide⟩ = -Complex.I := by
  rw [scaledRoot_def, Real.one_rpow, Complex.ofReal_one, one_mul]
  have harg : (2 : ℂ) * Real.pi * Complex.I * ((3 : ℕ) : ℂ) / ((4 : ℕ) : ℂ) =
      ((3 * Real.pi / 2 : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have hsplit : (3 * Real.pi / 2 : ℝ) = Real.pi / 2 + Real.pi := by ring
  rw [hsplit, Real.cos_add_pi, Real.sin_add_pi, Real.cos_pi_div_two, Real.sin_pi_div_two]
  simp

private lemma scaledRoot_eight_one_seven :
    scaledRoot 8 1 ⟨7, by decide⟩ =
      ((Real.sqrt 2 / 2 : ℝ) : ℂ) - ((Real.sqrt 2 / 2 : ℝ) : ℂ) * Complex.I := by
  rw [scaledRoot_def, Real.one_rpow, Complex.ofReal_one, one_mul]
  have harg : (2 : ℂ) * Real.pi * Complex.I * ((7 : ℕ) : ℂ) / ((8 : ℕ) : ℂ) =
      ((7 * Real.pi / 4 : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have hsplit : (7 * Real.pi / 4 : ℝ) = 2 * Real.pi - Real.pi / 4 := by ring
  rw [hsplit, Real.cos_two_pi_sub, Real.sin_two_pi_sub, Real.cos_pi_div_four, Real.sin_pi_div_four]
  simp [sub_eq_add_neg]

end Helpers

/-! ### Erratum 1: Eigenvalue clustering bound without $\mu_{\min}(A) \ge 1$ -/

/-- Counterexample showing that $|\lambda - 1| \le \alpha / (1 - \eta)$ fails without the
hypothesis $\mu_{\min}(A) \ge 1$: for $\ell = 4$, $A = \mathrm{diag}(1/2, 1)$, $\eta = 1/2$, and
$\alpha = 1/32 < \mu_{\min}(A)^4$, we have $2 \in \sigma(\mathcal{P}_\alpha^{-1}\mathcal{A})$
and $\alpha / (1 - \eta) = 1/16 < 1 = |2 - 1|$. -/
theorem erratum_remark1_counterexample :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![(1 : ℝ) / 2, 1]
    let η : ℝ := 1 / 2
    let α : ℝ := 1 / 32
    ∃ hA : A.PosDef,
      A 0 0 ≠ A 1 1 ∧
      0 < η ∧ η < 1 ∧ 0 < α ∧ α ≤ η ∧
      α < hA.isHermitian.isSymm.minEigenvalue ^ 4 ∧
      (2 : ℝ) ∈ spectrum ℝ ((blockAlphaPrecond 4 α A)⁻¹ * allAtOnceMatrix 4 A) ∧
      α / (1 - η) < |(2 : ℝ) - 1| := by
  dsimp only
  have hA : (Matrix.diagonal ![(1 : ℝ) / 2, 1]).PosDef :=
    diagonal_fin2_posDef (by norm_num) (by norm_num)
  have hmin : hA.isHermitian.isSymm.minEigenvalue = 1 / 2 :=
    diagonal_fin2_minEigenvalue (by norm_num) (by norm_num)
  refine ⟨hA, ?_, by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_, ?_⟩
  · norm_num
  · rw [hmin]
    norm_num
  · have hα_ne : ∀ j : Fin 2, (1 : ℝ) / 32 ≠ (hA.isHermitian.eigenvalues j) ^ 4 := by
      intro j
      have hge : (1 : ℝ) / 2 ≤ hA.isHermitian.eigenvalues j :=
        le_of_eq_of_le hmin.symm (minEigenvalue_le_eigenvalues hA j)
      have hpow : ((1 : ℝ) / 2) ^ 4 ≤ (hA.isHermitian.eigenvalues j) ^ 4 :=
        pow_le_pow_left₀ (by norm_num) hge 4
      linarith [show ((1 : ℝ) / 2) ^ 4 = 1 / 16 by norm_num]
    have hmemA : (1 : ℝ) / 2 ∈ spectrum ℝ (Matrix.diagonal ![(1 : ℝ) / 2, 1]) :=
      mem_spectrum_diagonal_fin2_zero _ _
    rw [hA.isHermitian.spectrum_real_eq_range_eigenvalues] at hmemA
    obtain ⟨j₀, hj₀⟩ := hmemA
    rw [spectrum_precond_mul_allAtOnce (by decide : 0 < 4) (by norm_num) hA hα_ne]
    right
    refine ⟨j₀, ?_⟩
    rw [hj₀]
    norm_num
  · norm_num

/-! ### Erratum 2: Swapped $U$ and $U^*$ in the Kronecker–DFT decompositions -/

/-- Counterexample showing that swapping $U$ and $U^*$ in the Kronecker–DFT factorizations of
$C_\alpha$, $\mathcal{P}_\alpha$, and $\mathcal{P}_\alpha^{-1}$ yields false matrix identities
already for $\ell = 4$, $A = \mathrm{diag}(2, 3)$, and $\alpha = 1$. -/
theorem erratum_kronecker_dft_swap_counterexample :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![(2 : ℝ), 3]
    ∃ hA : A.PosDef,
      A 0 0 ≠ A 1 1 ∧
      1 < hA.isHermitian.isSymm.minEigenvalue ∧
      (1 : ℝ) < hA.isHermitian.isSymm.minEigenvalue ^ 4 ∧
      (alphaCirculant 4 1).map Complex.ofReal ≠
        (gammaScaling 4 1)⁻¹ * fourierMatrix 4 * scaledRootDiag 4 1 *
          (fourierMatrix 4)ᴴ * gammaScaling 4 1 ∧
      (blockAlphaPrecond 4 1 A).map Complex.ofReal ≠
        (((gammaScaling 4 1)⁻¹ * fourierMatrix 4) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) *
          ((1 : Matrix (Fin 4) (Fin 4) ℂ) ⊗ₖ A.map Complex.ofReal -
            scaledRootDiag 4 1 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) *
          (((fourierMatrix 4)ᴴ * gammaScaling 4 1) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) ∧
      ((blockAlphaPrecond 4 1 A)⁻¹).map Complex.ofReal ≠
        (((gammaScaling 4 1)⁻¹ * fourierMatrix 4) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) *
          ((1 : Matrix (Fin 4) (Fin 4) ℂ) ⊗ₖ A.map Complex.ofReal -
            scaledRootDiag 4 1 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ))⁻¹ *
          (((fourierMatrix 4)ᴴ * gammaScaling 4 1) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) := by
  dsimp only
  set A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![(2 : ℝ), 3]
  have hA : A.PosDef := diagonal_fin2_posDef (by norm_num) (by norm_num)
  have hmin : hA.isHermitian.isSymm.minEigenvalue = 2 :=
    diagonal_fin2_minEigenvalue (by norm_num) (by norm_num)
  have hG1 : gammaScaling 4 1 = 1 := by
    ext r c
    rw [gammaScaling_apply, Matrix.one_apply]
    by_cases h : r = c <;> simp [h]
  have hG1_inv : (gammaScaling 4 1)⁻¹ = 1 :=
    Matrix.inv_eq_right_inv (by rw [hG1, Matrix.mul_one])
  have hU_symm : (fourierMatrix 4)ᵀ = fourierMatrix 4 := by
    ext r c
    simp only [Matrix.transpose_apply, fourierMatrix_apply, Nat.mul_comm]
  have hUstar_symm : ((fourierMatrix 4)ᴴ)ᵀ = (fourierMatrix 4)ᴴ := by
    ext r c
    simp only [Matrix.transpose_apply, Matrix.conjTranspose_apply, fourierMatrix_apply,
      Nat.mul_comm]
  have hC_trans :
      (gammaScaling 4 1)⁻¹ * fourierMatrix 4 * scaledRootDiag 4 1 *
          (fourierMatrix 4)ᴴ * gammaScaling 4 1 =
        ((alphaCirculant 4 1).map Complex.ofReal)ᵀ := by
    have hconj := alphaCirculant_eq_conj (by decide : 0 < 4) zero_lt_one
    rw [hG1_inv, hG1, Matrix.one_mul, Matrix.mul_one] at hconj ⊢
    rw [hconj, Matrix.transpose_mul, Matrix.transpose_mul, hU_symm, hUstar_symm,
      scaledRootDiag_def, Matrix.diagonal_transpose, Matrix.mul_assoc]
  have hC_ne : (alphaCirculant 4 1).map Complex.ofReal ≠
      (gammaScaling 4 1)⁻¹ * fourierMatrix 4 * scaledRootDiag 4 1 *
        (fourierMatrix 4)ᴴ * gammaScaling 4 1 := by
    rw [hC_trans]
    intro heq
    have hent := congrFun (congrFun heq ⟨1, by decide⟩) ⟨0, by decide⟩
    simp [Matrix.transpose_apply] at hent
  have hP_ne : (blockAlphaPrecond 4 1 A).map Complex.ofReal ≠
      (((gammaScaling 4 1)⁻¹ * fourierMatrix 4) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) *
        ((1 : Matrix (Fin 4) (Fin 4) ℂ) ⊗ₖ A.map Complex.ofReal -
          scaledRootDiag 4 1 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) *
        (((fourierMatrix 4)ᴴ * gammaScaling 4 1) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) := by
    have hUUstar : fourierMatrix 4 * (fourierMatrix 4)ᴴ = 1 :=
      fourierMatrix_mul_conjTranspose (by decide : 0 < 4)
    have hrhs :
        (((gammaScaling 4 1)⁻¹ * fourierMatrix 4) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) *
            ((1 : Matrix (Fin 4) (Fin 4) ℂ) ⊗ₖ A.map Complex.ofReal -
              scaledRootDiag 4 1 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) *
            (((fourierMatrix 4)ᴴ * gammaScaling 4 1) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) =
          (1 : Matrix (Fin 4) (Fin 4) ℂ) ⊗ₖ A.map Complex.ofReal -
            ((alphaCirculant 4 1).map Complex.ofReal)ᵀ ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
      rw [hG1_inv, hG1, Matrix.one_mul, Matrix.mul_one, Matrix.mul_sub, Matrix.sub_mul,
        ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
        ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
      simp only [Matrix.mul_one, Matrix.one_mul, hUUstar]
      have hC_trans' : fourierMatrix 4 * scaledRootDiag 4 1 * (fourierMatrix 4)ᴴ =
          ((alphaCirculant 4 1).map Complex.ofReal)ᵀ := by
        simpa [hG1_inv, hG1] using hC_trans
      rw [hC_trans']
    rw [hrhs]
    intro heq
    have hent := congrFun (congrFun heq (⟨1, by decide⟩, 0)) (⟨0, by decide⟩, 0)
    simp [Matrix.transpose_apply] at hent
  refine ⟨hA, by simp [A], by linarith, ?_, hC_ne, hP_ne, ?_⟩
  · rw [hmin]
    norm_num
  · intro hinv_eq
    have hα_ne : ∀ j : Fin 2, (1 : ℝ) ≠ (hA.isHermitian.eigenvalues j) ^ 4 := by
      intro j
      have hge : (2 : ℝ) ≤ hA.isHermitian.eigenvalues j := by
        rw [← hmin]
        exact minEigenvalue_le_eigenvalues hA j
      have hpow : (2 : ℝ) ^ 4 ≤ (hA.isHermitian.eigenvalues j) ^ 4 :=
        pow_le_pow_left₀ (by norm_num) hge 4
      linarith [show (2 : ℝ) ^ 4 = 16 by norm_num]
    let φ : Matrix (Fin 4 × Fin 2) (Fin 4 × Fin 2) ℝ →+*
        Matrix (Fin 4 × Fin 2) (Fin 4 × Fin 2) ℂ :=
      RingHom.mapMatrix Complex.ofRealHom
    have hφ_eq : ∀ M : Matrix (Fin 4 × Fin 2) (Fin 4 × Fin 2) ℝ,
        φ M = M.map Complex.ofReal := fun M ↦ by
      ext ij kl
      simp [φ, Complex.ofRealHom_eq_coe]
    have hPunit : IsUnit ((blockAlphaPrecond 4 1 A).map Complex.ofReal) := by
      rw [← hφ_eq]
      exact (blockAlphaPrecond_isUnit (by decide : 0 < 4) zero_lt_one hA hα_ne).map φ.toMonoidHom
    have hPdet : IsUnit ((blockAlphaPrecond 4 1 A).map Complex.ofReal).det :=
      (isUnit_iff_isUnit_det _).mp hPunit
    have hmap_inv : ((blockAlphaPrecond 4 1 A)⁻¹).map Complex.ofReal =
        ((blockAlphaPrecond 4 1 A).map Complex.ofReal)⁻¹ := by
      symm
      apply Matrix.inv_eq_right_inv
      rw [← hφ_eq, ← hφ_eq, ← map_mul,
        mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp
          (blockAlphaPrecond_isUnit (by decide : 0 < 4) zero_lt_one hA hα_ne)),
        map_one]
    set S1 : Matrix (Fin 4 × Fin 2) (Fin 4 × Fin 2) ℂ :=
      ((gammaScaling 4 1)⁻¹ * fourierMatrix 4) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)
    set S2 : Matrix (Fin 4 × Fin 2) (Fin 4 × Fin 2) ℂ :=
      ((fourierMatrix 4)ᴴ * gammaScaling 4 1) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)
    set B : Matrix (Fin 4 × Fin 2) (Fin 4 × Fin 2) ℂ :=
      (1 : Matrix (Fin 4) (Fin 4) ℂ) ⊗ₖ A.map Complex.ofReal -
        scaledRootDiag 4 1 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)
    have hS1S2 : S1 * S2 = 1 := by
      dsimp only [S1, S2]
      rw [hG1_inv, hG1, Matrix.one_mul, Matrix.mul_one, ← Matrix.mul_kronecker_mul,
        fourierMatrix_mul_conjTranspose (by decide : 0 < 4), Matrix.mul_one,
        Matrix.one_kronecker_one]
    have hS2S1 : S2 * S1 = 1 := by
      dsimp only [S1, S2]
      rw [hG1_inv, hG1, Matrix.one_mul, Matrix.mul_one, ← Matrix.mul_kronecker_mul,
        fourierMatrix_conjTranspose_mul_self (by decide : 0 < 4), Matrix.mul_one,
        Matrix.one_kronecker_one]
    have hBunit : IsUnit B := by
      have hdecomp := blockAlphaPrecond_kronecker_decomp (by decide : 0 < 4) zero_lt_one A
      have hBeq : B = S1 * (blockAlphaPrecond 4 1 A).map Complex.ofReal * S2 := by
        have hdecomp' : (blockAlphaPrecond 4 1 A).map Complex.ofReal = S2 * B * S1 := by
          simpa [S1, S2, B, hG1, hG1_inv] using hdecomp
        rw [hdecomp']
        calc
          B = 1 * B * 1 := by rw [Matrix.one_mul, Matrix.mul_one]
          _ = (S1 * S2) * B * (S1 * S2) := by rw [hS1S2]
          _ = S1 * (S2 * B * S1) * S2 := by simp only [Matrix.mul_assoc]
      have hS1u : IsUnit S1 := ⟨⟨S1, S2, hS1S2, hS2S1⟩, rfl⟩
      have hS2u : IsUnit S2 := ⟨⟨S2, S1, hS2S1, hS1S2⟩, rfl⟩
      exact hBeq ▸ (hS1u.mul hPunit).mul hS2u
    have hBdet : IsUnit B.det := (isUnit_iff_isUnit_det B).mp hBunit
    have hP_inv_inv : (((blockAlphaPrecond 4 1 A).map Complex.ofReal)⁻¹)⁻¹ =
        (blockAlphaPrecond 4 1 A).map Complex.ofReal :=
      Matrix.inv_eq_right_inv (nonsing_inv_mul _ hPdet)
    have hRHS_inv : (S1 * B⁻¹ * S2)⁻¹ = S1 * B * S2 := by
      apply Matrix.inv_eq_right_inv
      calc
        (S1 * B⁻¹ * S2) * (S1 * B * S2)
          = S1 * B⁻¹ * (S2 * S1) * B * S2 := by simp only [Matrix.mul_assoc]
        _ = S1 * (B⁻¹ * B) * S2 := by rw [hS2S1, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = S1 * S2 := by rw [nonsing_inv_mul B hBdet, Matrix.mul_one]
        _ = 1 := hS1S2
    have hP_eq : (blockAlphaPrecond 4 1 A).map Complex.ofReal = S1 * B * S2 := by
      rw [← hP_inv_inv, ← hmap_inv, hinv_eq, hRHS_inv]
    exact hP_ne hP_eq

/-! ### Erratum 3: Imaginary-part sign of eigenvalues of $B_j = A - \lambda_j I_N$ -/

/-- Counterexample showing that the eigenvalues of $B_j = A - \lambda_j I_N$ have imaginary part
$-\Im(\lambda_j)$ rather than $+\Im(\lambda_j)$: for $\ell = 4$, $A = \mathrm{diag}(2, 3)$,
$\alpha = 1$, and $j = 1$ ($\lambda_1 = i$), we have $2 - i \in \sigma(B_1)$ with imaginary part
$-1 \ne 1 = \Im(\lambda_1)$. -/
theorem erratum_lemma2_imag_sign_counterexample :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![(2 : ℝ), 3]
    let j : Fin 4 := ⟨1, by decide⟩
    ∃ hA : A.PosDef,
      A 0 0 ≠ A 1 1 ∧
      (1 : ℝ) < hA.isHermitian.isSymm.minEigenvalue ^ 4 ∧
      (scaledRoot 4 1 j).im = 1 ∧
      ((2 : ℂ) - Complex.I) ∈ spectrum ℂ (shiftedBlock 4 1 A j) ∧
      ((2 : ℂ) - Complex.I).im = -1 ∧
      ((2 : ℂ) - Complex.I).im ≠ (scaledRoot 4 1 j).im := by
  dsimp only
  set A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![(2 : ℝ), 3]
  have hA : A.PosDef := diagonal_fin2_posDef (by norm_num) (by norm_num)
  have hmin : hA.isHermitian.isSymm.minEigenvalue = 2 :=
    diagonal_fin2_minEigenvalue (by norm_num) (by norm_num)
  have hlam : scaledRoot 4 1 ⟨1, by decide⟩ = Complex.I := scaledRoot_four_one_one
  have hB : shiftedBlock 4 1 A ⟨1, by decide⟩ =
      Matrix.diagonal ![(2 : ℂ) - Complex.I, (3 : ℂ) - Complex.I] := by
    ext p q
    rw [shiftedBlock_apply, hlam]
    fin_cases p <;> fin_cases q <;> simp [A]
  refine ⟨hA, by simp [A], ?_, ?_, ?_, by simp, ?_⟩
  · rw [hmin]
    norm_num
  · rw [hlam]
    simp
  · rw [hB]
    exact mem_spectrum_diagonal_fin2_zero _ _
  · rw [hlam]
    norm_num

/-! ### Erratum 4: Radicand algebraic discrepancy in the proof of Theorem 4 -/

/-- Exact repaired radicand identity together with a genuine shifted-block witness
($\ell = 4$, $A = \mathrm{diag}(2, 3)$, $\alpha = 1$, $j = 1$, where $x = 5 - 2i$ has
$\Re(x) = 5 > 1$ and $\Im(x) = -2 \ne 0$) showing that the printed radicand strictly exceeds the
true one ($800 < 1184$). -/
theorem erratum_thm4_proof_radicand_identity :
    (∀ a b : ℝ,
      (a ^ 2 - b ^ 2 - 1) ^ 2 + 4 * a ^ 2 * b ^ 2 = (a ^ 2 + b ^ 2 - 1) ^ 2 + 4 * b ^ 2) ∧
    let x : ℂ := complexChebRatio 2 3 (scaledRoot 4 1 ⟨1, by decide⟩)
    x.re = 5 ∧ x.im = -2 ∧
      (x.re ^ 2 - x.im ^ 2 - 1) ^ 2 + 4 * x.re ^ 2 * x.im ^ 2 <
        (x.re ^ 2 + x.im ^ 2 - 1) ^ 2 + 4 * x.re ^ 2 * x.im ^ 2 := by
  refine ⟨fun a b ↦ by ring, ?_⟩
  dsimp only
  have hx : complexChebRatio 2 3 (scaledRoot 4 1 ⟨1, by decide⟩) = 5 - 2 * Complex.I := by
    rw [complexChebRatio_def, scaledRoot_four_one_one]
    push_cast
    rw [show (3 : ℂ) - 2 = 1 by norm_num, div_one]
    ring
  rw [hx]
  refine ⟨by simp, by simp, ?_⟩
  norm_num

/-! ### Erratum 5: Lower-half-plane roots in the real saddle-point preconditioner -/

/-- Counterexample showing that for a lower-half-plane root ($\ell = 4$, $A = \mathrm{diag}(2, 3)$,
$\alpha = 1$, $j = 3$, $\lambda_3 = -i$), $\Phi = \Im(\lambda_3) I_2 = -I_2$ is not positive
definite and $\sqrt{5} \in \sigma(\mathcal{P}_D^{-1}\mathcal{S})$ lies outside
$[-1, -1/\sqrt{2}] \cup [1/\sqrt{2}, 1]$. -/
theorem erratum_saddle_lowerHalf_counterexample :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![(2 : ℝ), 3]
    let j : Fin 4 := ⟨3, by decide⟩
    let Φ : Matrix (Fin 2) (Fin 2) ℝ := (scaledRoot 4 1 j).im • (1 : Matrix (Fin 2) (Fin 2) ℝ)
    let Ψ : Matrix (Fin 2) (Fin 2) ℝ := A - (scaledRoot 4 1 j).re • (1 : Matrix (Fin 2) (Fin 2) ℝ)
    ∃ hA : A.PosDef,
      A 0 0 ≠ A 1 1 ∧
      1 < hA.isHermitian.isSymm.minEigenvalue ∧
      (1 : ℝ) < hA.isHermitian.isSymm.minEigenvalue ^ 4 ∧
      (scaledRoot 4 1 j).im = -1 ∧
      ¬ Φ.PosDef ∧
      Ψ.PosDef ∧
      Real.sqrt 5 ∈ spectrum ℝ ((saddlePrecond Φ Ψ)⁻¹ * saddleSystem Φ Ψ) ∧
      Real.sqrt 5 ∉
        Set.Icc (-1 : ℝ) (-(1 / Real.sqrt 2)) ∪ Set.Icc (1 / Real.sqrt 2) 1 := by
  dsimp only
  set A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![(2 : ℝ), 3]
  have hA : A.PosDef := diagonal_fin2_posDef (by norm_num) (by norm_num)
  have hmin : hA.isHermitian.isSymm.minEigenvalue = 2 :=
    diagonal_fin2_minEigenvalue (by norm_num) (by norm_num)
  have hlam : scaledRoot 4 1 ⟨3, by decide⟩ = -Complex.I := scaledRoot_four_one_three
  have hre : (scaledRoot 4 1 ⟨3, by decide⟩).re = 0 := by rw [hlam]; simp
  have him : (scaledRoot 4 1 ⟨3, by decide⟩).im = -1 := by rw [hlam]; simp
  set Φ : Matrix (Fin 2) (Fin 2) ℝ :=
    (scaledRoot 4 1 ⟨3, by decide⟩).im • (1 : Matrix (Fin 2) (Fin 2) ℝ)
  set Ψ : Matrix (Fin 2) (Fin 2) ℝ :=
    A - (scaledRoot 4 1 ⟨3, by decide⟩).re • (1 : Matrix (Fin 2) (Fin 2) ℝ)
  have hΦ_eq : Φ = Matrix.diagonal ![(-1 : ℝ), -1] := by
    dsimp only [Φ]
    rw [him]
    ext p q
    fin_cases p <;> fin_cases q <;> simp
  have hΨ_eq : Ψ = A := by
    dsimp only [Ψ]
    rw [hre]
    simp
  have hnotΦ : ¬ Φ.PosDef := by
    rw [hΦ_eq, Matrix.posDef_diagonal_iff]
    intro hpos
    have h0 := hpos 0
    norm_num at h0
  have hΨ : Ψ.PosDef := hΨ_eq ▸ hA
  let Pinv : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ :=
    Matrix.fromBlocks (Matrix.diagonal ![(1 : ℝ), 1 / 2]) 0 0 (Matrix.diagonal ![(1 : ℝ), 1 / 2])
  have hPinv : (saddlePrecond Φ Ψ)⁻¹ = Pinv := by
    apply Matrix.inv_eq_right_inv
    have hΦΨ : Φ + Ψ = Matrix.diagonal ![(1 : ℝ), 2] := by
      rw [hΦ_eq, hΨ_eq]
      dsimp only [A]
      rw [Matrix.diagonal_add]
      congr 1
      ext i
      fin_cases i <;> norm_num
    have hmul_diag : Matrix.diagonal ![(1 : ℝ), 2] * Matrix.diagonal ![(1 : ℝ), 1 / 2] = 1 := by
      rw [Matrix.diagonal_mul_diagonal]
      ext i j
      fin_cases i <;> fin_cases j <;> norm_num
    rw [saddlePrecond_def, hΦΨ]
    dsimp only [Pinv]
    simp only [Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
      hmul_diag, Matrix.fromBlocks_one]
  let v : Fin 2 ⊕ Fin 2 → ℝ := Sum.elim ![2, 0] ![1 + Real.sqrt 5, 0]
  have hv_ne : v ≠ 0 := by
    intro h0
    have hval := congrFun h0 (Sum.inl 0)
    norm_num [v] at hval
  have heig : ((saddlePrecond Φ Ψ)⁻¹ * saddleSystem Φ Ψ) *ᵥ v = Real.sqrt 5 • v := by
    rw [hPinv]
    have hsq5 : Real.sqrt 5 * Real.sqrt 5 = 5 := Real.mul_self_sqrt (by norm_num)
    ext i
    rcases i with i | i <;> fin_cases i
    · simp only [Pinv, saddleSystem_def, hΦ_eq, hΨ_eq, A, v, Matrix.fromBlocks_multiply,
        Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two, Pi.smul_apply,
        smul_eq_mul, Sum.elim_inl, Sum.elim_inr, Matrix.fromBlocks_apply₁₁,
        Matrix.fromBlocks_apply₁₂, Matrix.zero_mul, add_zero, zero_add,
        Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      norm_num
      ring
    · simp [Pinv, saddleSystem_def, hΦ_eq, hΨ_eq, A, v, Matrix.mulVec, dotProduct,
        Fintype.sum_sum_type, Fin.sum_univ_two]
    · simp only [Pinv, saddleSystem_def, hΦ_eq, hΨ_eq, A, v, Matrix.fromBlocks_multiply,
        Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two, Pi.smul_apply,
        smul_eq_mul, Sum.elim_inl, Sum.elim_inr, Matrix.fromBlocks_apply₂₁,
        Matrix.fromBlocks_apply₂₂, Matrix.zero_mul, add_zero, zero_add,
        Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      norm_num
      nlinarith [hsq5]
    · simp [Pinv, saddleSystem_def, hΦ_eq, hΨ_eq, A, v, Matrix.mulVec, dotProduct,
        Fintype.sum_sum_type, Fin.sum_univ_two]
  have hspec : Real.sqrt 5 ∈ spectrum ℝ ((saddlePrecond Φ Ψ)⁻¹ * saddleSystem Φ Ψ) :=
    mem_spectrum_of_mulVec_eq_smul hv_ne heig
  have hgt1 : (1 : ℝ) < Real.sqrt 5 := by
    have h1 : Real.sqrt 1 < Real.sqrt 5 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    simpa using h1
  have hnotmem : Real.sqrt 5 ∉
      Set.Icc (-1 : ℝ) (-(1 / Real.sqrt 2)) ∪ Set.Icc (1 / Real.sqrt 2) 1 := by
    rintro (⟨_, hhi⟩ | ⟨_, hhi⟩)
    · have hpos : (0 : ℝ) < 1 / Real.sqrt 2 := div_pos zero_lt_one (Real.sqrt_pos.mpr (by norm_num))
      linarith
    · linarith
  refine ⟨hA, by simp [A], by linarith, ?_, him, hnotΦ, hΨ, hspec, hnotmem⟩
  rw [hmin]
  norm_num

/-- Counterexample showing that for a lower-half-plane root with $\Re(\lambda_j) - \Im(\lambda_j) =
\mu_{\min}(A)$ ($\ell = 8$, $A = \mathrm{diag}(\sqrt{2}, 2)$, $\alpha = 1$, $j = 7$,
$\lambda_7 = \frac{\sqrt{2}}{2} - i\frac{\sqrt{2}}{2}$), the block-diagonal preconditioner
$\mathcal{P}_D = \mathrm{blkdiag}(\Phi + \Psi, \Phi + \Psi)$ is singular. -/
theorem erratum_saddle_lowerHalf_singular_precond :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![Real.sqrt 2, 2]
    let j : Fin 8 := ⟨7, by decide⟩
    let Φ : Matrix (Fin 2) (Fin 2) ℝ := (scaledRoot 8 1 j).im • (1 : Matrix (Fin 2) (Fin 2) ℝ)
    let Ψ : Matrix (Fin 2) (Fin 2) ℝ := A - (scaledRoot 8 1 j).re • (1 : Matrix (Fin 2) (Fin 2) ℝ)
    ∃ hA : A.PosDef,
      A 0 0 ≠ A 1 1 ∧
      1 < hA.isHermitian.isSymm.minEigenvalue ∧
      (1 : ℝ) < hA.isHermitian.isSymm.minEigenvalue ^ 8 ∧
      ¬ Φ.PosDef ∧
      Ψ.PosDef ∧
      ¬ IsUnit (saddlePrecond Φ Ψ) := by
  dsimp only
  set A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![Real.sqrt 2, 2]
  have hsq2_pos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsq2_gt1 : (1 : ℝ) < Real.sqrt 2 := by
    have h1 : Real.sqrt 1 < Real.sqrt 2 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    simpa using h1
  have hsq2_lt2 : Real.sqrt 2 < 2 := by
    have h4 : Real.sqrt 2 < Real.sqrt 4 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have hsqrt4 : Real.sqrt 4 = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    linarith
  have hA : A.PosDef := diagonal_fin2_posDef hsq2_pos (by norm_num)
  have hmin : hA.isHermitian.isSymm.minEigenvalue = Real.sqrt 2 :=
    diagonal_fin2_minEigenvalue hsq2_pos hsq2_lt2.le
  have hlam := scaledRoot_eight_one_seven
  have hre : (scaledRoot 8 1 ⟨7, by decide⟩).re = Real.sqrt 2 / 2 := by rw [hlam]; simp
  have him : (scaledRoot 8 1 ⟨7, by decide⟩).im = -(Real.sqrt 2 / 2) := by rw [hlam]; simp
  set Φ : Matrix (Fin 2) (Fin 2) ℝ :=
    (scaledRoot 8 1 ⟨7, by decide⟩).im • (1 : Matrix (Fin 2) (Fin 2) ℝ)
  set Ψ : Matrix (Fin 2) (Fin 2) ℝ :=
    A - (scaledRoot 8 1 ⟨7, by decide⟩).re • (1 : Matrix (Fin 2) (Fin 2) ℝ)
  have hΦ_eq : Φ = Matrix.diagonal ![-(Real.sqrt 2 / 2), -(Real.sqrt 2 / 2)] := by
    dsimp only [Φ]
    rw [him]
    ext p q
    fin_cases p <;> fin_cases q <;> simp
  have hΨ_eq : Ψ = Matrix.diagonal ![Real.sqrt 2 / 2, 2 - Real.sqrt 2 / 2] := by
    dsimp only [Ψ]
    rw [hre]
    ext p q
    fin_cases p <;> fin_cases q <;> simp [A]
    ring
  have hnotΦ : ¬ Φ.PosDef := by
    rw [hΦ_eq, Matrix.posDef_diagonal_iff]
    intro hpos
    have h0 := hpos 0
    simp only [Matrix.cons_val_zero] at h0
    linarith
  have hΨ : Ψ.PosDef := by
    rw [hΨ_eq]
    exact diagonal_fin2_posDef (by linarith) (by linarith)
  have hnotUnit : ¬ IsUnit (saddlePrecond Φ Ψ) := by
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not]
    refine Matrix.exists_mulVec_eq_zero_iff.mp ⟨Sum.elim ![1, 0] ![0, 0], ?_, ?_⟩
    · intro h0
      have hval := congrFun h0 (Sum.inl 0)
      simp at hval
    · ext i
      rcases i with i | i <;> fin_cases i <;>
        simp [saddlePrecond_def, hΦ_eq, hΨ_eq, Matrix.mulVec, dotProduct,
          Fintype.sum_sum_type, Fin.sum_univ_two]
  refine ⟨hA, ?_, by linarith, ?_, hnotΦ, hΨ, hnotUnit⟩
  · simp [A, hsq2_lt2.ne]
  · rw [hmin]
    exact one_lt_pow₀ hsq2_gt1 (by decide)

end

end Papers.arxiv_2506_03947

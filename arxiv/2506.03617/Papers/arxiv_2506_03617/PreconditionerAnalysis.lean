module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shubin Fu, Qing Huo Liu, Qiwei Zhan,
   Eric T. Chung, Changqing Ye, "MatExPre: A matrix exponential preconditioner for the
   high-frequency Helmholtz equation", arXiv:2506.03617,
   https://arxiv.org/abs/2506.03617. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See
   Papers/arxiv_2506_03617/README.md.
-/
public import PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.GMRES
public import PaperLib.NumericalAnalysis.TimeIntegration.ExponentialIntegrator.PhiSeries
public import Mathlib.Analysis.Matrix.PosDef

import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm

/-!
# Preconditioner Analysis: GMRES Residual Bounds, Complex Shifts, and Algorithm 1

This module formalizes the preconditioning convergence analysis for the matrix exponential
Helmholtz preconditioner (`MatExPre`):

1. **GMRES residual bounds for the fixed-point system** $(I - \exp(i t A)) v = b$
   (`eq:fixed-point`, `eq:gmres-residual`, lines 396--412):
   spectral conjugation of `fixedPointMatrix`, invertibility under strictly positive imaginary
   part of eigenvalues, the Bauer--Fike residual polynomial bound in pointwise, infimum, and
   relative-residual forms, and the exponential contraction bound obtained from
   $p(z) = (1 - z)^n \in \mathcal{P}_n^{(1)}(\mathbb{C})$.
2. **Complex-shifted Helmholtz operator** $A_s = A + i \omega^2 s D$
   (lines 416--425 and `\label{subsubsec:effect-of-shift}`, lines 658--659):
   quadratic-form imaginary-part enhancement $\omega^2 s d_{\min} \le \mathrm{Im}(\mu)$ on
   eigenpairs, coercivity for real diagonal matrices and general symmetric/Hermitian
   positive-definite matrices $D$ via spectral decomposition, identity-shift eigenpair
   equivalence, and high-frequency scaling $t = c_t / \omega^2$, $s = c_s / \omega$ yielding
   $|\exp(i t \mu_s)| \le \exp(-(c_t c_s) / \omega) = 1 - \mathcal{O}(\omega^{-1})$.
3. **Algebraic properties of the inner-GMRES preconditioner step** (`\label{alg:preconditioner}`,
   lines 438--453):
   exact preconditioning operator `algPrecondExact` recovering $A_s^{-1}$ up to $-i t$ and
   solving the preconditioned system up to the nonzero scalar factor $i / t$, finite termination
   of `algPrecondGMRES` in at most $|\iota|$ steps, forward error propagation from the inner
   relative residual tolerance $\mathtt{fprtol}$, and the stopping-step preconditioner
   `algPrecond` via `algPrecondStopIter`.

## Main declarations

- `Papers.arxiv_2506_03617.fixedPointMatrix`,
  `Papers.arxiv_2506_03617.fixedPointMatrix_eq_conj_diagonal`,
  `Papers.arxiv_2506_03617.isUnit_fixedPointMatrix_of_im_pos`,
  `Papers.arxiv_2506_03617.norm_sub_gmresIterate_fixedPointMatrix_le`,
  `Papers.arxiv_2506_03617.norm_sub_gmresIterate_fixedPointMatrix_le_sInf`,
  `Papers.arxiv_2506_03617.div_norm_sub_gmresIterate_fixedPointMatrix_le_sInf`,
  `Papers.arxiv_2506_03617.one_sub_X_pow_mem_residualPolySet`,
  `Papers.arxiv_2506_03617.norm_sub_gmresIterate_fixedPointMatrix_le_exp`.
- `Papers.arxiv_2506_03617.shiftedOperator`,
  `Papers.arxiv_2506_03617.im_eigenvalue_shiftedOperator_ge`,
  `Papers.arxiv_2506_03617.im_eigenvalue_shiftedOperator_pos`,
  `Papers.arxiv_2506_03617.re_inner_diagonal_ge`,
  `Papers.arxiv_2506_03617.re_inner_posDef_ge`,
  `Papers.arxiv_2506_03617.im_eigenvalue_shiftedOperator_pos_of_posDef`,
  `Papers.arxiv_2506_03617.re_inner_isHermitian_ge`,
  `Papers.arxiv_2506_03617.im_eigenvalue_shiftedOperator_pos_of_isHermitian`,
  `Papers.arxiv_2506_03617.mulVec_shiftedOperator_one_iff`,
  `Papers.arxiv_2506_03617.norm_exp_shifted_eigenvalue_le`,
  `Papers.arxiv_2506_03617.norm_exp_shifted_eigenvalue_lt_one`,
  `Papers.arxiv_2506_03617.one_sub_norm_exp_shifted_eigenvalue_ge`,
  `Papers.arxiv_2506_03617.one_sub_norm_exp_shifted_eigenvalue_ge_half`,
  `Papers.arxiv_2506_03617.one_sub_exp_neg_div_le`,
  `Papers.arxiv_2506_03617.norm_exp_shiftedOperator_eigenvalue_le`,
  `Papers.arxiv_2506_03617.one_sub_norm_exp_shiftedOperator_eigenvalue_ge`,
  `Papers.arxiv_2506_03617.one_sub_norm_exp_shiftedOperator_eigenvalue_ge_of_posDef`.
- `Papers.arxiv_2506_03617.algPrecondExact`,
  `Papers.arxiv_2506_03617.algPrecondGMRES`,
  `Papers.arxiv_2506_03617.smul_algPrecondExact_eq_inv`,
  `Papers.arxiv_2506_03617.algPrecondExact_eq_smul_inv`,
  `Papers.arxiv_2506_03617.mulVec_algPrecondExact`,
  `Papers.arxiv_2506_03617.algPrecondGMRES_eq_algPrecondExact_of_card_le`,
  `Papers.arxiv_2506_03617.norm_algPrecondGMRES_sub_algPrecondExact_le`,
  `Papers.arxiv_2506_03617.algPrecondStopIter`,
  `Papers.arxiv_2506_03617.algPrecond`,
  `Papers.arxiv_2506_03617.algPrecondStopIter_le_card`,
  `Papers.arxiv_2506_03617.norm_sub_algPrecond_le`,
  `Papers.arxiv_2506_03617.norm_algPrecond_sub_algPrecondExact_le`,
  `Papers.arxiv_2506_03617.algPrecond_zero_tol`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2506_03617

open scoped Matrix InnerProductSpace Matrix.Norms.L2Operator

/-! ### 1. Fixed-Point System Matrix and GMRES Residual Bounds -/

section FixedPointGMRES

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma isUnit_diagonal_iff {d : ι → ℂ} :
    IsUnit (Matrix.diagonal d) ↔ ∀ k : ι, d k ≠ 0 := by
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_diagonal, isUnit_iff_ne_zero,
    Finset.prod_ne_zero_iff]
  simp

private lemma isUnit_conj_iff {X B : Matrix ι ι ℂ} (hX : IsUnit X) :
    IsUnit (X * B * X⁻¹) ↔ IsUnit B := by
  have hdetX : IsUnit X.det := X.isUnit_iff_isUnit_det.mp hX
  have hdet : (X * B * X⁻¹).det = B.det := by
    calc (X * B * X⁻¹).det
        = X.det * B.det * (X⁻¹).det := by rw [Matrix.det_mul, Matrix.det_mul]
      _ = B.det * (X.det * (X⁻¹).det) := by ring
      _ = B.det * (X * X⁻¹).det := by rw [← Matrix.det_mul]
      _ = B.det := by rw [Matrix.mul_nonsing_inv X hdetX, Matrix.det_one, mul_one]
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.isUnit_iff_isUnit_det, hdet]

private lemma norm_exp_I_mul_ofReal_mul (t : ℝ) (z : ℂ) :
    ‖Complex.exp (Complex.I * (t : ℂ) * z)‖ = Real.exp (-t * z.im) := by
  rw [Complex.norm_exp]
  congr 1
  simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
    Complex.ofReal_im]
  ring

/-- Fixed-point iteration system matrix $I - \exp(i t A)$ for $(I - \exp(i t A)) v = b$. -/
@[expose] noncomputable def fixedPointMatrix (A : Matrix ι ι ℂ) (t : ℝ) : Matrix ι ι ℂ :=
  1 - NormedSpace.exp ((Complex.I * (t : ℂ)) • A)

/-- Definitional unfolding of `fixedPointMatrix`. -/
theorem fixedPointMatrix_def (A : Matrix ι ι ℂ) (t : ℝ) :
    fixedPointMatrix A t = 1 - NormedSpace.exp ((Complex.I * (t : ℂ)) • A) :=
  rfl

@[simp, grind =]
theorem fixedPointMatrix_zero (A : Matrix ι ι ℂ) : fixedPointMatrix A 0 = 0 := by
  simp [fixedPointMatrix_def]

/-- Spectral conjugation of `fixedPointMatrix`: if $A = X \mathrm{diag}(\lambda) X^{-1}$ with
`IsUnit X`, then $I - \exp(i t A) = X \mathrm{diag}(1 - \exp(i t \lambda_k)) X^{-1}$. -/
theorem fixedPointMatrix_eq_conj_diagonal {A X : Matrix ι ι ℂ} {lam : ι → ℂ}
    (hX : IsUnit X) (hA : A = X * Matrix.diagonal lam * X⁻¹) (t : ℝ) :
    fixedPointMatrix A t =
      X * Matrix.diagonal (fun k ↦ 1 - Complex.exp (Complex.I * (t : ℂ) * lam k)) * X⁻¹ := by
  have hdetX : IsUnit X.det := X.isUnit_iff_isUnit_det.mp hX
  have hsmul : (Complex.I * (t : ℂ)) • A =
      X * Matrix.diagonal (fun k ↦ Complex.I * (t : ℂ) * lam k) * X⁻¹ := by
    rw [hA, ← smul_mul_assoc, ← mul_smul_comm, ← Matrix.diagonal_smul]
    rfl
  have hexp : NormedSpace.exp ((Complex.I * (t : ℂ)) • A) =
      X * Matrix.diagonal (fun k ↦ Complex.exp (Complex.I * (t : ℂ) * lam k)) * X⁻¹ := by
    open scoped Matrix.Norms.Operator in
    rw [hsmul, Matrix.exp_conj X _ hX, Matrix.exp_diagonal]
    congr 2
    refine congrArg Matrix.diagonal (funext fun k ↦ ?_)
    rw [Pi.coe_exp, ← Complex.exp_eq_exp_ℂ]
  have hone : (1 : Matrix ι ι ℂ) = X * Matrix.diagonal (fun _ ↦ (1 : ℂ)) * X⁻¹ := by
    have hd1 : Matrix.diagonal (fun _ : ι ↦ (1 : ℂ)) = 1 := Matrix.diagonal_one
    rw [hd1, Matrix.mul_one, Matrix.mul_nonsing_inv X hdetX]
  rw [fixedPointMatrix_def, hexp]
  conv_lhs => rw [hone]
  rw [← Matrix.sub_mul, ← Matrix.mul_sub, ← Matrix.diagonal_sub]

/-- Invertibility of `fixedPointMatrix A t` whenever $A = X \mathrm{diag}(\lambda) X^{-1}$,
$t > 0$, and every eigenvalue has strictly positive imaginary part $\mathrm{Im}(\lambda_k) > 0$. -/
theorem isUnit_fixedPointMatrix_of_im_pos {A X : Matrix ι ι ℂ} {lam : ι → ℂ} {t : ℝ}
    (hX : IsUnit X) (hA : A = X * Matrix.diagonal lam * X⁻¹) (ht : 0 < t)
    (him : ∀ k : ι, 0 < (lam k).im) :
    IsUnit (fixedPointMatrix A t) := by
  rw [fixedPointMatrix_eq_conj_diagonal hX hA t, isUnit_conj_iff hX, isUnit_diagonal_iff]
  intro k hsub
  have heq : Complex.exp (Complex.I * (t : ℂ) * lam k) = 1 := (sub_eq_zero.mp hsub).symm
  have hnorm : ‖Complex.exp (Complex.I * (t : ℂ) * lam k)‖ = 1 := by rw [heq, norm_one]
  rw [norm_exp_I_mul_ofReal_mul] at hnorm
  have hlt : Real.exp (-t * (lam k).im) < 1 :=
    Real.exp_lt_one_iff.mpr (by nlinarith [him k])
  linarith

/-- **Pointwise GMRES residual polynomial bound for $(I - \exp(i t A)) v = b$**: for any
diagonalizable $A = X \mathrm{diag}(\lambda) X^{-1}$ and $p \in \mathcal{P}_n^{(1)}(\mathbb{C})$,
$\|r_n\|_2 \le \kappa_2(X) \bigl(\sup_k |p(1 - \exp(i t \lambda_k))|\bigr) \|r_0\|_2$. -/
theorem norm_sub_gmresIterate_fixedPointMatrix_le [Nonempty ι] {A X : Matrix ι ι ℂ} {lam : ι → ℂ}
    (hX : IsUnit X) (hA : A = X * Matrix.diagonal lam * X⁻¹) (t : ℝ)
    (b v₀ : EuclideanSpace ℂ ι) (n : ℕ) {p : Polynomial ℂ}
    (hp : p ∈ Polynomial.residualPolySet ℂ n) :
    ‖b - (fixedPointMatrix A t).toEuclideanLin ((fixedPointMatrix A t).gmresIterate b v₀ n)‖ ≤
      X.l2CondNumber *
        sSup (Set.range fun k : ι ↦ ‖p.eval (1 - Complex.exp (Complex.I * (t : ℂ) * lam k))‖) *
        ‖b - (fixedPointMatrix A t).toEuclideanLin v₀‖ := by
  let d : ι → ℂ := fun k ↦ 1 - Complex.exp (Complex.I * (t : ℂ) * lam k)
  have hFP_diag : fixedPointMatrix A t = X * Matrix.diagonal d * X⁻¹ :=
    fixedPointMatrix_eq_conj_diagonal hX hA t
  by_cases hFP : IsUnit (fixedPointMatrix A t)
  · exact Matrix.norm_sub_gmresIterate_le_l2CondNumber_mul_sSup hFP hX hFP_diag b v₀ n hp
  · have hnot_det : ¬ IsUnit (fixedPointMatrix A t).det :=
      mt (fixedPointMatrix A t).isUnit_iff_isUnit_det.mpr hFP
    have hinv0 : (fixedPointMatrix A t)⁻¹ = 0 :=
      Matrix.nonsing_inv_apply_not_isUnit (fixedPointMatrix A t) hnot_det
    have hgmres : (fixedPointMatrix A t).gmresIterate b v₀ n = v₀ := by
      rw [Matrix.gmresIterate_def, hinv0]
      simp [Matrix.toEuclideanLin]
    have hnot_all : ¬ ∀ k : ι, d k ≠ 0 := by
      rw [← isUnit_diagonal_iff, ← isUnit_conj_iff hX, ← hFP_diag]
      exact hFP
    push Not at hnot_all
    obtain ⟨k₀, hk₀⟩ := hnot_all
    have hp0 : p.eval 0 = 1 := (Polynomial.mem_residualPolySet_iff.mp hp).2
    have h1_le_sup : 1 ≤ sSup (Set.range fun k : ι ↦ ‖p.eval (d k)‖) := by
      have heval : ‖p.eval (d k₀)‖ = 1 := by rw [hk₀, hp0, norm_one]
      rw [← heval]
      exact le_csSup (Set.finite_range _).bddAbove ⟨k₀, rfl⟩
    have h1_le_cond : 1 ≤ X.l2CondNumber := Matrix.one_le_l2CondNumber hX
    have h1_le_prod : 1 ≤ X.l2CondNumber * sSup (Set.range fun k : ι ↦ ‖p.eval (d k)‖) := by
      calc (1 : ℝ) = 1 * 1 := by ring
        _ ≤ X.l2CondNumber * sSup (Set.range fun k : ι ↦ ‖p.eval (d k)‖) :=
            mul_le_mul h1_le_cond h1_le_sup zero_le_one X.l2CondNumber_nonneg
    rw [hgmres]
    calc ‖b - (fixedPointMatrix A t).toEuclideanLin v₀‖
        = 1 * ‖b - (fixedPointMatrix A t).toEuclideanLin v₀‖ := (one_mul _).symm
      _ ≤ X.l2CondNumber * sSup (Set.range fun k : ι ↦ ‖p.eval (d k)‖) *
            ‖b - (fixedPointMatrix A t).toEuclideanLin v₀‖ :=
          mul_le_mul_of_nonneg_right h1_le_prod (norm_nonneg _)

/-- **Infimum GMRES residual bound for $(I - \exp(i t A)) v = b$**:
$\|r_n\|_2 \le \kappa_2(X) \bigl(\inf_{p \in \mathcal{P}_n^{(1)}(\mathbb{C})}
\sup_k |p(1 - \exp(i t \lambda_k))|\bigr) \|r_0\|_2$. -/
theorem norm_sub_gmresIterate_fixedPointMatrix_le_sInf [Nonempty ι] {A X : Matrix ι ι ℂ}
    {lam : ι → ℂ} (hX : IsUnit X) (hA : A = X * Matrix.diagonal lam * X⁻¹) (t : ℝ)
    (b v₀ : EuclideanSpace ℂ ι) (n : ℕ) :
    ‖b - (fixedPointMatrix A t).toEuclideanLin ((fixedPointMatrix A t).gmresIterate b v₀ n)‖ ≤
      X.l2CondNumber *
        sInf ((fun p : Polynomial ℂ ↦
          sSup (Set.range fun k : ι ↦ ‖p.eval (1 - Complex.exp (Complex.I * (t : ℂ) * lam k))‖)) ''
          Polynomial.residualPolySet ℂ n) *
        ‖b - (fixedPointMatrix A t).toEuclideanLin v₀‖ := by
  let f : Polynomial ℂ → ℝ := fun p ↦
    sSup (Set.range fun k : ι ↦ ‖p.eval (1 - Complex.exp (Complex.I * (t : ℂ) * lam k))‖)
  let S : Set ℝ := f '' Polynomial.residualPolySet ℂ n
  have hSne : S.Nonempty := ⟨f 1, 1, Polynomial.one_mem_residualPolySet n, rfl⟩
  let r₀ := b - (fixedPointMatrix A t).toEuclideanLin v₀
  let rₙ := b - (fixedPointMatrix A t).toEuclideanLin ((fixedPointMatrix A t).gmresIterate b v₀ n)
  rcases eq_or_lt_of_le (norm_nonneg r₀) with hr0 | hr0_pos
  · have hzero := norm_sub_gmresIterate_fixedPointMatrix_le hX hA t b v₀ n
      (Polynomial.one_mem_residualPolySet n)
    change ‖rₙ‖ ≤ X.l2CondNumber * f 1 * ‖r₀‖ at hzero
    rw [← hr0, mul_zero] at hzero
    have hrn0 : ‖rₙ‖ = 0 := le_antisymm hzero (norm_nonneg _)
    change ‖rₙ‖ ≤ X.l2CondNumber * sInf S * ‖r₀‖
    rw [hrn0, ← hr0, mul_zero]
  · have hcond_pos : 0 < X.l2CondNumber :=
      lt_of_lt_of_le zero_lt_one (Matrix.one_le_l2CondNumber hX)
    have hden_pos : 0 < X.l2CondNumber * ‖r₀‖ := mul_pos hcond_pos hr0_pos
    have hle_inf : ‖rₙ‖ / (X.l2CondNumber * ‖r₀‖) ≤ sInf S := by
      refine le_csInf hSne ?_
      rintro _ ⟨p, hp, rfl⟩
      rw [div_le_iff₀ hden_pos]
      have hpt := norm_sub_gmresIterate_fixedPointMatrix_le hX hA t b v₀ n hp
      change ‖rₙ‖ ≤ X.l2CondNumber * f p * ‖r₀‖ at hpt
      linarith
    have hmul := (div_le_iff₀ hden_pos).mp hle_inf
    change ‖rₙ‖ ≤ X.l2CondNumber * sInf S * ‖r₀‖
    linarith

/-- **Relative GMRES residual bound**: when the initial residual $r_0$ is nonzero,
$\|r_n\|_2 / \|r_0\|_2 \le \kappa_2(X) \inf_{p \in \mathcal{P}_n^{(1)}(\mathbb{C})}
\sup_k |p(1 - \exp(i t \lambda_k))|$. -/
theorem div_norm_sub_gmresIterate_fixedPointMatrix_le_sInf [Nonempty ι] {A X : Matrix ι ι ℂ}
    {lam : ι → ℂ} (hX : IsUnit X) (hA : A = X * Matrix.diagonal lam * X⁻¹) (t : ℝ)
    (b v₀ : EuclideanSpace ℂ ι) (n : ℕ)
    (hr₀ : b - (fixedPointMatrix A t).toEuclideanLin v₀ ≠ 0) :
    ‖b - (fixedPointMatrix A t).toEuclideanLin ((fixedPointMatrix A t).gmresIterate b v₀ n)‖ /
        ‖b - (fixedPointMatrix A t).toEuclideanLin v₀‖ ≤
      X.l2CondNumber *
        sInf ((fun p : Polynomial ℂ ↦
          sSup (Set.range fun k : ι ↦ ‖p.eval (1 - Complex.exp (Complex.I * (t : ℂ) * lam k))‖)) ''
          Polynomial.residualPolySet ℂ n) := by
  rw [div_le_iff₀ (norm_pos_iff.mpr hr₀)]
  exact norm_sub_gmresIterate_fixedPointMatrix_le_sInf hX hA t b v₀ n

/-- The shifted monomial $(1 - X)^n$ belongs to the residual polynomial space
$\mathcal{P}_n^{(1)}(\mathbb{C})$ for every $n \in \mathbb{N}$. -/
theorem one_sub_X_pow_mem_residualPolySet (n : ℕ) :
    ((1 - Polynomial.X : Polynomial ℂ) ^ n) ∈ Polynomial.residualPolySet ℂ n := by
  rw [Polynomial.mem_residualPolySet_iff]
  refine ⟨Polynomial.mem_degreeLE.mpr ?_, by simp⟩
  have hdeg1 : (1 - Polynomial.X : Polynomial ℂ).degree ≤ 1 :=
    (Polynomial.degree_sub_le 1 Polynomial.X).trans
      (max_le (Polynomial.degree_one_le.trans zero_le_one) Polynomial.degree_X_le)
  calc ((1 - Polynomial.X : Polynomial ℂ) ^ n).degree
      ≤ n • (1 - Polynomial.X : Polynomial ℂ).degree := Polynomial.degree_pow_le _ n
    _ ≤ n • (1 : WithBot ℕ) := nsmul_le_nsmul_right hdeg1 n
    _ = (n : WithBot ℕ) := nsmul_one n

/-- **Exponential GMRES residual bound via $p(z) = (1 - z)^n$**: if
$A = X \mathrm{diag}(\lambda) X^{-1}$, $t \ge 0$, and $\mathrm{Im}(\lambda_k) \ge \lambda^*$ for
all $k$, then $\|r_n\|_2 \le \kappa_2(X) \exp(-n t \lambda^*) \|r_0\|_2$. -/
theorem norm_sub_gmresIterate_fixedPointMatrix_le_exp [Nonempty ι] {A X : Matrix ι ι ℂ}
    {lam : ι → ℂ} {t lamStar : ℝ} (hX : IsUnit X) (hA : A = X * Matrix.diagonal lam * X⁻¹)
    (ht : 0 ≤ t) (hlam : ∀ k : ι, lamStar ≤ (lam k).im)
    (b v₀ : EuclideanSpace ℂ ι) (n : ℕ) :
    ‖b - (fixedPointMatrix A t).toEuclideanLin ((fixedPointMatrix A t).gmresIterate b v₀ n)‖ ≤
      X.l2CondNumber * Real.exp (-(n : ℝ) * t * lamStar) *
        ‖b - (fixedPointMatrix A t).toEuclideanLin v₀‖ := by
  let p : Polynomial ℂ := (1 - Polynomial.X) ^ n
  have hbase := norm_sub_gmresIterate_fixedPointMatrix_le hX hA t b v₀ n
    (one_sub_X_pow_mem_residualPolySet n)
  have hsup :
      sSup (Set.range fun k : ι ↦ ‖p.eval (1 - Complex.exp (Complex.I * (t : ℂ) * lam k))‖) ≤
        Real.exp (-(n : ℝ) * t * lamStar) := by
    refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨k, rfl⟩
    dsimp only
    have heval : p.eval (1 - Complex.exp (Complex.I * (t : ℂ) * lam k)) =
        Complex.exp (Complex.I * (t : ℂ) * lam k) ^ n := by
      simp [p]
    rw [heval, norm_pow, norm_exp_I_mul_ofReal_mul]
    have hexp_le : Real.exp (-t * (lam k).im) ≤ Real.exp (-t * lamStar) :=
      Real.exp_le_exp.mpr (by nlinarith [hlam k])
    calc Real.exp (-t * (lam k).im) ^ n
        ≤ Real.exp (-t * lamStar) ^ n := pow_le_pow_left₀ (Real.exp_nonneg _) hexp_le n
      _ = Real.exp ((n : ℝ) * (-t * lamStar)) := (Real.exp_nat_mul (-t * lamStar) n).symm
      _ = Real.exp (-(n : ℝ) * t * lamStar) := by ring_nf
  exact hbase.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hsup X.l2CondNumber_nonneg) (norm_nonneg _))

end FixedPointGMRES

/-! ### 2. Complex-Shifted Operator $A_s = A + i \omega^2 s D$ -/

section ShiftedOperator

/-- Complex-shifted Helmholtz matrix $A_s = A + i \omega^2 s D$. -/
@[expose] def shiftedOperator {ι : Type*} (A D : Matrix ι ι ℂ) (ω s : ℝ) : Matrix ι ι ℂ :=
  A + (Complex.I * ((ω ^ 2 * s : ℝ) : ℂ)) • D

/-- Definitional unfolding of `shiftedOperator`. -/
theorem shiftedOperator_def {ι : Type*} (A D : Matrix ι ι ℂ) (ω s : ℝ) :
    shiftedOperator A D ω s = A + (Complex.I * ((ω ^ 2 * s : ℝ) : ℂ)) • D :=
  rfl

@[simp, grind =]
theorem shiftedOperator_zero_right {ι : Type*} (A D : Matrix ι ι ℂ) (ω : ℝ) :
    shiftedOperator A D ω 0 = A := by
  simp [shiftedOperator_def]

@[simp, grind =]
theorem shiftedOperator_zero_left {ι : Type*} (A D : Matrix ι ι ℂ) (s : ℝ) :
    shiftedOperator A D 0 s = A := by
  simp [shiftedOperator_def]

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Spectral gap enhancement of `shiftedOperator`**: if $\mathrm{Im}\langle v, A v \rangle \ge 0$,
$\mathrm{Re}\langle v, D v \rangle \ge d_{\min} \|v\|_2^2$, and $s \ge 0$, then every eigenpair
$A_s v = \mu v$ with $v \ne 0$ satisfies $\omega^2 s d_{\min} \le \mathrm{Im}(\mu)$. -/
theorem im_eigenvalue_shiftedOperator_ge {A D : Matrix ι ι ℂ} {ω s dMin : ℝ}
    (hA : ∀ v : EuclideanSpace ℂ ι, 0 ≤ (⟪v, A.toEuclideanLin v⟫_ℂ).im)
    (hD : ∀ v : EuclideanSpace ℂ ι, dMin * ‖v‖ ^ 2 ≤ (⟪v, D.toEuclideanLin v⟫_ℂ).re)
    (hs : 0 ≤ s) {v : ι → ℂ} {μ : ℂ}
    (heig : shiftedOperator A D ω s *ᵥ v = μ • v) (hv : v ≠ 0) :
    ω ^ 2 * s * dMin ≤ μ.im := by
  let w : EuclideanSpace ℂ ι := WithLp.toLp 2 v
  have hw_ne : w ≠ 0 := fun hw0 ↦ hv (by simpa [w] using congr_arg (WithLp.ofLp (p := 2)) hw0)
  have hw_pos : 0 < ‖w‖ ^ 2 := pow_pos (norm_pos_iff.mpr hw_ne) 2
  have hAw : (shiftedOperator A D ω s).toEuclideanLin w = μ • w := by
    apply WithLp.ofLp_injective 2
    simpa [Matrix.toLpLin_apply, w] using heig
  have hinner_lhs : (⟪w, (shiftedOperator A D ω s).toEuclideanLin w⟫_ℂ).im = μ.im * ‖w‖ ^ 2 := by
    rw [hAw, inner_smul_right, inner_self_eq_norm_sq_to_K]
    change (μ * (‖w‖ : ℂ) ^ 2).im = μ.im * ‖w‖ ^ 2
    rw [← Complex.ofReal_pow]
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  have hlin : (shiftedOperator A D ω s).toEuclideanLin w =
      A.toEuclideanLin w + (Complex.I * ((ω ^ 2 * s : ℝ) : ℂ)) • D.toEuclideanLin w := by
    rw [shiftedOperator_def]
    simp [Matrix.toEuclideanLin]
  have hinner_rhs : (⟪w, (shiftedOperator A D ω s).toEuclideanLin w⟫_ℂ).im =
      (⟪w, A.toEuclideanLin w⟫_ℂ).im + ω ^ 2 * s * (⟪w, D.toEuclideanLin w⟫_ℂ).re := by
    rw [hlin, inner_add_right, inner_smul_right]
    simp only [Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im]
    ring
  have hmul : ω ^ 2 * s * dMin * ‖w‖ ^ 2 ≤ μ.im * ‖w‖ ^ 2 := by
    have hcoeff : 0 ≤ ω ^ 2 * s := mul_nonneg (sq_nonneg ω) hs
    have hD_scaled : ω ^ 2 * s * (dMin * ‖w‖ ^ 2) ≤
        ω ^ 2 * s * (⟪w, D.toEuclideanLin w⟫_ℂ).re :=
      mul_le_mul_of_nonneg_left (hD w) hcoeff
    nlinarith [hinner_lhs, hinner_rhs, hA w, hD_scaled]
  exact le_of_mul_le_mul_right hmul hw_pos

/-- Strict positivity of $\mathrm{Im}(\mu)$ for eigenpairs of `shiftedOperator A D ω s` when
$\omega \ne 0$, $s > 0$, and $d_{\min} > 0$. -/
theorem im_eigenvalue_shiftedOperator_pos {A D : Matrix ι ι ℂ} {ω s dMin : ℝ}
    (hA : ∀ v : EuclideanSpace ℂ ι, 0 ≤ (⟪v, A.toEuclideanLin v⟫_ℂ).im)
    (hD : ∀ v : EuclideanSpace ℂ ι, dMin * ‖v‖ ^ 2 ≤ (⟪v, D.toEuclideanLin v⟫_ℂ).re)
    (hω : ω ≠ 0) (hs : 0 < s) (hd : 0 < dMin) {v : ι → ℂ} {μ : ℂ}
    (heig : shiftedOperator A D ω s *ᵥ v = μ • v) (hv : v ≠ 0) :
    0 < μ.im := by
  have hω2 : 0 < ω ^ 2 := sq_pos_of_ne_zero hω
  exact (mul_pos (mul_pos hω2 hs) hd).trans_le
    (im_eigenvalue_shiftedOperator_ge hA hD hs.le heig hv)

/-- Coercivity of a real diagonal matrix $D = \mathrm{diag}(d_i)$ bounded below by $d_{\min}$:
$d_{\min} \|v\|_2^2 \le \mathrm{Re}\langle v, D v \rangle$ for all $v \in \mathbb{C}^\iota$. -/
theorem re_inner_diagonal_ge {D : Matrix ι ι ℂ} {d : ι → ℝ} {dMin : ℝ}
    (hD : D = Matrix.diagonal (fun i ↦ (d i : ℂ))) (hd : ∀ i : ι, dMin ≤ d i)
    (v : EuclideanSpace ℂ ι) :
    dMin * ‖v‖ ^ 2 ≤ (⟪v, D.toEuclideanLin v⟫_ℂ).re := by
  have hself : ‖v‖ ^ 2 = ∑ i : ι, ‖v.ofLp i‖ ^ 2 := by
    have h1 := Matrix.re_inner_toEuclideanLin_diagonal_apply_self (𝕜 := ℂ) (fun _ : ι ↦ (1 : ℝ)) v
    have hd1 : Matrix.diagonal (fun _ : ι ↦ (RCLike.ofReal (1 : ℝ) : ℂ)) =
        (1 : Matrix ι ι ℂ) := by
      ext i j
      by_cases hij : i = j
      · subst hij; simp
      · simp [Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]
    rw [hd1] at h1
    have h1' : (⟪v, v⟫_ℂ).re = ∑ i : ι, ‖v.ofLp i‖ ^ 2 * 1 := by
      simpa [Matrix.toEuclideanLin] using h1
    have hv2 : (⟪v, v⟫_ℂ).re = ‖v‖ ^ 2 := by
      rw [inner_self_eq_norm_sq_to_K]
      change ((‖v‖ : ℂ) ^ 2).re = ‖v‖ ^ 2
      rw [← Complex.ofReal_pow, Complex.ofReal_re]
    have hsum1 : (∑ i : ι, ‖v.ofLp i‖ ^ 2 * 1) = ∑ i : ι, ‖v.ofLp i‖ ^ 2 :=
      Finset.sum_congr rfl fun i _ ↦ mul_one _
    linarith
  have hdiag : (⟪v, D.toEuclideanLin v⟫_ℂ).re = ∑ i : ι, ‖v.ofLp i‖ ^ 2 * d i := by
    rw [hD]
    have hconj : (⟪v, (Matrix.diagonal fun i ↦ (d i : ℂ)).toEuclideanLin v⟫_ℂ).re =
        (⟪(Matrix.diagonal fun i ↦ (d i : ℂ)).toEuclideanLin v, v⟫_ℂ).re := by
      rw [← inner_conj_symm, Complex.conj_re]
    rw [hconj]
    exact Matrix.re_inner_toEuclideanLin_diagonal_apply_self d v
  rw [hself, hdiag, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  nlinarith [hd i, sq_nonneg ‖v.ofLp i‖]

private lemma re_inner_unitary_conj_diagonal_ge [Nonempty ι] {D U : Matrix ι ι ℂ} {d : ι → ℝ}
    (hUU : U * Uᴴ = 1) (hspec : D = U * Matrix.diagonal (fun i ↦ (d i : ℂ)) * Uᴴ)
    (v : EuclideanSpace ℂ ι) :
    (Finset.univ.inf' Finset.univ_nonempty d) * ‖v‖ ^ 2 ≤
      (⟪v, D.toEuclideanLin v⟫_ℂ).re := by
  let Λ : Matrix ι ι ℂ := Matrix.diagonal (fun i ↦ (d i : ℂ))
  let w : EuclideanSpace ℂ ι := Uᴴ.toEuclideanLin v
  have hw_norm : ‖w‖ ^ 2 = ‖v‖ ^ 2 := by
    have hinner_w : ⟪w, w⟫_ℂ = ⟪v, v⟫_ℂ := by
      calc ⟪w, w⟫_ℂ
          = ⟪Uᴴ.toEuclideanLin v, Uᴴ.toEuclideanLin v⟫_ℂ := rfl
        _ = ⟪(LinearMap.adjoint U.toEuclideanLin) v, Uᴴ.toEuclideanLin v⟫_ℂ := by
            rw [Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
        _ = ⟪v, U.toEuclideanLin (Uᴴ.toEuclideanLin v)⟫_ℂ :=
            LinearMap.adjoint_inner_left _ _ _
        _ = ⟪v, (U * Uᴴ).toEuclideanLin v⟫_ℂ := by
            simp only [Matrix.toEuclideanLin, ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same]
        _ = ⟪v, v⟫_ℂ := by rw [hUU]; simp [Matrix.toEuclideanLin]
    have hre := congr_arg Complex.re hinner_w
    simpa [inner_self_eq_norm_sq_to_K, ← Complex.ofReal_pow] using hre
  have hinner_D : ⟪v, D.toEuclideanLin v⟫_ℂ = ⟪w, Λ.toEuclideanLin w⟫_ℂ := by
    calc ⟪v, D.toEuclideanLin v⟫_ℂ
        = ⟪v, (U * (Λ * Uᴴ)).toEuclideanLin v⟫_ℂ := by rw [hspec, Matrix.mul_assoc]
      _ = ⟪v, U.toEuclideanLin (Λ.toEuclideanLin w)⟫_ℂ := by
          simp only [w, Matrix.toEuclideanLin, ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same]
      _ = ⟪(LinearMap.adjoint U.toEuclideanLin) v, Λ.toEuclideanLin w⟫_ℂ :=
          (LinearMap.adjoint_inner_left _ _ _).symm
      _ = ⟪w, Λ.toEuclideanLin w⟫_ℂ := by
          rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
  have hdiag_ge := re_inner_diagonal_ge (D := Λ) (d := d)
    (dMin := Finset.univ.inf' Finset.univ_nonempty d) rfl
    (fun i ↦ Finset.inf'_le d (Finset.mem_univ i)) w
  rw [← hw_norm, hinner_D]
  exact hdiag_ge

/-- Coercivity of a real symmetric positive-definite matrix $D$ (such as the discretization of
$1/c^2$) complexified via `D.map Complex.ofReal`:
$\lambda_{\min}(D) \|v\|_2^2 \le \mathrm{Re}\langle v,
  D v \rangle$ for all $v \in \mathbb{C}^\iota$. -/
theorem re_inner_posDef_ge [Nonempty ι] {D : Matrix ι ι ℝ} (hD : D.PosDef)
    (v : EuclideanSpace ℂ ι) :
    (Finset.univ.inf' Finset.univ_nonempty hD.1.eigenvalues) * ‖v‖ ^ 2 ≤
      (⟪v, (D.map Complex.ofReal).toEuclideanLin v⟫_ℂ).re := by
  let U_R : Matrix ι ι ℝ := hD.1.eigenvectorUnitary
  let U : Matrix ι ι ℂ := U_R.map Complex.ofRealHom
  have hU_conj : Uᴴ = (star U_R).map Complex.ofRealHom := by
    ext i j
    simp [U, U_R, Matrix.conjTranspose_apply, Matrix.star_eq_conjTranspose]
  have hUU_R : U_R * star U_R = 1 := by
    simp [U_R]
  have hUU : U * Uᴴ = 1 := by
    rw [hU_conj, ← Matrix.map_mul, hUU_R,
      Matrix.map_one Complex.ofRealHom (map_zero _) (map_one _)]
  have hspec_R : D = U_R * Matrix.diagonal hD.1.eigenvalues * star U_R := by
    simpa [U_R, Unitary.conjStarAlgAut_apply, Function.comp_def] using hD.1.spectral_theorem
  have hspec : D.map Complex.ofReal =
      U * Matrix.diagonal (fun i ↦ (hD.1.eigenvalues i : ℂ)) * Uᴴ := by
    change D.map Complex.ofRealHom = _
    conv_lhs => rw [hspec_R]
    rw [Matrix.map_mul, Matrix.map_mul, hU_conj]
    congr 2
    ext i j
    by_cases hij : i = j
    · subst hij; simp
    · simp [Matrix.diagonal_apply_ne _ hij]
  exact re_inner_unitary_conj_diagonal_ge hUU hspec v

/-- Strict positivity of $\mathrm{Im}(\mu)$ for eigenpairs of `shiftedOperator` with a real
symmetric positive-definite shift matrix $D$, $\omega \ne 0$, and $s > 0$. -/
theorem im_eigenvalue_shiftedOperator_pos_of_posDef [Nonempty ι] {A : Matrix ι ι ℂ}
    {D : Matrix ι ι ℝ} {ω s : ℝ}
    (hA : ∀ v : EuclideanSpace ℂ ι, 0 ≤ (⟪v, A.toEuclideanLin v⟫_ℂ).im)
    (hD : D.PosDef) (hω : ω ≠ 0) (hs : 0 < s) {v : ι → ℂ} {μ : ℂ}
    (heig : shiftedOperator A (D.map Complex.ofReal) ω s *ᵥ v = μ • v) (hv : v ≠ 0) :
    0 < μ.im := by
  have hdMin_pos : 0 < Finset.univ.inf' Finset.univ_nonempty hD.1.eigenvalues := by
    rw [Finset.lt_inf'_iff]
    intro i _
    exact hD.eigenvalues_pos i
  exact im_eigenvalue_shiftedOperator_pos hA (re_inner_posDef_ge hD) hω hs hdMin_pos heig hv

/-- Coercivity of a complex Hermitian positive-definite matrix $D$:
$\lambda_{\min}(D) \|v\|_2^2 \le \mathrm{Re}\langle v,
  D v \rangle$ for all $v \in \mathbb{C}^\iota$. -/
theorem re_inner_isHermitian_ge [Nonempty ι] {D : Matrix ι ι ℂ} (hD : D.IsHermitian)
    (v : EuclideanSpace ℂ ι) :
    (Finset.univ.inf' Finset.univ_nonempty hD.eigenvalues) * ‖v‖ ^ 2 ≤
      (⟪v, D.toEuclideanLin v⟫_ℂ).re := by
  let U : Matrix ι ι ℂ := hD.eigenvectorUnitary
  have hUU : U * Uᴴ = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using
      Unitary.coe_mul_star_self hD.eigenvectorUnitary
  have hspec : D = U * Matrix.diagonal (fun i ↦ (hD.eigenvalues i : ℂ)) * Uᴴ := by
    simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Function.comp_def] using hD.spectral_theorem
  exact re_inner_unitary_conj_diagonal_ge hUU hspec v

/-- Strict positivity of $\mathrm{Im}(\mu)$ for eigenpairs of `shiftedOperator A D ω s` when
$D$ is complex Hermitian with strictly positive eigenvalues, $\omega \ne 0$, and $s > 0$. -/
theorem im_eigenvalue_shiftedOperator_pos_of_isHermitian [Nonempty ι] {A D : Matrix ι ι ℂ}
    {ω s : ℝ} (hA : ∀ v : EuclideanSpace ℂ ι, 0 ≤ (⟪v, A.toEuclideanLin v⟫_ℂ).im)
    (hD : D.IsHermitian) (heigD : ∀ i : ι, 0 < hD.eigenvalues i)
    (hω : ω ≠ 0) (hs : 0 < s) {v : ι → ℂ} {μ : ℂ}
    (heig : shiftedOperator A D ω s *ᵥ v = μ • v) (hv : v ≠ 0) :
    0 < μ.im := by
  have hdMin_pos : 0 < Finset.univ.inf' Finset.univ_nonempty hD.eigenvalues := by
    rw [Finset.lt_inf'_iff]
    intro i _
    exact heigD i
  exact im_eigenvalue_shiftedOperator_pos hA (re_inner_isHermitian_ge hD) hω hs hdMin_pos heig hv

/-- Identity-shift eigenpair equivalence: $v$ is an eigenvector of `shiftedOperator A 1 ω s` with
eigenvalue $\lambda + i \omega^2 s$ if and only if $v$ is an eigenvector of $A$ with eigenvalue
$\lambda$. -/
theorem mulVec_shiftedOperator_one_iff (A : Matrix ι ι ℂ) (ω s : ℝ) (lam : ℂ) (v : ι → ℂ) :
    shiftedOperator A 1 ω s *ᵥ v = (lam + Complex.I * ((ω ^ 2 * s : ℝ) : ℂ)) • v ↔
      A *ᵥ v = lam • v := by
  rw [shiftedOperator_def, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, add_smul,
    add_right_cancel_iff]

private lemma im_add_I_mul_sq_mul (lam : ℂ) (ω s : ℝ) :
    (lam + Complex.I * ((ω ^ 2 * s : ℝ) : ℂ)).im = lam.im + ω ^ 2 * s := by
  simp only [Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
    Complex.ofReal_im]
  ring

/-- **High-frequency shift-and-step exponential modulus bound**: for $\omega > 0$, $c_t \ge 0$,
$t = c_t / \omega^2$, $s = c_s / \omega$, and $\mathrm{Im}(\lambda) \ge 0$,
$|\exp(i t (\lambda + i \omega^2 s))| \le \exp(-(c_t c_s) / \omega)$. -/
theorem norm_exp_shifted_eigenvalue_le {ω c_t c_s t s : ℝ} {lam : ℂ}
    (hω : 0 < ω) (hct : 0 ≤ c_t) (ht : t = c_t / ω ^ 2) (hs : s = c_s / ω)
    (hlam : 0 ≤ lam.im) :
    ‖Complex.exp (Complex.I * (t : ℂ) * (lam + Complex.I * ((ω ^ 2 * s : ℝ) : ℂ)))‖ ≤
      Real.exp (-(c_t * c_s) / ω) := by
  rw [norm_exp_I_mul_ofReal_mul, im_add_I_mul_sq_mul, neg_div]
  refine Real.exp_le_exp.mpr ?_
  have ht_nonneg : 0 ≤ t := by rw [ht]; exact div_nonneg hct (sq_nonneg ω)
  have hprod : t * (ω ^ 2 * s) = c_t * c_s / ω := by
    rw [ht, hs]
    have hω_ne : ω ≠ 0 := hω.ne'
    field_simp
  nlinarith [mul_nonneg ht_nonneg hlam]

/-- **Strict high-frequency exponential contraction** under $t = c_t / \omega^2$ and
$s = c_s / \omega$ with $\omega > 0$, $c_t > 0$, $c_s > 0$, and $\mathrm{Im}(\lambda) \ge 0$. -/
theorem norm_exp_shifted_eigenvalue_lt_one {ω c_t c_s t s : ℝ} {lam : ℂ}
    (hω : 0 < ω) (hct : 0 < c_t) (hcs : 0 < c_s) (ht : t = c_t / ω ^ 2) (hs : s = c_s / ω)
    (hlam : 0 ≤ lam.im) :
    ‖Complex.exp (Complex.I * (t : ℂ) * (lam + Complex.I * ((ω ^ 2 * s : ℝ) : ℂ)))‖ ≤
        Real.exp (-(c_t * c_s) / ω) ∧
      Real.exp (-(c_t * c_s) / ω) < 1 := by
  refine ⟨norm_exp_shifted_eigenvalue_le hω hct.le ht hs hlam, Real.exp_lt_one_iff.mpr ?_⟩
  rw [neg_div]
  exact neg_lt_zero.mpr (div_pos (mul_pos hct hcs) hω)

/-- **High-frequency spectral gap lower bound** under $t = c_t / \omega^2$ and $s = c_s / \omega$:
$1 - |\exp(i t (\lambda + i \omega^2 s))| \ge 1 - \exp(-(c_t c_s) / \omega) \ge
(c_t c_s) / (\omega + c_t c_s)$. -/
theorem one_sub_norm_exp_shifted_eigenvalue_ge {ω c_t c_s t s : ℝ} {lam : ℂ}
    (hω : 0 < ω) (hct : 0 ≤ c_t) (hcs : 0 ≤ c_s) (ht : t = c_t / ω ^ 2) (hs : s = c_s / ω)
    (hlam : 0 ≤ lam.im) :
    (c_t * c_s) / (ω + c_t * c_s) ≤ 1 - Real.exp (-(c_t * c_s) / ω) ∧
      (c_t * c_s) / (ω + c_t * c_s) ≤
        1 - ‖Complex.exp (Complex.I * (t : ℂ) * (lam + Complex.I * ((ω ^ 2 * s : ℝ) : ℂ)))‖ := by
  have hx_nonneg : 0 ≤ (c_t * c_s) / ω := div_nonneg (mul_nonneg hct hcs) hω.le
  have hden_pos : 0 < ω + c_t * c_s := by nlinarith [mul_nonneg hct hcs]
  have hone_add_pos : 0 < (c_t * c_s) / ω + 1 := by linarith
  have hexp_ge : (c_t * c_s) / ω + 1 ≤ Real.exp ((c_t * c_s) / ω) :=
    Real.add_one_le_exp ((c_t * c_s) / ω)
  have hexp_neg_le : Real.exp (-(c_t * c_s) / ω) ≤ ((c_t * c_s) / ω + 1)⁻¹ := by
    rw [neg_div, Real.exp_neg]
    exact inv_anti₀ hone_add_pos hexp_ge
  have hinv_eq : 1 - ((c_t * c_s) / ω + 1)⁻¹ = (c_t * c_s) / (ω + c_t * c_s) := by
    have hω_ne : ω ≠ 0 := hω.ne'
    have hden_ne : ω + c_t * c_s ≠ 0 := hden_pos.ne'
    have hone_ne : (c_t * c_s) / ω + 1 ≠ 0 := hone_add_pos.ne'
    field_simp
    ring
  have hfirst : (c_t * c_s) / (ω + c_t * c_s) ≤ 1 - Real.exp (-(c_t * c_s) / ω) := by
    linarith [hexp_neg_le, hinv_eq]
  have hmod := norm_exp_shifted_eigenvalue_le hω hct ht hs hlam
  exact ⟨hfirst, hfirst.trans (sub_le_sub_left hmod 1)⟩

/-- **Explicit $(c_t c_s) / (2\omega)$ spectral gap in the high-frequency regime
$\omega \ge c_t c_s$**. -/
theorem one_sub_norm_exp_shifted_eigenvalue_ge_half {ω c_t c_s t s : ℝ} {lam : ℂ}
    (hω : 0 < ω) (hct : 0 ≤ c_t) (hcs : 0 ≤ c_s) (hω_ge : c_t * c_s ≤ ω)
    (ht : t = c_t / ω ^ 2) (hs : s = c_s / ω) (hlam : 0 ≤ lam.im) :
    (c_t * c_s) / (2 * ω) ≤
      1 - ‖Complex.exp (Complex.I * (t : ℂ) * (lam + Complex.I * ((ω ^ 2 * s : ℝ) : ℂ)))‖ := by
  have hprod_nonneg : 0 ≤ c_t * c_s := mul_nonneg hct hcs
  have hden_pos : 0 < ω + c_t * c_s := by linarith
  have hhalf : (c_t * c_s) / (2 * ω) ≤ (c_t * c_s) / (ω + c_t * c_s) :=
    div_le_div_of_nonneg_left hprod_nonneg hden_pos (by linarith)
  exact hhalf.trans (one_sub_norm_exp_shifted_eigenvalue_ge hω hct hcs ht hs hlam).2

/-- Upper bound matching the $\mathcal{O}(\omega^{-1})$ spectral-radius scaling:
$1 - \exp(-(c_t c_s) / \omega) \le (c_t c_s) / \omega$. -/
theorem one_sub_exp_neg_div_le (ω c_t c_s : ℝ) :
    1 - Real.exp (-(c_t * c_s) / ω) ≤ (c_t * c_s) / ω := by
  have h := Real.add_one_le_exp (-(c_t * c_s) / ω)
  rw [neg_div] at h ⊢
  linarith

/-- **General-shift high-frequency exponential modulus bound**: if
$\mathrm{Im}\langle v, A v \rangle \ge 0$,
$\mathrm{Re}\langle v, D v \rangle \ge d_{\min} \|v\|_2^2$ with $d_{\min} \ge 0$,
$\omega > 0$, $c_t \ge 0$, $c_s \ge 0$, $t = c_t / \omega^2$, and $s = c_s / \omega$, then every
eigenpair $A_s v = \mu v$ with $v \ne 0$ satisfies
$|\exp(i t \mu)| \le \exp(-(c_t c_s d_{\min}) / \omega)$. -/
theorem norm_exp_shiftedOperator_eigenvalue_le {A D : Matrix ι ι ℂ} {ω c_t c_s t s dMin : ℝ}
    {v : ι → ℂ} {μ : ℂ}
    (hA : ∀ v : EuclideanSpace ℂ ι, 0 ≤ (⟪v, A.toEuclideanLin v⟫_ℂ).im)
    (hD : ∀ v : EuclideanSpace ℂ ι, dMin * ‖v‖ ^ 2 ≤ (⟪v, D.toEuclideanLin v⟫_ℂ).re)
    (hω : 0 < ω) (hct : 0 ≤ c_t) (hcs : 0 ≤ c_s) (hdMin : 0 ≤ dMin)
    (ht : t = c_t / ω ^ 2) (hs : s = c_s / ω)
    (heig : shiftedOperator A D ω s *ᵥ v = μ • v) (hv : v ≠ 0) :
    ‖Complex.exp (Complex.I * (t : ℂ) * μ)‖ ≤ Real.exp (-(c_t * c_s * dMin) / ω) := by
  have hs_nonneg : 0 ≤ s := by rw [hs]; exact div_nonneg hcs hω.le
  have hμ_im : ω ^ 2 * s * dMin ≤ μ.im :=
    im_eigenvalue_shiftedOperator_ge hA hD hs_nonneg heig hv
  have ht_nonneg : 0 ≤ t := by rw [ht]; exact div_nonneg hct (sq_nonneg ω)
  have hgap_nonneg : 0 ≤ ω ^ 2 * s * dMin :=
    mul_nonneg (mul_nonneg (sq_nonneg ω) hs_nonneg) hdMin
  have hmul_im : t * (ω ^ 2 * s * dMin) ≤ t * μ.im :=
    mul_le_mul le_rfl hμ_im hgap_nonneg ht_nonneg
  have hprod : t * (ω ^ 2 * s * dMin) = c_t * c_s * dMin / ω := by
    rw [ht, hs]
    have hω_ne : ω ≠ 0 := hω.ne'
    field_simp
  rw [norm_exp_I_mul_ofReal_mul, neg_div]
  refine Real.exp_le_exp.mpr ?_
  linarith

/-- **General-shift high-frequency spectral gap lower bound**: under the hypotheses of
`norm_exp_shiftedOperator_eigenvalue_le`,
$(c_t c_s d_{\min}) / (\omega + c_t c_s d_{\min}) \le 1 - |\exp(i t \mu)|$. -/
theorem one_sub_norm_exp_shiftedOperator_eigenvalue_ge
    {A D : Matrix ι ι ℂ} {ω c_t c_s t s dMin : ℝ} {v : ι → ℂ} {μ : ℂ}
    (hA : ∀ v : EuclideanSpace ℂ ι, 0 ≤ (⟪v, A.toEuclideanLin v⟫_ℂ).im)
    (hD : ∀ v : EuclideanSpace ℂ ι, dMin * ‖v‖ ^ 2 ≤ (⟪v, D.toEuclideanLin v⟫_ℂ).re)
    (hω : 0 < ω) (hct : 0 ≤ c_t) (hcs : 0 ≤ c_s) (hdMin : 0 ≤ dMin)
    (ht : t = c_t / ω ^ 2) (hs : s = c_s / ω)
    (heig : shiftedOperator A D ω s *ᵥ v = μ • v) (hv : v ≠ 0) :
    (c_t * c_s * dMin) / (ω + c_t * c_s * dMin) ≤
      1 - ‖Complex.exp (Complex.I * (t : ℂ) * μ)‖ := by
  have hprod_nonneg : 0 ≤ c_t * c_s * dMin := mul_nonneg (mul_nonneg hct hcs) hdMin
  have hden_pos : 0 < ω + c_t * c_s * dMin := by linarith
  have hone_add_pos : 0 < (c_t * c_s * dMin) / ω + 1 :=
    add_pos_of_nonneg_of_pos (div_nonneg hprod_nonneg hω.le) zero_lt_one
  have hexp_ge : (c_t * c_s * dMin) / ω + 1 ≤ Real.exp ((c_t * c_s * dMin) / ω) :=
    Real.add_one_le_exp ((c_t * c_s * dMin) / ω)
  have hexp_neg_le : Real.exp (-(c_t * c_s * dMin) / ω) ≤ ((c_t * c_s * dMin) / ω + 1)⁻¹ := by
    rw [neg_div, Real.exp_neg]
    exact inv_anti₀ hone_add_pos hexp_ge
  have hinv_eq :
      1 - ((c_t * c_s * dMin) / ω + 1)⁻¹ = (c_t * c_s * dMin) / (ω + c_t * c_s * dMin) := by
    have hω_ne : ω ≠ 0 := hω.ne'
    have hden_ne : ω + c_t * c_s * dMin ≠ 0 := hden_pos.ne'
    have hone_ne : (c_t * c_s * dMin) / ω + 1 ≠ 0 := hone_add_pos.ne'
    field_simp
    ring
  have hfirst : (c_t * c_s * dMin) / (ω + c_t * c_s * dMin) ≤
      1 - Real.exp (-(c_t * c_s * dMin) / ω) := by
    linarith [hexp_neg_le, hinv_eq]
  have hmod := norm_exp_shiftedOperator_eigenvalue_le hA hD hω hct hcs hdMin ht hs heig hv
  exact hfirst.trans (sub_le_sub_left hmod 1)

/-- **Positive-definite shift high-frequency spectral gap lower bound**: for a real symmetric
positive-definite shift matrix $D$,
$(c_t c_s \lambda_{\min}(D)) / (\omega + c_t c_s \lambda_{\min}(D)) \le 1 - |\exp(i t \mu)|$. -/
theorem one_sub_norm_exp_shiftedOperator_eigenvalue_ge_of_posDef [Nonempty ι]
    {A : Matrix ι ι ℂ} {D : Matrix ι ι ℝ} {ω c_t c_s t s : ℝ} {v : ι → ℂ} {μ : ℂ}
    (hA : ∀ v : EuclideanSpace ℂ ι, 0 ≤ (⟪v, A.toEuclideanLin v⟫_ℂ).im)
    (hD : D.PosDef) (hω : 0 < ω) (hct : 0 ≤ c_t) (hcs : 0 ≤ c_s)
    (ht : t = c_t / ω ^ 2) (hs : s = c_s / ω)
    (heig : shiftedOperator A (D.map Complex.ofReal) ω s *ᵥ v = μ • v) (hv : v ≠ 0) :
    (c_t * c_s * Finset.univ.inf' Finset.univ_nonempty hD.1.eigenvalues) /
        (ω + c_t * c_s * Finset.univ.inf' Finset.univ_nonempty hD.1.eigenvalues) ≤
      1 - ‖Complex.exp (Complex.I * (t : ℂ) * μ)‖ := by
  have hdMin_nonneg : 0 ≤ Finset.univ.inf' Finset.univ_nonempty hD.1.eigenvalues := by
    rw [Finset.le_inf'_iff]
    intro i _
    exact (hD.eigenvalues_pos i).le
  exact one_sub_norm_exp_shiftedOperator_eigenvalue_ge hA (re_inner_posDef_ge hD)
    hω hct hcs hdMin_nonneg ht hs heig hv

end ShiftedOperator

/-! ### 3. Algebraic Properties of the Inner-GMRES Preconditioning Step (Algorithm 1) -/

section AlgorithmOne

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma toEuclideanLin_mul_apply (B C : Matrix ι ι ℂ) (x : EuclideanSpace ℂ ι) :
    B.toEuclideanLin (C.toEuclideanLin x) = (B * C).toEuclideanLin x := by
  simp only [Matrix.toEuclideanLin, ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same]

/-- Exact preconditioning action $(I - \exp(i t A_s))^{-1} \varphi_1(i t A_s) r$. -/
@[expose] noncomputable def algPrecondExact (A_s : Matrix ι ι ℂ) (t : ℝ)
    (r : EuclideanSpace ℂ ι) : EuclideanSpace ℂ ι :=
  (fixedPointMatrix A_s t)⁻¹.toEuclideanLin
    ((NumericalAnalysis.phiSeries 1 ((Complex.I * (t : ℂ)) • A_s)).toEuclideanLin r)

/-- Definitional unfolding of `algPrecondExact`. -/
theorem algPrecondExact_def (A_s : Matrix ι ι ℂ) (t : ℝ) (r : EuclideanSpace ℂ ι) :
    algPrecondExact A_s t r =
      (fixedPointMatrix A_s t)⁻¹.toEuclideanLin
        ((NumericalAnalysis.phiSeries 1 ((Complex.I * (t : ℂ)) • A_s)).toEuclideanLin r) :=
  rfl

@[simp, grind =]
theorem algPrecondExact_zero_right (A_s : Matrix ι ι ℂ) (t : ℝ) :
    algPrecondExact A_s t 0 = 0 := by
  simp [algPrecondExact_def]

/-- $k$-step inner-GMRES preconditioning action solving
$(I - \exp(i t A_s)) w = \varphi_1(i t A_s) r$ from zero initial guess `0`. -/
@[expose] noncomputable def algPrecondGMRES (A_s : Matrix ι ι ℂ) (t : ℝ) (k : ℕ)
    (r : EuclideanSpace ℂ ι) : EuclideanSpace ℂ ι :=
  (fixedPointMatrix A_s t).gmresIterate
    ((NumericalAnalysis.phiSeries 1 ((Complex.I * (t : ℂ)) • A_s)).toEuclideanLin r) 0 k

/-- Definitional unfolding of `algPrecondGMRES`. -/
theorem algPrecondGMRES_def (A_s : Matrix ι ι ℂ) (t : ℝ) (k : ℕ) (r : EuclideanSpace ℂ ι) :
    algPrecondGMRES A_s t k r =
      (fixedPointMatrix A_s t).gmresIterate
        ((NumericalAnalysis.phiSeries 1 ((Complex.I * (t : ℂ)) • A_s)).toEuclideanLin r) 0 k :=
  rfl

@[simp, grind =]
theorem algPrecondGMRES_zero_step (A_s : Matrix ι ι ℂ) (t : ℝ) (r : EuclideanSpace ℂ ι) :
    algPrecondGMRES A_s t 0 r = 0 := by
  simp [algPrecondGMRES_def]

/-- **Exact recovery of $A_s^{-1}$ up to the scalar factor $-i t$**: when both $A_s$ and
$I - \exp(i t A_s)$ are invertible, $(-i t) \, \mathrm{algPrecondExact}(A_s, t, r) = A_s^{-1} r$. -/
theorem smul_algPrecondExact_eq_inv {A_s : Matrix ι ι ℂ} {t : ℝ}
    (hA : IsUnit A_s) (hFP : IsUnit (fixedPointMatrix A_s t)) (r : EuclideanSpace ℂ ι) :
    (-Complex.I * (t : ℂ)) • algPrecondExact A_s t r = A_s⁻¹.toEuclideanLin r := by
  let M : Matrix ι ι ℂ := (Complex.I * (t : ℂ)) • A_s
  let F : Matrix ι ι ℂ := fixedPointMatrix A_s t
  let P₁ : Matrix ι ι ℂ := NumericalAnalysis.phiSeries 1 M
  have hdetA : IsUnit A_s.det := A_s.isUnit_iff_isUnit_det.mp hA
  have hdetF : IsUnit F.det := F.isUnit_iff_isUnit_det.mp hFP
  have hrec : P₁ * M = -F := by
    have hmul := NumericalAnalysis.matrix_phiSeries_succ_mul 0 M
    rw [NumericalAnalysis.matrix_phiSeries_zero] at hmul
    simp only [Nat.factorial_zero, Nat.cast_one, inv_one, one_smul] at hmul
    change P₁ * M = NormedSpace.exp M - 1 at hmul
    rw [hmul, show F = 1 - NormedSpace.exp M from fixedPointMatrix_def A_s t]
    abel
  have hright : ((-Complex.I * (t : ℂ)) • (F⁻¹ * P₁)) * A_s = 1 := by
    have hsmul : ((-Complex.I * (t : ℂ)) • (F⁻¹ * P₁)) * A_s = -(F⁻¹ * (P₁ * M)) := by
      rw [neg_mul, neg_smul, Matrix.neg_mul, smul_mul_assoc, Matrix.mul_assoc,
        ← mul_smul_comm, ← mul_smul_comm]
    rw [hsmul, hrec, Matrix.mul_neg, neg_neg, Matrix.nonsing_inv_mul F hdetF]
  have hmat : (-Complex.I * (t : ℂ)) • (F⁻¹ * P₁) = A_s⁻¹ := by
    calc (-Complex.I * (t : ℂ)) • (F⁻¹ * P₁)
        = ((-Complex.I * (t : ℂ)) • (F⁻¹ * P₁)) * (A_s * A_s⁻¹) := by
            rw [Matrix.mul_nonsing_inv A_s hdetA, Matrix.mul_one]
      _ = (((-Complex.I * (t : ℂ)) • (F⁻¹ * P₁)) * A_s) * A_s⁻¹ := by rw [← Matrix.mul_assoc]
      _ = A_s⁻¹ := by rw [hright, Matrix.one_mul]
  rw [algPrecondExact_def]
  change (-Complex.I * (t : ℂ)) • (F⁻¹.toEuclideanLin (P₁.toEuclideanLin r)) =
    A_s⁻¹.toEuclideanLin r
  rw [toEuclideanLin_mul_apply, ← hmat]
  simp [Matrix.toEuclideanLin]

/-- Explicit rescaled inverse identity: when $t \ne 0$ and both $A_s$ and $I - \exp(i t A_s)$ are
invertible, $\mathrm{algPrecondExact}(A_s, t, r) = (i / t) A_s^{-1} r$. -/
theorem algPrecondExact_eq_smul_inv {A_s : Matrix ι ι ℂ} {t : ℝ}
    (hA : IsUnit A_s) (hFP : IsUnit (fixedPointMatrix A_s t)) (ht : t ≠ 0)
    (r : EuclideanSpace ℂ ι) :
    algPrecondExact A_s t r = (Complex.I / (t : ℂ)) • A_s⁻¹.toEuclideanLin r := by
  rw [← smul_algPrecondExact_eq_inv hA hFP r, smul_smul]
  have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht
  have hscalar : (Complex.I / (t : ℂ)) * (-Complex.I * (t : ℂ)) = 1 := by
    calc (Complex.I / (t : ℂ)) * (-Complex.I * (t : ℂ))
        = (-(Complex.I * Complex.I)) * (((t : ℂ))⁻¹ * (t : ℂ)) := by ring
      _ = 1 := by rw [Complex.I_mul_I, inv_mul_cancel₀ htC]; norm_num
  rw [hscalar, one_smul]

/-- **Scale invariance of the preconditioned system**: when $t \ne 0$ and both $A_s$ and
$I - \exp(i t A_s)$ are invertible, $A_s \, \mathrm{algPrecondExact}(A_s, t, r) = (i / t) r$,
so the scalar factor $-i t$ does not affect the preconditioned system in FGMRES. -/
theorem mulVec_algPrecondExact {A_s : Matrix ι ι ℂ} {t : ℝ}
    (hA : IsUnit A_s) (hFP : IsUnit (fixedPointMatrix A_s t)) (ht : t ≠ 0)
    (r : EuclideanSpace ℂ ι) :
    A_s.toEuclideanLin (algPrecondExact A_s t r) = (Complex.I / (t : ℂ)) • r := by
  have hdetA : IsUnit A_s.det := A_s.isUnit_iff_isUnit_det.mp hA
  rw [algPrecondExact_eq_smul_inv hA hFP ht r, map_smul, toEuclideanLin_mul_apply,
    Matrix.mul_nonsing_inv A_s hdetA]
  simp [Matrix.toEuclideanLin]

/-- **Exact finite termination of `algPrecondGMRES`**: when $I - \exp(i t A_s)$ is invertible and
$|\iota| \le k$, $k$ inner GMRES steps recover `algPrecondExact` exactly. -/
theorem algPrecondGMRES_eq_algPrecondExact_of_card_le {A_s : Matrix ι ι ℂ} {t : ℝ}
    (hFP : IsUnit (fixedPointMatrix A_s t)) {k : ℕ} (hk : Fintype.card ι ≤ k)
    (r : EuclideanSpace ℂ ι) :
    algPrecondGMRES A_s t k r = algPrecondExact A_s t r := by
  let F := fixedPointMatrix A_s t
  let rTilde := (NumericalAnalysis.phiSeries 1 ((Complex.I * (t : ℂ)) • A_s)).toEuclideanLin r
  have hdetF : IsUnit F.det := F.isUnit_iff_isUnit_det.mp hFP
  have hres0 : rTilde - F.toEuclideanLin (algPrecondGMRES A_s t k r) = 0 :=
    Matrix.sub_toEuclideanLin_gmresIterate_eq_zero_of_card_le hFP rTilde 0 hk
  have heq : F.toEuclideanLin (algPrecondGMRES A_s t k r) = rTilde :=
    (sub_eq_zero.mp hres0).symm
  have hleft : F⁻¹.toEuclideanLin (F.toEuclideanLin (algPrecondGMRES A_s t k r)) =
      algPrecondGMRES A_s t k r := by
    rw [toEuclideanLin_mul_apply, Matrix.nonsing_inv_mul F hdetF]
    simp [Matrix.toEuclideanLin]
  rw [algPrecondExact_def, ← hleft, heq]

/-- **Inner-tolerance forward error bound**: if the $k$-th inner GMRES iterate achieves relative
residual tolerance $\mathtt{fprtol}$ on $(I - \exp(i t A_s)) w = \tilde{r}$, then
$\|w - w_{\mathrm{exact}}\|_2 \le \|(I - \exp(i t A_s))^{-1}\|_{2 \to 2} \, \mathtt{fprtol} \,
\|\tilde{r}\|_2$. -/
theorem norm_algPrecondGMRES_sub_algPrecondExact_le {A_s : Matrix ι ι ℂ} {t fprtol : ℝ}
    (hFP : IsUnit (fixedPointMatrix A_s t)) {k : ℕ} {r : EuclideanSpace ℂ ι}
    (htol :
      let rTilde := (NumericalAnalysis.phiSeries 1 ((Complex.I * (t : ℂ)) • A_s)).toEuclideanLin r
      let w := algPrecondGMRES A_s t k r
      ‖rTilde - (fixedPointMatrix A_s t).toEuclideanLin w‖ ≤ fprtol * ‖rTilde‖) :
    let rTilde := (NumericalAnalysis.phiSeries 1 ((Complex.I * (t : ℂ)) • A_s)).toEuclideanLin r
    let w := algPrecondGMRES A_s t k r
    ‖w - algPrecondExact A_s t r‖ ≤ ‖(fixedPointMatrix A_s t)⁻¹‖ * fprtol * ‖rTilde‖ := by
  intro rTilde w
  let F := fixedPointMatrix A_s t
  have hdetF : IsUnit F.det := F.isUnit_iff_isUnit_det.mp hFP
  have hw : F⁻¹.toEuclideanLin (F.toEuclideanLin w) = w := by
    rw [toEuclideanLin_mul_apply, Matrix.nonsing_inv_mul F hdetF]
    simp [Matrix.toEuclideanLin]
  have hdiff : w - algPrecondExact A_s t r = -F⁻¹.toEuclideanLin (rTilde - F.toEuclideanLin w) := by
    rw [algPrecondExact_def]
    change w - F⁻¹.toEuclideanLin rTilde = -F⁻¹.toEuclideanLin (rTilde - F.toEuclideanLin w)
    rw [map_sub, neg_sub, hw]
  rw [hdiff, norm_neg, mul_assoc]
  exact (F⁻¹.l2_opNorm_mulVec (rTilde - F.toEuclideanLin w)).trans
    (mul_le_mul_of_nonneg_left htol (norm_nonneg _))

/-- Least inner-GMRES iteration index $k$ at which the residual for
$(I - \exp(i t A_s)) w = \varphi_1(i t A_s) r$ satisfies the relative tolerance
$\| \tilde{r} - (I - \exp(i t A_s)) w_k \|_2 \le \mathtt{fprtol} \, \|\tilde{r}\|_2$
(defaulting to $|\iota|$ if no such index exists). -/
@[expose] noncomputable def algPrecondStopIter (A_s : Matrix ι ι ℂ) (t fprtol : ℝ)
    (r : EuclideanSpace ℂ ι) : ℕ := by
  classical
  exact if h : ∃ k : ℕ,
      let rTilde :=
        (NumericalAnalysis.phiSeries 1 ((Complex.I * (t : ℂ)) • A_s)).toEuclideanLin r
      ‖rTilde - (fixedPointMatrix A_s t).toEuclideanLin (algPrecondGMRES A_s t k r)‖ ≤
        fprtol * ‖rTilde‖
    then Nat.find h else Fintype.card ι

/-- Definitional unfolding of `algPrecondStopIter`. -/
theorem algPrecondStopIter_def (A_s : Matrix ι ι ℂ) (t fprtol : ℝ)
    (r : EuclideanSpace ℂ ι) :
    algPrecondStopIter A_s t fprtol r = by
      classical
      exact if h : ∃ k : ℕ,
          let rTilde :=
            (NumericalAnalysis.phiSeries 1 ((Complex.I * (t : ℂ)) • A_s)).toEuclideanLin r
          ‖rTilde - (fixedPointMatrix A_s t).toEuclideanLin (algPrecondGMRES A_s t k r)‖ ≤
            fprtol * ‖rTilde‖
        then Nat.find h else Fintype.card ι :=
  rfl

/-- Inner-GMRES preconditioning action `algPrecond` stopped at `algPrecondStopIter`, modeling
the `while` loop in Algorithm 1. -/
@[expose] noncomputable def algPrecond (A_s : Matrix ι ι ℂ) (t fprtol : ℝ)
    (r : EuclideanSpace ℂ ι) : EuclideanSpace ℂ ι :=
  algPrecondGMRES A_s t (algPrecondStopIter A_s t fprtol r) r

/-- Definitional unfolding of `algPrecond`. -/
theorem algPrecond_def (A_s : Matrix ι ι ℂ) (t fprtol : ℝ) (r : EuclideanSpace ℂ ι) :
    algPrecond A_s t fprtol r =
      algPrecondGMRES A_s t (algPrecondStopIter A_s t fprtol r) r :=
  rfl

@[simp, grind =]
theorem algPrecond_zero_right (A_s : Matrix ι ι ℂ) (t fprtol : ℝ) :
    algPrecond A_s t fprtol 0 = 0 := by
  rw [algPrecond_def, algPrecondGMRES_def, map_zero, Matrix.gmresIterate_def]
  simp [Matrix.toEuclideanLin]

private lemma card_satisfies_algPrecondGMRES_tol {A_s : Matrix ι ι ℂ} {t fprtol : ℝ}
    (hFP : IsUnit (fixedPointMatrix A_s t)) (hfprtol : 0 ≤ fprtol)
    (r : EuclideanSpace ℂ ι) :
    let rTilde :=
      (NumericalAnalysis.phiSeries 1 ((Complex.I * (t : ℂ)) • A_s)).toEuclideanLin r
    ‖rTilde - (fixedPointMatrix A_s t).toEuclideanLin
        (algPrecondGMRES A_s t (Fintype.card ι) r)‖ ≤
      fprtol * ‖rTilde‖ := by
  intro rTilde
  have hres0 : rTilde - (fixedPointMatrix A_s t).toEuclideanLin
      (algPrecondGMRES A_s t (Fintype.card ι) r) = 0 :=
    Matrix.sub_toEuclideanLin_gmresIterate_eq_zero_of_card_le hFP rTilde 0 le_rfl
  rw [hres0, norm_zero]
  exact mul_nonneg hfprtol (norm_nonneg rTilde)

/-- **Upper bound on the inner-GMRES stopping step**: when $I - \exp(i t A_s)$ is invertible and
$0 \le \mathtt{fprtol}$, the inner stopping iteration satisfies
$\mathrm{algPrecondStopIter}(A_s, t, \mathtt{fprtol}, r) \le |\iota|$. -/
theorem algPrecondStopIter_le_card {A_s : Matrix ι ι ℂ} {t fprtol : ℝ}
    (hFP : IsUnit (fixedPointMatrix A_s t)) (hfprtol : 0 ≤ fprtol)
    (r : EuclideanSpace ℂ ι) :
    algPrecondStopIter A_s t fprtol r ≤ Fintype.card ι := by
  have hcard := card_satisfies_algPrecondGMRES_tol hFP hfprtol r
  have hex : ∃ k : ℕ,
      let rTilde :=
        (NumericalAnalysis.phiSeries 1 ((Complex.I * (t : ℂ)) • A_s)).toEuclideanLin r
      ‖rTilde - (fixedPointMatrix A_s t).toEuclideanLin (algPrecondGMRES A_s t k r)‖ ≤
        fprtol * ‖rTilde‖ :=
    ⟨Fintype.card ι, hcard⟩
  rw [algPrecondStopIter_def]
  split_ifs with h
  · exact Nat.find_le hcard
  · exact (h hex).elim

/-- **Inner-tolerance residual guarantee for `algPrecond`**: when $I - \exp(i t A_s)$ is
invertible and $0 \le \mathtt{fprtol}$, the stopping-step inner-GMRES iterate achieves the
relative residual tolerance $\mathtt{fprtol}$ on $(I - \exp(i t A_s)) w = \tilde{r}$. -/
theorem norm_sub_algPrecond_le {A_s : Matrix ι ι ℂ} {t fprtol : ℝ}
    (hFP : IsUnit (fixedPointMatrix A_s t)) (hfprtol : 0 ≤ fprtol)
    (r : EuclideanSpace ℂ ι) :
    let rTilde :=
      (NumericalAnalysis.phiSeries 1 ((Complex.I * (t : ℂ)) • A_s)).toEuclideanLin r
    ‖rTilde - (fixedPointMatrix A_s t).toEuclideanLin (algPrecond A_s t fprtol r)‖ ≤
      fprtol * ‖rTilde‖ := by
  have hex : ∃ k : ℕ,
      let rTilde :=
        (NumericalAnalysis.phiSeries 1 ((Complex.I * (t : ℂ)) • A_s)).toEuclideanLin r
      ‖rTilde - (fixedPointMatrix A_s t).toEuclideanLin (algPrecondGMRES A_s t k r)‖ ≤
        fprtol * ‖rTilde‖ :=
    ⟨Fintype.card ι, card_satisfies_algPrecondGMRES_tol hFP hfprtol r⟩
  intro rTilde
  rw [algPrecond_def, algPrecondStopIter_def]
  split_ifs with h
  · exact Nat.find_spec h
  · exact (h hex).elim

/-- **Forward error bound for the stopping-step preconditioner `algPrecond`**: when
$I - \exp(i t A_s)$ is invertible and $0 \le \mathtt{fprtol}$,
$\|\mathrm{algPrecond}(A_s, t, \mathtt{fprtol}, r) - w_{\mathrm{exact}}\|_2 \le
\|(I - \exp(i t A_s))^{-1}\|_{2 \to 2} \, \mathtt{fprtol} \, \|\tilde{r}\|_2$. -/
theorem norm_algPrecond_sub_algPrecondExact_le {A_s : Matrix ι ι ℂ} {t fprtol : ℝ}
    (hFP : IsUnit (fixedPointMatrix A_s t)) (hfprtol : 0 ≤ fprtol)
    (r : EuclideanSpace ℂ ι) :
    let rTilde :=
      (NumericalAnalysis.phiSeries 1 ((Complex.I * (t : ℂ)) • A_s)).toEuclideanLin r
    ‖algPrecond A_s t fprtol r - algPrecondExact A_s t r‖ ≤
      ‖(fixedPointMatrix A_s t)⁻¹‖ * fprtol * ‖rTilde‖ := by
  rw [algPrecond_def]
  exact norm_algPrecondGMRES_sub_algPrecondExact_le hFP (norm_sub_algPrecond_le hFP hfprtol r)

/-- **Zero-tolerance exactness of `algPrecond`**: when $I - \exp(i t A_s)$ is invertible and
$\mathtt{fprtol} = 0$, the stopping-step preconditioner coincides with `algPrecondExact`. -/
theorem algPrecond_zero_tol {A_s : Matrix ι ι ℂ} {t : ℝ}
    (hFP : IsUnit (fixedPointMatrix A_s t)) (r : EuclideanSpace ℂ ι) :
    algPrecond A_s t 0 r = algPrecondExact A_s t r := by
  have hle :
      ‖algPrecond A_s t 0 r - algPrecondExact A_s t r‖ ≤
        ‖(fixedPointMatrix A_s t)⁻¹‖ * (0 : ℝ) *
          ‖(NumericalAnalysis.phiSeries 1 ((Complex.I * (t : ℂ)) • A_s)).toEuclideanLin r‖ :=
    norm_algPrecond_sub_algPrecondExact_le hFP le_rfl r
  simp only [mul_zero, zero_mul] at hle
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hle)

end AlgorithmOne

end Papers.arxiv_2506_03617

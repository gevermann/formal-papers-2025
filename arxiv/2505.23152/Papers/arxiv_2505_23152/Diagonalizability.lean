module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Donghwa Kim, Jaewook Lee, Chulhee Yun,
   "Provable Benefit of Random Permutations over Uniform Sampling in Stochastic Coordinate
   Descent", arXiv:2505.23152, https://arxiv.org/abs/2505.23152. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2505_23152.Operators
public import PaperLib.LinearAlgebra.Matrix.Diagonalizable
public import Mathlib.Analysis.Matrix.Order

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Diagonalizability of RCD and RPCD Operators and RCD Asymptotic Limits

Formalizes Lemma 1 (`lem:diagonalizable`, Appendix A), the Sun--Ye projection factorization
(`eq:matrixamgm`, `eq:matrixamgm2`), and existence/equivalence of the asymptotic RCD convergence
rate limit for squared Euclidean norm and quadratic objective value under standard Lean axioms.

## Main declarations

- `tildeOp`, `tildeRcdOp`, `tildeRpcdOp`, `sqrtCongrEquiv`: similarity transformation
  $\widetilde{\mathcal{M}}_A(X) = A^{-1/2} \mathcal{M}_A(A^{1/2} X A^{1/2}) A^{-1/2}$
  (`eq:similaroperator`).
- `tildeRcdStep`, `tildeRpcdEpoch`, `tildeRcdKronMat`, `tildeRpcdKronMat`: conjugated iteration
  matrices (`eq:ttilde`) and symmetric Kronecker forms (PSD for RCD).
- `revPerm`, `rpcdPermMatrix_revPerm_gamma_transpose`, `tildeRpcdEpoch_revPerm`,
  `left_reversal_counterexample`: right-reversal complementary permutation $p'(i) = p(n+1-i)$ and
  a $3 \times 3$ counterexample for the left-reversal formula printed in `seca.tex:47`.
- `rcdOp_isDiagonalizable`, `rpcdOp_isDiagonalizable`: diagonalizability of
  $\mathcal{M}_A^{\mathrm{RCD}}$ and $\mathcal{M}_A^{\mathrm{RPCD}}$ (`lem:diagonalizable`).
- `rpcdEpochMatrix_eq_foldl`, `tildeRpcdEpoch_eq_foldl_tildeRcdStep`,
  `tildeRpcdEpoch_eq_foldl_proj`: Sun--Ye projection factorization (`eq:matrixamgm2`).
- `rcd_asymp_rate_exists`, `rcd_asymp_rate_quadObj_iff`, `rcd_asymp_rate_quadObj_exists`:
  existence and equivalence of asymptotic RCD limits.

## Source correspondence

Section 2.3 (`sec2.tex:227-250`, `lem:diagonalizable`, `eq:similaroperator`, `eq:ttilde`),
Appendix A (`seca.tex`), Section 4.3 (`sec4.tex:139-143`), and Appendix E.2 (`sece.tex:148-168`)
of `arXiv:2505.23152`.

## Formalization Notes

Appendix A (`seca.tex:47`) prints left reversal $p'(i) = (n+1) - p(i)$ instead of right reversal
$p'(i) = p((n+1) - i)$. `left_reversal_counterexample` refutes left reversal on a unit-diagonal
positive-definite $3 \times 3$ Hessian; `revPerm` restores the transpose identity.
-/

open scoped Matrix MatrixOrder Kronecker InnerProductSpace BigOperators

namespace Papers.arxiv_2505_23152

public section

variable {n : ℕ}

/-! ### Square-root matrix helpers -/

private theorem sqrt_transpose (A : Matrix (Fin n) (Fin n) ℝ) : (CFC.sqrt A)ᵀ = CFC.sqrt A := by
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg A)).isHermitian.eq

private theorem sqrt_mul_sqrt {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosSemidef) :
    CFC.sqrt A * CFC.sqrt A = A := CFC.sqrt_mul_sqrt_self A hA.nonneg

private theorem sqrt_mul_inv {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) :
    CFC.sqrt A * (CFC.sqrt A)⁻¹ = 1 :=
  Matrix.mul_nonsing_inv _
    ((Matrix.isUnit_iff_isUnit_det _).mp (hA.isStrictlyPositive.isUnit_cfcSqrt A))

private theorem inv_mul_sqrt {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) :
    (CFC.sqrt A)⁻¹ * CFC.sqrt A = 1 :=
  Matrix.nonsing_inv_mul _
    ((Matrix.isUnit_iff_isUnit_det _).mp (hA.isStrictlyPositive.isUnit_cfcSqrt A))

private theorem inv_sqrt_transpose (A : Matrix (Fin n) (Fin n) ℝ) :
    ((CFC.sqrt A)⁻¹)ᵀ = (CFC.sqrt A)⁻¹ := by rw [Matrix.transpose_nonsing_inv, sqrt_transpose]

/-! ### Similarity operator `eq:similaroperator` -/

/-- The similarity-transformed matrix operator
$\widetilde{\mathcal{M}}_A(X) = A^{-1/2} \mathcal{M}_A(A^{1/2} X A^{1/2}) A^{-1/2}$
(`eq:similaroperator`). -/
noncomputable def tildeOp (A : Matrix (Fin n) (Fin n) ℝ)
    (M : Module.End ℝ (Matrix (Fin n) (Fin n) ℝ)) :
    Module.End ℝ (Matrix (Fin n) (Fin n) ℝ) where
  toFun X := (CFC.sqrt A)⁻¹ * M (CFC.sqrt A * X * CFC.sqrt A) * (CFC.sqrt A)⁻¹
  map_add' _ _ := by simp only [Matrix.mul_add, Matrix.add_mul, map_add]
  map_smul' _ _ := by simp only [Matrix.mul_smul, Matrix.smul_mul, map_smul, RingHom.id_apply]

theorem tildeOp_apply (A : Matrix (Fin n) (Fin n) ℝ)
    (M : Module.End ℝ (Matrix (Fin n) (Fin n) ℝ)) (X : Matrix (Fin n) (Fin n) ℝ) :
    tildeOp A M X = (CFC.sqrt A)⁻¹ * M (CFC.sqrt A * X * CFC.sqrt A) * (CFC.sqrt A)⁻¹ := by rfl

/-- The similarity-transformed RCD operator $\widetilde{\mathcal{M}}_A^{\mathrm{RCD}}$. -/
noncomputable def tildeRcdOp (A : Matrix (Fin n) (Fin n) ℝ) :
    Module.End ℝ (Matrix (Fin n) (Fin n) ℝ) := tildeOp A (rcdOp A)

theorem tildeRcdOp_def (A : Matrix (Fin n) (Fin n) ℝ) : tildeRcdOp A = tildeOp A (rcdOp A) := by
  rfl

theorem tildeRcdOp_apply (A X : Matrix (Fin n) (Fin n) ℝ) :
    tildeRcdOp A X =
      (CFC.sqrt A)⁻¹ * rcdOp A (CFC.sqrt A * X * CFC.sqrt A) * (CFC.sqrt A)⁻¹ := by rfl

/-- The similarity-transformed RPCD operator $\widetilde{\mathcal{M}}_A^{\mathrm{RPCD}}$. -/
noncomputable def tildeRpcdOp (A : Matrix (Fin n) (Fin n) ℝ) :
    Module.End ℝ (Matrix (Fin n) (Fin n) ℝ) := tildeOp A (rpcdOp A)

theorem tildeRpcdOp_def (A : Matrix (Fin n) (Fin n) ℝ) : tildeRpcdOp A = tildeOp A (rpcdOp A) := by
  rfl

theorem tildeRpcdOp_apply (A X : Matrix (Fin n) (Fin n) ℝ) :
    tildeRpcdOp A X =
      (CFC.sqrt A)⁻¹ * rpcdOp A (CFC.sqrt A * X * CFC.sqrt A) * (CFC.sqrt A)⁻¹ := by rfl

/-- Linear equivalence $Y \mapsto A^{-1/2} Y A^{-1/2}$ on $n \times n$ real matrices for
positive-definite $A$. -/
noncomputable def sqrtCongrEquiv {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) :
    Matrix (Fin n) (Fin n) ℝ ≃ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ where
  toFun Y := (CFC.sqrt A)⁻¹ * Y * (CFC.sqrt A)⁻¹
  invFun X := CFC.sqrt A * X * CFC.sqrt A
  map_add' _ _ := by simp only [Matrix.mul_add, Matrix.add_mul]
  map_smul' _ _ := by simp only [Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply]
  left_inv _ := by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (CFC.sqrt A), sqrt_mul_inv hA, Matrix.one_mul, inv_mul_sqrt hA,
      Matrix.mul_one]
  right_inv _ := by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (CFC.sqrt A)⁻¹, inv_mul_sqrt hA, Matrix.one_mul, sqrt_mul_inv hA,
      Matrix.mul_one]

theorem sqrtCongrEquiv_apply {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    (Y : Matrix (Fin n) (Fin n) ℝ) :
    sqrtCongrEquiv hA Y = (CFC.sqrt A)⁻¹ * Y * (CFC.sqrt A)⁻¹ := by rfl

theorem sqrtCongrEquiv_symm_apply {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    (X : Matrix (Fin n) (Fin n) ℝ) :
    (sqrtCongrEquiv hA).symm X = CFC.sqrt A * X * CFC.sqrt A := by rfl

theorem tildeOp_eq_conj {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    (M : Module.End ℝ (Matrix (Fin n) (Fin n) ℝ)) : tildeOp A M = (sqrtCongrEquiv hA).conj M :=
  LinearMap.ext fun _ ↦ by
    rw [tildeOp_apply, LinearEquiv.conj_apply_apply, sqrtCongrEquiv_apply,
      sqrtCongrEquiv_symm_apply]

theorem tildeRcdOp_eq_conj {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) :
    tildeRcdOp A = (sqrtCongrEquiv hA).conj (rcdOp A) := tildeOp_eq_conj hA (rcdOp A)

theorem tildeRpcdOp_eq_conj {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) :
    tildeRpcdOp A = (sqrtCongrEquiv hA).conj (rpcdOp A) := tildeOp_eq_conj hA (rpcdOp A)

theorem rcdOp_pow_eq_conj_tildeRcdOp_pow {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    (X : Matrix (Fin n) (Fin n) ℝ) (T : ℕ) :
    (rcdOp A ^ T) X =
      CFC.sqrt A * ((tildeRcdOp A ^ T) ((CFC.sqrt A)⁻¹ * X * (CFC.sqrt A)⁻¹)) * CFC.sqrt A := by
  have hpow : ∀ k : ℕ, tildeRcdOp A ^ k = (sqrtCongrEquiv hA).conj (rcdOp A ^ k) := fun k ↦ by
    induction k with
    | zero => exact LinearMap.ext fun _ ↦ by simp [LinearEquiv.conj_apply_apply]
    | succ k ih =>
      refine LinearMap.ext fun Y ↦ ?_
      rw [pow_succ', mul_apply_eq_comp, ih, tildeRcdOp_eq_conj hA, LinearEquiv.conj_apply_apply,
        LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply, LinearEquiv.conj_apply_apply,
        pow_succ', mul_apply_eq_comp]
  have h1 := LinearMap.congr_fun (hpow T) (sqrtCongrEquiv hA X)
  rw [LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply] at h1
  have h2 := congr_arg (sqrtCongrEquiv hA).symm h1
  rw [LinearEquiv.symm_apply_apply, sqrtCongrEquiv_apply, sqrtCongrEquiv_symm_apply] at h2
  exact h2.symm

/-! ### Transformed iteration matrices (`eq:ttilde`) -/

/-- The conjugated single-step RCD matrix
$\widetilde{T}_{A,i}^{\mathrm{RCD}} = I - \frac{1}{a_{ii}} A^{1/2} E_i A^{1/2}$
(`seca.tex:24`). -/
noncomputable def tildeRcdStep (A : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    Matrix (Fin n) (Fin n) ℝ :=
  1 - (A i i)⁻¹ • (CFC.sqrt A * unitMat i * CFC.sqrt A)

theorem tildeRcdStep_def (A : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    tildeRcdStep A i = 1 - (A i i)⁻¹ • (CFC.sqrt A * unitMat i * CFC.sqrt A) := by rfl

private theorem mul_inv_sqrt_eq_sqrt {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) :
    A * (CFC.sqrt A)⁻¹ = CFC.sqrt A := by
  calc A * (CFC.sqrt A)⁻¹ = (CFC.sqrt A * CFC.sqrt A) * (CFC.sqrt A)⁻¹ := by
        rw [sqrt_mul_sqrt hA.posSemidef]
    _ = CFC.sqrt A := by rw [Matrix.mul_assoc, sqrt_mul_inv hA, Matrix.mul_one]

theorem tildeRcdStep_eq_conj {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) (i : Fin n) :
    tildeRcdStep A i = CFC.sqrt A * rcdStepMatrix A i * (CFC.sqrt A)⁻¹ := by
  rw [tildeRcdStep_def, rcdStepMatrix_def, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one,
    sqrt_mul_inv hA, Matrix.mul_smul, Matrix.smul_mul]
  congr 2; simp only [Matrix.mul_assoc, mul_inv_sqrt_eq_sqrt hA]

theorem tildeRcdStep_transpose (A : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    (tildeRcdStep A i)ᵀ = tildeRcdStep A i := by
  rw [tildeRcdStep_def, Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_smul,
    Matrix.transpose_mul, Matrix.transpose_mul, sqrt_transpose, unitMat_transpose,
    Matrix.mul_assoc]

theorem tildeRcdStep_isHermitian (A : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    (tildeRcdStep A i).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  exact tildeRcdStep_transpose A i

theorem tildeRcdStep_mul_self {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) (i : Fin n) :
    tildeRcdStep A i * tildeRcdStep A i = tildeRcdStep A i := by
  have hAii : A i i ≠ 0 := (hA.diag_pos (i := i)).ne'
  have hEAE : unitMat i * A * unitMat i = A i i • unitMat i := by
    ext r c
    simp only [Matrix.mul_apply, unitMat_apply, Matrix.smul_apply, smul_eq_mul]
    by_cases hc : c = i
    · subst hc; rw [Finset.sum_eq_single c]
      · by_cases hr : r = c
        · subst hr; rw [Finset.sum_eq_single r] <;> simp_all
        · simp [hr]
      · intro k _ hkc; simp [hkc]
      · exact fun h ↦ (h (Finset.mem_univ _)).elim
    · simp [hc]
  set P := CFC.sqrt A * unitMat i * CFC.sqrt A
  have hPsq : P * P = A i i • P := by
    calc P * P = CFC.sqrt A * (unitMat i * (CFC.sqrt A * CFC.sqrt A) * unitMat i) * CFC.sqrt A := by
          simp only [P, Matrix.mul_assoc]
      _ = A i i • P := by
          rw [sqrt_mul_sqrt hA.posSemidef, hEAE]; simp only [P, Matrix.mul_smul, Matrix.smul_mul]
  rw [tildeRcdStep_def]
  change (1 - (A i i)⁻¹ • P) * (1 - (A i i)⁻¹ • P) = 1 - (A i i)⁻¹ • P
  rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_smul, Matrix.one_mul, hPsq, smul_smul, smul_smul,
    mul_assoc, inv_mul_cancel₀ hAii, mul_one]
  abel

theorem tildeRcdStep_posSemidef {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) (i : Fin n) :
    (tildeRcdStep A i).PosSemidef := by
  have hfac : (tildeRcdStep A i)ᴴ * tildeRcdStep A i = tildeRcdStep A i := by
    rw [(tildeRcdStep_isHermitian A i).eq, tildeRcdStep_mul_self hA i]
  rw [← hfac]; exact Matrix.posSemidef_conjTranspose_mul_self _

/-- The conjugated one-epoch RPCD matrix
$\widetilde{T}_{A,p}^{\mathrm{RPCD}} = I - A^{1/2} P \Gamma_P^{-1} P^\top A^{1/2}$
(`seca.tex:43`). -/
noncomputable def tildeRpcdEpoch (A : Matrix (Fin n) (Fin n) ℝ) (p : Equiv.Perm (Fin n)) :
    Matrix (Fin n) (Fin n) ℝ :=
  1 - CFC.sqrt A * rpcdPermMatrix p * (gammaMatrix A p)⁻¹ * (rpcdPermMatrix p)ᵀ * CFC.sqrt A

theorem tildeRpcdEpoch_def (A : Matrix (Fin n) (Fin n) ℝ) (p : Equiv.Perm (Fin n)) :
    tildeRpcdEpoch A p =
      1 - CFC.sqrt A * rpcdPermMatrix p * (gammaMatrix A p)⁻¹ *
        (rpcdPermMatrix p)ᵀ * CFC.sqrt A := by rfl

theorem tildeRpcdEpoch_eq_conj {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    (p : Equiv.Perm (Fin n)) :
    tildeRpcdEpoch A p = CFC.sqrt A * rpcdEpochMatrix A p * (CFC.sqrt A)⁻¹ := by
  rw [tildeRpcdEpoch_def, rpcdEpochMatrix_def, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one,
    sqrt_mul_inv hA]
  congr 1; simp only [Matrix.mul_assoc, mul_inv_sqrt_eq_sqrt hA]

private theorem sqrt_conj_sum_eq {ι : Type*} [Fintype ι] {A : Matrix (Fin n) (Fin n) ℝ}
    (c : ℝ) (T T' : ι → Matrix (Fin n) (Fin n) ℝ)
    (hT : ∀ i, T' i = CFC.sqrt A * T i * (CFC.sqrt A)⁻¹) (X : Matrix (Fin n) (Fin n) ℝ) :
    (CFC.sqrt A)⁻¹ * (c • ∑ i : ι, (T i)ᵀ * (CFC.sqrt A * X * CFC.sqrt A) * T i) *
        (CFC.sqrt A)⁻¹ =
      c • ∑ i : ι, (T' i)ᵀ * X * T' i := by
  rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sum, Matrix.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hT i, Matrix.transpose_mul, Matrix.transpose_mul, inv_sqrt_transpose, sqrt_transpose]
  simp only [Matrix.mul_assoc]

theorem tildeRcdOp_eq_sum {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    (X : Matrix (Fin n) (Fin n) ℝ) :
    tildeRcdOp A X =
      (n : ℝ)⁻¹ • ∑ i : Fin n, (tildeRcdStep A i)ᵀ * X * tildeRcdStep A i := by
  rw [tildeRcdOp_apply, rcdOp_apply]
  exact sqrt_conj_sum_eq _ (rcdStepMatrix A) (tildeRcdStep A) (tildeRcdStep_eq_conj hA) X

theorem tildeRpcdOp_eq_sum {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    (X : Matrix (Fin n) (Fin n) ℝ) :
    tildeRpcdOp A X =
      ((Nat.factorial n : ℝ))⁻¹ •
        ∑ p : Equiv.Perm (Fin n), (tildeRpcdEpoch A p)ᵀ * X * tildeRpcdEpoch A p := by
  rw [tildeRpcdOp_apply, rpcdOp_apply]
  exact sqrt_conj_sum_eq _ (rpcdEpochMatrix A) (tildeRpcdEpoch A) (tildeRpcdEpoch_eq_conj hA) X

/-! ### Kronecker matrix representations -/

/-- The vectorized Kronecker matrix of $\widetilde{\mathcal{M}}_A^{\mathrm{RCD}}$. -/
noncomputable def tildeRcdKronMat (A : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ :=
  (n : ℝ)⁻¹ • ∑ i : Fin n, (tildeRcdStep A i)ᵀ ⊗ₖ (tildeRcdStep A i)ᵀ

theorem tildeRcdKronMat_def (A : Matrix (Fin n) (Fin n) ℝ) :
    tildeRcdKronMat A = (n : ℝ)⁻¹ • ∑ i : Fin n, (tildeRcdStep A i)ᵀ ⊗ₖ (tildeRcdStep A i)ᵀ := by
  rfl

/-- The vectorized Kronecker matrix of $\widetilde{\mathcal{M}}_A^{\mathrm{RPCD}}$. -/
noncomputable def tildeRpcdKronMat (A : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ :=
  ((Nat.factorial n : ℝ))⁻¹ •
    ∑ p : Equiv.Perm (Fin n), (tildeRpcdEpoch A p)ᵀ ⊗ₖ (tildeRpcdEpoch A p)ᵀ

theorem tildeRpcdKronMat_def (A : Matrix (Fin n) (Fin n) ℝ) :
    tildeRpcdKronMat A = ((Nat.factorial n : ℝ))⁻¹ •
      ∑ p : Equiv.Perm (Fin n), (tildeRpcdEpoch A p)ᵀ ⊗ₖ (tildeRpcdEpoch A p)ᵀ := by rfl

private theorem vec_sum_conj_eq_kronecker {ι : Type*} [Fintype ι] (c : ℝ)
    (T : ι → Matrix (Fin n) (Fin n) ℝ) (X : Matrix (Fin n) (Fin n) ℝ) :
    Matrix.vec (c • ∑ i : ι, (T i)ᵀ * X * T i) =
      (c • ∑ i : ι, (T i)ᵀ ⊗ₖ (T i)ᵀ) *ᵥ Matrix.vec X := by
  rw [Matrix.smul_mulVec, Matrix.sum_mulVec]
  ext p
  change (c • ∑ i : ι, (T i)ᵀ * X * T i) p.2 p.1 = _
  rw [Matrix.smul_apply, Matrix.sum_apply, Pi.smul_apply, Finset.sum_apply]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hk := Matrix.kronecker_mulVec_vec (T i)ᵀ X (T i)ᵀ
  rw [Matrix.transpose_transpose] at hk
  exact (congr_fun hk p).symm

theorem vec_tildeRcdOp_eq {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    (X : Matrix (Fin n) (Fin n) ℝ) :
    Matrix.vec (tildeRcdOp A X) = tildeRcdKronMat A *ᵥ Matrix.vec X := by
  rw [tildeRcdOp_eq_sum hA, tildeRcdKronMat_def]
  exact vec_sum_conj_eq_kronecker _ (tildeRcdStep A) X

theorem vec_tildeRpcdOp_eq {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    (X : Matrix (Fin n) (Fin n) ℝ) :
    Matrix.vec (tildeRpcdOp A X) = tildeRpcdKronMat A *ᵥ Matrix.vec X := by
  rw [tildeRpcdOp_eq_sum hA, tildeRpcdKronMat_def]
  exact vec_sum_conj_eq_kronecker _ (tildeRpcdEpoch A) X

theorem tildeRcdKronMat_posSemidef {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) :
    (tildeRcdKronMat A).PosSemidef := by
  rw [tildeRcdKronMat_def]
  refine Matrix.PosSemidef.smul ?_ (inv_nonneg.mpr (Nat.cast_nonneg n))
  refine Finset.sum_induction (p := Matrix.PosSemidef) _
    (fun _ _ h₁ h₂ ↦ h₁.add h₂) Matrix.PosSemidef.zero fun i _ ↦ ?_
  rw [tildeRcdStep_transpose]
  exact (tildeRcdStep_posSemidef hA i).kronecker (tildeRcdStep_posSemidef hA i)

theorem tildeRcdKronMat_isHermitian {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) :
    (tildeRcdKronMat A).IsHermitian :=
  (tildeRcdKronMat_posSemidef hA).isHermitian

/-! ### Right-reversal complementary permutation and left-reversal counterexample -/

/-- The right-reversal complementary permutation $p'(i) = p((n+1) - i)$ (in 0-based indexing,
`p (Fin.rev i)`), reversing the sequential coordinate-update order. -/
def revPerm (p : Equiv.Perm (Fin n)) : Equiv.Perm (Fin n) :=
  p * Fin.revPerm

theorem revPerm_def (p : Equiv.Perm (Fin n)) : revPerm p = p * Fin.revPerm := by rfl

@[simp]
theorem revPerm_apply (p : Equiv.Perm (Fin n)) (i : Fin n) : revPerm p i = p (Fin.rev i) := by rfl

@[simp]
theorem revPerm_revPerm (p : Equiv.Perm (Fin n)) : revPerm (revPerm p) = p := by
  ext i; simp [revPerm_apply]

private theorem inv_perm_gamma_perm {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    (q : Equiv.Perm (Fin n)) :
    (rpcdPermMatrix q * gammaMatrix A q * (rpcdPermMatrix q)ᵀ)⁻¹ =
      rpcdPermMatrix q * (gammaMatrix A q)⁻¹ * (rpcdPermMatrix q)ᵀ := by
  have hdetG : IsUnit (gammaMatrix A q).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_gammaMatrix_of_posDef hA q)
  refine Matrix.inv_eq_right_inv ?_
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (rpcdPermMatrix q)ᵀ, rpcdPermMatrix_transpose_mul, Matrix.one_mul,
    ← Matrix.mul_assoc (gammaMatrix A q), Matrix.mul_nonsing_inv _ hdetG, Matrix.one_mul,
    rpcdPermMatrix_mul_transpose]

theorem rpcdPermMatrix_revPerm_gamma_transpose {A : Matrix (Fin n) (Fin n) ℝ}
    (hsym : A.IsHermitian) (p : Equiv.Perm (Fin n)) :
    rpcdPermMatrix (revPerm p) * gammaMatrix A (revPerm p) * (rpcdPermMatrix (revPerm p))ᵀ =
      (rpcdPermMatrix p * gammaMatrix A p * (rpcdPermMatrix p)ᵀ)ᵀ := by
  have hAT : ∀ r c : Fin n, A r c = A c r := fun r c ↦ by
    simpa [Matrix.conjTranspose_apply] using (congr_fun (congr_fun hsym.eq r) c).symm
  have hinv : ∀ r : Fin n, (revPerm p)⁻¹ r = Fin.rev (p⁻¹ r) := fun r ↦ by
    rw [revPerm_def, mul_inv_rev]; rfl
  ext r c
  rw [Matrix.transpose_apply, rpcdPermMatrix_mul_mul_transpose, rpcdPermMatrix_mul_mul_transpose,
    gammaMatrix_apply, gammaMatrix_apply, hinv r, hinv c]
  rw [show revPerm p (Fin.rev (p⁻¹ r)) = r by simp [revPerm_apply],
    show revPerm p (Fin.rev (p⁻¹ c)) = c by simp [revPerm_apply],
    show p (p⁻¹ c) = c by simp, show p (p⁻¹ r) = r by simp, hAT r c]
  simp only [Fin.rev_le_rev]

theorem tildeRpcdEpoch_revPerm {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    (p : Equiv.Perm (Fin n)) :
    tildeRpcdEpoch A (revPerm p) = (tildeRpcdEpoch A p)ᵀ := by
  have hmid : rpcdPermMatrix (revPerm p) * (gammaMatrix A (revPerm p))⁻¹ *
        (rpcdPermMatrix (revPerm p))ᵀ =
      (rpcdPermMatrix p * (gammaMatrix A p)⁻¹ * (rpcdPermMatrix p)ᵀ)ᵀ := by
    rw [← inv_perm_gamma_perm hA (revPerm p), ← inv_perm_gamma_perm hA p,
      rpcdPermMatrix_revPerm_gamma_transpose hA.isHermitian p, Matrix.transpose_nonsing_inv]
  rw [tildeRpcdEpoch_def, tildeRpcdEpoch_def, Matrix.transpose_sub, Matrix.transpose_one]
  congr 1
  have hl : CFC.sqrt A * rpcdPermMatrix (revPerm p) * (gammaMatrix A (revPerm p))⁻¹ *
        (rpcdPermMatrix (revPerm p))ᵀ * CFC.sqrt A =
      CFC.sqrt A * (rpcdPermMatrix (revPerm p) * (gammaMatrix A (revPerm p))⁻¹ *
        (rpcdPermMatrix (revPerm p))ᵀ) * CFC.sqrt A := by simp only [Matrix.mul_assoc]
  rw [hl, hmid]
  simp only [Matrix.transpose_mul, sqrt_transpose, Matrix.mul_assoc]

theorem tildeRpcdKronMat_isHermitian {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) :
    (tildeRpcdKronMat A).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, tildeRpcdKronMat_def,
    Matrix.transpose_smul, Matrix.transpose_sum]
  congr 1
  have hterm : ∀ p : Equiv.Perm (Fin n),
      ((tildeRpcdEpoch A p)ᵀ ⊗ₖ (tildeRpcdEpoch A p)ᵀ)ᵀ =
        (tildeRpcdEpoch A (revPerm p))ᵀ ⊗ₖ (tildeRpcdEpoch A (revPerm p))ᵀ := fun p ↦ by
    rw [← Matrix.kroneckerMap_transpose, Matrix.transpose_transpose, tildeRpcdEpoch_revPerm hA p,
      Matrix.transpose_transpose]
  simp_rw [hterm]
  exact Equiv.sum_comp ⟨revPerm, revPerm, revPerm_revPerm, revPerm_revPerm⟩
    fun p ↦ (tildeRpcdEpoch A p)ᵀ ⊗ₖ (tildeRpcdEpoch A p)ᵀ

/-- Counterexample to the left-reversal formula $p_{\mathrm{left}}(i) = (n+1) - p(i)$ printed in
`seca.tex:47`: on the unit-diagonal positive-definite matrix $A = \mathrm{piMatrix}\, 3\, (1/2)$
and the transposition $p = (0\;1) \in S_3$, left reversal fails both
$P_{\mathrm{left}} \Gamma_{P_{\mathrm{left}}} P_{\mathrm{left}}^\top = (P \Gamma_P P^\top)^\top$
and $\widetilde{T}_{A, p_{\mathrm{left}}}^{\mathrm{RPCD}} =
(\widetilde{T}_{A, p}^{\mathrm{RPCD}})^\top$. -/
theorem left_reversal_counterexample :
    let A : Matrix (Fin 3) (Fin 3) ℝ := piMatrix 3 (1 / 2)
    let p : Equiv.Perm (Fin 3) := Equiv.swap 0 1
    let pLeft : Equiv.Perm (Fin 3) := Fin.revPerm * p
    A.PosDef ∧ IsUnitDiag A ∧
      (∀ i : Fin 3, pLeft i = Fin.rev (p i)) ∧
      rpcdPermMatrix pLeft * gammaMatrix A pLeft * (rpcdPermMatrix pLeft)ᵀ ≠
        (rpcdPermMatrix p * gammaMatrix A p * (rpcdPermMatrix p)ᵀ)ᵀ ∧
      tildeRpcdEpoch A pLeft ≠ (tildeRpcdEpoch A p)ᵀ := by
  intro A p pLeft
  have hA : A.PosDef := piMatrix_posDef (by norm_num) (by norm_num)
  have hne_mat :
      rpcdPermMatrix pLeft * gammaMatrix A pLeft * (rpcdPermMatrix pLeft)ᵀ ≠
        (rpcdPermMatrix p * gammaMatrix A p * (rpcdPermMatrix p)ᵀ)ᵀ := by
    intro heq
    have hent := congr_fun (congr_fun heq 0) 1
    rw [Matrix.transpose_apply, rpcdPermMatrix_mul_mul_transpose,
      rpcdPermMatrix_mul_mul_transpose, gammaMatrix_apply, gammaMatrix_apply,
      show p⁻¹ (0 : Fin 3) = 1 by decide, show p⁻¹ (1 : Fin 3) = 0 by decide,
      show pLeft⁻¹ (0 : Fin 3) = 2 by decide, show pLeft⁻¹ (1 : Fin 3) = 0 by decide,
      show pLeft (2 : Fin 3) = 0 by decide, show pLeft (0 : Fin 3) = 1 by decide] at hent
    simp only [Fin.isValue, show (0 : Fin 3) ≤ 2 by decide, ↓reduceIte,
      show ¬ ((1 : Fin 3) ≤ 0) by decide] at hent
    have hA01 : A 0 1 = 1 / 2 := by simp [A]; norm_num
    rw [hA01] at hent; norm_num at hent
  have hne_tilde : tildeRpcdEpoch A pLeft ≠ (tildeRpcdEpoch A p)ᵀ := by
    intro heq
    rw [← tildeRpcdEpoch_revPerm hA p, tildeRpcdEpoch_def, tildeRpcdEpoch_def] at heq
    have hmid : (rpcdPermMatrix pLeft * gammaMatrix A pLeft * (rpcdPermMatrix pLeft)ᵀ)⁻¹ =
        (rpcdPermMatrix (revPerm p) * gammaMatrix A (revPerm p) *
          (rpcdPermMatrix (revPerm p))ᵀ)⁻¹ := by
      rw [inv_perm_gamma_perm hA pLeft, inv_perm_gamma_perm hA (revPerm p)]
      apply (sqrtCongrEquiv hA).symm.injective
      have h1 := congr_arg (fun M ↦ 1 - M) heq
      rw [sub_sub_cancel, sub_sub_cancel] at h1
      simpa only [sqrtCongrEquiv_symm_apply, Matrix.mul_assoc] using h1
    have hunit : ∀ q : Equiv.Perm (Fin 3),
        IsUnit (rpcdPermMatrix q * gammaMatrix A q * (rpcdPermMatrix q)ᵀ) := fun q ↦ by
      have hPq : IsUnit (rpcdPermMatrix q) :=
        ⟨⟨rpcdPermMatrix q, (rpcdPermMatrix q)ᵀ, rpcdPermMatrix_mul_transpose q,
          rpcdPermMatrix_transpose_mul q⟩, rfl⟩
      exact (hPq.mul (isUnit_gammaMatrix_of_posDef hA q)).mul
        ⟨⟨(rpcdPermMatrix q)ᵀ, rpcdPermMatrix q, rpcdPermMatrix_transpose_mul q,
          rpcdPermMatrix_mul_transpose q⟩, rfl⟩
    have h2 := congr_arg Inv.inv hmid
    rw [Matrix.nonsing_inv_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp (hunit pLeft)),
      Matrix.nonsing_inv_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp (hunit (revPerm p))),
      rpcdPermMatrix_revPerm_gamma_transpose hA.isHermitian p] at h2
    exact hne_mat h2
  exact ⟨hA, piMatrix_isUnitDiag 3 (1 / 2), fun _ ↦ rfl, hne_mat, hne_tilde⟩

/-! ### Diagonalizability (`lem:diagonalizable`) -/

private noncomputable def vecLinearEquiv (n : ℕ) :
    Matrix (Fin n) (Fin n) ℝ ≃ₗ[ℝ] (Fin n × Fin n → ℝ) where
  toFun := Matrix.vec
  invFun v := Matrix.of fun i j ↦ v (j, i)
  map_add' := Matrix.vec_add
  map_smul' := Matrix.vec_smul
  left_inv _ := rfl
  right_inv _ := rfl

private theorem isDiagonalizable_of_vec_hermitian {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    {M : Module.End ℝ (Matrix (Fin n) (Fin n) ℝ)} {K : Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ}
    (hvec : ∀ X, Matrix.vec (tildeOp A M X) = K *ᵥ Matrix.vec X) (hK : K.IsHermitian) :
    Module.End.IsDiagonalizable M := by
  rw [← (sqrtCongrEquiv hA).isDiagonalizable_conj_iff, ← tildeOp_eq_conj hA M,
    ← (vecLinearEquiv n).isDiagonalizable_conj_iff]
  have hconj : (vecLinearEquiv n).conj (tildeOp A M) = Matrix.toLin' K := by
    refine LinearMap.ext fun v ↦ ?_
    rw [LinearEquiv.conj_apply_apply]
    change Matrix.vec (tildeOp A M ((vecLinearEquiv n).symm v)) = K *ᵥ v
    rw [hvec]
    rfl
  rw [hconj]
  have hdiag : K.IsDiagonalizable := by
    refine ⟨Unitary.toUnits hK.eigenvectorUnitary, hK.eigenvalues, ?_⟩
    have hspec := hK.conjStarAlgAut_star_eigenvectorUnitary
    rw [Unitary.conjStarAlgAut_star_apply] at hspec
    simpa [Function.comp_def] using hspec
  exact hdiag.isDiagonalizable_toLin'

/-- Diagonalizability of $\mathcal{M}_A^{\mathrm{RCD}}$ (`lem:diagonalizable`): for any
positive-definite Hessian $A$, the linear matrix operator $\mathcal{M}_A^{\mathrm{RCD}}$ is
diagonalizable. -/
theorem rcdOp_isDiagonalizable {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) :
    Module.End.IsDiagonalizable (rcdOp A) :=
  isDiagonalizable_of_vec_hermitian hA (vec_tildeRcdOp_eq hA) (tildeRcdKronMat_isHermitian hA)

/-- Diagonalizability of $\mathcal{M}_A^{\mathrm{RPCD}}$ (`lem:diagonalizable`): for any
positive-definite Hessian $A$, the linear matrix operator $\mathcal{M}_A^{\mathrm{RPCD}}$ is
diagonalizable. -/
theorem rpcdOp_isDiagonalizable {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) :
    Module.End.IsDiagonalizable (rpcdOp A) :=
  isDiagonalizable_of_vec_hermitian hA (vec_tildeRpcdOp_eq hA) (tildeRpcdKronMat_isHermitian hA)

/-! ### Sun--Ye projection factorization (`eq:matrixamgm`, `eq:matrixamgm2`) -/

/-- One-epoch RPCD matrix factored as the ordered product
$T_{A, p(n-1)}^{\mathrm{RCD}} \cdots T_{A, p(0)}^{\mathrm{RCD}}$. -/
theorem rpcdEpochMatrix_eq_foldl {A : Matrix (Fin n) (Fin n) ℝ} (hdiag : ∀ i, A i i ≠ 0)
    (p : Equiv.Perm (Fin n)) :
    rpcdEpochMatrix A p = Fin.foldl n (fun acc ℓ ↦ rcdStepMatrix A (p ℓ) * acc) 1 := by
  have hact : ∀ x : EuclideanSpace ℝ (Fin n),
      (rpcdEpochMatrix A p).toEuclideanLin x =
        (Fin.foldl n (fun acc ℓ ↦ rcdStepMatrix A (p ℓ) * acc) 1).toEuclideanLin x := fun x ↦ by
    rw [← rpcdEpochStep_eq_mulVec hdiag p x, rpcdEpochStep_def]
    have hfold : ∀ (k : ℕ) (hk : k ≤ n),
        Fin.foldl k (fun acc (ℓ : Fin k) ↦ cdStep A (p ⟨ℓ.val, by omega⟩) acc) x =
          (Fin.foldl k (fun acc (ℓ : Fin k) ↦
            rcdStepMatrix A (p ⟨ℓ.val, by omega⟩) * acc) 1).toEuclideanLin x := fun k ↦ by
      induction k with
      | zero =>
        intro _; simp only [Fin.foldl_zero]; apply WithLp.ofLp_injective 2
        change WithLp.ofLp x = (1 : Matrix (Fin n) (Fin n) ℝ) *ᵥ WithLp.ofLp x
        rw [Matrix.one_mulVec]
      | succ k ih =>
        intro hk
        rw [Fin.foldl_succ_last, Fin.foldl_succ_last]
        simp only [Fin.val_castSucc, Fin.val_last]
        rw [ih (Nat.le_of_succ_le hk), cdStep_def]; apply WithLp.ofLp_injective 2
        change rcdStepMatrix A _ *ᵥ (_ *ᵥ WithLp.ofLp x) = (rcdStepMatrix A _ * _) *ᵥ WithLp.ofLp x
        rw [Matrix.mulVec_mulVec]
    exact hfold n le_rfl
  ext r c
  have hc := congr_arg (fun y : EuclideanSpace ℝ (Fin n) ↦ y r)
    (hact (WithLp.toLp 2 (Pi.single c (1 : ℝ))))
  change (rpcdEpochMatrix A p *ᵥ Pi.single c (1 : ℝ)) r =
    (Fin.foldl n (fun acc ℓ ↦ rcdStepMatrix A (p ℓ) * acc) 1 *ᵥ Pi.single c (1 : ℝ)) r at hc
  simpa [Matrix.mulVec_single] using hc

/-- Conjugated one-epoch RPCD matrix factored as the ordered product
$\widetilde{T}_{A, p(n-1)}^{\mathrm{RCD}} \cdots \widetilde{T}_{A, p(0)}^{\mathrm{RCD}}$. -/
theorem tildeRpcdEpoch_eq_foldl_tildeRcdStep {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    (p : Equiv.Perm (Fin n)) :
    tildeRpcdEpoch A p = Fin.foldl n (fun acc ℓ ↦ tildeRcdStep A (p ℓ) * acc) 1 := by
  rw [tildeRpcdEpoch_eq_conj hA p,
    rpcdEpochMatrix_eq_foldl (fun i ↦ (hA.diag_pos (i := i)).ne') p]
  have hfold : ∀ (k : ℕ) (hk : k ≤ n),
      CFC.sqrt A * (Fin.foldl k (fun acc (ℓ : Fin k) ↦
          rcdStepMatrix A (p ⟨ℓ.val, by omega⟩) * acc) 1) * (CFC.sqrt A)⁻¹ =
        Fin.foldl k (fun acc (ℓ : Fin k) ↦ tildeRcdStep A (p ⟨ℓ.val, by omega⟩) * acc) 1 := by
    intro k; induction k with
    | zero => intro _; simp only [Fin.foldl_zero, Matrix.mul_one, sqrt_mul_inv hA]
    | succ k ih =>
      intro hk
      rw [Fin.foldl_succ_last, Fin.foldl_succ_last]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [← ih (Nat.le_of_succ_le hk), tildeRcdStep_eq_conj hA]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (CFC.sqrt A)⁻¹, inv_mul_sqrt hA, Matrix.one_mul]
  exact hfold n le_rfl

/-- Under unit diagonals, $\widetilde{T}_{A,i}^{\mathrm{RCD}} = I - v_i v_i^\top$, where $v_i$ is
the $i$-th column of $A^{1/2}$ (`sec4.tex:143`, `sece.tex:159`). -/
theorem tildeRcdStep_eq_one_sub_vecMulVec {A : Matrix (Fin n) (Fin n) ℝ} (hu : IsUnitDiag A)
    (i : Fin n) :
    tildeRcdStep A i =
      1 - Matrix.vecMulVec (fun r ↦ CFC.sqrt A r i) (fun r ↦ CFC.sqrt A r i) := by
  rw [tildeRcdStep_def, hu.apply i, inv_one, one_smul]
  congr 1; ext r c
  rw [Matrix.vecMulVec_apply, Matrix.mul_apply, Finset.sum_eq_single i]
  · rw [Matrix.mul_apply, Finset.sum_eq_single i]
    · simp only [unitMat_apply, and_self, ↓reduceIte, mul_one]
      have hsym := congr_fun (congr_fun (sqrt_transpose A) c) i
      simp only [Matrix.transpose_apply] at hsym; rw [hsym]
    · intro k _ hki; simp [hki]
    · exact fun h ↦ (h (Finset.mem_univ _)).elim
  · intro k _ hki
    have h0 : (CFC.sqrt A * unitMat i) r k = 0 := by
      rw [Matrix.mul_apply]; exact Finset.sum_eq_zero fun _ _ ↦ by simp [hki]
    rw [h0, zero_mul]
  · exact fun h ↦ (h (Finset.mem_univ _)).elim

/-- Sun--Ye projection factorization (`eq:matrixamgm`, `eq:matrixamgm2`): for a unit-diagonal
positive-definite Hessian $A$, $\widetilde{T}_{A, p}^{\mathrm{RPCD}} = Z_{p(n-1)} \cdots Z_{p(0)}$
where $Z_i = I - v_i v_i^\top$ and $v_i$ is the $i$-th column of $A^{1/2}$. -/
theorem tildeRpcdEpoch_eq_foldl_proj {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    (hu : IsUnitDiag A) (p : Equiv.Perm (Fin n)) :
    tildeRpcdEpoch A p =
      Fin.foldl n (fun acc ℓ ↦
        (1 - Matrix.vecMulVec (fun r ↦ CFC.sqrt A r (p ℓ))
          (fun r ↦ CFC.sqrt A r (p ℓ))) * acc) 1 := by
  rw [tildeRpcdEpoch_eq_foldl_tildeRcdStep hA p]
  simp_rw [tildeRcdStep_eq_one_sub_vecMulVec hu]

/-! ### RCD asymptotic rate existence and norm/function-value equivalence -/

private theorem tendsto_const_rpow_inv {c : ℝ} (hc : 0 < c) :
    Filter.Tendsto (fun T : ℕ ↦ c ^ ((T : ℝ)⁻¹)) Filter.atTop (nhds 1) := by
  have hinv : Filter.Tendsto (fun T : ℕ ↦ ((T : ℝ)⁻¹)) Filter.atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  simpa only [Real.rpow_zero] using (tendsto_const_nhds (x := c)).rpow hinv (Or.inl hc.ne')

/-- Multiplicative constant sandwich preserves the $T$-th-root asymptotic limit. -/
theorem tendsto_rpow_inv_of_const_bounds {f g : ℕ → ℝ} {c₁ c₂ L : ℝ}
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hf : ∀ T, 0 ≤ f T)
    (hlow : ∀ T, c₁ * f T ≤ g T) (hhigh : ∀ T, g T ≤ c₂ * f T)
    (hlim : Filter.Tendsto (fun T : ℕ ↦ (f T) ^ ((T : ℝ)⁻¹)) Filter.atTop (nhds L)) :
    Filter.Tendsto (fun T : ℕ ↦ (g T) ^ ((T : ℝ)⁻¹)) Filter.atTop (nhds L) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (by simpa only [one_mul] using (tendsto_const_rpow_inv hc₁).mul hlim)
    (by simpa only [one_mul] using (tendsto_const_rpow_inv hc₂).mul hlim) ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 1] with T _
    rw [← Real.mul_rpow hc₁.le (hf T)]
    exact Real.rpow_le_rpow (mul_nonneg hc₁.le (hf T)) (hlow T) (inv_nonneg.mpr (Nat.cast_nonneg T))
  · filter_upwards [Filter.eventually_ge_atTop 1] with T _
    rw [← Real.mul_rpow hc₂.le (hf T)]
    exact Real.rpow_le_rpow ((mul_nonneg hc₁.le (hf T)).trans (hlow T)) (hhigh T)
      (inv_nonneg.mpr (Nat.cast_nonneg T))

private theorem tendsto_rpow_inv_of_nonneg_eigen_sum {ι : Type*} [Fintype ι]
    (c μ : ι → ℝ) (hμ : ∀ k, 0 ≤ μ k) (hnn : ∀ T : ℕ, 0 ≤ ∑ k : ι, c k * (μ k) ^ T) :
    ∃ L : ℝ, 0 ≤ L ∧
      Filter.Tendsto (fun T : ℕ ↦ (∑ k : ι, c k * (μ k) ^ T) ^ ((T : ℝ)⁻¹))
        Filter.atTop (nhds L) := by
  classical
  let vals : Finset ℝ := Finset.univ.image μ
  let coeff : ℝ → ℝ := fun r ↦ ∑ k ∈ Finset.univ.filter (fun k ↦ μ k = r), c k
  have hgroup : ∀ T : ℕ, ∑ k : ι, c k * (μ k) ^ T = ∑ r ∈ vals, coeff r * r ^ T := fun T ↦ by
    rw [← Finset.sum_fiberwise_of_maps_to (g := μ) (t := vals)
      (fun k _ ↦ Finset.mem_image_of_mem μ (Finset.mem_univ k))]
    exact Finset.sum_congr rfl fun r _ ↦ by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun k hk ↦ by rw [(Finset.mem_filter.mp hk).2]
  let posVals : Finset ℝ := vals.filter (fun r ↦ 0 < r ∧ coeff r ≠ 0)
  have hpos_sum : ∀ T : ℕ, 1 ≤ T →
      ∑ k : ι, c k * (μ k) ^ T = ∑ r ∈ posVals, coeff r * r ^ T := fun T hT ↦ by
    rw [hgroup T]; symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun r hr hnot ↦ ?_
    rcases Finset.mem_image.mp hr with ⟨k, _, rfl⟩
    by_cases hc0 : coeff (μ k) = 0
    · simp [hc0]
    · have hr0 : μ k = 0 := le_antisymm
        (not_lt.mp fun hp ↦ hnot (Finset.mem_filter.mpr ⟨hr, hp, hc0⟩)) (hμ k)
      rw [hr0, zero_pow (by omega : T ≠ 0), mul_zero]
  by_cases hempty : posVals = ∅
  · refine ⟨0, le_rfl, tendsto_const_nhds.congr' ?_⟩
    filter_upwards [Filter.eventually_ge_atTop 1] with T hT
    rw [hpos_sum T hT, hempty, Finset.sum_empty]
    exact (Real.zero_rpow (inv_ne_zero (Nat.cast_ne_zero.mpr (by omega)))).symm
  · have hne : posVals.Nonempty := Finset.nonempty_iff_ne_empty.mpr hempty
    set lam := posVals.max' hne
    have hlam_mem : lam ∈ posVals := Finset.max'_mem posVals hne
    have hlam_pos : 0 < lam := (Finset.mem_filter.mp hlam_mem).2.1
    have hlam_coeff_ne : coeff lam ≠ 0 := (Finset.mem_filter.mp hlam_mem).2.2
    have hrest_lim : Filter.Tendsto
        (fun T : ℕ ↦ ∑ r ∈ posVals.erase lam, coeff r * (r / lam) ^ T) Filter.atTop (nhds 0) := by
      have hterm : ∀ r ∈ posVals.erase lam,
          Filter.Tendsto (fun T : ℕ ↦ coeff r * (r / lam) ^ T) Filter.atTop (nhds 0) := by
        intro r hr
        have hr_mem : r ∈ posVals := Finset.mem_of_mem_erase hr
        have hr_pos : 0 < r := (Finset.mem_filter.mp hr_mem).2.1
        have hr_lt : r < lam :=
          lt_of_le_of_ne (Finset.le_max' posVals r hr_mem) (Finset.ne_of_mem_erase hr)
        simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one
          (div_nonneg hr_pos.le hlam_pos.le) ((div_lt_one hlam_pos).mpr hr_lt)).const_mul _
      have hsum : ∀ s : Finset ℝ, (∀ r ∈ s, Filter.Tendsto (fun T : ℕ ↦ coeff r * (r / lam) ^ T)
          Filter.atTop (nhds 0)) →
          Filter.Tendsto (fun T : ℕ ↦ ∑ r ∈ s, coeff r * (r / lam) ^ T) Filter.atTop (nhds 0) := by
        intro s; induction s using Finset.induction_on with
        | empty => intro _; simp
        | insert a s ha ih =>
          intro hs; simp_rw [Finset.sum_insert ha]
          simpa only [add_zero] using (hs a (Finset.mem_insert_self a s)).add
            (ih fun b hb ↦ hs b (Finset.mem_insert_of_mem hb))
      exact hsum _ hterm
    have hratio_lim : Filter.Tendsto
        (fun T : ℕ ↦ (∑ k : ι, c k * (μ k) ^ T) / lam ^ T) Filter.atTop (nhds (coeff lam)) := by
      have hadd_lim : Filter.Tendsto
          (fun T : ℕ ↦ coeff lam + ∑ r ∈ posVals.erase lam, coeff r * (r / lam) ^ T)
          Filter.atTop (nhds (coeff lam)) := by
        simpa only [add_zero] using tendsto_const_nhds.add hrest_lim
      refine hadd_lim.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop 1] with T hT
      rw [hpos_sum T hT, ← Finset.add_sum_erase _ _ hlam_mem, add_div,
        mul_div_cancel_right₀ _ (pow_ne_zero T hlam_pos.ne'), Finset.sum_div]
      congr 1; exact Finset.sum_congr rfl fun r _ ↦ by rw [div_pow, mul_div_assoc]
    have hcoeff_pos : 0 < coeff lam := lt_of_le_of_ne
      (ge_of_tendsto hratio_lim (Filter.Eventually.of_forall fun T ↦
        div_nonneg (hnn T) (pow_nonneg hlam_pos.le T)))
      hlam_coeff_ne.symm
    have hratio_rpow : Filter.Tendsto
        (fun T : ℕ ↦ ((∑ k : ι, c k * (μ k) ^ T) / lam ^ T) ^ ((T : ℝ)⁻¹))
        Filter.atTop (nhds 1) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
        (tendsto_const_rpow_inv (half_pos hcoeff_pos))
        (tendsto_const_rpow_inv (by linarith : 0 < 2 * coeff lam)) ?_ ?_
      · filter_upwards [hratio_lim.eventually (Ici_mem_nhds (half_lt_self hcoeff_pos)),
          Filter.eventually_ge_atTop 1] with T hlo _
        exact Real.rpow_le_rpow (half_pos hcoeff_pos).le hlo (inv_nonneg.mpr (Nat.cast_nonneg T))
      · filter_upwards [hratio_lim.eventually
            (Iic_mem_nhds (by linarith : coeff lam < 2 * coeff lam)),
          Filter.eventually_ge_atTop 1] with T hhi _
        exact Real.rpow_le_rpow (div_nonneg (hnn T) (pow_nonneg hlam_pos.le T)) hhi
          (inv_nonneg.mpr (Nat.cast_nonneg T))
    have hmul_lim : Filter.Tendsto
        (fun T : ℕ ↦ ((∑ k : ι, c k * (μ k) ^ T) / lam ^ T) ^ ((T : ℝ)⁻¹) * lam)
        Filter.atTop (nhds lam) := by simpa only [one_mul] using hratio_rpow.mul_const lam
    refine ⟨lam, hlam_pos.le, hmul_lim.congr' ?_⟩
    filter_upwards [Filter.eventually_ge_atTop 1] with T hT
    have hTne : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hpow_inv : (lam ^ T) ^ ((T : ℝ)⁻¹) = lam := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hlam_pos.le, mul_inv_cancel₀ hTne, Real.rpow_one]
    have h1 := Real.mul_rpow (div_nonneg (hnn T) (pow_nonneg hlam_pos.le T))
      (pow_nonneg hlam_pos.le T) (z := (T : ℝ)⁻¹)
    rw [div_mul_cancel₀ _ (pow_ne_zero T hlam_pos.ne'), hpow_inv] at h1
    exact h1.symm

private theorem toEuclideanLin_pow_eigenvectorBasis {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : M.IsHermitian) (k : ι) (T : ℕ) :
    (M ^ T).toEuclideanLin (hM.eigenvectorBasis k) =
      (hM.eigenvalues k) ^ T • hM.eigenvectorBasis k := by
  induction T with
  | zero =>
    simp only [pow_zero, one_smul]; apply WithLp.ofLp_injective 2
    change (1 : Matrix ι ι ℝ) *ᵥ (hM.eigenvectorBasis k).ofLp = (hM.eigenvectorBasis k).ofLp
    rw [Matrix.one_mulVec]
  | succ T ih =>
    have hmul : (M ^ (T + 1)).toEuclideanLin (hM.eigenvectorBasis k) =
        M.toEuclideanLin ((M ^ T).toEuclideanLin (hM.eigenvectorBasis k)) := by
      apply WithLp.ofLp_injective 2
      change (M ^ (T + 1)) *ᵥ _ = M *ᵥ ((M ^ T) *ᵥ _); rw [pow_succ', Matrix.mulVec_mulVec]
    rw [hmul, ih, map_smul, hM.toEuclideanLin_eigenvectorBasis k, smul_smul,
      RCLike.ofReal_real_eq_id, id_eq, ← pow_succ]

/-- Existence of the asymptotic RCD convergence rate limit for every positive-definite Hessian $A$
and every nonzero initialization $x_0 \in \mathbb{R}^n$. -/
theorem rcd_asymp_rate_exists [NeZero n] {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ≠ 0) :
    ∃ L : ℝ, 0 ≤ L ∧
      Filter.Tendsto (fun T : ℕ ↦ (rcdExpNormSq A x₀ T / ‖x₀‖ ^ 2) ^ ((T : ℝ)⁻¹))
        Filter.atTop (nhds L) := by
  set M := tildeRcdKronMat A
  have hM_psd : M.PosSemidef := tildeRcdKronMat_posSemidef hA
  have hM_herm : M.IsHermitian := hM_psd.isHermitian
  set u : Fin n → ℝ := CFC.sqrt A *ᵥ WithLp.ofLp x₀
  set W : Matrix (Fin n) (Fin n) ℝ := Matrix.vecMulVec u u
  set B : Matrix (Fin n) (Fin n) ℝ :=
    (CFC.sqrt A)⁻¹ * (1 : Matrix (Fin n) (Fin n) ℝ) * (CFC.sqrt A)⁻¹
  have hvec_pow : ∀ T : ℕ, Matrix.vec ((tildeRcdOp A ^ T) B) = (M ^ T) *ᵥ Matrix.vec B := fun T ↦ by
    induction T with
    | zero => simp only [pow_zero, one_apply_eq_self, Matrix.one_mulVec]
    | succ T ih =>
      rw [pow_succ', mul_apply_eq_comp, vec_tildeRcdOp_eq hA, ih, Matrix.mulVec_mulVec, ← pow_succ']
  have hnorm_pos : 0 < ‖x₀‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx₀)
  let w : EuclideanSpace ℝ (Fin n × Fin n) := WithLp.toLp 2 (Matrix.vec W)
  let z : EuclideanSpace ℝ (Fin n × Fin n) := WithLp.toLp 2 (Matrix.vec B)
  let b := hM_herm.eigenvectorBasis
  let c : Fin n × Fin n → ℝ := fun k ↦ (⟪b k, w⟫_ℝ * ⟪b k, z⟫_ℝ) / ‖x₀‖ ^ 2
  have hexpr : ∀ T : ℕ,
      rcdExpNormSq A x₀ T / ‖x₀‖ ^ 2 = ∑ k : Fin n × Fin n, c k * (hM_herm.eigenvalues k) ^ T := by
    intro T
    have hdot : rcdExpNormSq A x₀ T = Matrix.vec W ⬝ᵥ ((M ^ T) *ᵥ Matrix.vec B) := by
      rw [rcdExpNormSq_eq_dotProduct, rcdOp_pow_eq_conj_tildeRcdOp_pow hA 1 T, ← hvec_pow T]
      set Y := (tildeRcdOp A ^ T) B
      have hquad : WithLp.ofLp x₀ ⬝ᵥ ((CFC.sqrt A * Y * CFC.sqrt A) *ᵥ WithLp.ofLp x₀) =
          u ⬝ᵥ (Y *ᵥ u) := by
        rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
          Matrix.dotProduct_mulVec]
        rw [show WithLp.ofLp x₀ ᵥ* CFC.sqrt A = u by
          rw [← sqrt_transpose A, Matrix.vecMul_transpose]]
      rw [hquad, Matrix.vec_dotProduct_vec]
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, dotProduct, Matrix.mulVec,
        W, Matrix.transpose_apply, Matrix.vecMulVec_apply]
      simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    have hinner : Matrix.vec W ⬝ᵥ ((M ^ T) *ᵥ Matrix.vec B) =
        ∑ k : Fin n × Fin n, (⟪b k, w⟫_ℝ * ⟪b k, z⟫_ℝ) * (hM_herm.eigenvalues k) ^ T := by
      have h1 : Matrix.vec W ⬝ᵥ ((M ^ T) *ᵥ Matrix.vec B) = ⟪w, (M ^ T).toEuclideanLin z⟫_ℝ := by
        rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]; rfl
      have hMz : (M ^ T).toEuclideanLin z =
          ∑ k : Fin n × Fin n, (⟪b k, z⟫_ℝ * (hM_herm.eigenvalues k) ^ T) • b k := by
        conv_lhs => rw [(b.sum_repr' z).symm]
        rw [map_sum]
        exact Finset.sum_congr rfl fun k _ ↦ by
          rw [map_smul, toEuclideanLin_pow_eigenvectorBasis hM_herm k T, smul_smul]
      rw [h1, hMz, inner_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [inner_smul_right, real_inner_comm w (b k)]; ring
    rw [hdot, hinner, Finset.sum_div]
    exact Finset.sum_congr rfl fun k _ ↦ by simp only [c]; ring
  obtain ⟨L, hL0, hL⟩ := tendsto_rpow_inv_of_nonneg_eigen_sum c hM_herm.eigenvalues
    hM_psd.eigenvalues_nonneg fun T ↦ by
      rw [← hexpr T]; exact div_nonneg (rcdExpNormSq_nonneg A x₀ T) hnorm_pos.le
  exact ⟨L, hL0, by simpa only [← hexpr] using hL⟩

/-- For any positive-definite Hessian $A$ and nonzero $x_0$, the asymptotic RCD convergence rate
limits for squared Euclidean norm and quadratic objective value coincide (`sec3.tex:126-133`). -/
theorem rcd_asymp_rate_quadObj_iff [NeZero n] {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ≠ 0) (L : ℝ) :
    Filter.Tendsto (fun T : ℕ ↦ (rcdExpNormSq A x₀ T / ‖x₀‖ ^ 2) ^ ((T : ℝ)⁻¹))
        Filter.atTop (nhds L) ↔
      Filter.Tendsto (fun T : ℕ ↦ (rcdExpQuad A A x₀ T / quadObj A x₀) ^ ((T : ℝ)⁻¹))
        Filter.atTop (nhds L) := by
  have hmin_pos : 0 < hA.isHermitian.minEigenvalue := hA.minEigenvalue_pos
  have hmax_pos : 0 < hA.isHermitian.maxEigenvalue :=
    lt_of_lt_of_le hmin_pos hA.isHermitian.minEigenvalue_le_maxEigenvalue
  have hq0_pos : 0 < quadObj A x₀ := quadObj_pos_of_posDef hA hx₀
  have hnorm_pos : 0 < ‖x₀‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx₀)
  have hpt : ∀ x : EuclideanSpace ℝ (Fin n),
      (hA.isHermitian.minEigenvalue / 2) * ‖x‖ ^ 2 ≤ quadObj A x ∧
        quadObj A x ≤ (hA.isHermitian.maxEigenvalue / 2) * ‖x‖ ^ 2 := fun x ↦ by
    have hlo := hA.isHermitian.minEigenvalue_mul_norm_sq_le_re_inner x
    have hhi := hA.isHermitian.re_inner_le_maxEigenvalue_mul_norm_sq x
    simp only [RCLike.re_to_real] at hlo hhi; rw [quadObj_def]
    exact ⟨by linarith, by linarith⟩
  have hexp_bounds : ∀ T : ℕ,
      (hA.isHermitian.minEigenvalue / 2) * rcdExpNormSq A x₀ T ≤ rcdExpQuad A A x₀ T ∧
        rcdExpQuad A A x₀ T ≤ (hA.isHermitian.maxEigenvalue / 2) * rcdExpNormSq A x₀ T := fun T ↦ by
    rw [rcdExpQuad_def, rcdExpNormSq_def, unifExpect_def, unifExpect_def]
    have hcard_nn : 0 ≤ (Fintype.card (Fin T → Fin n) : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg _)
    refine ⟨?_, ?_⟩
    · rw [mul_left_comm, Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun ω _ ↦ (hpt (rcdIterate A x₀ ω)).1) hcard_nn
    · conv_rhs => rw [mul_left_comm, Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun ω _ ↦ (hpt (rcdIterate A x₀ ω)).2) hcard_nn
  set c₁ := (hA.isHermitian.minEigenvalue / 2) * ‖x₀‖ ^ 2 / quadObj A x₀
  set c₂ := (hA.isHermitian.maxEigenvalue / 2) * ‖x₀‖ ^ 2 / quadObj A x₀
  have hc₁ : 0 < c₁ := by positivity
  have hc₂ : 0 < c₂ := by positivity
  have hlow : ∀ T : ℕ, c₁ * (rcdExpNormSq A x₀ T / ‖x₀‖ ^ 2) ≤
      rcdExpQuad A A x₀ T / quadObj A x₀ := fun T ↦ by
    rw [show c₁ * (rcdExpNormSq A x₀ T / ‖x₀‖ ^ 2) =
        (hA.isHermitian.minEigenvalue / 2) * rcdExpNormSq A x₀ T / quadObj A x₀ by
      simp only [c₁]; field_simp [hnorm_pos.ne', hq0_pos.ne']]
    exact div_le_div_of_nonneg_right (hexp_bounds T).1 hq0_pos.le
  have hhigh : ∀ T : ℕ, rcdExpQuad A A x₀ T / quadObj A x₀ ≤
      c₂ * (rcdExpNormSq A x₀ T / ‖x₀‖ ^ 2) := fun T ↦ by
    rw [show c₂ * (rcdExpNormSq A x₀ T / ‖x₀‖ ^ 2) =
        (hA.isHermitian.maxEigenvalue / 2) * rcdExpNormSq A x₀ T / quadObj A x₀ by
      simp only [c₂]; field_simp [hnorm_pos.ne', hq0_pos.ne']]
    exact div_le_div_of_nonneg_right (hexp_bounds T).2 hq0_pos.le
  refine ⟨tendsto_rpow_inv_of_const_bounds hc₁ hc₂
      (fun T ↦ div_nonneg (rcdExpNormSq_nonneg A x₀ T) hnorm_pos.le) hlow hhigh,
    tendsto_rpow_inv_of_const_bounds (inv_pos.mpr hc₂) (inv_pos.mpr hc₁)
      (fun T ↦ div_nonneg
        ((mul_nonneg (by positivity) (rcdExpNormSq_nonneg A x₀ T)).trans (hexp_bounds T).1)
        hq0_pos.le)
      (fun T ↦ (inv_mul_le_iff₀ hc₂).mpr (hhigh T))
      (fun T ↦ (le_inv_mul_iff₀ hc₁).mpr (hlow T))⟩

/-- Existence of the asymptotic RCD convergence rate limit for the quadratic objective value
$f(x_T) = \frac{1}{2} x_T^\top A x_T$, agreeing with the squared-norm limit. -/
theorem rcd_asymp_rate_quadObj_exists [NeZero n] {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ≠ 0) :
    ∃ L : ℝ, 0 ≤ L ∧
      Filter.Tendsto (fun T : ℕ ↦ (rcdExpNormSq A x₀ T / ‖x₀‖ ^ 2) ^ ((T : ℝ)⁻¹))
        Filter.atTop (nhds L) ∧
      Filter.Tendsto (fun T : ℕ ↦ (rcdExpQuad A A x₀ T / quadObj A x₀) ^ ((T : ℝ)⁻¹))
        Filter.atTop (nhds L) := by
  obtain ⟨L, hL0, hL⟩ := rcd_asymp_rate_exists hA hx₀
  exact ⟨L, hL0, hL, (rcd_asymp_rate_quadObj_iff hA hx₀ L).mp hL⟩

end

end Papers.arxiv_2505_23152

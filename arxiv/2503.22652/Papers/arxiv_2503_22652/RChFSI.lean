module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikhil Kodali, Kartick Ramakrishnan, Phani
   Motamarri, "Residual-based Chebyshev filtered subspace iteration for sparse Hermitian
   eigenvalue problems tolerant to inexact matrix-vector products", arXiv:2503.22652 (v5),
   https://arxiv.org/abs/2503.22652. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2503.22652/README.md.
-/

public import Papers.arxiv_2503_22652.Chebyshev
public import Papers.arxiv_2503_22652.ChFSI
public import Papers.arxiv_2503_22652.ErrorRecurrence
public import Papers.arxiv_2503_22652.SubspaceAngle

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Tactic.Abel
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Residual-Based Chebyshev Filtered Subspace Iteration (R-ChFSI) and Residual Bounds

Formalizes the residual-based reformulation of Chebyshev filtered subspace iteration (R-ChFSI)
for generalized Hermitian definite eigenvalue problems $A u_i = \lambda_i B u_i$ ($A$ Hermitian,
$B$ positive definite), Algorithm 3 (`alg:RChFSiGhep`), and polynomial commutator and
metric-corrected residual norm bounds (`arXiv:2503.22652v5`):

1. **Weighted residual and exact R-ChFSI recurrence (`weightedResidual`, `rChFSILamIter`,
   `rChFSIZIter`)**: defines $Z_k^{(i)} = D (Y_k^{(i)} - X^{(i)} C_k(\Lambda^{(i)}))$ and
   proves `rChFSIZIter_eq_weightedResidual` and `chfsiIter_eq_inv_mul_rChFSIZIter`.
2. **Inexact R-ChFSI recurrence and Algorithm 3 (`inexactRChFSIZIter`, `inexactRChFSIIter`,
   `rChFSiGhepRegisters`, `rChFSiGhepOutput`)**: formalizes the mixed-precision residual
   recurrence using $D^{-1} \approx B^{-1}$ and `mulApprox`, proving the two-register loop
   invariant `rChFSiGhepRegisters_eq` and output identity `rChFSiGhepOutput_eq`.
3. **Polynomial commutator and metric-corrected residual bounds (`rkbound`,
   `norm_ritzMat_le_transformedHermitian`, `twoNormBound_metric`, `twoNormBound`,
   `twoNormBound_std`)**: proves $\|C_k(H) X - X C_k(\Lambda)\| \le f_k \|H X - X \Lambda\|$,
   bounds $\|\Lambda\| \le \|\hat{H}\|$, and proves
   $\|B^{1/2} R\| \le 2 \|\hat{H}\| \sin \angle(\mathcal{S}_i, \mathcal{S})$ and
   $\|R\| \le 2 \|B^{-1/2}\| \|\hat{H}\| \sin \angle(\mathcal{S}_i, \mathcal{S})$.

## Main declarations

* `Papers.«arxiv-2503.22652».weightedResidual`, `Papers.«arxiv-2503.22652».rChFSILamIter`,
  `Papers.«arxiv-2503.22652».rChFSILamIter_eq_aeval`, `Papers.«arxiv-2503.22652».rChFSIZIter`,
  `Papers.«arxiv-2503.22652».rChFSIZIter_eq_weightedResidual`,
  `Papers.«arxiv-2503.22652».chfsiIter_eq_inv_mul_rChFSIZIter`.
* `Papers.«arxiv-2503.22652».inexactRChFSIZIter`, `Papers.«arxiv-2503.22652».inexactRChFSIIter`,
  `Papers.«arxiv-2503.22652».rChFSiGhepRegisters`,
  `Papers.«arxiv-2503.22652».rChFSiGhepRegisters_eq`,
  `Papers.«arxiv-2503.22652».rChFSiGhepOutput`, `Papers.«arxiv-2503.22652».rChFSiGhepOutput_eq`.
* `Papers.«arxiv-2503.22652».rChFSIPolyBound`, `Papers.«arxiv-2503.22652».rkbound`,
  `Papers.«arxiv-2503.22652».norm_ritzMat_le_transformedHermitian`,
  `Papers.«arxiv-2503.22652».rChFSIPolyBoundUnif`,
  `Papers.«arxiv-2503.22652».rChFSIPolyBound_le_unif`,
  `Papers.«arxiv-2503.22652».twoNormBound_metric`, `Papers.«arxiv-2503.22652».twoNormBound`,
  `Papers.«arxiv-2503.22652».twoNormBound_std`.

## Source correspondence

Section 3.2.2 (`eqn:residual`, Proposition 3.3, `eqn:rChFSIrecurrence`,
`eqn:ChFSIrecurrenceEigval`, `eqn:rChFSIrecurrenceMP`, Algorithm 3 `alg:RChFSiGhep`) and
Appendix A (`lem:rkbound`, Lemma A.4 `lem:TwoNormBound`) of `arXiv:2503.22652v5`. Inexact error
and convergence bounds (`thm:dkboundGen`, Theorem 3.5, Appendix C `prf:dkboundGen`) are in
`RChFSIError.lean`. Note that Lemma A.4 (`lem:TwoNormBound`) as printed omits $B^{\pm 1/2}$
metric distortion factors when $B \ne I$; see `Errata.lean` for the compiling counterexample and
`twoNormBound_metric`, `twoNormBound`, and `twoNormBound_std` for the repaired and $B = I$ bounds.
-/

@[expose] public section

noncomputable section

open Polynomial
open scoped Matrix ComplexOrder InnerProductSpace MatrixOrder Matrix.Norms.L2Operator

namespace Papers.arxiv_2503_22652

/-! ### Private algebraic and spectral helpers -/

section Helpers

private lemma algebraMap_mul_eq_smul {m n : ℕ} {𝕜 : Type*} [RCLike 𝕜] (r : ℝ)
    (Y : Matrix (Fin m) (Fin n) 𝕜) : algebraMap ℝ (Matrix (Fin m) (Fin m) 𝕜) r * Y = r • Y := by
  ext i j; rw [Matrix.algebraMap_eq_diagonal, Matrix.diagonal_mul, Pi.algebraMap_apply,
    Matrix.smul_apply, Algebra.smul_def]

private lemma mul_algebraMap_eq_smul {m n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (X : Matrix (Fin m) (Fin n) 𝕜) (r : ℝ) :
    X * algebraMap ℝ (Matrix (Fin n) (Fin n) 𝕜) r = r • X := by
  ext i j; rw [Matrix.algebraMap_eq_diagonal, Matrix.mul_diagonal, Pi.algebraMap_apply,
    Matrix.smul_apply, Algebra.smul_def, mul_comm]

private lemma aeval_mul_self {n : ℕ} {𝕜 : Type*} [RCLike 𝕜] (p : ℝ[X])
    (Lam : Matrix (Fin n) (Fin n) 𝕜) :
    Polynomial.aeval Lam p * Lam = Lam * Polynomial.aeval Lam p := by
  have h : Polynomial.aeval Lam (p * Polynomial.X) = Polynomial.aeval Lam (Polynomial.X * p) :=
    by rw [mul_comm]
  simpa only [map_mul, Polynomial.aeval_X] using h

private lemma isUnit_cfcSqrt_of_posDef {m : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {B : Matrix (Fin m) (Fin m) 𝕜} (hB : B.PosDef) : IsUnit (CFC.sqrt B) := by
  have hS_sq : CFC.sqrt B * CFC.sqrt B = B := CFC.sqrt_mul_sqrt_self B hB.posSemidef.nonneg
  exact (Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 fun h0 ↦
    hB.det_pos.ne' (by rw [← hS_sq, Matrix.det_mul, h0, zero_mul]))

private lemma cfcSqrt_one {m : ℕ} {𝕜 : Type*} [RCLike 𝕜] :
    CFC.sqrt (1 : Matrix (Fin m) (Fin m) 𝕜) = 1 := by
  have h1 : (0 : Matrix (Fin m) (Fin m) 𝕜) ≤ 1 := by
    rw [← Matrix.diagonal_one]
    exact Matrix.nonneg_iff_posSemidef.2 (Matrix.posSemidef_diagonal_iff.2 fun _ ↦ zero_le_one)
  exact (CFC.sqrt_eq_iff 1 1 h1 h1).2 (Matrix.mul_one 1)

private lemma norm_real_smul_mat {m n : ℕ} {𝕜 : Type*} [RCLike 𝕜] (r : ℝ)
    (M : Matrix (Fin m) (Fin n) 𝕜) : ‖r • M‖ = |r| * ‖M‖ := by
  rw [RCLike.real_smul_eq_coe_smul (K := 𝕜) r M, norm_smul, RCLike.norm_ofReal]

private lemma l2_opNorm_le_one_of_conjTranspose_mul_self {m n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {X : Matrix (Fin m) (Fin n) 𝕜} (hX : Xᴴ * X = 1) : ‖X‖ ≤ 1 :=
  (sq_le_sq₀ (norm_nonneg X) zero_le_one).mp (by
    rw [pow_two, ← Matrix.l2_opNorm_conjTranspose_mul_self, hX, one_pow]
    exact Matrix.l2_opNorm_one_le)

private lemma l2_opNorm_pow_le {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (M : Matrix (Fin n) (Fin n) 𝕜) (r : ℕ) : ‖M ^ r‖ ≤ ‖M‖ ^ r := by
  induction r with
  | zero => rw [pow_zero, pow_zero]; exact Matrix.l2_opNorm_one_le
  | succ s ih =>
    rw [pow_succ, pow_succ]
    exact (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_right ih (norm_nonneg M))

end Helpers

/-! ### Weighted residual and exact R-ChFSI recurrence -/

section ExactRChFSI

variable {𝕜 : Type*} [RCLike 𝕜] {m n : ℕ}

/-- Weighted residual `Z_k = D (Y_k - X C_k(Λ))`, where
`Y_k = chfsiIter H aLow lamT lamMax X k`. -/
def weightedResidual (D H : Matrix (Fin m) (Fin m) 𝕜) (aLow lamT lamMax : ℝ)
    (X : Matrix (Fin m) (Fin n) 𝕜) (Lam : Matrix (Fin n) (Fin n) 𝕜) (k : ℕ) :
    Matrix (Fin m) (Fin n) 𝕜 := D * (chfsiIter H aLow lamT lamMax X k -
    X * Polynomial.aeval Lam (scaledChebPoly aLow lamT lamMax k))

/-- Definitional expansion of `weightedResidual`. -/
theorem weightedResidual_def (D H : Matrix (Fin m) (Fin m) 𝕜) (aLow lamT lamMax : ℝ)
    (X : Matrix (Fin m) (Fin n) 𝕜) (Lam : Matrix (Fin n) (Fin n) 𝕜) (k : ℕ) :
    weightedResidual D H aLow lamT lamMax X Lam k = D * (chfsiIter H aLow lamT lamMax X k -
      X * Polynomial.aeval Lam (scaledChebPoly aLow lamT lamMax k)) := rfl

/-- Three-term matrix polynomial recurrence `Λ_k = C_k(Λ)` for the Ritz value matrix
`Λ : Matrix (Fin n) (Fin n) 𝕜`. -/
def rChFSILamIter (Lam : Matrix (Fin n) (Fin n) 𝕜) (aLow lamT lamMax : ℝ) :
    ℕ → Matrix (Fin n) (Fin n) 𝕜
  | 0 => 1
  | 1 => (chebSigma aLow lamT lamMax 1 / chebHalfWidth lamT lamMax) •
      (Lam - algebraMap ℝ (Matrix (Fin n) (Fin n) 𝕜) (chebCenter lamT lamMax))
  | k + 2 => chebRecCoeffA aLow lamT lamMax (k + 1) •
        (rChFSILamIter Lam aLow lamT lamMax (k + 1) * Lam) +
      chebRecCoeffB aLow lamT lamMax (k + 1) • rChFSILamIter Lam aLow lamT lamMax (k + 1) +
      chebRecCoeffC aLow lamT lamMax (k + 1) • rChFSILamIter Lam aLow lamT lamMax k

/-- Evaluation of `rChFSILamIter` at `0`. -/
@[simp, grind =] theorem rChFSILamIter_zero (Lam : Matrix (Fin n) (Fin n) 𝕜)
    (aLow lamT lamMax : ℝ) : rChFSILamIter Lam aLow lamT lamMax 0 = 1 := rfl

/-- Evaluation of `rChFSILamIter` at `1`. -/
@[simp, grind =] theorem rChFSILamIter_one (Lam : Matrix (Fin n) (Fin n) 𝕜)
    (aLow lamT lamMax : ℝ) : rChFSILamIter Lam aLow lamT lamMax 1 =
      (chebSigma aLow lamT lamMax 1 / chebHalfWidth lamT lamMax) •
        (Lam - algebraMap ℝ (Matrix (Fin n) (Fin n) 𝕜) (chebCenter lamT lamMax)) := rfl

/-- Recurrence step of `rChFSILamIter` at `k + 2`. -/
@[simp, grind =] theorem rChFSILamIter_succ_succ (Lam : Matrix (Fin n) (Fin n) 𝕜)
    (aLow lamT lamMax : ℝ) (k : ℕ) : rChFSILamIter Lam aLow lamT lamMax (k + 2) =
      chebRecCoeffA aLow lamT lamMax (k + 1) • (rChFSILamIter Lam aLow lamT lamMax (k + 1) * Lam) +
        chebRecCoeffB aLow lamT lamMax (k + 1) • rChFSILamIter Lam aLow lamT lamMax (k + 1) +
        chebRecCoeffC aLow lamT lamMax (k + 1) • rChFSILamIter Lam aLow lamT lamMax k := rfl

/-- Exact polynomial identity `rChFSILamIter Lam aLow lamT lamMax k = C_k(Lam)` for all `k : ℕ`
whenever `lamT < lamMax` and `aLow ≤ lamT`. -/
theorem rChFSILamIter_eq_aeval (Lam : Matrix (Fin n) (Fin n) 𝕜) {aLow lamT lamMax : ℝ}
    (h : lamT < lamMax) (ha : aLow ≤ lamT) (k : ℕ) : rChFSILamIter Lam aLow lamT lamMax k =
      Polynomial.aeval Lam (scaledChebPoly aLow lamT lamMax k) := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    match k with
    | 0 => rw [rChFSILamIter_zero, scaledChebPoly_zero, map_one]
    | 1 => rw [rChFSILamIter_one, scaledChebPoly_one, map_mul, map_sub, Polynomial.aeval_C,
        Polynomial.aeval_X, Polynomial.aeval_C, algebraMap_mul_eq_smul]
    | k + 2 =>
      rw [rChFSILamIter_succ_succ, ih (k + 1) (Nat.lt_succ_self _),
        ih k (Nat.lt_add_of_pos_right zero_lt_two), scaledChebPoly_succ_succ h ha k]
      have hcomm : Polynomial.C (chebRecCoeffA aLow lamT lamMax (k + 1)) * Polynomial.X *
          scaledChebPoly aLow lamT lamMax (k + 1) =
          Polynomial.C (chebRecCoeffA aLow lamT lamMax (k + 1)) *
            (scaledChebPoly aLow lamT lamMax (k + 1) * Polynomial.X) := by
        rw [mul_assoc, mul_comm Polynomial.X (scaledChebPoly aLow lamT lamMax (k + 1))]
      rw [hcomm]; simp only [map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X,
        algebraMap_mul_eq_smul]

/-- Exact R-ChFSI weighted residual recurrence over generalized eigenproblem matrices
`(B, A, D)`. -/
def rChFSIZIter (B A D : Matrix (Fin m) (Fin m) 𝕜) (aLow lamT lamMax : ℝ)
    (X : Matrix (Fin m) (Fin n) 𝕜) (Lam : Matrix (Fin n) (Fin n) 𝕜) : ℕ → Matrix (Fin m) (Fin n) 𝕜
  | 0 => 0
  | 1 => (chebSigma aLow lamT lamMax 1 / chebHalfWidth lamT lamMax) •
      (D * (ghepOp B A * X - X * Lam))
  | k + 2 => chebRecCoeffA aLow lamT lamMax (k + 1) •
        (D * ghepOp B A * D⁻¹ * rChFSIZIter B A D aLow lamT lamMax X Lam (k + 1)) +
      chebRecCoeffB aLow lamT lamMax (k + 1) • rChFSIZIter B A D aLow lamT lamMax X Lam (k + 1) +
      chebRecCoeffC aLow lamT lamMax (k + 1) • rChFSIZIter B A D aLow lamT lamMax X Lam k +
      chebRecCoeffA aLow lamT lamMax (k + 1) •
        (D * (ghepOp B A * X - X * Lam) * rChFSILamIter Lam aLow lamT lamMax (k + 1))

/-- Evaluation of `rChFSIZIter` at `0`. -/
@[simp, grind =] theorem rChFSIZIter_zero (B A D : Matrix (Fin m) (Fin m) 𝕜)
    (aLow lamT lamMax : ℝ) (X : Matrix (Fin m) (Fin n) 𝕜) (Lam : Matrix (Fin n) (Fin n) 𝕜) :
    rChFSIZIter B A D aLow lamT lamMax X Lam 0 = 0 := rfl

/-- Evaluation of `rChFSIZIter` at `1`. -/
@[simp, grind =] theorem rChFSIZIter_one (B A D : Matrix (Fin m) (Fin m) 𝕜) (aLow lamT lamMax : ℝ)
    (X : Matrix (Fin m) (Fin n) 𝕜) (Lam : Matrix (Fin n) (Fin n) 𝕜) :
    rChFSIZIter B A D aLow lamT lamMax X Lam 1 = (chebSigma aLow lamT lamMax 1 /
      chebHalfWidth lamT lamMax) • (D * (ghepOp B A * X - X * Lam)) := rfl

/-- Recurrence step of `rChFSIZIter` at `k + 2`. -/
@[simp, grind =] theorem rChFSIZIter_succ_succ (B A D : Matrix (Fin m) (Fin m) 𝕜)
    (aLow lamT lamMax : ℝ) (X : Matrix (Fin m) (Fin n) 𝕜) (Lam : Matrix (Fin n) (Fin n) 𝕜)
    (k : ℕ) : rChFSIZIter B A D aLow lamT lamMax X Lam (k + 2) =
      chebRecCoeffA aLow lamT lamMax (k + 1) •
          (D * ghepOp B A * D⁻¹ * rChFSIZIter B A D aLow lamT lamMax X Lam (k + 1)) +
        chebRecCoeffB aLow lamT lamMax (k + 1) • rChFSIZIter B A D aLow lamT lamMax X Lam (k + 1) +
        chebRecCoeffC aLow lamT lamMax (k + 1) • rChFSIZIter B A D aLow lamT lamMax X Lam k +
        chebRecCoeffA aLow lamT lamMax (k + 1) •
          (D * (ghepOp B A * X - X * Lam) * rChFSILamIter Lam aLow lamT lamMax (k + 1)) := rfl

/-- **Exact R-ChFSI reformulation identity**: when `IsUnit D`, `lamT < lamMax`, and `aLow ≤ lamT`,
`rChFSIZIter` equals `weightedResidual`. -/
theorem rChFSIZIter_eq_weightedResidual (B A D : Matrix (Fin m) (Fin m) 𝕜)
    {aLow lamT lamMax : ℝ} (hD : IsUnit D) (h : lamT < lamMax) (ha : aLow ≤ lamT)
    (X : Matrix (Fin m) (Fin n) 𝕜) (Lam : Matrix (Fin n) (Fin n) 𝕜) (k : ℕ) :
    rChFSIZIter B A D aLow lamT lamMax X Lam k =
      weightedResidual D (ghepOp B A) aLow lamT lamMax X Lam k := by
  have hD_det : IsUnit D.det := (Matrix.isUnit_iff_isUnit_det D).1 hD
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    match k with
    | 0 => rw [rChFSIZIter_zero, weightedResidual_def, chfsiIter_zero, scaledChebPoly_zero,
        map_one, Matrix.mul_one, sub_self, Matrix.mul_zero]
    | 1 =>
      rw [rChFSIZIter_one, weightedResidual_def, ← rChFSILamIter_eq_aeval Lam h ha 1,
        chfsiIter_one, rChFSILamIter_one, Matrix.mul_smul, ← smul_sub, Matrix.mul_smul]
      congr 2; rw [Matrix.sub_mul, Matrix.mul_sub, algebraMap_mul_eq_smul, mul_algebraMap_eq_smul]
      abel
    | k + 2 =>
      have hZ : ∀ j < k + 2, rChFSIZIter B A D aLow lamT lamMax X Lam j =
          D * (chfsiIter (ghepOp B A) aLow lamT lamMax X j -
            X * rChFSILamIter Lam aLow lamT lamMax j) := fun j hj ↦ by
        rw [ih j hj, weightedResidual_def, rChFSILamIter_eq_aeval Lam h ha j]
      have hZ1 := hZ (k + 1) (Nat.lt_succ_self _)
      have hL_comm : rChFSILamIter Lam aLow lamT lamMax (k + 1) * Lam =
          Lam * rChFSILamIter Lam aLow lamT lamMax (k + 1) := by
        rw [rChFSILamIter_eq_aeval Lam h ha (k + 1)]; exact aeval_mul_self _ Lam
      have hDinv_Z1 : D⁻¹ * rChFSIZIter B A D aLow lamT lamMax X Lam (k + 1) =
          chfsiIter (ghepOp B A) aLow lamT lamMax X (k + 1) -
            X * rChFSILamIter Lam aLow lamT lamMax (k + 1) := by
        rw [hZ1, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul D hD_det, Matrix.one_mul]
      rw [rChFSIZIter_succ_succ, weightedResidual_def, ← rChFSILamIter_eq_aeval Lam h ha (k + 2),
        Matrix.mul_assoc (D * ghepOp B A) D⁻¹, hDinv_Z1, hZ1,
        hZ k (Nat.lt_add_of_pos_right zero_lt_two), chfsiIter_succ_succ,
        rChFSILamIter_succ_succ, hL_comm]
      simp only [Matrix.mul_add, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, smul_sub,
        Matrix.mul_assoc]; abel

/-- Exact recovery `Y_k = D⁻¹ Z_k + X Λ_k` of the ChFSI iterate from `rChFSIZIter`. -/
theorem chfsiIter_eq_inv_mul_rChFSIZIter (B A D : Matrix (Fin m) (Fin m) 𝕜)
    {aLow lamT lamMax : ℝ} (hD : IsUnit D) (h : lamT < lamMax) (ha : aLow ≤ lamT)
    (X : Matrix (Fin m) (Fin n) 𝕜) (Lam : Matrix (Fin n) (Fin n) 𝕜) (k : ℕ) :
    chfsiIter (ghepOp B A) aLow lamT lamMax X k = D⁻¹ * rChFSIZIter B A D aLow lamT lamMax X Lam k +
      X * rChFSILamIter Lam aLow lamT lamMax k := by
  have hD_det : IsUnit D.det := (Matrix.isUnit_iff_isUnit_det D).1 hD
  rw [rChFSIZIter_eq_weightedResidual B A D hD h ha X Lam k, weightedResidual_def,
    rChFSILamIter_eq_aeval Lam h ha k, ← Matrix.mul_assoc,
    Matrix.nonsing_inv_mul D hD_det, Matrix.one_mul, sub_add_cancel]

end ExactRChFSI

/-! ### Inexact R-ChFSI recurrence and two-register filter loop -/

section InexactRChFSI

variable {𝕜 : Type*} [RCLike 𝕜] {m n : ℕ}

/-- Inexact R-ChFSI weighted residual recurrence using approximate inverse `D⁻¹` and approximate
matrix-matrix product `mulApprox`. -/
def inexactRChFSIZIter (B A D : Matrix (Fin m) (Fin m) 𝕜)
    (mulApprox : Matrix (Fin m) (Fin m) 𝕜 → Matrix (Fin m) (Fin n) 𝕜 → Matrix (Fin m) (Fin n) 𝕜)
    (aLow lamT lamMax : ℝ) (X : Matrix (Fin m) (Fin n) 𝕜) (Lam : Matrix (Fin n) (Fin n) 𝕜) :
    ℕ → Matrix (Fin m) (Fin n) 𝕜
  | 0 => 0
  | 1 => (chebSigma aLow lamT lamMax 1 / chebHalfWidth lamT lamMax) •
      (B * (ghepOp B A * X - X * Lam))
  | k + 2 => chebRecCoeffA aLow lamT lamMax (k + 1) • mulApprox A (mulApprox D⁻¹
        (inexactRChFSIZIter B A D mulApprox aLow lamT lamMax X Lam (k + 1))) +
      chebRecCoeffB aLow lamT lamMax (k + 1) •
        inexactRChFSIZIter B A D mulApprox aLow lamT lamMax X Lam (k + 1) +
      chebRecCoeffC aLow lamT lamMax (k + 1) •
        inexactRChFSIZIter B A D mulApprox aLow lamT lamMax X Lam k +
      chebRecCoeffA aLow lamT lamMax (k + 1) •
        (B * (ghepOp B A * X - X * Lam) * rChFSILamIter Lam aLow lamT lamMax (k + 1))

/-- Evaluation of `inexactRChFSIZIter` at `0`. -/
@[simp, grind =] theorem inexactRChFSIZIter_zero (B A D : Matrix (Fin m) (Fin m) 𝕜)
    (mulApprox : Matrix (Fin m) (Fin m) 𝕜 → Matrix (Fin m) (Fin n) 𝕜 → Matrix (Fin m) (Fin n) 𝕜)
    (aLow lamT lamMax : ℝ) (X : Matrix (Fin m) (Fin n) 𝕜) (Lam : Matrix (Fin n) (Fin n) 𝕜) :
    inexactRChFSIZIter B A D mulApprox aLow lamT lamMax X Lam 0 = 0 := rfl

/-- Evaluation of `inexactRChFSIZIter` at `1`. -/
@[simp, grind =] theorem inexactRChFSIZIter_one (B A D : Matrix (Fin m) (Fin m) 𝕜)
    (mulApprox : Matrix (Fin m) (Fin m) 𝕜 → Matrix (Fin m) (Fin n) 𝕜 → Matrix (Fin m) (Fin n) 𝕜)
    (aLow lamT lamMax : ℝ) (X : Matrix (Fin m) (Fin n) 𝕜) (Lam : Matrix (Fin n) (Fin n) 𝕜) :
    inexactRChFSIZIter B A D mulApprox aLow lamT lamMax X Lam 1 =
      (chebSigma aLow lamT lamMax 1 / chebHalfWidth lamT lamMax) •
        (B * (ghepOp B A * X - X * Lam)) := rfl

/-- Recurrence step of `inexactRChFSIZIter` at `k + 2`. -/
@[simp, grind =] theorem inexactRChFSIZIter_succ_succ (B A D : Matrix (Fin m) (Fin m) 𝕜)
    (mulApprox : Matrix (Fin m) (Fin m) 𝕜 → Matrix (Fin m) (Fin n) 𝕜 → Matrix (Fin m) (Fin n) 𝕜)
    (aLow lamT lamMax : ℝ) (X : Matrix (Fin m) (Fin n) 𝕜) (Lam : Matrix (Fin n) (Fin n) 𝕜)
    (k : ℕ) : inexactRChFSIZIter B A D mulApprox aLow lamT lamMax X Lam (k + 2) =
      chebRecCoeffA aLow lamT lamMax (k + 1) • mulApprox A (mulApprox D⁻¹
          (inexactRChFSIZIter B A D mulApprox aLow lamT lamMax X Lam (k + 1))) +
        chebRecCoeffB aLow lamT lamMax (k + 1) •
          inexactRChFSIZIter B A D mulApprox aLow lamT lamMax X Lam (k + 1) +
        chebRecCoeffC aLow lamT lamMax (k + 1) •
          inexactRChFSIZIter B A D mulApprox aLow lamT lamMax X Lam k +
        chebRecCoeffA aLow lamT lamMax (k + 1) •
          (B * (ghepOp B A * X - X * Lam) * rChFSILamIter Lam aLow lamT lamMax (k + 1)) := rfl

/-- Inexact R-ChFSI filtered subspace iterate `\underline{Y}_k = D⁻¹ \underline{Z}_k + X Λ_k`. -/
def inexactRChFSIIter (B A D : Matrix (Fin m) (Fin m) 𝕜)
    (mulApprox : Matrix (Fin m) (Fin m) 𝕜 → Matrix (Fin m) (Fin n) 𝕜 → Matrix (Fin m) (Fin n) 𝕜)
    (aLow lamT lamMax : ℝ) (X : Matrix (Fin m) (Fin n) 𝕜) (Lam : Matrix (Fin n) (Fin n) 𝕜)
    (k : ℕ) : Matrix (Fin m) (Fin n) 𝕜 :=
  D⁻¹ * inexactRChFSIZIter B A D mulApprox aLow lamT lamMax X Lam k +
    X * rChFSILamIter Lam aLow lamT lamMax k

/-- Definitional expansion of `inexactRChFSIIter`. -/
theorem inexactRChFSIIter_def (B A D : Matrix (Fin m) (Fin m) 𝕜)
    (mulApprox : Matrix (Fin m) (Fin m) 𝕜 → Matrix (Fin m) (Fin n) 𝕜 → Matrix (Fin m) (Fin n) 𝕜)
    (aLow lamT lamMax : ℝ) (X : Matrix (Fin m) (Fin n) 𝕜) (Lam : Matrix (Fin n) (Fin n) 𝕜)
    (k : ℕ) :
    inexactRChFSIIter B A D mulApprox aLow lamT lamMax X Lam k =
      D⁻¹ * inexactRChFSIZIter B A D mulApprox aLow lamT lamMax X Lam k +
        X * rChFSILamIter Lam aLow lamT lamMax k := rfl

/-- Evaluation of `inexactRChFSIIter` at `0`. -/
@[simp, grind =] theorem inexactRChFSIIter_zero (B A D : Matrix (Fin m) (Fin m) 𝕜)
    (mulApprox : Matrix (Fin m) (Fin m) 𝕜 → Matrix (Fin m) (Fin n) 𝕜 → Matrix (Fin m) (Fin n) 𝕜)
    (aLow lamT lamMax : ℝ) (X : Matrix (Fin m) (Fin n) 𝕜) (Lam : Matrix (Fin n) (Fin n) 𝕜) :
    inexactRChFSIIter B A D mulApprox aLow lamT lamMax X Lam 0 = X := by
  simp [inexactRChFSIIter]

/-- Two-register state `(R_X, R_Y, Lam_X, Lam_Y, σ)` of the generalized R-ChFSI filter loop after
`t` iterations, using `Y_res = A * X - B * X * Lam` and `mulApprox`. -/
def rChFSiGhepRegisters (B A D : Matrix (Fin m) (Fin m) 𝕜)
    (mulApprox : Matrix (Fin m) (Fin m) 𝕜 → Matrix (Fin m) (Fin n) 𝕜 → Matrix (Fin m) (Fin n) 𝕜)
    (lamMin lamT lamMax : ℝ) (X : Matrix (Fin m) (Fin n) 𝕜) (Lam : Matrix (Fin n) (Fin n) 𝕜) :
    ℕ → Matrix (Fin m) (Fin n) 𝕜 × Matrix (Fin m) (Fin n) 𝕜 ×
      Matrix (Fin n) (Fin n) 𝕜 × Matrix (Fin n) (Fin n) 𝕜 × ℝ
  | 0 => let σ₁ := chebSigma lamMin lamT lamMax 1; let e := chebHalfWidth lamT lamMax
      (0, (σ₁ / e) • (A * X - B * X * Lam), 1,
        (σ₁ / e) • (Lam - algebraMap ℝ (Matrix (Fin n) (Fin n) 𝕜) (chebCenter lamT lamMax)), σ₁)
  | t + 1 => let st := rChFSiGhepRegisters B A D mulApprox lamMin lamT lamMax X Lam t
      let e := chebHalfWidth lamT lamMax; let c := chebCenter lamT lamMax
      let σ₂ := 1 / (2 / chebSigma lamMin lamT lamMax 1 - st.2.2.2.2)
      (st.2.1, (2 * σ₂ / e) • mulApprox A (mulApprox D⁻¹ st.2.1) - (2 * σ₂ * c / e) • st.2.1 -
          (st.2.2.2.2 * σ₂) • st.1 + (2 * σ₂ / e) • ((A * X - B * X * Lam) * st.2.2.2.1),
        st.2.2.2.1, (2 * σ₂ / e) • (st.2.2.2.1 * Lam) - (2 * σ₂ * c / e) • st.2.2.2.1 -
          (st.2.2.2.2 * σ₂) • st.2.2.1, σ₂)

/-- Definitional expansion of `rChFSiGhepRegisters` at `0`. -/
@[simp, grind =] theorem rChFSiGhepRegisters_zero (B A D : Matrix (Fin m) (Fin m) 𝕜)
    (mulApprox : Matrix (Fin m) (Fin m) 𝕜 → Matrix (Fin m) (Fin n) 𝕜 → Matrix (Fin m) (Fin n) 𝕜)
    (lamMin lamT lamMax : ℝ) (X : Matrix (Fin m) (Fin n) 𝕜) (Lam : Matrix (Fin n) (Fin n) 𝕜) :
    rChFSiGhepRegisters B A D mulApprox lamMin lamT lamMax X Lam 0 =
      (0, (chebSigma lamMin lamT lamMax 1 / chebHalfWidth lamT lamMax) • (A * X - B * X * Lam), 1,
        (chebSigma lamMin lamT lamMax 1 / chebHalfWidth lamT lamMax) •
          (Lam - algebraMap ℝ (Matrix (Fin n) (Fin n) 𝕜) (chebCenter lamT lamMax)),
        chebSigma lamMin lamT lamMax 1) := rfl

/-- Definitional expansion of `rChFSiGhepRegisters` at `t + 1`. -/
@[simp, grind =] theorem rChFSiGhepRegisters_succ (B A D : Matrix (Fin m) (Fin m) 𝕜)
    (mulApprox : Matrix (Fin m) (Fin m) 𝕜 → Matrix (Fin m) (Fin n) 𝕜 → Matrix (Fin m) (Fin n) 𝕜)
    (lamMin lamT lamMax : ℝ) (X : Matrix (Fin m) (Fin n) 𝕜) (Lam : Matrix (Fin n) (Fin n) 𝕜)
    (t : ℕ) : rChFSiGhepRegisters B A D mulApprox lamMin lamT lamMax X Lam (t + 1) =
      let st := rChFSiGhepRegisters B A D mulApprox lamMin lamT lamMax X Lam t
      let e := chebHalfWidth lamT lamMax; let c := chebCenter lamT lamMax
      let σ₂ := 1 / (2 / chebSigma lamMin lamT lamMax 1 - st.2.2.2.2)
      (st.2.1, (2 * σ₂ / e) • mulApprox A (mulApprox D⁻¹ st.2.1) - (2 * σ₂ * c / e) • st.2.1 -
          (st.2.2.2.2 * σ₂) • st.1 + (2 * σ₂ / e) • ((A * X - B * X * Lam) * st.2.2.2.1),
        st.2.2.2.1, (2 * σ₂ / e) • (st.2.2.2.1 * Lam) - (2 * σ₂ * c / e) • st.2.2.2.1 -
          (st.2.2.2.2 * σ₂) • st.2.2.1, σ₂) := rfl

/-- **R-ChFSI two-register loop invariant**: when `IsUnit B`, after `t` loop steps the register
quintuple equals `(\underline{Z}_t, \underline{Z}_{t+1}, Λ_t, Λ_{t+1}, σ_{t+1})`. -/
theorem rChFSiGhepRegisters_eq (B A D : Matrix (Fin m) (Fin m) 𝕜)
    (mulApprox : Matrix (Fin m) (Fin m) 𝕜 → Matrix (Fin m) (Fin n) 𝕜 → Matrix (Fin m) (Fin n) 𝕜)
    {lamMin lamT lamMax : ℝ} (hB : IsUnit B)
    (X : Matrix (Fin m) (Fin n) 𝕜) (Lam : Matrix (Fin n) (Fin n) 𝕜) (t : ℕ) :
    rChFSiGhepRegisters B A D mulApprox lamMin lamT lamMax X Lam t =
      (inexactRChFSIZIter B A D mulApprox lamMin lamT lamMax X Lam t,
        inexactRChFSIZIter B A D mulApprox lamMin lamT lamMax X Lam (t + 1),
        rChFSILamIter Lam lamMin lamT lamMax t, rChFSILamIter Lam lamMin lamT lamMax (t + 1),
        chebSigma lamMin lamT lamMax (t + 1)) := by
  have hB_det : IsUnit B.det := (Matrix.isUnit_iff_isUnit_det B).1 hB
  have hY_res : A * X - B * X * Lam = B * (ghepOp B A * X - X * Lam) := by
    rw [ghepOp_def, Matrix.mul_sub, Matrix.mul_assoc B⁻¹ A X, ← Matrix.mul_assoc B B⁻¹ (A * X),
      Matrix.mul_nonsing_inv B hB_det, Matrix.one_mul, Matrix.mul_assoc]
  induction t with
  | zero => rw [rChFSiGhepRegisters_zero, inexactRChFSIZIter_zero, inexactRChFSIZIter_one,
      rChFSILamIter_zero, rChFSILamIter_one, hY_res]
  | succ t ih =>
    rw [rChFSiGhepRegisters_succ, ih]; dsimp only
    rw [← chebSigma_succ_succ lamMin lamT lamMax t, inexactRChFSIZIter_succ_succ,
      rChFSILamIter_succ_succ, chebRecCoeffA_def, chebRecCoeffB_def, chebRecCoeffC_def, hY_res]
    simp only [neg_smul, ← sub_eq_add_neg]

/-- Reconstructed filtered subspace matrix `D⁻¹ R_Y + X Lam_Y` returned after `t` iterations of
the R-ChFSI filter loop. -/
def rChFSiGhepOutput (B A D : Matrix (Fin m) (Fin m) 𝕜)
    (mulApprox : Matrix (Fin m) (Fin m) 𝕜 → Matrix (Fin m) (Fin n) 𝕜 → Matrix (Fin m) (Fin n) 𝕜)
    (lamMin lamT lamMax : ℝ) (X : Matrix (Fin m) (Fin n) 𝕜) (Lam : Matrix (Fin n) (Fin n) 𝕜)
    (t : ℕ) : Matrix (Fin m) (Fin n) 𝕜 :=
  let st := rChFSiGhepRegisters B A D mulApprox lamMin lamT lamMax X Lam t
  D⁻¹ * st.2.1 + X * st.2.2.2.1

/-- **R-ChFSI output identity**: when `IsUnit B`, after `t` loop iterations `D⁻¹ R_Y + X Lam_Y`
equals the `(t + 1)`-th inexact R-ChFSI iterate `inexactRChFSIIter`. -/
theorem rChFSiGhepOutput_eq (B A D : Matrix (Fin m) (Fin m) 𝕜)
    (mulApprox : Matrix (Fin m) (Fin m) 𝕜 → Matrix (Fin m) (Fin n) 𝕜 → Matrix (Fin m) (Fin n) 𝕜)
    {lamMin lamT lamMax : ℝ} (hB : IsUnit B)
    (X : Matrix (Fin m) (Fin n) 𝕜) (Lam : Matrix (Fin n) (Fin n) 𝕜) (t : ℕ) :
    rChFSiGhepOutput B A D mulApprox lamMin lamT lamMax X Lam t =
      inexactRChFSIIter B A D mulApprox lamMin lamT lamMax X Lam (t + 1) := by
  dsimp only [rChFSiGhepOutput, inexactRChFSIIter]
  rw [rChFSiGhepRegisters_eq B A D mulApprox hB X Lam t]

end InexactRChFSI

/-! ### Polynomial commutator and metric-corrected residual bounds -/

section ResidualBounds

variable {𝕜 : Type*} [RCLike 𝕜]

/-- Polynomial commutator amplification constant
`f_k = ∑_{j=0}^k ∑_{r=0}^{j-1} |(C_k).coeff j| ‖H^{j-1-r}‖ ‖Λ^r‖`. -/
def rChFSIPolyBound {m n : ℕ} (H : Matrix (Fin m) (Fin m) 𝕜) (Lam : Matrix (Fin n) (Fin n) 𝕜)
    (aLow lamT lamMax : ℝ) (k : ℕ) : ℝ := ∑ j ∈ Finset.range (k + 1), ∑ r ∈ Finset.range j,
    |(scaledChebPoly aLow lamT lamMax k).coeff j| * ‖H ^ (j - 1 - r)‖ * ‖Lam ^ r‖

/-- Nonnegativity of `rChFSIPolyBound`. -/
theorem rChFSIPolyBound_nonneg {m n : ℕ} (H : Matrix (Fin m) (Fin m) 𝕜)
    (Lam : Matrix (Fin n) (Fin n) 𝕜) (aLow lamT lamMax : ℝ) (k : ℕ) :
    0 ≤ rChFSIPolyBound H Lam aLow lamT lamMax k :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity

private lemma pow_mul_sub_mul_pow {m n : ℕ} (H : Matrix (Fin m) (Fin m) 𝕜)
    (X : Matrix (Fin m) (Fin n) 𝕜) (Lam : Matrix (Fin n) (Fin n) 𝕜) (j : ℕ) :
    H ^ j * X - X * Lam ^ j =
      ∑ r ∈ Finset.range j, H ^ (j - 1 - r) * (H * X - X * Lam) * Lam ^ r := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Finset.sum_range_succ', Nat.add_sub_cancel, Nat.sub_zero, pow_zero, Matrix.mul_one]
    have hsum : (∑ r ∈ Finset.range j, H ^ (j - (r + 1)) * (H * X - X * Lam) * Lam ^ (r + 1)) =
        (∑ r ∈ Finset.range j, H ^ (j - 1 - r) * (H * X - X * Lam) * Lam ^ r) * Lam := by
      rw [Matrix.sum_mul]; refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [show j - (r + 1) = j - 1 - r by omega, pow_succ Lam r, ← Matrix.mul_assoc]
    rw [hsum, ← ih, pow_succ H j, pow_succ Lam j]
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]; abel

/-- **Polynomial commutator residual bound**: the commutator residual `C_k(H) X - X C_k(Λ)` is
bounded in spectral norm by `rChFSIPolyBound H Lam aLow lamT lamMax k * ‖H * X - X * Lam‖`. -/
theorem rkbound {m n : ℕ} (H : Matrix (Fin m) (Fin m) 𝕜) (aLow lamT lamMax : ℝ)
    (X : Matrix (Fin m) (Fin n) 𝕜) (Lam : Matrix (Fin n) (Fin n) 𝕜) (k : ℕ) :
    ‖Polynomial.aeval H (scaledChebPoly aLow lamT lamMax k) * X -
        X * Polynomial.aeval Lam (scaledChebPoly aLow lamT lamMax k)‖ ≤
      rChFSIPolyBound H Lam aLow lamT lamMax k * ‖H * X - X * Lam‖ := by
  let p := scaledChebPoly aLow lamT lamMax k; have hk : p.natDegree < k + 1 :=
    Nat.lt_succ_of_le (natDegree_scaledChebPoly_le aLow lamT lamMax k)
  have hdiff : Polynomial.aeval H p * X - X * Polynomial.aeval Lam p = ∑ j ∈ Finset.range (k + 1),
        p.coeff j • ∑ r ∈ Finset.range j, H ^ (j - 1 - r) * (H * X - X * Lam) * Lam ^ r := by
    rw [Polynomial.aeval_eq_sum_range' hk, Polynomial.aeval_eq_sum_range' hk,
      Matrix.sum_mul, Matrix.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, ← smul_sub, pow_mul_sub_mul_pow]
  rw [hdiff]; dsimp only [rChFSIPolyBound]; have h1 : ‖∑ j ∈ Finset.range (k + 1),
      p.coeff j • ∑ r ∈ Finset.range j, H ^ (j - 1 - r) * (H * X - X * Lam) * Lam ^ r‖ ≤
      ∑ j ∈ Finset.range (k + 1), |p.coeff j| *
        ∑ r ∈ Finset.range j, ‖H ^ (j - 1 - r)‖ * ‖H * X - X * Lam‖ * ‖Lam ^ r‖ := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_); rw [norm_real_smul_mat]
    refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun r _ ↦ ?_))
      (abs_nonneg _)
    exact (Matrix.l2_opNorm_mul _ _).trans
      (mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _))
  refine h1.trans_eq ?_; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.mul_sum, Finset.sum_mul]; exact Finset.sum_congr rfl fun r _ ↦ by ring

/-- **Ritz matrix operator-norm bound**: when `B` is positive definite and `Xᴴ * B * X = 1`,
the projected Ritz matrix `Xᴴ * A * X` satisfies `‖Xᴴ * A * X‖ ≤ ‖transformedHermitian B A‖`. -/
theorem norm_ritzMat_le_transformedHermitian {m n : ℕ} {A B : Matrix (Fin m) (Fin m) 𝕜}
    (hB : B.PosDef) {X : Matrix (Fin m) (Fin n) 𝕜} (hX : Xᴴ * B * X = 1) :
    ‖Xᴴ * A * X‖ ≤ ‖transformedHermitian B A‖ := by
  let S : Matrix (Fin m) (Fin m) 𝕜 := CFC.sqrt B
  have hS_det : IsUnit S.det := (Matrix.isUnit_iff_isUnit_det S).1 (isUnit_cfcSqrt_of_posDef hB)
  have hS_herm : S.IsHermitian := (Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg B)).isHermitian
  let X_hat : Matrix (Fin m) (Fin n) 𝕜 := S * X; have hX_hat_norm : ‖X_hat‖ ≤ 1 :=
    l2_opNorm_le_one_of_conjTranspose_mul_self ((conjTranspose_cfcSqrt_mul hB X).trans hX)
  have hX_hatH_norm : ‖X_hatᴴ‖ ≤ 1 := by rw [Matrix.l2_opNorm_conjTranspose]; exact hX_hat_norm
  have hritz_eq : Xᴴ * A * X = X_hatᴴ * transformedHermitian B A * X_hat := by
    calc Xᴴ * A * X
      _ = (Xᴴ * (S * S⁻¹)) * (A * ((S⁻¹ * S) * X)) := by
          rw [Matrix.mul_nonsing_inv S hS_det, Matrix.nonsing_inv_mul S hS_det,
            Matrix.mul_one, Matrix.one_mul, Matrix.mul_assoc]
      _ = X_hatᴴ * transformedHermitian B A * X_hat := by
          dsimp only [X_hat]; rw [transformedHermitian_def, Matrix.conjTranspose_mul, hS_herm.eq]
          dsimp only [S]; simp only [Matrix.mul_assoc]
  rw [hritz_eq]; exact ((Matrix.l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_right
    (Matrix.l2_opNorm_mul _ _) (norm_nonneg _))).trans ((mul_le_mul
    (mul_le_mul_of_nonneg_right hX_hatH_norm (norm_nonneg _)) hX_hat_norm (norm_nonneg _)
    (mul_nonneg zero_le_one (norm_nonneg _))).trans_eq (by ring))

/-- Uniform polynomial commutator bound independent of `(X, Lam)` for `B`-orthonormal `X`. -/
def rChFSIPolyBoundUnif {m : ℕ} (B A : Matrix (Fin m) (Fin m) 𝕜) (aLow lamT lamMax : ℝ)
    (k : ℕ) : ℝ := ∑ j ∈ Finset.range (k + 1), ∑ r ∈ Finset.range j,
    |(scaledChebPoly aLow lamT lamMax k).coeff j| *
      ‖ghepOp B A ^ (j - 1 - r)‖ * ‖transformedHermitian B A‖ ^ r

/-- Uniform upper bound `rChFSIPolyBound (ghepOp B A) Lam aLow lamT lamMax k ≤
rChFSIPolyBoundUnif B A aLow lamT lamMax k` when `B.PosDef`, `Xᴴ * B * X = 1`, and
`Lam = Xᴴ * A * X`. -/
theorem rChFSIPolyBound_le_unif {m n : ℕ} {A B : Matrix (Fin m) (Fin m) 𝕜} (hB : B.PosDef)
    {X : Matrix (Fin m) (Fin n) 𝕜} (hX : Xᴴ * B * X = 1)
    {Lam : Matrix (Fin n) (Fin n) 𝕜} (hLam : Lam = Xᴴ * A * X) (aLow lamT lamMax : ℝ) (k : ℕ) :
    rChFSIPolyBound (ghepOp B A) Lam aLow lamT lamMax k ≤
      rChFSIPolyBoundUnif B A aLow lamT lamMax k := by
  have hLam_norm : ‖Lam‖ ≤ ‖transformedHermitian B A‖ := by
    rw [hLam]; exact norm_ritzMat_le_transformedHermitian hB hX
  dsimp only [rChFSIPolyBound, rChFSIPolyBoundUnif]
  refine Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun r _ ↦ ?_
  have hpow : ‖Lam ^ r‖ ≤ ‖transformedHermitian B A‖ ^ r :=
    (l2_opNorm_pow_le Lam r).trans (pow_le_pow_left₀ (norm_nonneg Lam) hLam_norm r)
  gcongr

private lemma unitary_block_diag_split {n k : ℕ} (U : Matrix (Fin (n + k)) (Fin (n + k)) 𝕜)
    (lam : Fin (n + k) → ℝ) :
    U * Matrix.diagonal (RCLike.ofReal ∘ lam) * Uᴴ = U.submatrix id (finSumFinEquiv ∘ Sum.inl) *
          Matrix.diagonal (fun a ↦ (RCLike.ofReal (lam (finSumFinEquiv (Sum.inl a))) : 𝕜)) *
          (U.submatrix id (finSumFinEquiv ∘ Sum.inl))ᴴ +
        U.submatrix id (finSumFinEquiv ∘ Sum.inr) *
          Matrix.diagonal (fun b ↦ (RCLike.ofReal (lam (finSumFinEquiv (Sum.inr b))) : 𝕜)) *
          (U.submatrix id (finSumFinEquiv ∘ Sum.inr))ᴴ := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.submatrix_apply, id_eq,
    Function.comp_apply, Matrix.conjTranspose_apply, Matrix.diagonal_apply]
  rw [← Equiv.sum_comp finSumFinEquiv, Fintype.sum_sum_type]; congr 1
  · refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.sum_eq_single a, Finset.sum_eq_single (finSumFinEquiv (Sum.inl a))]
    · simp
    · intro r _ hr; split_ifs with h <;> simp_all
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
    · intro c _ hc; split_ifs with h <;> simp_all
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  · refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [Finset.sum_eq_single b, Finset.sum_eq_single (finSumFinEquiv (Sum.inr b))]
    · simp
    · intro r _ hr; split_ifs with h <;> simp_all
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
    · intro c _ hc; split_ifs with h <;> simp_all
    · intro hmem; exact absurd (Finset.mem_univ _) hmem

private lemma l2_opNorm_block_diag_le {n k : ℕ} {H_hat U : Matrix (Fin (n + k)) (Fin (n + k)) 𝕜}
    (hU : U ∈ Matrix.unitaryGroup (Fin (n + k)) 𝕜) {lam : Fin (n + k) → ℝ}
    (hspec : H_hat = U * Matrix.diagonal (RCLike.ofReal ∘ lam) * Uᴴ) :
    ‖Matrix.diagonal (fun a ↦ (RCLike.ofReal (lam (finSumFinEquiv (Sum.inl a))) : 𝕜))‖ ≤ ‖H_hat‖ ∧
      ‖Matrix.diagonal (fun b ↦ (RCLike.ofReal (lam (finSumFinEquiv (Sum.inr b))) : 𝕜))‖ ≤
        ‖H_hat‖ := by
  have hUHU : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.1 hU; have hU_norm : ‖U‖ ≤ 1 :=
    l2_opNorm_le_one_of_conjTranspose_mul_self (m := n + k) (n := n + k) (𝕜 := 𝕜) hUHU
  have hUH_norm : ‖Uᴴ‖ ≤ 1 := by rw [Matrix.l2_opNorm_conjTranspose]; exact hU_norm
  have hdiag_norm : ‖Matrix.diagonal ((RCLike.ofReal : ℝ → 𝕜) ∘ lam)‖ ≤ ‖H_hat‖ := by
    have hdiag_eq : Matrix.diagonal ((RCLike.ofReal : ℝ → 𝕜) ∘ lam) = Uᴴ * H_hat * U := by
      rw [hspec]; calc Matrix.diagonal ((RCLike.ofReal : ℝ → 𝕜) ∘ lam)
        _ = (Uᴴ * U) * Matrix.diagonal ((RCLike.ofReal : ℝ → 𝕜) ∘ lam) * (Uᴴ * U) := by
            rw [hUHU, Matrix.one_mul, Matrix.mul_one]
        _ = Uᴴ * (U * Matrix.diagonal ((RCLike.ofReal : ℝ → 𝕜) ∘ lam) * Uᴴ) * U := by
            simp only [Matrix.mul_assoc]
    rw [hdiag_eq]; exact ((Matrix.l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_right
      (Matrix.l2_opNorm_mul _ _) (norm_nonneg _))).trans ((mul_le_mul
      (mul_le_mul_of_nonneg_right hUH_norm (norm_nonneg _)) hU_norm (norm_nonneg _)
      (mul_nonneg zero_le_one (norm_nonneg _))).trans_eq (by ring))
  have hsub : ∀ {p : ℕ} (f : Fin p → Fin (n + k)),
      ‖Matrix.diagonal (fun i ↦ (RCLike.ofReal (lam (f i)) : 𝕜))‖ ≤
        ‖Matrix.diagonal ((RCLike.ofReal : ℝ → 𝕜) ∘ lam)‖ := fun f ↦ by
    rw [Matrix.l2_opNorm_diagonal]; refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i ↦ ?_
    simpa [Function.comp_apply] using norm_le_pi_norm ((RCLike.ofReal : ℝ → 𝕜) ∘ lam) (f i)
  exact ⟨(hsub (finSumFinEquiv ∘ Sum.inl)).trans hdiag_norm,
    (hsub (finSumFinEquiv ∘ Sum.inr)).trans hdiag_norm⟩

private lemma l2_opNorm_orthProj_and_uBot_eq_sin {n k : ℕ}
    {X_hat : Matrix (Fin (n + k)) (Fin n) 𝕜} (hX : X_hatᴴ * X_hat = 1)
    {U : Matrix (Fin (n + k)) (Fin (n + k)) 𝕜} (hU : U ∈ Matrix.unitaryGroup (Fin (n + k)) 𝕜) :
    let U₁ := U.submatrix id (finSumFinEquiv ∘ Sum.inl)
    let U₂ := U.submatrix id (finSumFinEquiv ∘ Sum.inr)
    let S := LinearMap.range (Matrix.toEuclideanLin U₁)
    let Si := LinearMap.range (Matrix.toEuclideanLin X_hat)
    ‖(1 - X_hat * X_hatᴴ) * U₁‖ = Real.sin (Si.maxPrincipalAngle S) ∧
      ‖U₂ᴴ * X_hat‖ = Real.sin (Si.maxPrincipalAngle S) ∧ ‖1 - X_hat * X_hatᴴ‖ ≤ 1 := by
  dsimp only; set U₁ := U.submatrix id (finSumFinEquiv ∘ Sum.inl)
  set U₂ := U.submatrix id (finSumFinEquiv ∘ Sum.inr)
  set S := LinearMap.range (Matrix.toEuclideanLin U₁)
  set Si := LinearMap.range (Matrix.toEuclideanLin X_hat)
  obtain ⟨hU₁_orth, hU₂_orth, _, hcomp⟩ := unitary_block_cols_props hU
  have hdim : Module.finrank 𝕜 Si = Module.finrank 𝕜 S := by
    rw [finrank_range_toEuclideanLin_eq_of_isometry hX,
      finrank_range_toEuclideanLin_eq_of_isometry hU₁_orth]
  have h1 : (1 : EuclideanSpace 𝕜 (Fin (n + k)) →L[𝕜] EuclideanSpace 𝕜 (Fin (n + k))) =
      Matrix.toEuclideanCLM (𝕜 := 𝕜) (1 : Matrix (Fin (n + k)) (Fin (n + k)) 𝕜) :=
    (map_one (Matrix.toEuclideanCLM (n := Fin (n + k)) (𝕜 := 𝕜))).symm
  have hcompX : Matrix.toEuclideanCLM (𝕜 := 𝕜) (1 - X_hat * X_hatᴴ) = Siᗮ.starProjection := by
    rw [Submodule.starProjection_orthogonal', starProjection_range_toEuclideanLin hX, h1, ← map_sub]
  have hcompU : Matrix.toEuclideanCLM (𝕜 := 𝕜) (U₂ * U₂ᴴ) = Sᗮ.starProjection := by
    rw [Submodule.starProjection_orthogonal', starProjection_range_toEuclideanLin hU₁_orth,
      h1, ← map_sub]
    exact congrArg (Matrix.toEuclideanCLM (𝕜 := 𝕜))
      (sub_eq_of_eq_add (hcomp.symm.trans (add_comm _ _))).symm
  have hsin1 : ‖(1 - X_hat * X_hatᴴ) * U₁‖ = Real.sin (Si.maxPrincipalAngle S) := by
    have hprod : Siᗮ.starProjection ∘L S.starProjection =
        Matrix.toEuclideanCLM (𝕜 := 𝕜) (((1 - X_hat * X_hatᴴ) * U₁) * U₁ᴴ) := by
      rw [← hcompX, starProjection_range_toEuclideanLin hU₁_orth, ← ContinuousLinearMap.mul_def,
        ← map_mul]; exact congrArg (Matrix.toEuclideanCLM (𝕜 := 𝕜)) (Matrix.mul_assoc _ _ _).symm
    rw [Submodule.maxPrincipalAngle_comm, Submodule.sin_maxPrincipalAngle,
      Submodule.projectionGap_eq_directedProjectionGap_of_finrank_eq S Si hdim.symm,
      Submodule.directedProjectionGap_def, hprod, Matrix.l2_opNorm_toEuclideanCLM,
      l2_opNorm_mul_conjTranspose_isometry hU₁_orth]
  have hsin2 : ‖U₂ᴴ * X_hat‖ = Real.sin (Si.maxPrincipalAngle S) := by
    have hprod : Sᗮ.starProjection ∘L Si.starProjection =
        Matrix.toEuclideanCLM (𝕜 := 𝕜) (U₂ * (U₂ᴴ * X_hat) * X_hatᴴ) := by
      rw [← hcompU, starProjection_range_toEuclideanLin hX, ← ContinuousLinearMap.mul_def,
        ← map_mul]
      exact congrArg (Matrix.toEuclideanCLM (𝕜 := 𝕜)) (by simp only [Matrix.mul_assoc])
    rw [Submodule.sin_maxPrincipalAngle,
      Submodule.projectionGap_eq_directedProjectionGap_of_finrank_eq Si S hdim,
      Submodule.directedProjectionGap_def, hprod, Matrix.l2_opNorm_toEuclideanCLM,
      l2_opNorm_mul_conjTranspose_isometry hX, l2_opNorm_isometry_mul hU₂_orth]
  have hproj : ‖1 - X_hat * X_hatᴴ‖ ≤ 1 := by
    rw [← Matrix.l2_opNorm_toEuclideanCLM, hcompX]; exact Siᗮ.starProjection_norm_le
  exact ⟨hsin1, hsin2, hproj⟩

/-- **Metric-corrected residual norm bound**: when `B` is positive definite, `Xᴴ * B * X = 1`,
`Lam = Xᴴ * A * X`, and `transformedHermitian B A = U * diag(lam) * Uᴴ` with `U` unitary,
`‖CFC.sqrt B * (ghepOp B A * X - X * Lam)‖ ≤ 2 * ‖transformedHermitian B A‖ * sin ∠(Si, S)`. -/
theorem twoNormBound_metric {n k : ℕ} {A B : Matrix (Fin (n + k)) (Fin (n + k)) 𝕜}
    (hB : B.PosDef) {U : Matrix (Fin (n + k)) (Fin (n + k)) 𝕜} {lam : Fin (n + k) → ℝ}
    (hU : U ∈ Matrix.unitaryGroup (Fin (n + k)) 𝕜)
    (hspec : transformedHermitian B A = U * Matrix.diagonal (RCLike.ofReal ∘ lam) * Uᴴ)
    (X : Matrix (Fin (n + k)) (Fin n) 𝕜) (hX : Xᴴ * B * X = 1)
    (Lam : Matrix (Fin n) (Fin n) 𝕜) (hLam : Lam = Xᴴ * A * X) :
    ‖CFC.sqrt B * (ghepOp B A * X - X * Lam)‖ ≤ 2 * ‖transformedHermitian B A‖ *
        Real.sin ((LinearMap.range (Matrix.toEuclideanLin (CFC.sqrt B * X))).maxPrincipalAngle
          (LinearMap.range
            (Matrix.toEuclideanLin (U.submatrix id (finSumFinEquiv ∘ Sum.inl))))) := by
  let H_hat := transformedHermitian B A; let X_hat := CFC.sqrt B * X
  let U₁ := U.submatrix id (finSumFinEquiv ∘ Sum.inl)
  let U₂ := U.submatrix id (finSumFinEquiv ∘ Sum.inr); let D₁ : Matrix (Fin n) (Fin n) 𝕜 :=
    Matrix.diagonal fun a ↦ RCLike.ofReal (lam (finSumFinEquiv (Sum.inl a)))
  let D₂ : Matrix (Fin k) (Fin k) 𝕜 :=
    Matrix.diagonal fun b ↦ RCLike.ofReal (lam (finSumFinEquiv (Sum.inr b)))
  let θ := (LinearMap.range (Matrix.toEuclideanLin (CFC.sqrt B * X))).maxPrincipalAngle
    (LinearMap.range (Matrix.toEuclideanLin (U.submatrix id (finSumFinEquiv ∘ Sum.inl))))
  have hS_det : IsUnit (CFC.sqrt B).det :=
    (Matrix.isUnit_iff_isUnit_det _).1 (isUnit_cfcSqrt_of_posDef hB)
  have hS_herm : (CFC.sqrt B).IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg B)).isHermitian
  have hX_hat : X_hatᴴ * X_hat = 1 := (conjTranspose_cfcSqrt_mul hB X).trans hX
  have hLam_eq : Lam = X_hatᴴ * H_hat * X_hat := by
    rw [hLam]; calc Xᴴ * A * X
      _ = (Xᴴ * (CFC.sqrt B * (CFC.sqrt B)⁻¹)) * (A * (((CFC.sqrt B)⁻¹ * CFC.sqrt B) * X)) := by
          rw [Matrix.mul_nonsing_inv _ hS_det, Matrix.nonsing_inv_mul _ hS_det,
            Matrix.mul_one, Matrix.one_mul, Matrix.mul_assoc]
      _ = X_hatᴴ * H_hat * X_hat := by
          dsimp only [X_hat, H_hat]; rw [transformedHermitian_def, Matrix.conjTranspose_mul,
            hS_herm.eq]; simp only [Matrix.mul_assoc]
  have hres_eq : CFC.sqrt B * (ghepOp B A * X - X * Lam) =
      (1 - X_hat * X_hatᴴ) * H_hat * X_hat := by
    have hHX : CFC.sqrt B * (ghepOp B A * X) = H_hat * X_hat := by
      calc CFC.sqrt B * (ghepOp B A * X)
        _ = CFC.sqrt B * (ghepOp B A * (((CFC.sqrt B)⁻¹ * CFC.sqrt B) * X)) := by
            rw [Matrix.nonsing_inv_mul _ hS_det, Matrix.one_mul]
        _ = H_hat * X_hat := by
            dsimp only [H_hat, X_hat]; rw [← sqrt_mul_ghepOp_mul_inv_sqrt hB A]
            simp only [Matrix.mul_assoc]
    rw [Matrix.mul_sub, hHX, hLam_eq]; dsimp only [X_hat]
    simp only [Matrix.sub_mul, Matrix.one_mul, ← Matrix.mul_assoc]
  obtain ⟨hD₁_norm, hD₂_norm⟩ := l2_opNorm_block_diag_le hU hspec
  obtain ⟨hU₁_orth, hU₂_orth, _, _⟩ := unitary_block_cols_props hU
  obtain ⟨hsin1, hsin2, hproj_norm⟩ := l2_opNorm_orthProj_and_uBot_eq_sin hX_hat hU
  have hsin_nn : 0 ≤ Real.sin θ := hsin1 ▸ norm_nonneg _; have hU₁H_norm : ‖U₁ᴴ‖ ≤ 1 := by
    rw [Matrix.l2_opNorm_conjTranspose]; exact l2_opNorm_le_one_of_conjTranspose_mul_self hU₁_orth
  have hU₁X_norm : ‖U₁ᴴ * X_hat‖ ≤ 1 := (Matrix.l2_opNorm_mul _ _).trans ((mul_le_mul hU₁H_norm
    (l2_opNorm_le_one_of_conjTranspose_mul_self hX_hat) (norm_nonneg _) zero_le_one).trans_eq
    (one_mul 1))
  have hPU₂_norm : ‖(1 - X_hat * X_hatᴴ) * U₂‖ ≤ 1 := (Matrix.l2_opNorm_mul _ _).trans
    ((mul_le_mul hproj_norm (l2_opNorm_le_one_of_conjTranspose_mul_self hU₂_orth) (norm_nonneg _)
      zero_le_one).trans_eq (one_mul 1))
  have ht1 : ‖((1 - X_hat * X_hatᴴ) * U₁) * D₁ * (U₁ᴴ * X_hat)‖ ≤ ‖H_hat‖ * Real.sin θ :=
    ((Matrix.l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _)
      (norm_nonneg _))).trans (by rw [hsin1]; exact (mul_le_mul
        (mul_le_mul_of_nonneg_left hD₁_norm hsin_nn) hU₁X_norm (norm_nonneg _)
        (mul_nonneg hsin_nn (norm_nonneg _))).trans_eq (by ring))
  have ht2 : ‖((1 - X_hat * X_hatᴴ) * U₂) * D₂ * (U₂ᴴ * X_hat)‖ ≤ ‖H_hat‖ * Real.sin θ :=
    ((Matrix.l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _)
      (norm_nonneg _))).trans (by rw [hsin2]; exact (mul_le_mul_of_nonneg_right
        (mul_le_mul hPU₂_norm hD₂_norm (norm_nonneg _) zero_le_one) hsin_nn).trans_eq (by ring))
  have hassoc : ∀ (P : Matrix (Fin (n + k)) (Fin (n + k)) 𝕜) {p : ℕ}
      (V : Matrix (Fin (n + k)) (Fin p) 𝕜) (D : Matrix (Fin p) (Fin p) 𝕜),
      P * (V * D * Vᴴ) * X_hat = ((P * V) * D) * (Vᴴ * X_hat) := fun P {p} V D ↦ by
    simp only [Matrix.mul_assoc]
  rw [hres_eq, show H_hat = U₁ * D₁ * U₁ᴴ + U₂ * D₂ * U₂ᴴ from
    hspec.trans (unitary_block_diag_split U lam), Matrix.mul_add, Matrix.add_mul,
    hassoc _ U₁ D₁, hassoc _ U₂ D₂]
  exact (norm_add_le _ _).trans ((add_le_add ht1 ht2).trans_eq (by ring))

/-- **Generalized residual norm bound**: under the hypotheses of `twoNormBound_metric`,
`‖ghepOp B A * X - X * Lam‖ ≤ 2 * ‖(CFC.sqrt B)⁻¹‖ * ‖transformedHermitian B A‖ * sin ∠(Si, S)`. -/
theorem twoNormBound {n k : ℕ} {A B : Matrix (Fin (n + k)) (Fin (n + k)) 𝕜}
    (hB : B.PosDef) {U : Matrix (Fin (n + k)) (Fin (n + k)) 𝕜} {lam : Fin (n + k) → ℝ}
    (hU : U ∈ Matrix.unitaryGroup (Fin (n + k)) 𝕜)
    (hspec : transformedHermitian B A = U * Matrix.diagonal (RCLike.ofReal ∘ lam) * Uᴴ)
    (X : Matrix (Fin (n + k)) (Fin n) 𝕜) (hX : Xᴴ * B * X = 1)
    (Lam : Matrix (Fin n) (Fin n) 𝕜) (hLam : Lam = Xᴴ * A * X) :
    ‖ghepOp B A * X - X * Lam‖ ≤ 2 * ‖(CFC.sqrt B)⁻¹‖ * ‖transformedHermitian B A‖ *
        Real.sin ((LinearMap.range (Matrix.toEuclideanLin (CFC.sqrt B * X))).maxPrincipalAngle
          (LinearMap.range
            (Matrix.toEuclideanLin (U.submatrix id (finSumFinEquiv ∘ Sum.inl))))) := by
  have hS_det : IsUnit (CFC.sqrt B).det :=
    (Matrix.isUnit_iff_isUnit_det _).1 (isUnit_cfcSqrt_of_posDef hB)
  have hfactor : ghepOp B A * X - X * Lam =
      (CFC.sqrt B)⁻¹ * (CFC.sqrt B * (ghepOp B A * X - X * Lam)) := by
    rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hS_det, Matrix.one_mul]
  rw [hfactor]; exact (Matrix.l2_opNorm_mul _ _).trans
    ((mul_le_mul_of_nonneg_left (twoNormBound_metric hB hU hspec X hX Lam hLam)
      (norm_nonneg _)).trans_eq (by ring))

/-- **Standard-eigenproblem residual norm bound (`B = 1`)**: when `Xᴴ * X = 1`,
`Lam = Xᴴ * A * X`, and `A = U * diag(lam) * Uᴴ` with `U` unitary,
`‖ghepOp 1 A * X - X * Lam‖ ≤ 2 * ‖A‖ * sin ∠(Si, S)`. -/
theorem twoNormBound_std {n k : ℕ} {A : Matrix (Fin (n + k)) (Fin (n + k)) 𝕜}
    {U : Matrix (Fin (n + k)) (Fin (n + k)) 𝕜} {lam : Fin (n + k) → ℝ}
    (hU : U ∈ Matrix.unitaryGroup (Fin (n + k)) 𝕜)
    (hspec : A = U * Matrix.diagonal (RCLike.ofReal ∘ lam) * Uᴴ)
    (X : Matrix (Fin (n + k)) (Fin n) 𝕜) (hX : Xᴴ * X = 1)
    (Lam : Matrix (Fin n) (Fin n) 𝕜) (hLam : Lam = Xᴴ * A * X) :
    ‖ghepOp 1 A * X - X * Lam‖ ≤ 2 * ‖A‖ *
        Real.sin ((LinearMap.range (Matrix.toEuclideanLin X)).maxPrincipalAngle (LinearMap.range
            (Matrix.toEuclideanLin (U.submatrix id (finSumFinEquiv ∘ Sum.inl))))) := by
  have hX1 : Xᴴ * (1 : Matrix (Fin (n + k)) (Fin (n + k)) 𝕜) * X = 1 := by
    rw [Matrix.mul_one]; exact hX
  have htrans1 : transformedHermitian (1 : Matrix (Fin (n + k)) (Fin (n + k)) 𝕜) A = A := by
    rw [transformedHermitian_def, cfcSqrt_one, inv_one, Matrix.one_mul, Matrix.mul_one]
  have hmetric := twoNormBound_metric Matrix.PosDef.one hU (htrans1.trans hspec) X hX1 Lam hLam
  simp only [cfcSqrt_one, Matrix.one_mul, htrans1] at hmetric; exact hmetric

end ResidualBounds

end Papers.arxiv_2503_22652

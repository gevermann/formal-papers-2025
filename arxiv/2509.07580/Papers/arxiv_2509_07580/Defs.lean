module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Coralia Cartis, Sadok Jerad, Karl Welzel,
   "On Global Rates for Regularization Methods based on Secant Derivative Approximations",
   arXiv:2509.07580, https://arxiv.org/abs/2509.07580. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.MinEigenvalueViscosity
public import PaperLib.Optimization.HighOrder.InexactTaylor
public import PaperLib.Optimization.HighOrder.TaylorError
public import PaperLib.Optimization.HighOrder.WeightedSecant
public import PaperLib.Optimization.NonlinearProgramming.SecondOrder

import Mathlib.Analysis.Calculus.ContDiff.CPolynomial
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import TauCeti.Analysis.Calculus.IteratedFDeriv.FDerivApply

/-!
# Framework Definitions, Standing Assumptions, and Weighted Norm Bridges (`arXiv:2509.07580`)

Core definitions, tensor-matrix bridges, standing smoothness/boundedness predicates, regularized
polynomial models, averaged secant derivative tensors, and the generic adaptive $p$-th order
regularization trajectory predicates for `arXiv:2509.07580` (*On Global Rates for Regularization
Methods based on Secant Derivative Approximations*), proved under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2509.07580».weightedOpNorm_comparison`,
  `Papers.«arxiv-2509.07580».weightedOpNorm_inv_comparison`: repaired two-sided spectral
  comparison between `‖T‖` and `Optimization.weightedOpNorm T W` (`\label{weightednormcomparison}`).
- `Papers.«arxiv-2509.07580».twoTensorMatrix`,
  `Papers.«arxiv-2509.07580».minEigenvalue_hessianMatrix_inexactTaylorPoly_two`,
  `Papers.«arxiv-2509.07580».neg_minEigenvalue_hessianMatrix_le_opNorm_sub`,
  `Papers.«arxiv-2509.07580».neg_minEigenvalue_twoTensorMatrix_le`: matrix representation of
  $2$-tensors and leftmost-eigenvalue perturbation bounds.
- `Papers.«arxiv-2509.07580».HasLowerBoundedIntermDerivs`,
  `Papers.«arxiv-2509.07580».HasBoundedPthDeriv`: standing Assumptions 4 and 5
  (`\label{assum4}`, `\label{assum5}`).
- `Papers.«arxiv-2509.07580».regularizedModel`, `Papers.«arxiv-2509.07580».averagedTensor`,
  `Papers.«arxiv-2509.07580».averagedTensor_secant`,
  `Papers.«arxiv-2509.07580».norm_averagedTensor_sub_left_le`,
  `Papers.«arxiv-2509.07580».norm_averagedTensor_sub_right_le`,
  `Papers.«arxiv-2509.07580».norm_averagedTensor_le`.
- `Papers.«arxiv-2509.07580».extStepNorm`, `Papers.«arxiv-2509.07580».extSigma`,
  `Papers.«arxiv-2509.07580».xiSeq`, `Papers.«arxiv-2509.07580».trueNegCurv`,
  `Papers.«arxiv-2509.07580».approxNegCurv`, `Papers.«arxiv-2509.07580».IsARpStep`,
  `Papers.«arxiv-2509.07580».IsTensorApproxStep`,
  `Papers.«arxiv-2509.07580».IsARpApproxTrajectory`.

## Source correspondence

Compiled source `lazytensor.tex` (`arXiv:2509.07580`):
- `\label{weightednormcomparison}` (L210–215): `weightedOpNorm_comparison`,
  `weightedOpNorm_inv_comparison`.
- `\label{assum1}`–`\label{assum5}` (L246–248, L330–355): `ContDiff ℝ p f`, `∀ x, f_low ≤ f x`,
  `Optimization.HasLipschitzIteratedFDeriv f p L_p`, `HasLowerBoundedIntermDerivs`,
  `HasBoundedPthDeriv`.
- `\label{taylor}`, `\label{approxtaylor}`, `\label{model}` (L258–269):
  `Optimization.highOrderTaylorPoly`, `Optimization.inexactTaylorPoly`, `regularizedModel`.
- `\label{AlgolazyOFFO}`, `\label{modelconditions}`, `\label{addedcond}`, `\label{sigmakupdate}`
  (L278–326): `IsARpStep`, `IsARpApproxTrajectory`.
- `\label{averagedtensor}`, `\label{highordsecant}`, `\label{avregaredtotrue}`,
  `\label{averagedbound}` (L362–380): `averagedTensor`, `averagedTensor_secant`,
  `norm_averagedTensor_sub_left_le`, `norm_averagedTensor_sub_right_le`, `norm_averagedTensor_le`.
- `\label{Tkmodmcomp}`, `\label{updatecondition}` (L404–415): `IsTensorApproxStep`.
- `\label{xikdef}`, `\label{sigmajnegdef}`, `\label{chikdef}`, `\label{trueneg}` (L495–527):
  `xiSeq`, `extStepNorm`, `extSigma`, `approxNegCurv`, `trueNegCurv`.

## Formalization notes

1. `\label{weightednormcomparison}` (L213) writes
   $\lambda_{\min}(W)^p \|T\|_W \le \|T\| \le \lambda_{\max}(W)^p \|T\|_W$, inverting $W$ and
   $W^{-1}$; `weightedOpNorm_comparison` states the sharp inequality
   $\lambda_{\min}(W)^p \|T\| \le \|T\|_W \le \lambda_{\max}(W)^p \|T\|$ (and
   `weightedOpNorm_inv_comparison` gives the $W^{-1}$ form).
2. `\label{approxtaylor}` (L264) divides $T_k[s]^p$ by $(p + 1)!$ rather than $p!$ (whereas
   `\eqref{taylor}`, L556, and Appendix A L1202 use $1 / p!$), and `\label{modelconditions}` (L315)
   writes $\overline{T_{f,p}}(s_k, s_k)$ for $\overline{T_{f,p}}(x_k, s_k)$; `inexactTaylorPoly`
   and `IsARpStep` use $1 / p!$ and $(x_k, s_k)$.
3. Algorithm 1 (L282) writes $\kappa_A, \kappa_B > 0$, whereas Algorithms 2 and 4 set
   $\kappa_A = \kappa_B = 0$; `IsARpApproxTrajectory` requires `0 ≤ κ_A` and `0 ≤ κ_B`.
-/

public section

namespace Papers.arxiv_2509_07580

open Finset Matrix Optimization
open scoped RealInnerProductSpace

/-! ### Section 1: Repaired Weighted Tensor Norm Comparison -/

/-- Repaired comparison between the Euclidean multilinear operator norm `‖T‖` and the $W$-weighted
operator norm `Optimization.weightedOpNorm T W` (`\label{weightednormcomparison}`, L210–215):
for symmetric positive definite `W`, `λ_min(W)^p * ‖T‖ ≤ ‖T‖_W ≤ λ_max(W)^p * ‖T‖`. -/
theorem weightedOpNorm_comparison {n p : ℕ} [NeZero n]
    (T : ContinuousMultilinearMap ℝ (fun _ : Fin p ↦ EuclideanSpace ℝ (Fin n)) ℝ)
    {W : Matrix (Fin n) (Fin n) ℝ} (hW : W.PosDef) :
    hW.isHermitian.minEigenvalue ^ p * ‖T‖ ≤ weightedOpNorm T W ∧
      weightedOpNorm T W ≤ hW.isHermitian.maxEigenvalue ^ p * ‖T‖ :=
  ⟨minEigenvalue_pow_mul_opNorm_le_weightedOpNorm T hW,
    weightedOpNorm_le_maxEigenvalue_pow_mul_opNorm T hW⟩

/-- Equivalent $W^{-1}$-weighted comparison matching the rearranged proof of
`\label{weightednormcomparison}`: `λ_min(W)^p * ‖T‖_{W⁻¹} ≤ ‖T‖ ≤ λ_max(W)^p * ‖T‖_{W⁻¹}`. -/
theorem weightedOpNorm_inv_comparison {n p : ℕ} [NeZero n]
    (T : ContinuousMultilinearMap ℝ (fun _ : Fin p ↦ EuclideanSpace ℝ (Fin n)) ℝ)
    {W : Matrix (Fin n) (Fin n) ℝ} (hW : W.PosDef) :
    hW.isHermitian.minEigenvalue ^ p * weightedOpNorm T W⁻¹ ≤ ‖T‖ ∧
      ‖T‖ ≤ hW.isHermitian.maxEigenvalue ^ p * weightedOpNorm T W⁻¹ := by
  have hmin : 0 < hW.isHermitian.minEigenvalue ^ p := pow_pos hW.minEigenvalue_pos p
  refine ⟨?_, opNorm_le_maxEigenvalue_pow_mul_weightedOpNorm_inv T hW⟩
  have hbd := weightedOpNorm_inv_le_inv_minEigenvalue_pow_mul T hW
  calc hW.isHermitian.minEigenvalue ^ p * weightedOpNorm T W⁻¹
      ≤ hW.isHermitian.minEigenvalue ^ p * (hW.isHermitian.minEigenvalue⁻¹ ^ p * ‖T‖) :=
        mul_le_mul_of_nonneg_left hbd hmin.le
    _ = ‖T‖ := by
        rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ hW.minEigenvalue_pos.ne', one_pow, one_mul]

/-! ### Section 2: Matrix Representation of $2$-Tensors and Eigenvalue Perturbation Bounds -/

/-- Matrix representation `B_k ∈ ℝ^{n × n}` of a continuous $2$-multilinear form `B` on
`EuclideanSpace ℝ (Fin n)` with entries `(twoTensorMatrix B) i j = B ![e_i, e_j]`. -/
noncomputable def twoTensorMatrix {n : ℕ}
    (B : ContinuousMultilinearMap ℝ (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin n)) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ B ![EuclideanSpace.single i (1 : ℝ), EuclideanSpace.single j (1 : ℝ)]

theorem twoTensorMatrix_def {n : ℕ}
    (B : ContinuousMultilinearMap ℝ (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin n)) ℝ) :
    twoTensorMatrix B = Matrix.of fun i j ↦
      B ![EuclideanSpace.single i (1 : ℝ), EuclideanSpace.single j (1 : ℝ)] := by
  rfl

@[simp, grind =]
theorem twoTensorMatrix_apply {n : ℕ}
    (B : ContinuousMultilinearMap ℝ (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin n)) ℝ) (i j : Fin n) :
    twoTensorMatrix B i j =
      B ![EuclideanSpace.single i (1 : ℝ), EuclideanSpace.single j (1 : ℝ)] := by rfl

/-- Evaluating a $2$-tensor `B` on `(u, v)` agrees with
`u.ofLp ⬝ᵥ (twoTensorMatrix B *ᵥ v.ofLp)`. -/
theorem dotProduct_twoTensorMatrix_mulVec {n : ℕ}
    (B : ContinuousMultilinearMap ℝ (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin n)) ℝ)
    (u v : EuclideanSpace ℝ (Fin n)) :
    u.ofLp ⬝ᵥ (twoTensorMatrix B *ᵥ v.ofLp) = B ![u, v] := by
  have hexp : ∀ w : EuclideanSpace ℝ (Fin n),
      w = ∑ i : Fin n, w.ofLp i • EuclideanSpace.single i (1 : ℝ) := fun w ↦ by
    ext i; simp [EuclideanSpace.single, Pi.single_apply]
  have hfst : ∀ x₁ x₂ y : EuclideanSpace ℝ (Fin n),
      B ![x₁ + x₂, y] = B ![x₁, y] + B ![x₂, y] := fun x₁ x₂ y ↦ by
    rw [show ![x₁ + x₂, y] = Function.update ![x₁, y] 0 (x₁ + x₂) from
          funext fun k ↦ by fin_cases k <;> rfl, B.map_update_add,
      show Function.update ![x₁, y] 0 x₁ = ![x₁, y] from funext fun k ↦ by fin_cases k <;> rfl,
      show Function.update ![x₁, y] 0 x₂ = ![x₂, y] from funext fun k ↦ by fin_cases k <;> rfl]
  have hsmul0 : ∀ (c : ℝ) (x y : EuclideanSpace ℝ (Fin n)),
      B ![c • x, y] = c * B ![x, y] := fun c x y ↦ by
    rw [show ![c • x, y] = Function.update ![x, y] 0 (c • x) from
          funext fun k ↦ by fin_cases k <;> rfl, B.map_update_smul,
      show Function.update ![x, y] 0 x = ![x, y] from funext fun k ↦ by fin_cases k <;> rfl,
      smul_eq_mul]
  have hsnd : ∀ x y₁ y₂ : EuclideanSpace ℝ (Fin n),
      B ![x, y₁ + y₂] = B ![x, y₁] + B ![x, y₂] := fun x y₁ y₂ ↦ by
    rw [show ![x, y₁ + y₂] = Function.update ![x, y₁] 1 (y₁ + y₂) from
          funext fun k ↦ by fin_cases k <;> rfl, B.map_update_add,
      show Function.update ![x, y₁] 1 y₁ = ![x, y₁] from funext fun k ↦ by fin_cases k <;> rfl,
      show Function.update ![x, y₁] 1 y₂ = ![x, y₂] from funext fun k ↦ by fin_cases k <;> rfl]
  have hsmul1 : ∀ (c : ℝ) (x y : EuclideanSpace ℝ (Fin n)),
      B ![x, c • y] = c * B ![x, y] := fun c x y ↦ by
    rw [show ![x, c • y] = Function.update ![x, y] 1 (c • y) from
          funext fun k ↦ by fin_cases k <;> rfl, B.map_update_smul,
      show Function.update ![x, y] 1 y = ![x, y] from funext fun k ↦ by fin_cases k <;> rfl,
      smul_eq_mul]
  let L : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) →ₗ[ℝ] ℝ :=
    { toFun := fun x ↦
        { toFun := fun y ↦ B ![x, y]
          map_add' := hsnd x
          map_smul' := fun c y ↦ hsmul1 c x y }
      map_add' := fun x₁ x₂ ↦ LinearMap.ext (hfst x₁ x₂)
      map_smul' := fun c x ↦ LinearMap.ext (hsmul0 c x) }
  change u.ofLp ⬝ᵥ (twoTensorMatrix B *ᵥ v.ofLp) = L u v
  conv_rhs => rw [hexp u]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
  rw [dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  conv_rhs => rw [hexp v]
  simp only [map_sum, map_smul, smul_eq_mul, mulVec, dotProduct, twoTensorMatrix_apply]
  congr 1
  exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

@[simp, grind =]
theorem bilinearTensor_twoTensorMatrix {n : ℕ}
    (B : ContinuousMultilinearMap ℝ (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin n)) ℝ) :
    bilinearTensor (twoTensorMatrix B) = B := by
  ext m
  have hdot : ∀ a b : EuclideanSpace ℝ (Fin n), ⟪a, b⟫ = a.ofLp ⬝ᵥ b.ofLp := fun a b ↦ by
    simp [PiLp.inner_apply, dotProduct, mul_comm]
  rw [bilinearTensor_apply, hdot, Matrix.ofLp_toEuclideanCLM, dotProduct_twoTensorMatrix_mulVec]
  congr 1; ext k; fin_cases k <;> rfl

@[simp, grind =]
theorem twoTensorMatrix_bilinearTensor {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    twoTensorMatrix (bilinearTensor M) = M := by
  ext i j
  rw [twoTensorMatrix_apply, bilinearTensor_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    EuclideanSpace.inner_single_left, Matrix.ofLp_toEuclideanCLM]
  simp [EuclideanSpace.single]

/-- If `B` is a symmetric $2$-tensor, then `twoTensorMatrix B` is a symmetric matrix. -/
theorem twoTensorMatrix_isSymm {n : ℕ}
    {B : ContinuousMultilinearMap ℝ (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin n)) ℝ}
    (hB : IsSymmetricTensor B) : (twoTensorMatrix B).IsSymm := by
  ext i j
  simp only [transpose_apply, twoTensorMatrix_apply]
  have hswap := hB (Equiv.swap 0 1) ![EuclideanSpace.single i 1, EuclideanSpace.single j 1]
  refine (congrArg B ?_).trans hswap
  ext k; fin_cases k <;> rfl

/-- The matrix of `iteratedFDeriv ℝ 2 f x` coincides with `Optimization.hessianMatrix f x`. -/
theorem twoTensorMatrix_iteratedFDeriv_two {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    twoTensorMatrix (iteratedFDeriv ℝ 2 f x) = hessianMatrix f x := by
  ext i j; simp [twoTensorMatrix_apply, hessianMatrix_apply, iteratedFDeriv_two_apply]

/-- For `p = 2`, the Hessian matrix of `s' ↦ inexactTaylorPoly f 2 B x s'` at any step `s` has the
same quadratic form and leftmost Rayleigh quotient `Matrix.minEigenvalue` as `twoTensorMatrix B`. -/
theorem dotProduct_hessianMatrix_inexactTaylorPoly_two {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (B : ContinuousMultilinearMap ℝ (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin n)) ℝ)
    (x s : EuclideanSpace ℝ (Fin n)) (v : Fin n → ℝ) :
    v ⬝ᵥ (hessianMatrix (fun s' ↦ inexactTaylorPoly f 2 B x s') s *ᵥ v) =
      v ⬝ᵥ (twoTensorMatrix B *ᵥ v) := by
  let u : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 v
  have hu : u.ofLp = v := rfl
  rw [← hu, ← fderiv_fderiv_eq_dotProduct_mulVec, dotProduct_twoTensorMatrix_mulVec]
  have heq : (fun s' ↦ inexactTaylorPoly f 2 B x s') =
      fun s' ↦ f x + fderiv ℝ f x s' + (1 / 2 : ℝ) * (symmetrizeTensor B) (fun _ ↦ s') := by
    ext s'
    rw [← inexactTaylorPoly_symmetrizeTensor f 2 B x s', inexactTaylorPoly_def]
    simp [highOrderTaylorPoly_succ, highOrderTaylorPoly_zero, iteratedDirectionalDeriv_one]
  have hlin_cd : ContDiff ℝ ⊤ (fun s' : EuclideanSpace ℝ (Fin n) ↦ f x + fderiv ℝ f x s') :=
    contDiff_const.add (fderiv ℝ f x).contDiff
  have hlin1 : fderiv ℝ (fun s' ↦ f x + fderiv ℝ f x s') = fun _ ↦ fderiv ℝ f x := by
    ext s' w; exact ((hasFDerivAt_const (f x) s').add (fderiv ℝ f x).hasFDerivAt).fderiv ▸ by simp
  have hlin2 : fderiv ℝ (fderiv ℝ (fun s' ↦ f x + fderiv ℝ f x s')) s = 0 := by
    rw [hlin1]; exact (hasFDerivAt_const (fderiv ℝ f x) s).fderiv
  let S := symmetrizeTensor B
  have hS_sym : ∀ (σ : Equiv.Perm (Fin 2)) (w : Fin 2 → EuclideanSpace ℝ (Fin n)),
      S (w ∘ σ) = S w := isSymmetricTensor_symmetrizeTensor B
  have hS_cd : ContDiff ℝ ⊤ (fun s' : EuclideanSpace ℝ (Fin n) ↦ (1 / 2 : ℝ) * S (fun _ ↦ s')) :=
    contDiff_const.mul ((S.contDiff (n := ⊤)).comp (contDiff_pi.mpr fun _ ↦ contDiff_id))
  have hf1 : fderiv ℝ (fun s' ↦ f x + fderiv ℝ f x s' + (1 / 2 : ℝ) * S (fun _ ↦ s')) =
      fun s' ↦ fderiv ℝ (fun w ↦ f x + fderiv ℝ f x w) s' +
        fderiv ℝ (fun w ↦ (1 / 2 : ℝ) * S (fun _ ↦ w)) s' := by
    ext s' w
    exact (((hlin_cd.differentiable (by simp) s').hasFDerivAt.add
      (hS_cd.differentiable (by simp) s').hasFDerivAt).fderiv) ▸ rfl
  have hf2 : fderiv ℝ (fderiv ℝ (fun s' ↦ f x + fderiv ℝ f x s' +
        (1 / 2 : ℝ) * S (fun _ ↦ s'))) s =
      fderiv ℝ (fderiv ℝ (fun w ↦ f x + fderiv ℝ f x w)) s +
        fderiv ℝ (fderiv ℝ (fun w ↦ (1 / 2 : ℝ) * S (fun _ ↦ w))) s := by
    rw [hf1]
    exact ((((hlin_cd.fderiv_right (m := 1) (by simp)).differentiable one_ne_zero s).hasFDerivAt.add
      (((hS_cd.fderiv_right (m := 1) (by simp)).differentiable
        one_ne_zero s).hasFDerivAt)).fderiv)
  have hS_pure : ContDiff ℝ ⊤ (fun w : EuclideanSpace ℝ (Fin n) ↦ S (fun _ ↦ w)) :=
    (S.contDiff (n := ⊤)).comp (contDiff_pi.mpr fun _ ↦ contDiff_id)
  have hS1 : fderiv ℝ (fun w ↦ (1 / 2 : ℝ) * S (fun _ ↦ w)) =
      fun w ↦ (1 / 2 : ℝ) • fderiv ℝ (fun z ↦ S (fun _ ↦ z)) w := by
    ext w z; exact ((hS_pure.differentiable (by simp) w).hasFDerivAt.const_mul (1 / 2 : ℝ)).fderiv ▸
      rfl
  have hS2 : fderiv ℝ (fderiv ℝ (fun w ↦ (1 / 2 : ℝ) * S (fun _ ↦ w))) s =
      (1 / 2 : ℝ) • fderiv ℝ (fderiv ℝ (fun z ↦ S (fun _ ↦ z))) s := by
    rw [hS1]
    exact (((hS_pure.fderiv_right (m := 1) (by simp)).differentiable
      one_ne_zero s).hasFDerivAt.const_smul (1 / 2 : ℝ)).fderiv
  rw [heq, hf2, hlin2, zero_add, hS2]
  simp only [smul_apply, smul_eq_mul]
  have hdiag := fderiv_fderiv_symmetricDiag_apply (p := 0) S hS_sym s u u
  rw [hdiag]
  have hSuu : S (Fin.cons u (Fin.cons u (fun _ : Fin 0 ↦ s))) = B ![u, u] := by
    have harg : Fin.cons u (Fin.cons u (fun _ : Fin 0 ↦ s)) = fun _ : Fin 2 ↦ u := by
      ext k; fin_cases k <;> rfl
    have hbij : ![u, u] = fun _ : Fin 2 ↦ u := by ext k; fin_cases k <;> rfl
    rw [harg, hbij, symmetrizeTensor_apply]
    simp [Function.comp_def, Fintype.card_perm]
  rw [hSuu]; push_cast; ring

@[simp]
theorem minEigenvalue_hessianMatrix_inexactTaylorPoly_two {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (B : ContinuousMultilinearMap ℝ (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin n)) ℝ)
    (x s : EuclideanSpace ℝ (Fin n)) :
    Matrix.minEigenvalue (hessianMatrix (fun s' ↦ inexactTaylorPoly f 2 B x s') s) =
      Matrix.minEigenvalue (twoTensorMatrix B) := by
  simp only [Matrix.minEigenvalue_def, dotProduct_hessianMatrix_inexactTaylorPoly_two]

/-- Perturbation bound for `-Matrix.minEigenvalue (hessianMatrix φ x)` in terms of the second
Fréchet derivative operator-norm difference. -/
theorem neg_minEigenvalue_hessianMatrix_le_opNorm_sub {n : ℕ} [NeZero n]
    (φ ψ : EuclideanSpace ℝ (Fin n) → ℝ) (x y : EuclideanSpace ℝ (Fin n)) :
    -Matrix.minEigenvalue (hessianMatrix φ x) ≤
      ‖fderiv ℝ (fderiv ℝ φ) x - fderiv ℝ (fderiv ℝ ψ) y‖ +
        (-Matrix.minEigenvalue (hessianMatrix ψ y)) := by
  obtain ⟨v, hv_unit, hv_eq⟩ := Matrix.exists_unit_dotProduct_eq_minEigenvalue (hessianMatrix φ x)
  let u : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 v
  have hu_norm : ‖u‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    have hsq : ∑ i : Fin n, ‖v i‖ ^ 2 = 1 := by
      simpa [dotProduct, pow_two] using hv_unit
    rw [hsq, Real.sqrt_one]
  have hφ : fderiv ℝ (fderiv ℝ φ) x u u = Matrix.minEigenvalue (hessianMatrix φ x) := by
    rw [fderiv_fderiv_eq_dotProduct_mulVec]; exact hv_eq
  have hψ : Matrix.minEigenvalue (hessianMatrix ψ y) ≤ fderiv ℝ (fderiv ℝ ψ) y u u := by
    rw [fderiv_fderiv_eq_dotProduct_mulVec]
    exact Matrix.minEigenvalue_le_dotProduct (hessianMatrix ψ y) hv_unit
  have hdiff : |(fderiv ℝ (fderiv ℝ φ) x - fderiv ℝ (fderiv ℝ ψ) y) u u| ≤
      ‖fderiv ℝ (fderiv ℝ φ) x - fderiv ℝ (fderiv ℝ ψ) y‖ := by
    have h1 := ((fderiv ℝ (fderiv ℝ φ) x - fderiv ℝ (fderiv ℝ ψ) y) u).le_opNorm u
    have h2 := (fderiv ℝ (fderiv ℝ φ) x - fderiv ℝ (fderiv ℝ ψ) y).le_opNorm u
    rw [Real.norm_eq_abs, hu_norm, mul_one] at h1
    rw [hu_norm, mul_one] at h2
    exact h1.trans h2
  have hlow := (abs_le.mp hdiff).1
  simp only [sub_apply] at hlow
  linarith

/-- Perturbation bound for `-Matrix.minEigenvalue (twoTensorMatrix B)` against
`hessianMatrix f x`. -/
theorem neg_minEigenvalue_twoTensorMatrix_le {n : ℕ} [NeZero n]
    (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (B : ContinuousMultilinearMap ℝ (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin n)) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    -Matrix.minEigenvalue (twoTensorMatrix B) ≤
      ‖B - iteratedFDeriv ℝ 2 f x‖ + (-Matrix.minEigenvalue (hessianMatrix f x)) := by
  obtain ⟨v, hv_unit, hv_eq⟩ := Matrix.exists_unit_dotProduct_eq_minEigenvalue (twoTensorMatrix B)
  let u : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 v
  have hu_norm : ‖u‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    have hsq : ∑ i : Fin n, ‖v i‖ ^ 2 = 1 := by simpa [dotProduct, pow_two] using hv_unit
    rw [hsq, Real.sqrt_one]
  have hB : B ![u, u] = Matrix.minEigenvalue (twoTensorMatrix B) := by
    rw [← dotProduct_twoTensorMatrix_mulVec]; exact hv_eq
  have hf : Matrix.minEigenvalue (hessianMatrix f x) ≤ iteratedFDeriv ℝ 2 f x ![u, u] := by
    rw [iteratedFDeriv_two_apply, fderiv_fderiv_eq_dotProduct_mulVec]
    exact Matrix.minEigenvalue_le_dotProduct (hessianMatrix f x) hv_unit
  have hdiff : |(B - iteratedFDeriv ℝ 2 f x) ![u, u]| ≤ ‖B - iteratedFDeriv ℝ 2 f x‖ := by
    have h1 := (B - iteratedFDeriv ℝ 2 f x).le_opNorm ![u, u]
    simpa [Real.norm_eq_abs, Fin.prod_univ_two, hu_norm] using h1
  have hlow := (abs_le.mp hdiff).1
  simp only [sub_apply] at hlow
  linarith

/-! ### Section 3: Standing Assumptions, Regularized Model, and Averaged Secant Tensor -/

/-- Standing Assumption 4 (`\label{assum4}`, `\label{kappahighbound}`, L343–348): `0 ≤ κ_high` and
`∀ x, ∀ ‖d‖ ≤ 1, ∀ i ∈ {3, …, p - 1}, ∇_x^i f(x)[d]^i ≥ -κ_high`. -/
def HasLowerBoundedIntermDerivs {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (p : ℕ)
    (κ_high : ℝ) : Prop :=
  0 ≤ κ_high ∧ ∀ (x d : EuclideanSpace ℝ (Fin n)), ‖d‖ ≤ 1 →
    ∀ i ∈ Finset.Icc 3 (p - 1), -κ_high ≤ iteratedFDeriv ℝ i f x (fun _ ↦ d)

theorem hasLowerBoundedIntermDerivs_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (p : ℕ)
    (κ_high : ℝ) :
    HasLowerBoundedIntermDerivs f p κ_high =
      (0 ≤ κ_high ∧ ∀ (x d : EuclideanSpace ℝ (Fin n)), ‖d‖ ≤ 1 →
        ∀ i ∈ Finset.Icc 3 (p - 1), -κ_high ≤ iteratedFDeriv ℝ i f x (fun _ ↦ d)) := by rfl

@[simp, grind =]
theorem hasLowerBoundedIntermDerivs_iff {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (p : ℕ)
    (κ_high : ℝ) :
    HasLowerBoundedIntermDerivs f p κ_high ↔
      0 ≤ κ_high ∧ ∀ (x d : EuclideanSpace ℝ (Fin n)), ‖d‖ ≤ 1 →
        ∀ i ∈ Finset.Icc 3 (p - 1), -κ_high ≤ iteratedFDeriv ℝ i f x (fun _ ↦ d) := by rfl

/-- For `p ≤ 3`, the index range `{3, …, p - 1}` is empty, so `HasLowerBoundedIntermDerivs f p 0`
holds automatically without extra assumptions on `f`. -/
theorem hasLowerBoundedIntermDerivs_of_le_three {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    {p : ℕ} (hp : p ≤ 3) : HasLowerBoundedIntermDerivs f p 0 := by
  exact ⟨le_rfl, fun _ _ _ i hi ↦ absurd (Finset.mem_Icc.mp hi) (by omega)⟩

/-- Scaling bound `-∇_x^i f(x)[s]^i ≤ κ_high * ‖s‖ ^ i` for `i ∈ {3, …, p - 1}` under
Assumption 4. -/
theorem neg_iteratedFDeriv_le_of_hasLowerBoundedIntermDerivs {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {p : ℕ} {κ_high : ℝ}
    (h4 : HasLowerBoundedIntermDerivs f p κ_high) (x s : EuclideanSpace ℝ (Fin n))
    {i : ℕ} (hi : i ∈ Finset.Icc 3 (p - 1)) :
    -iteratedFDeriv ℝ i f x (fun _ ↦ s) ≤ κ_high * ‖s‖ ^ i := by
  have hi_pos : 1 ≤ i := by have := (Finset.mem_Icc.mp hi).1; omega
  by_cases hs : s = 0
  · subst hs
    have h0 : iteratedFDeriv ℝ i f x (fun _ ↦ (0 : EuclideanSpace ℝ (Fin n))) = 0 :=
      (iteratedFDeriv ℝ i f x).map_coord_zero ⟨0, hi_pos⟩ rfl
    rw [h0, neg_zero, norm_zero, zero_pow (by omega), mul_zero]
  · have hsn : 0 < ‖s‖ := norm_pos_iff.mpr hs
    let d : EuclideanSpace ℝ (Fin n) := ‖s‖⁻¹ • s
    have hd : ‖d‖ ≤ 1 := by rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hsn.le),
      inv_mul_cancel₀ hsn.ne']
    have hunit := h4.2 x d hd i hi
    have hsmul : iteratedFDeriv ℝ i f x (fun _ ↦ s) =
        ‖s‖ ^ i * iteratedFDeriv ℝ i f x (fun _ ↦ d) := by
      have hs_eq : (fun _ : Fin i ↦ s) = fun _ : Fin i ↦ ‖s‖ • d := by
        ext _; simp [d, smul_smul, mul_inv_cancel₀ hsn.ne']
      rw [hs_eq, (iteratedFDeriv ℝ i f x).map_smul_univ]
      simp [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [hsmul]
    nlinarith [pow_pos hsn i]

/-- Standing Assumption 5 (`\label{assum5}`, `\label{bound$p$th}`, L350–355): if `p ≥ 3`, then
`‖∇_x^p f(x)‖ ≤ κ_p` for all `x ∈ ℝ^n` (vacuous when `p = 2`). -/
def HasBoundedPthDeriv {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (p : ℕ) (κ_p : ℝ) : Prop :=
  3 ≤ p → ∀ x : EuclideanSpace ℝ (Fin n), ‖iteratedFDeriv ℝ p f x‖ ≤ κ_p

theorem hasBoundedPthDeriv_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (p : ℕ) (κ_p : ℝ) :
    HasBoundedPthDeriv f p κ_p =
      (3 ≤ p → ∀ x : EuclideanSpace ℝ (Fin n), ‖iteratedFDeriv ℝ p f x‖ ≤ κ_p) := by rfl

@[simp, grind =]
theorem hasBoundedPthDeriv_iff {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (p : ℕ) (κ_p : ℝ) :
    HasBoundedPthDeriv f p κ_p ↔
      (3 ≤ p → ∀ x : EuclideanSpace ℝ (Fin n), ‖iteratedFDeriv ℝ p f x‖ ≤ κ_p) := by rfl

theorem hasBoundedPthDeriv_two {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (κ_p : ℝ) :
    HasBoundedPthDeriv f 2 κ_p := by exact fun h ↦ absurd h (by omega)

/-- The $(p + 1)$-st degree regularized model $m_k(s) = \overline{T_{f,p}}(x_k, s) +
\frac{\sigma_k}{(p + 1)!} \|s\|^{p + 1}$ (`\label{model}`, L268). -/
noncomputable def regularizedModel {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (p : ℕ)
    (T : ContinuousMultilinearMap ℝ (fun _ : Fin p ↦ EuclideanSpace ℝ (Fin n)) ℝ)
    (σ : ℝ) (x s : EuclideanSpace ℝ (Fin n)) : ℝ :=
  inexactTaylorPoly f p T x s + (σ / ((p + 1).factorial : ℝ)) * ‖s‖ ^ (p + 1)

theorem regularizedModel_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (p : ℕ)
    (T : ContinuousMultilinearMap ℝ (fun _ : Fin p ↦ EuclideanSpace ℝ (Fin n)) ℝ)
    (σ : ℝ) (x s : EuclideanSpace ℝ (Fin n)) :
    regularizedModel f p T σ x s =
      inexactTaylorPoly f p T x s + (σ / ((p + 1).factorial : ℝ)) * ‖s‖ ^ (p + 1) := by rfl

@[simp, grind =]
theorem regularizedModel_zero_right {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) {p : ℕ}
    (hp : 1 ≤ p) (T : ContinuousMultilinearMap ℝ (fun _ : Fin p ↦ EuclideanSpace ℝ (Fin n)) ℝ)
    (σ : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    regularizedModel f p T σ x 0 = f x := by
  simp [regularizedModel_def, inexactTaylorPoly_zero_right f hp]

/-- Averaged $p$-th order derivative tensor $\widetilde{T}_k = \int_0^1 \nabla_x^p f(x_k + t s_k)\,
\mathrm{d}t$ (`\label{averagedtensor}`, L363). -/
noncomputable def averagedTensor {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (p : ℕ)
    (x s : EuclideanSpace ℝ (Fin n)) :
    ContinuousMultilinearMap ℝ (fun _ : Fin p ↦ EuclideanSpace ℝ (Fin n)) ℝ :=
  averagedIteratedFDeriv f p x s

theorem averagedTensor_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (p : ℕ)
    (x s : EuclideanSpace ℝ (Fin n)) :
    averagedTensor f p x s = averagedIteratedFDeriv f p x s := by rfl

/-- High-order secant equation `\label{highordsecant}` (L367):
`averagedTensor f (p + 1) x s` contracted with `s` equals `∇_x^p f(x + s) - ∇_x^p f(x)`. -/
theorem averagedTensor_secant {n p : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContDiff ℝ (p + 1) f) (x s : EuclideanSpace ℝ (Fin n)) :
    (averagedTensor f (p + 1) x s).curryLeft s =
      iteratedFDeriv ℝ p f (x + s) - iteratedFDeriv ℝ p f x := by
  rw [averagedTensor_def]
  exact averagedIteratedFDeriv_curryLeft hf x s

/-- Symmetry of `averagedTensor f p x s` when `f` is `C^p`. -/
theorem isSymmetricTensor_averagedTensor {n p : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContDiff ℝ p f) (x s : EuclideanSpace ℝ (Fin n)) :
    IsSymmetricTensor (averagedTensor f p x s) := by
  rw [averagedTensor_def]
  exact averagedIteratedFDeriv_perm_eq hf x s

/-- Left endpoint error bound `\label{avregaredtotrue}` (L374):
`‖averagedTensor f p x s - ∇_x^p f(x)‖ ≤ (L_p / 2) * ‖s‖`. -/
theorem norm_averagedTensor_sub_left_le {n p : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ} {L_p : ℝ}
    (hf : ContDiff ℝ p f) (hlip : HasLipschitzIteratedFDeriv f p L_p)
    (x s : EuclideanSpace ℝ (Fin n)) :
    ‖averagedTensor f p x s - iteratedFDeriv ℝ p f x‖ ≤ (L_p / 2) * ‖s‖ := by
  rw [averagedTensor_def]
  exact norm_averagedIteratedFDeriv_sub_left_le hf hlip x s

/-- Right endpoint error bound `\label{avregaredtotrue}` (L375):
`‖averagedTensor f p x s - ∇_x^p f(x + s)‖ ≤ (L_p / 2) * ‖s‖`. -/
theorem norm_averagedTensor_sub_right_le {n p : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ} {L_p : ℝ}
    (hf : ContDiff ℝ p f) (hlip : HasLipschitzIteratedFDeriv f p L_p)
    (x s : EuclideanSpace ℝ (Fin n)) :
    ‖averagedTensor f p x s - iteratedFDeriv ℝ p f (x + s)‖ ≤ (L_p / 2) * ‖s‖ := by
  rw [averagedTensor_def]
  exact norm_averagedIteratedFDeriv_sub_right_le hf hlip x s

/-- Uniform bound `\label{averagedbound}` (L379): `‖averagedTensor f p x s‖ ≤ κ_p` when `3 ≤ p`
and Assumption 5 holds. -/
theorem norm_averagedTensor_le {n p : ℕ} (hp3 : 3 ≤ p) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {κ_p : ℝ} (hf : ContDiff ℝ p f) (h5 : HasBoundedPthDeriv f p κ_p)
    (x s : EuclideanSpace ℝ (Fin n)) :
    ‖averagedTensor f p x s‖ ≤ κ_p := by
  rw [averagedTensor_def]
  exact norm_averagedIteratedFDeriv_le hf (h5 hp3) x s

/-! ### Section 4: Algorithm 1, Condition 2.1, Past-Iterate Sequences, and Curvature Measures -/

/-- Extended step-norm sequence `‖s_j‖` for `j : ℤ`, equal to `‖s_j‖` for `j ≥ 0` and `1` for
`j < 0` (`\label{sigmajnegdef}`, L282 & L500). -/
noncomputable def extStepNorm {n : ℕ} (s : ℕ → EuclideanSpace ℝ (Fin n)) (j : ℤ) : ℝ :=
  if 0 ≤ j then ‖s j.toNat‖ else 1

theorem extStepNorm_def {n : ℕ} (s : ℕ → EuclideanSpace ℝ (Fin n)) (j : ℤ) :
    extStepNorm s j = if 0 ≤ j then ‖s j.toNat‖ else 1 := by rfl

@[simp, grind =]
theorem extStepNorm_natCast {n : ℕ} (s : ℕ → EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    extStepNorm s (k : ℤ) = ‖s k‖ := by simp [extStepNorm_def]

@[simp, grind =]
theorem extStepNorm_of_neg {n : ℕ} (s : ℕ → EuclideanSpace ℝ (Fin n)) {j : ℤ} (hj : j < 0) :
    extStepNorm s j = 1 := by simp [extStepNorm_def, not_le.mpr hj]

theorem extStepNorm_nonneg {n : ℕ} (s : ℕ → EuclideanSpace ℝ (Fin n)) (j : ℤ) :
    0 ≤ extStepNorm s j := by
  by_cases hj : 0 ≤ j <;> simp [extStepNorm_def, hj]

/-- Extended regularization sequence `σ_j` for `j : ℤ`, equal to `σ_j` for `j ≥ 0` and
`σ₀ / 2 ^ (-j)` for `j < 0` (`\label{sigmajnegdef}`, L500). -/
noncomputable def extSigma (σ₀ : ℝ) (σ : ℕ → ℝ) (j : ℤ) : ℝ :=
  if 0 ≤ j then σ j.toNat else σ₀ / (2 : ℝ) ^ (-j).toNat

theorem extSigma_def (σ₀ : ℝ) (σ : ℕ → ℝ) (j : ℤ) :
    extSigma σ₀ σ j = if 0 ≤ j then σ j.toNat else σ₀ / (2 : ℝ) ^ (-j).toNat := by rfl

@[simp, grind =]
theorem extSigma_natCast (σ₀ : ℝ) (σ : ℕ → ℝ) (k : ℕ) :
    extSigma σ₀ σ (k : ℤ) = σ k := by simp [extSigma_def]

theorem extSigma_of_neg (σ₀ : ℝ) (σ : ℕ → ℝ) {j : ℤ} (hj : j < 0) :
    extSigma σ₀ σ j = σ₀ / (2 : ℝ) ^ (-j).toNat := by simp [extSigma_def, not_le.mpr hj]

/-- Past-step power sum $\xi_k = \sum_{i = 1}^{2m - 1} \|s_{k - i}\|^{p + 1}$
(`\label{xikdef}`, L496). -/
noncomputable def xiSeq {n : ℕ} (m p : ℕ) (s : ℕ → EuclideanSpace ℝ (Fin n)) (k : ℕ) : ℝ :=
  ∑ i ∈ Finset.Icc 1 (2 * m - 1), extStepNorm s ((k : ℤ) - (i : ℤ)) ^ (p + 1)

theorem xiSeq_def {n : ℕ} (m p : ℕ) (s : ℕ → EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    xiSeq m p s k =
      ∑ i ∈ Finset.Icc 1 (2 * m - 1), extStepNorm s ((k : ℤ) - (i : ℤ)) ^ (p + 1) := by rfl

/-- True negative curvature $\beta_k = \max(0, -\lambda_{\min}(\nabla_x^2 f(x_k)))$
(`\label{trueneg}`, L526). -/
noncomputable def trueNegCurv {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  max 0 (-Matrix.minEigenvalue (hessianMatrix f x))

theorem trueNegCurv_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    trueNegCurv f x = max 0 (-Matrix.minEigenvalue (hessianMatrix f x)) := by rfl

theorem trueNegCurv_nonneg {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : 0 ≤ trueNegCurv f x := by
  rw [trueNegCurv_def]
  exact le_max_left 0 _

/-- Approximate negative curvature $\chi_k$ (`\label{chikdef}`, L516–519): equals
$\max(0, -\lambda_{\min}(B_k))$ when $p = 2$, and $\beta_k = \max(0, -\lambda_{\min}(\nabla_x^2
f(x_k)))$ when $p \ge 3$. -/
noncomputable def approxNegCurv {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (p : ℕ)
    (T : ContinuousMultilinearMap ℝ (fun _ : Fin p ↦ EuclideanSpace ℝ (Fin n)) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  if h : p = 2 then max 0 (-Matrix.minEigenvalue (twoTensorMatrix (h ▸ T)))
  else trueNegCurv f x

theorem approxNegCurv_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (p : ℕ)
    (T : ContinuousMultilinearMap ℝ (fun _ : Fin p ↦ EuclideanSpace ℝ (Fin n)) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    approxNegCurv f p T x =
      if h : p = 2 then max 0 (-Matrix.minEigenvalue (twoTensorMatrix (h ▸ T)))
      else trueNegCurv f x := by rfl

@[simp, grind =]
theorem approxNegCurv_two {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (B : ContinuousMultilinearMap ℝ (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin n)) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    approxNegCurv f 2 B x = max 0 (-Matrix.minEigenvalue (twoTensorMatrix B)) := by
  simp [approxNegCurv_def]

@[simp, grind =]
theorem approxNegCurv_of_three_le {n p : ℕ} (hp : 3 ≤ p) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (T : ContinuousMultilinearMap ℝ (fun _ : Fin p ↦ EuclideanSpace ℝ (Fin n)) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    approxNegCurv f p T x = trueNegCurv f x := by
  have hne : p ≠ 2 := by omega
  simp [approxNegCurv_def, hne]

theorem approxNegCurv_nonneg {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (p : ℕ)
    (T : ContinuousMultilinearMap ℝ (fun _ : Fin p ↦ EuclideanSpace ℝ (Fin n)) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : 0 ≤ approxNegCurv f p T x := by
  by_cases h : p = 2
  · subst h; rw [approxNegCurv_two]; exact le_max_left 0 _
  · simp only [approxNegCurv_def, h, ↓reduceDIte]; exact trueNegCurv_nonneg f x

/-- Trial-step acceptance conditions `\label{modelconditions}` and `\label{addedcond}` (L314–317)
of Algorithm 1 (`ARp-approx`): model decrease $m_k(s_k) \le m_k(0)$, approximate first-order
stationarity $\|\nabla_s^1 \overline{T_{f,p}}(x_k, s_k)\| \le \frac{\theta_1 \sigma_k}{p!}
\|s_k\|^p$, and approximate second-order curvature control
$\max(0, -\lambda_{\min}(\nabla_s^2 \overline{T_{f,p}}(x_k, s_k))) \le
\frac{\theta_2 \sigma_k \|s_k\|^{p - 1}}{(p - 1)!}$. -/
def IsARpStep {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (p : ℕ) (θ₁ θ₂ : ℝ)
    (T : ContinuousMultilinearMap ℝ (fun _ : Fin p ↦ EuclideanSpace ℝ (Fin n)) ℝ)
    (σ : ℝ) (x s : EuclideanSpace ℝ (Fin n)) : Prop :=
  regularizedModel f p T σ x s ≤ regularizedModel f p T σ x 0 ∧
    ‖fderiv ℝ (fun s' ↦ inexactTaylorPoly f p T x s') s‖ ≤
      (θ₁ * σ / (p.factorial : ℝ)) * ‖s‖ ^ p ∧
    max 0 (-Matrix.minEigenvalue (hessianMatrix (fun s' ↦ inexactTaylorPoly f p T x s') s)) ≤
      (θ₂ * σ / ((p - 1).factorial : ℝ)) * ‖s‖ ^ (p - 1)

theorem isARpStep_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (p : ℕ) (θ₁ θ₂ : ℝ)
    (T : ContinuousMultilinearMap ℝ (fun _ : Fin p ↦ EuclideanSpace ℝ (Fin n)) ℝ)
    (σ : ℝ) (x s : EuclideanSpace ℝ (Fin n)) :
    IsARpStep f p θ₁ θ₂ T σ x s =
      (regularizedModel f p T σ x s ≤ regularizedModel f p T σ x 0 ∧
        ‖fderiv ℝ (fun s' ↦ inexactTaylorPoly f p T x s') s‖ ≤
          (θ₁ * σ / (p.factorial : ℝ)) * ‖s‖ ^ p ∧
        max 0 (-Matrix.minEigenvalue (hessianMatrix (fun s' ↦ inexactTaylorPoly f p T x s') s)) ≤
          (θ₂ * σ / ((p - 1).factorial : ℝ)) * ‖s‖ ^ (p - 1)) := by rfl

@[simp, grind =]
theorem isARpStep_iff {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (p : ℕ) (θ₁ θ₂ : ℝ)
    (T : ContinuousMultilinearMap ℝ (fun _ : Fin p ↦ EuclideanSpace ℝ (Fin n)) ℝ)
    (σ : ℝ) (x s : EuclideanSpace ℝ (Fin n)) :
    IsARpStep f p θ₁ θ₂ T σ x s ↔
      regularizedModel f p T σ x s ≤ regularizedModel f p T σ x 0 ∧
        ‖fderiv ℝ (fun s' ↦ inexactTaylorPoly f p T x s') s‖ ≤
          (θ₁ * σ / (p.factorial : ℝ)) * ‖s‖ ^ p ∧
        max 0 (-Matrix.minEigenvalue (hessianMatrix (fun s' ↦ inexactTaylorPoly f p T x s') s)) ≤
          (θ₂ * σ / ((p - 1).factorial : ℝ)) * ‖s‖ ^ (p - 1) := by rfl

/-- Condition 2.1 (`\label{Conditionpth}`, `\label{Tkmodmcomp}`, `\label{updatecondition}`,
L404–415) on the approximate $p$-th order tensor $T_k$ at iteration $k$:
when $k \bmod m = 0$, $\|T_k - \nabla_x^p f(x_k)\| \le \min(\kappa_A \sum_{i=1}^m \|s_{k-i}\|,
\kappa_B)$; else $\|T_k - \widetilde{T}_{k-1}\| \le \kappa_C \|T_{k-1} - \widetilde{T}_{k-1}\|$. -/
def IsTensorApproxStep {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (p m : ℕ)
    (κ_A κ_B κ_C : ℝ) (x s : ℕ → EuclideanSpace ℝ (Fin n))
    (T : ℕ → ContinuousMultilinearMap ℝ (fun _ : Fin p ↦ EuclideanSpace ℝ (Fin n)) ℝ)
    (k : ℕ) : Prop :=
  if k % m = 0 then
    ‖T k - iteratedFDeriv ℝ p f (x k)‖ ≤
      min (κ_A * ∑ i ∈ Finset.Icc 1 m, extStepNorm s ((k : ℤ) - (i : ℤ))) κ_B
  else
    ‖T k - averagedTensor f p (x (k - 1)) (s (k - 1))‖ ≤
      κ_C * ‖T (k - 1) - averagedTensor f p (x (k - 1)) (s (k - 1))‖

theorem isTensorApproxStep_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (p m : ℕ)
    (κ_A κ_B κ_C : ℝ) (x s : ℕ → EuclideanSpace ℝ (Fin n))
    (T : ℕ → ContinuousMultilinearMap ℝ (fun _ : Fin p ↦ EuclideanSpace ℝ (Fin n)) ℝ)
    (k : ℕ) :
    IsTensorApproxStep f p m κ_A κ_B κ_C x s T k =
      if k % m = 0 then
        ‖T k - iteratedFDeriv ℝ p f (x k)‖ ≤
          min (κ_A * ∑ i ∈ Finset.Icc 1 m, extStepNorm s ((k : ℤ) - (i : ℤ))) κ_B
      else
        ‖T k - averagedTensor f p (x (k - 1)) (s (k - 1))‖ ≤
          κ_C * ‖T (k - 1) - averagedTensor f p (x (k - 1)) (s (k - 1))‖ := by rfl

theorem isTensorApproxStep_of_mod_eq_zero {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {p m : ℕ} {κ_A κ_B κ_C : ℝ} {x s : ℕ → EuclideanSpace ℝ (Fin n)}
    {T : ℕ → ContinuousMultilinearMap ℝ (fun _ : Fin p ↦ EuclideanSpace ℝ (Fin n)) ℝ}
    {k : ℕ} (hk : k % m = 0) :
    IsTensorApproxStep f p m κ_A κ_B κ_C x s T k ↔
      ‖T k - iteratedFDeriv ℝ p f (x k)‖ ≤
        min (κ_A * ∑ i ∈ Finset.Icc 1 m, extStepNorm s ((k : ℤ) - (i : ℤ))) κ_B := by
  simp [isTensorApproxStep_def, hk]

theorem isTensorApproxStep_of_mod_ne_zero {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {p m : ℕ} {κ_A κ_B κ_C : ℝ} {x s : ℕ → EuclideanSpace ℝ (Fin n)}
    {T : ℕ → ContinuousMultilinearMap ℝ (fun _ : Fin p ↦ EuclideanSpace ℝ (Fin n)) ℝ}
    {k : ℕ} (hk : k % m ≠ 0) :
    IsTensorApproxStep f p m κ_A κ_B κ_C x s T k ↔
      ‖T k - averagedTensor f p (x (k - 1)) (s (k - 1))‖ ≤
        κ_C * ‖T (k - 1) - averagedTensor f p (x (k - 1)) (s (k - 1))‖ := by
  simp [isTensorApproxStep_def, hk]

/-- Execution trajectory of Algorithm 1 (`ARp-approx`, `\label{AlgolazyOFFO}`, L278–326) coupled
with Condition 2.1 (`\label{Conditionpth}`): initial regularization `σ₀ > 0`, parameters
`θ₁ > 1`, `θ₂ > 1`, memory length `m ≥ 1`, constants `κ_A ≥ 0`, `κ_B ≥ 0`, `κ_C ≥ 1`, iterate
update `x_{k+1} = x_k + s_k`, regularization update `σ_{k+1} = σ_k + σ_k ‖s_k‖^{p+1}`
(`\label{sigmakupdate}`), step condition `IsARpStep`, and tensor condition `IsTensorApproxStep`. -/
def IsARpApproxTrajectory {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (p m : ℕ)
    (σ₀ θ₁ θ₂ κ_A κ_B κ_C : ℝ) (x s : ℕ → EuclideanSpace ℝ (Fin n))
    (T : ℕ → ContinuousMultilinearMap ℝ (fun _ : Fin p ↦ EuclideanSpace ℝ (Fin n)) ℝ)
    (σ : ℕ → ℝ) : Prop :=
  1 ≤ m ∧ 0 < σ₀ ∧ 1 < θ₁ ∧ 1 < θ₂ ∧ 0 ≤ κ_A ∧ 0 ≤ κ_B ∧ 1 ≤ κ_C ∧ σ 0 = σ₀ ∧
    ∀ k : ℕ,
      x (k + 1) = x k + s k ∧
      σ (k + 1) = σ k + σ k * ‖s k‖ ^ (p + 1) ∧
      IsARpStep f p θ₁ θ₂ (T k) (σ k) (x k) (s k) ∧
      IsTensorApproxStep f p m κ_A κ_B κ_C x s T k

theorem isARpApproxTrajectory_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (p m : ℕ)
    (σ₀ θ₁ θ₂ κ_A κ_B κ_C : ℝ) (x s : ℕ → EuclideanSpace ℝ (Fin n))
    (T : ℕ → ContinuousMultilinearMap ℝ (fun _ : Fin p ↦ EuclideanSpace ℝ (Fin n)) ℝ)
    (σ : ℕ → ℝ) :
    IsARpApproxTrajectory f p m σ₀ θ₁ θ₂ κ_A κ_B κ_C x s T σ =
      (1 ≤ m ∧ 0 < σ₀ ∧ 1 < θ₁ ∧ 1 < θ₂ ∧ 0 ≤ κ_A ∧ 0 ≤ κ_B ∧ 1 ≤ κ_C ∧ σ 0 = σ₀ ∧
        ∀ k : ℕ,
          x (k + 1) = x k + s k ∧
          σ (k + 1) = σ k + σ k * ‖s k‖ ^ (p + 1) ∧
          IsARpStep f p θ₁ θ₂ (T k) (σ k) (x k) (s k) ∧
          IsTensorApproxStep f p m κ_A κ_B κ_C x s T k) := by rfl

end Papers.arxiv_2509_07580

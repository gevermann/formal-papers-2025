module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrey Kharitenko, Zebang Shen, Riccardo de
   Santi, Niao He, Florian Doerfler, "Landing with the Score: Riemannian Optimization through
   Denoising", arXiv:2509.23357 (v2), https://arxiv.org/abs/2509.23357. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_23357.LaplaceFirstOrder

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.Analysis.Calculus.FDeriv.Prod

/-!
# Second-Order Nonasymptotic Laplace Method on Product Space

This module formalizes the product-space Hessian, second-order trace coefficient $A_2(f, \bar{h})$,
whitened operator norm $\|\Sigma^{-1/2}\nabla^2 f(0)\Sigma^{-1/2}\|_{\mathrm{op}}$, separated-sum
remainder bounds, and nonasymptotic second-order Laplace method of `arXiv:2509.23357v2` inside
`namespace Papers.«arxiv-2509.23357»`.

## Main declarations

- `prodBasisVec`, `prodHessianMatrix`, `prodHessianMatrix_def`,
  `isHermitian_prodHessianMatrix`, `inner_prodHessianMatrix_toEuclideanLin`: canonical basis
  vectors and $2n \times 2n$ Euclidean Hessian matrix on $\mathbb{R}^n \times \mathbb{R}^n$.
- `laplaceSecondOrderCoeff`, `laplaceSecondOrderCoeff_def`,
  `laplaceSecondOrderCoeff_eq_add_trace`: second-order trace coefficient
  $A_2(f, \bar{h}) = \frac{1}{2}\mathrm{tr}(\Sigma^{-1}\nabla^2 f(0))$ and its block decomposition.
- `whitenedProdHessianNorm`, `whitenedProdHessianNorm_def`, `whitenedProdHessianNorm_le`: operator
  norm $\|\Sigma^{-1/2}\nabla^2 f(0)\Sigma^{-1/2}\|_{\mathrm{op}}$ and its spectral bound via
  $\lambda_{\min}(\bar{\Sigma})$.
- `laplaceSecondRemainder_add_prod`, `laplaceSecondRemainder_add_prod_le`: exact additivity and
  cubic remainder bound for additively separable exponents $h(z_1, z_2) = \bar{h}(z_1) +
  \bar{h}(z_2)$.
- `laplaceSecondOrderError`, `laplaceSecondOrderError_def`, `laplaceSecondSigmaBar`,
  `laplaceSecondSigmaBar_def`, `laplaceSecondSigmaBar_pos`, `mem_Ioo_laplaceSecondSigmaBar`,
  `laplaceSecondOrder_nonasymptotic`, `laplaceSecondOrder_minEig`,
  `laplaceSecondOrderError_div_sq_isBigO`, `laplaceSecondOrderError_isBigO`: nonasymptotic
  second-order Laplace approximation theorem, valid noise threshold, minimum-eigenvalue
  specialization, and $O(\sigma^3\lvert\log\sigma\rvert^3)$ error rate.
- `erratum_laplaceSecondOrder_crossTerm`: concrete $n = 1$ counterexample witnessing why the
  complement-square integral on $(B_R(0) \times B_R(0))^{\mathrm{c}}$ incurs the cross-term
  $n\,\mathrm{G}_0(R)$ alongside $\mathrm{G}_2(R)$.

## Source correspondence

- Appendix E.1, Theorem 16 (`thm:laplaceSecondOrderNonasymptotic`,
  `eq:asymptoticLaplaceQuadratic`, `eq:laplaceSecondOrderTerm`,
  `eq:asymptoticLaplaceQuadraticErrorBound`, lines 1486–1639 of
  `iclr2026_conference_camera.tex` in `arXiv:2509.23357v2`): `laplaceSecondOrderCoeff`,
  `laplaceSecondOrder_nonasymptotic`, `laplaceSecondOrder_minEig`,
  `laplaceSecondOrderError_isBigO`.

## Formalization notes

In `arXiv:2509.23357v2`, Appendix E.1 Theorem 16 inherits the $\bar{\sigma}$ threshold and
$\sqrt{\lambda_{\min}(\Sigma)}$ radius scaling discrepancies from Theorem 15 (`LaplaceFirstOrder`),
and line 1584 bounds the complement-square integral on $\mathbb{R}^{2n} \setminus (A \times A)$ by
$2\,\mathrm{G}_2(R)$ alone; `laplaceSecondOrderError` includes the missing $n\,\mathrm{G}_0(R)$
cross-term from $(A^{\mathrm{c}} \times \mathbb{R}^n) \cup (\mathbb{R}^n \times A^{\mathrm{c}})$
(witnessed by `erratum_laplaceSecondOrder_crossTerm`) and the $2\sqrt{2}$ product-ball norm
factor $\|(w_1, w_2)\| \le \sqrt{2}\beta$, preserving the $O(\sigma^3\lvert\log\sigma\rvert^3)$
asymptotic rate.
-/

public section

namespace Papers.arxiv_2509_23357

open Asymptotics Filter Function MeasureTheory Metric ProbabilityTheory Real Set
open scoped ContDiff ENNReal Gradient Matrix MatrixOrder NNReal Pointwise RealInnerProductSpace
open scoped Topology

noncomputable section

private abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)
private abbrev E2 (n : ℕ) := EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)
private abbrev ESum (n : ℕ) := EuclideanSpace ℝ (Fin n ⊕ Fin n)
private abbrev prodEquiv (n : ℕ) : ESum n ≃L[ℝ] E2 n :=
  EuclideanSpace.sumEquivProd (𝕜 := ℝ) (ι := Fin n) (κ := Fin n)
private abbrev diagBlock {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
  Matrix.fromBlocks A 0 (0 : Matrix (Fin n) (Fin n) ℝ) A
private abbrev BBall (n : ℕ) (r : ℝ) : Set (E2 n) :=
  Metric.ball (0 : E n) r ×ˢ Metric.ball (0 : E n) r
private abbrev stdWt {ι : Type*} [Fintype ι] (v : EuclideanSpace ℝ ι) : ℝ :=
  Real.exp (-‖v‖ ^ 2 / 2)
private abbrev prodExp {n : ℕ} (hBar : E n → ℝ) (σ : ℝ) (z : E2 n) : ℝ :=
  Real.exp (-((hBar z.1 + hBar z.2) - (hBar 0 + hBar 0)) / σ ^ 2)
private abbrev prodGauss {n : ℕ} (S : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)
    (w : E2 n) : ℝ :=
  Real.exp (-(1 / 2 : ℝ) * ⟪(prodEquiv n).symm w, S.toEuclideanLin ((prodEquiv n).symm w)⟫)
private abbrev remH {n : ℕ} (hBar : E n → ℝ) (σ : ℝ) (w : E2 n) : ℝ :=
  laplaceSecondRemainder (fun p : E2 n ↦ hBar p.1 + hBar p.2) (σ • w) / σ ^ 2

/-! ### 1. Product-Space Hessian, Trace Coefficient, and Whitened Operator Norm -/

/-- Canonical basis vector in $\mathbb{R}^n \times \mathbb{R}^n$ indexed by `Fin n ⊕ Fin n`. -/
def prodBasisVec {n : ℕ} (a : Fin n ⊕ Fin n) :
    EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) :=
  Sum.elim (fun i ↦ (EuclideanSpace.single i 1, 0))
    (fun j ↦ (0, EuclideanSpace.single j 1)) a

/-- Definitional unfolding of `prodBasisVec`. -/
theorem prodBasisVec_def {n : ℕ} (a : Fin n ⊕ Fin n) :
    prodBasisVec a =
      Sum.elim (fun i ↦ (EuclideanSpace.single i 1, 0))
        (fun j ↦ (0, EuclideanSpace.single j 1)) a := by rfl

/-- Euclidean Hessian matrix $\nabla^2 f(x) \in \mathbb{R}^{(n \oplus n) \times (n \oplus n)}$ of a
scalar function on $\mathbb{R}^n \times \mathbb{R}^n$. -/
def prodHessianMatrix {n : ℕ} (f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
  Matrix.of fun a b ↦ fderiv ℝ (fderiv ℝ f) x (prodBasisVec a) (prodBasisVec b)

/-- Definitional unfolding of `prodHessianMatrix`. -/
theorem prodHessianMatrix_def {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    prodHessianMatrix f x =
      Matrix.of fun a b ↦ fderiv ℝ (fderiv ℝ f) x (prodBasisVec a) (prodBasisVec b) := by rfl

/-- Hermitian symmetry of `prodHessianMatrix f x` when $f$ is $C^2$ at $x$. -/
theorem isHermitian_prodHessianMatrix {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)} (hf : ContDiffAt ℝ 2 f x) :
    (prodHessianMatrix f x).IsHermitian := by
  have hsymm : IsSymmSndFDerivAt ℝ f x := hf.isSymmSndFDerivAt (by simp)
  ext a b; simpa [prodHessianMatrix_def] using hsymm.eq (prodBasisVec b) (prodBasisVec a)

/-- Bilinear evaluation identity for `prodHessianMatrix`:
$\langle \mathrm{sumEquivProd}^{-1}(v), (\nabla^2 f(x)) \mathrm{sumEquivProd}^{-1}(w)\rangle =
\mathrm{d}^2 f(x)(v, w)$. -/
theorem inner_prodHessianMatrix_toEuclideanLin {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ)
    (x v w : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    ⟪(EuclideanSpace.sumEquivProd (𝕜 := ℝ)).symm v,
        (prodHessianMatrix f x).toEuclideanLin
          ((EuclideanSpace.sumEquivProd (𝕜 := ℝ)).symm w)⟫ =
      fderiv ℝ (fderiv ℝ f) x v w := by
  have hbasis : ∀ a : Fin n ⊕ Fin n, prodEquiv n (EuclideanSpace.single a 1) = prodBasisVec a := by
    rintro (i | j) <;> apply Prod.ext <;> ext k <;> simp [prodBasisVec_def, PiLp.single_apply]
  have hsum : ∀ u : E2 n,
      u = ∑ a : Fin n ⊕ Fin n, ((prodEquiv n).symm u) a • prodBasisVec a := fun u ↦ by
    have hz : (prodEquiv n).symm u =
        ∑ a : Fin n ⊕ Fin n, ((prodEquiv n).symm u) a • EuclideanSpace.single a 1 := by
      ext a; rcases a with i | j <;> simp [WithLp.ofLp_sum, Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [← (prodEquiv n).apply_symm_apply u, hz, map_sum]
    simp only [map_smul, hbasis]
  conv_rhs => rw [hsum v, hsum w]
  simp only [map_sum, map_smul, FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul, Finset.mul_sum, PiLp.inner_apply, RCLike.inner_apply,
    conj_trivial, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, prodHessianMatrix_def,
    Matrix.of_apply, Finset.sum_mul]
  rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring

/-- Second-order Laplace trace coefficient
$A_2(f, \bar{h}) = \frac{1}{2}\mathrm{tr}(\Sigma^{-1}\nabla^2 f(0))$ where
$\Sigma = \mathrm{diag}(\bar{\Sigma}, \bar{\Sigma})$ for $\bar{\Sigma} = \nabla^2\bar{h}(0)$. -/
def laplaceSecondOrderCoeff {n : ℕ} (f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ)
    (hBar : EuclideanSpace ℝ (Fin n) → ℝ) : ℝ :=
  (1 / 2 : ℝ) *
    ((Matrix.fromBlocks (hessianMatrix hBar 0) 0 0 (hessianMatrix hBar 0))⁻¹ *
      prodHessianMatrix f (0, 0)).trace

/-- Definitional unfolding of `laplaceSecondOrderCoeff`. -/
theorem laplaceSecondOrderCoeff_def {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ)
    (hBar : EuclideanSpace ℝ (Fin n) → ℝ) :
    laplaceSecondOrderCoeff f hBar =
      (1 / 2 : ℝ) *
        ((Matrix.fromBlocks (hessianMatrix hBar 0) 0 0 (hessianMatrix hBar 0))⁻¹ *
          prodHessianMatrix f (0, 0)).trace := by rfl

private lemma trace_fromBlocks {m n R : Type*} [Fintype m] [Fintype n] [AddCommMonoid R]
    (A : Matrix m m R) (B : Matrix m n R) (C : Matrix n m R) (D : Matrix n n R) :
    (Matrix.fromBlocks A B C D).trace = A.trace + D.trace := by
  simp [Matrix.trace, Fintype.sum_sum_type]

/-- Block trace decomposition
$A_2(f, \bar{h}) = \frac{1}{2}(\mathrm{tr}(\bar{\Sigma}^{-1} H_{11}) +
\mathrm{tr}(\bar{\Sigma}^{-1} H_{22}))$. -/
theorem laplaceSecondOrderCoeff_eq_add_trace {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ)
    (hBar : EuclideanSpace ℝ (Fin n) → ℝ) :
    let SbarInv := (hessianMatrix hBar 0)⁻¹
    let Hf := prodHessianMatrix f (0, 0)
    laplaceSecondOrderCoeff f hBar =
      (1 / 2 : ℝ) * ((SbarInv * Hf.toBlocks₁₁).trace + (SbarInv * Hf.toBlocks₂₂).trace) := by
  intro SbarInv Hf; rw [laplaceSecondOrderCoeff_def]
  have hinv : (diagBlock (hessianMatrix hBar 0))⁻¹ = diagBlock SbarInv :=
    (Matrix.inv_fromBlocks_zero₂₁_of_isUnit_iff _ 0 _ Iff.rfl).trans (by simp [SbarInv])
  change (1 / 2 : ℝ) * ((diagBlock (hessianMatrix hBar 0))⁻¹ * Hf).trace = _
  conv_lhs => rw [hinv, ← Matrix.fromBlocks_toBlocks Hf, Matrix.fromBlocks_multiply]
  simp only [Matrix.zero_mul, add_zero, zero_add, trace_fromBlocks]

/-- Operator norm $\lVert \Sigma^{-1/2} \nabla^2 f(0) \Sigma^{-1/2}\rVert_{\mathrm{op}}$ of the
whitened product Hessian, where $\Sigma = \mathrm{diag}(\bar{\Sigma}, \bar{\Sigma})$. -/
def whitenedProdHessianNorm {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ)
    (hBar : EuclideanSpace ℝ (Fin n) → ℝ) : ℝ :=
  let S := Matrix.fromBlocks (hessianMatrix hBar 0) 0 (0 : Matrix (Fin n) (Fin n) ℝ)
    (hessianMatrix hBar 0)
  ‖Matrix.toEuclideanCLM (𝕜 := ℝ) ((CFC.sqrt S)⁻¹ * prodHessianMatrix f (0, 0) * (CFC.sqrt S)⁻¹)‖

/-- Definitional unfolding of `whitenedProdHessianNorm`. -/
theorem whitenedProdHessianNorm_def {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ)
    (hBar : EuclideanSpace ℝ (Fin n) → ℝ) :
    whitenedProdHessianNorm f hBar =
      let S := Matrix.fromBlocks (hessianMatrix hBar 0) 0 (0 : Matrix (Fin n) (Fin n) ℝ)
        (hessianMatrix hBar 0)
      ‖Matrix.toEuclideanCLM (𝕜 := ℝ)
        ((CFC.sqrt S)⁻¹ * prodHessianMatrix f (0, 0) * (CFC.sqrt S)⁻¹)‖ := by rfl

private lemma dotProduct_diagBlock {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (x : Fin n ⊕ Fin n → ℝ) :
    star x ⬝ᵥ (diagBlock A *ᵥ x) = star (x ∘ Sum.inl) ⬝ᵥ (A *ᵥ (x ∘ Sum.inl)) +
      star (x ∘ Sum.inr) ⬝ᵥ (A *ᵥ (x ∘ Sum.inr)) := by
  simp [Matrix.fromBlocks_mulVec, dotProduct, Fintype.sum_sum_type]

private lemma fromBlocks_posSemidef {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosSemidef) :
    (diagBlock A).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨hA.isHermitian.fromBlocks Matrix.conjTranspose_zero hA.isHermitian, fun x ↦ ?_⟩
  rw [dotProduct_diagBlock]; exact add_nonneg (hA.dotProduct_mulVec_nonneg _)
    (hA.dotProduct_mulVec_nonneg _)

private lemma fromBlocks_posDef {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) :
    (diagBlock A).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨hA.isHermitian.fromBlocks Matrix.conjTranspose_zero hA.isHermitian, fun x hx ↦ ?_⟩
  rw [dotProduct_diagBlock]
  by_cases hl : x ∘ Sum.inl = 0
  · have hr : x ∘ Sum.inr ≠ 0 := fun hr ↦ hx (by ext (i | j); exacts [congrFun hl i, congrFun hr j])
    exact add_pos_of_nonneg_of_pos (hA.posSemidef.dotProduct_mulVec_nonneg _)
      (hA.dotProduct_mulVec_pos hr)
  · exact add_pos_of_pos_of_nonneg (hA.dotProduct_mulVec_pos hl)
      (hA.posSemidef.dotProduct_mulVec_nonneg _)

private lemma sqrt_fromBlocks_self {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosSemidef) :
    CFC.sqrt (diagBlock A) = diagBlock (CFC.sqrt A) := by
  refine (CFC.sqrt_eq_iff _ _ (fromBlocks_posSemidef hA).nonneg
    (fromBlocks_posSemidef (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg A))).nonneg).mpr ?_
  rw [Matrix.fromBlocks_multiply]; simp [CFC.sqrt_mul_sqrt_self A hA.nonneg]

private lemma sqrt_posDef_det_ne_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.PosDef) : (CFC.sqrt A).det ≠ 0 := by
  have hdet : (CFC.sqrt A).det = Real.sqrt A.det := by simpa using hA.posSemidef.det_sqrt
  rw [hdet]; exact (Real.sqrt_pos.mpr hA.det_pos).ne'

private lemma toEuclideanCLM_mul {ι : Type*} [Fintype ι] [DecidableEq ι] (A B : Matrix ι ι ℝ) :
    Matrix.toEuclideanCLM (𝕜 := ℝ) (A * B) =
      (Matrix.toEuclideanCLM (𝕜 := ℝ) A).comp (Matrix.toEuclideanCLM (𝕜 := ℝ) B) := by
  ext1 x; simp [Matrix.toEuclideanCLM_apply, Matrix.toLpLin_apply, Matrix.mulVec_mulVec]

private lemma inner_diagBlock_toEuclideanLin {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (w : E2 n) :
    ⟪(prodEquiv n).symm w, (diagBlock A).toEuclideanLin ((prodEquiv n).symm w)⟫ =
      ⟪w.1, A.toEuclideanLin w.1⟫ + ⟪w.2, A.toEuclideanLin w.2⟫ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply,
    Matrix.fromBlocks_mulVec, Fintype.sum_sum_type]
  simp; rfl

/-- Spectral upper bound $\lVert \Sigma^{-1/2}\nabla^2 f(0)\Sigma^{-1/2}\rVert_{\mathrm{op}} \le
\lambda_{\min}^{-1}\lVert\nabla^2 f(0)\rVert_{\mathrm{op}}$ when $\lambda_{\min} I \preceq
\bar{\Sigma}$. -/
theorem whitenedProdHessianNorm_le {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ)
    {hBar : EuclideanSpace ℝ (Fin n) → ℝ} (hSbar : (hessianMatrix hBar 0).PosDef)
    {lamMin : ℝ} (hlamMin : 0 < lamMin)
    (hlam : ∀ w : EuclideanSpace ℝ (Fin n),
      lamMin * ‖w‖ ^ 2 ≤ ⟪w, (hessianMatrix hBar 0).toEuclideanLin w⟫) :
    whitenedProdHessianNorm f hBar ≤
      lamMin⁻¹ * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (prodHessianMatrix f (0, 0))‖ := by
  set Sbar := hessianMatrix hBar 0; set S := diagBlock Sbar
  have hS : S.PosDef := fromBlocks_posDef hSbar
  have hR_det : (CFC.sqrt S).det ≠ 0 := sqrt_posDef_det_ne_zero hS
  set RinvCLM := Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S)⁻¹
  have hS_low : ∀ z : ESum n, lamMin * ‖z‖ ^ 2 ≤ ⟪z, S.toEuclideanLin z⟫ := fun z ↦ by
    set p := prodEquiv n z
    have hnorm : ‖z‖ ^ 2 = ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 := by
      simp only [p, EuclideanSpace.real_norm_sq_eq, Fintype.sum_sum_type]; rfl
    have hquad : ⟪z, S.toEuclideanLin z⟫ =
        ⟪p.1, Sbar.toEuclideanLin p.1⟫ + ⟪p.2, Sbar.toEuclideanLin p.2⟫ := by
      have h := inner_diagBlock_toEuclideanLin Sbar p; rwa [(prodEquiv n).symm_apply_apply] at h
    rw [hnorm, hquad, mul_add]; exact add_le_add (hlam p.1) (hlam p.2)
  have hRinv_op : ‖RinvCLM‖ ≤ Real.sqrt lamMin⁻¹ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun y ↦ ?_
    set w := RinvCLM y
    have hRw : Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S) w = y := by
      simpa [w, RinvCLM] using Matrix.toEuclideanCLM_apply_toEuclideanCLM_nonsing_inv_apply hR_det y
    have hsq : lamMin * ‖w‖ ^ 2 ≤ ‖y‖ ^ 2 := by
      rw [← hRw, norm_sqrt_toEuclideanCLM_sq hS.posSemidef w]; exact hS_low w
    have hsq2 : ‖w‖ ^ 2 ≤ (Real.sqrt lamMin⁻¹ * ‖y‖) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (inv_nonneg.mpr hlamMin.le)]
      exact (mul_le_mul_of_nonneg_left hsq (inv_nonneg.mpr hlamMin.le)).trans_eq'
        (by field_simp [hlamMin.ne'])
    nlinarith [norm_nonneg w, show 0 ≤ Real.sqrt lamMin⁻¹ * ‖y‖ by positivity]
  rw [whitenedProdHessianNorm_def]
  set Mf := Matrix.toEuclideanCLM (𝕜 := ℝ) (prodHessianMatrix f (0, 0))
  change ‖Matrix.toEuclideanCLM (𝕜 := ℝ)
    ((CFC.sqrt S)⁻¹ * prodHessianMatrix f (0, 0) * (CFC.sqrt S)⁻¹)‖ ≤ _
  rw [toEuclideanCLM_mul, toEuclideanCLM_mul]
  calc ‖(RinvCLM.comp Mf).comp RinvCLM‖ ≤ ‖RinvCLM‖ * ‖Mf‖ * ‖RinvCLM‖ :=
        (ContinuousLinearMap.opNorm_comp_le _ _).trans
          (mul_le_mul_of_nonneg_right (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))
    _ ≤ Real.sqrt lamMin⁻¹ * ‖Mf‖ * Real.sqrt lamMin⁻¹ := by gcongr
    _ = lamMin⁻¹ * ‖Mf‖ := by rw [mul_right_comm, Real.mul_self_sqrt (inv_nonneg.mpr hlamMin.le)]

/-! ### 2. Additivity of Taylor Remainders and Error Constant -/

/-- Additivity of the second-order Taylor remainder for a separated sum $h(z_1, z_2) =
\bar{h}(z_1) + \bar{h}(z_2)$ on $\mathbb{R}^n \times \mathbb{R}^n$. -/
theorem laplaceSecondRemainder_add_prod {n : ℕ} {hBar : EuclideanSpace ℝ (Fin n) → ℝ}
    {V : Set (EuclideanSpace ℝ (Fin n))} (hV_open : IsOpen V) (h0 : 0 ∈ V)
    (hhBar : ContDiffOn ℝ 2 hBar V)
    (z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    laplaceSecondRemainder (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      hBar p.1 + hBar p.2) z =
      laplaceSecondRemainder hBar z.1 + laplaceSecondRemainder hBar z.2 := by
  let h : E2 n → ℝ := fun p ↦ hBar p.1 + hBar p.2
  have hh1 : ∀ x ∈ V, DifferentiableAt ℝ hBar x := fun x hx ↦
    ((hhBar.differentiableOn (by norm_num)) x hx).differentiableAt (hV_open.mem_nhds hx)
  have hd_hBar0 : DifferentiableAt ℝ (fderiv ℝ hBar) 0 :=
    ((hhBar.fderiv_of_isOpen hV_open (m := 1) (by norm_num)).contDiffAt
      (hV_open.mem_nhds h0)).differentiableAt (by norm_num)
  have h1_nhds : ∀ᶠ p : E2 n in 𝓝 (0, 0),
      fderiv ℝ h p = (fderiv ℝ hBar p.1).coprod (fderiv ℝ hBar p.2) := by
    filter_upwards [(hV_open.prod hV_open).mem_nhds (mk_mem_prod h0 h0)] with p hp
    exact TauCeti.fderiv_comp_fst_add_comp_snd (hh1 p.1 hp.1) (hh1 p.2 hp.2)
  let L₁ : (E n →L[ℝ] ℝ) →L[ℝ] (E2 n →L[ℝ] ℝ) :=
    (ContinuousLinearMap.compL ℝ (E2 n) (E n) ℝ).flip (ContinuousLinearMap.fst ℝ (E n) (E n))
  let L₂ : (E n →L[ℝ] ℝ) →L[ℝ] (E2 n →L[ℝ] ℝ) :=
    (ContinuousLinearMap.compL ℝ (E2 n) (E n) ℝ).flip (ContinuousLinearMap.snd ℝ (E n) (E n))
  have hcop : HasFDerivAt (fun p : E2 n ↦ (fderiv ℝ hBar p.1).coprod (fderiv ℝ hBar p.2))
      (L₁.comp (fderiv ℝ (fderiv ℝ hBar) 0 ∘L ContinuousLinearMap.fst ℝ (E n) (E n)) +
        L₂.comp (fderiv ℝ (fderiv ℝ hBar) 0 ∘L ContinuousLinearMap.snd ℝ (E n) (E n))) (0, 0) := by
    rw [show (fun p : E2 n ↦ (fderiv ℝ hBar p.1).coprod (fderiv ℝ hBar p.2)) =
        fun p : E2 n ↦ L₁ (fderiv ℝ hBar p.1) + L₂ (fderiv ℝ hBar p.2) from
      funext fun p ↦ ContinuousLinearMap.ext fun ⟨w₁, w₂⟩ ↦ by simp [L₁, L₂]]
    exact (L₁.hasFDerivAt.comp (0, 0) (hd_hBar0.hasFDerivAt.comp (0, 0)
      (hasFDerivAt_fst (𝕜 := ℝ) (p := (0, 0))))).add (L₂.hasFDerivAt.comp (0, 0)
      (hd_hBar0.hasFDerivAt.comp (0, 0) (hasFDerivAt_snd (𝕜 := ℝ) (p := (0, 0)))))
  rw [laplaceSecondRemainder_def, laplaceSecondRemainder_def, laplaceSecondRemainder_def]
  change h z - h (0, 0) - fderiv ℝ h (0, 0) z -
      1 / 2 * fderiv ℝ (fderiv ℝ h) (0, 0) z z = _
  rw [h1_nhds.self_of_nhds, ContinuousLinearMap.coprod_apply,
    (hcop.congr_of_eventuallyEq h1_nhds).fderiv]
  simp only [L₁, L₂, h, add_apply, ContinuousLinearMap.coe_comp,
    ContinuousLinearMap.flip_apply, ContinuousLinearMap.compL_apply, Function.comp_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd']; ring

/-- Cubic product remainder bound: if $\lvert \chi_{\bar{h}}(u)\rvert \le C \|u\|^3$ on
$B_\eta(0)$, then $\lvert \chi_h(z_1, z_2)\rvert \le C (\|z_1\|^2 + \|z_2\|^2)^{3/2}$ on
$(V \cap B_\eta(0)) \times (V \cap B_\eta(0))$. -/
theorem laplaceSecondRemainder_add_prod_le {n : ℕ} {hBar : EuclideanSpace ℝ (Fin n) → ℝ}
    {V : Set (EuclideanSpace ℝ (Fin n))} (hV_open : IsOpen V) (h0 : 0 ∈ V)
    (hhBar : ContDiffOn ℝ 2 hBar V) {η C : ℝ} (hC : 0 ≤ C)
    (hrem : ∀ u ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) η,
      |laplaceSecondRemainder hBar u| ≤ C * ‖u‖ ^ 3)
    (z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))
    (hz : z ∈ (V ∩ Metric.ball 0 η) ×ˢ (V ∩ Metric.ball 0 η)) :
    |laplaceSecondRemainder (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      hBar p.1 + hBar p.2) z| ≤
      C * (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2) ^ ((3 : ℝ) / 2) := by
  rw [laplaceSecondRemainder_add_prod hV_open h0 hhBar z]
  set s := ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2; have hs : 0 ≤ s := by positivity
  have hc : ∀ u : E n, ‖u‖ ^ 2 ≤ s → ‖u‖ ^ 3 ≤ ‖u‖ ^ 2 * Real.sqrt s := fun u hu ↦ by
    nlinarith [sq_nonneg ‖u‖, Real.le_sqrt_of_sq_le hu]
  have hrpow : s ^ ((3 : ℝ) / 2) = s * Real.sqrt s := by
    rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add' hs (by norm_num),
      Real.rpow_one, Real.sqrt_eq_rpow]
  have h12 : ‖z.1‖ ^ 3 + ‖z.2‖ ^ 3 ≤ s * Real.sqrt s := by
    linarith [hc z.1 (by simp [s]), hc z.2 (by simp [s])]
  rw [hrpow]; refine (abs_add_le _ _).trans ((add_le_add (hrem z.1 hz.1.2)
    (hrem z.2 hz.2.2)).trans ?_)
  rw [← mul_add]; exact mul_le_mul_of_nonneg_left h12 hC

/-- Second-order nonasymptotic Laplace error bound $E_2(\sigma)$ on $\mathbb{R}^n \times
\mathbb{R}^n$:
$\frac{\det\bar{\Sigma}}{Z_\sigma^{(2n)}} \exp(-\min\{c(\log\sigma)^2, \Delta/\sigma^2\})
\|f\|_{L^1(V \times V)} + \sigma^2 \bigl(M_H (4\sqrt{2}\,n C\sigma\lvert\log\sigma\rvert^3 +
\mathrm{G}_2(R) + n\,\mathrm{G}_0(R)) + 2\sqrt{2}\,C\sigma\lvert\log\sigma\rvert^3
(1 + 4\sqrt{2}\,C\sigma\lvert\log\sigma\rvert^3)\bigr)$
with $R = \sqrt{\lambda_{\min}}\min\{r/\sigma, \lvert\log\sigma\rvert\}$. -/
def laplaceSecondOrderError (n : ℕ)
    (detSbar r c Δ C lamMin normMH normF1 σ : ℝ) : ℝ :=
  (detSbar / gaussianNormConst (2 * n) σ) *
      Real.exp (-min (c * Real.log σ ^ 2) (Δ / σ ^ 2)) * normF1 +
    σ ^ 2 * (normMH * (4 * Real.sqrt 2 * (n : ℝ) * C * σ * |Real.log σ| ^ 3 +
        gaussianTailG2 n (Real.sqrt lamMin * min (r / σ) |Real.log σ|) +
        (n : ℝ) * gaussianTailG0 n (Real.sqrt lamMin * min (r / σ) |Real.log σ|)) +
      2 * Real.sqrt 2 * C * σ * |Real.log σ| ^ 3 *
        (1 + 4 * Real.sqrt 2 * C * σ * |Real.log σ| ^ 3))

/-- Definitional unfolding of `laplaceSecondOrderError`. -/
theorem laplaceSecondOrderError_def (n : ℕ)
    (detSbar r c Δ C lamMin normMH normF1 σ : ℝ) :
    laplaceSecondOrderError n detSbar r c Δ C lamMin normMH normF1 σ =
      (detSbar / gaussianNormConst (2 * n) σ) *
          Real.exp (-min (c * Real.log σ ^ 2) (Δ / σ ^ 2)) * normF1 +
        σ ^ 2 * (normMH * (4 * Real.sqrt 2 * (n : ℝ) * C * σ * |Real.log σ| ^ 3 +
            gaussianTailG2 n (Real.sqrt lamMin * min (r / σ) |Real.log σ|) +
            (n : ℝ) * gaussianTailG0 n (Real.sqrt lamMin * min (r / σ) |Real.log σ|)) +
          2 * Real.sqrt 2 * C * σ * |Real.log σ| ^ 3 *
            (1 + 4 * Real.sqrt 2 * C * σ * |Real.log σ| ^ 3)) := by rfl

/-! ### 3. Second-Order Nonasymptotic Laplace Method -/

private lemma sub_zero_nonneg_of_mem {n : ℕ} {V : Set (E n)} {hBar : E n → ℝ} {η c Δ : ℝ}
    (hc : 0 ≤ c) (hΔ : 0 ≤ Δ)
    (hquad : ∀ z ∈ Metric.ball (0 : E n) η, c * ‖z‖ ^ 2 ≤ hBar z - hBar 0)
    (hsep : ∀ z ∈ V \ Metric.ball (0 : E n) η, Δ ≤ hBar z - hBar 0)
    {u : E n} (hu : u ∈ V) : 0 ≤ hBar u - hBar 0 := by
  by_cases huη : u ∈ Metric.ball (0 : E n) η
  · exact (mul_nonneg hc (sq_nonneg _)).trans (hquad u huη)
  · exact hΔ.trans (hsep u ⟨hu, huη⟩)

private lemma laplaceSecondOrder_outer_bound {n : ℕ} {V : Set (E n)} (hV_open : IsOpen V)
    {hBar : E n → ℝ} {f : E2 n → ℝ} {η c Δ σ : ℝ} (hf_int : IntegrableOn f (V ×ˢ V))
    (hint_VV : IntegrableOn (fun z : E2 n ↦ f z * prodExp hBar σ z) (V ×ˢ V))
    (hc : 0 < c) (hΔ : 0 < Δ) (hσ : σ ∈ Ioo (0 : ℝ) 1)
    (hquad : ∀ z ∈ Metric.ball (0 : E n) η, c * ‖z‖ ^ 2 ≤ hBar z - hBar 0)
    (hsep : ∀ z ∈ V \ Metric.ball (0 : E n) η, Δ ≤ hBar z - hBar 0) :
    let α := σ * |Real.log σ|
    |∫ z in (V ×ˢ V) \ BBall n α, f z * prodExp hBar σ z| ≤
      Real.exp (-min (c * Real.log σ ^ 2) (Δ / σ ^ 2)) * ∫ z in V ×ˢ V, ‖f z‖ := by
  intro α
  have hα_pos : 0 < α := mul_pos hσ.1 (abs_pos.mpr (Real.log_neg hσ.1 hσ.2).ne)
  have hnn := fun u hu ↦ sub_zero_nonneg_of_mem hc.le hΔ.le hquad hsep (u := u) hu
  have hmeas : MeasurableSet ((V ×ˢ V) \ BBall n α) :=
    (hV_open.measurableSet.prod hV_open.measurableSet).diff
      (measurableSet_ball.prod measurableSet_ball)
  calc |∫ z in (V ×ˢ V) \ BBall n α, f z * prodExp hBar σ z|
      ≤ ∫ z in (V ×ˢ V) \ BBall n α, |f z * prodExp hBar σ z| :=
        MeasureTheory.abs_integral_le_integral_abs
    _ ≤ ∫ z in (V ×ˢ V) \ BBall n α, ‖f z‖ * Real.exp (-min (c * Real.log σ ^ 2) (Δ / σ ^ 2)) := by
        refine setIntegral_mono_on (hint_VV.mono_set sdiff_subset).abs
          ((hf_int.mono_set sdiff_subset).norm.mul_const _) hmeas fun z hz ↦ ?_
        rw [abs_mul, abs_of_pos (Real.exp_pos _), ← Real.norm_eq_abs]
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (norm_nonneg _)
        have hgap : min (c * α ^ 2) Δ ≤ (hBar z.1 + hBar z.2) - (hBar 0 + hBar 0) := by
          by_cases h1 : z.1 ∈ Metric.ball (0 : E n) α
          · have h2 : z.2 ∉ Metric.ball (0 : E n) α := fun h2 ↦ hz.2 ⟨h1, h2⟩
            linarith [sub_zero_ge_min_of_notMem_ball hc.le hα_pos.le hquad hsep ⟨hz.1.2, h2⟩,
              hnn z.1 hz.1.1]
          · linarith [sub_zero_ge_min_of_notMem_ball hc.le hα_pos.le hquad hsep ⟨hz.1.1, h1⟩,
              hnn z.2 hz.1.2]
        have hmin_eq : min (c * α ^ 2) Δ / σ ^ 2 = min (c * Real.log σ ^ 2) (Δ / σ ^ 2) := by
          rw [← min_div_div_right (sq_pos_of_pos hσ.1).le]; congr 1
          simp only [α, mul_pow, sq_abs]; field_simp [hσ.1.ne']
        rw [← hmin_eq, neg_div]
        exact neg_le_neg (div_le_div_of_nonneg_right hgap (sq_nonneg σ))
    _ ≤ Real.exp (-min (c * Real.log σ ^ 2) (Δ / σ ^ 2)) * ∫ z in V ×ˢ V, ‖f z‖ := by
        rw [integral_mul_const, mul_comm]
        exact mul_le_mul_of_nonneg_left (setIntegral_mono_set hf_int.norm
          (Eventually.of_forall fun _ ↦ norm_nonneg _) (Eventually.of_forall fun _ hz ↦ hz.1))
          (Real.exp_pos _).le

private lemma laplaceSecondOrder_linear_vanish {n : ℕ} {hBar : E n → ℝ} {f : E2 n → ℝ}
    {q : E n} (B : Set (E n)) (hB : MeasurableSet B) {σ : ℝ}
    (hgrad_f : ∀ w : E2 n, fderiv ℝ f (0, 0) w = ⟪q, w.1⟫ - ⟪q, w.2⟫) :
    ∫ w in B ×ˢ B, fderiv ℝ f (0, 0) w * prodExp hBar σ (σ • w) = 0 := by
  let g : E2 n → ℝ := fun w ↦ fderiv ℝ f (0, 0) w * prodExp hBar σ (σ • w)
  have hneg : ∀ w : E2 n, g w.swap = -g w := fun w ↦ by
    dsimp only [g, prodExp]; rw [hgrad_f, hgrad_f]
    simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_swap, Prod.snd_swap]
    rw [add_comm (hBar (σ • w.2)) (hBar (σ • w.1))]; ring
  have heq : (∫ w in B ×ˢ B, g w) = -(∫ w in B ×ˢ B, g w) :=
    (setIntegral_prod_swap B B g).symm.trans ((setIntegral_congr_fun (hB.prod hB)
      fun w _ ↦ hneg w).trans (integral_neg g))
  linarith

private lemma measurePreserving_sumEquivProd (n : ℕ) :
    MeasurePreserving (prodEquiv n) volume (volume.prod volume) :=
  (WithLp.volume_preserving_ofLp (E n) (E n)).comp
    (LinearIsometryEquiv.measurePreserving
      (PiLp.sumPiLpEquivProdLpPiLp 2 (fun _ : Fin n ⊕ Fin n ↦ ℝ)))

private lemma setIntegral_sumEquivProd_symm {n : ℕ} (s : Set (E2 n)) (g : E2 n → ℝ) :
    ∫ w in s, g w = ∫ z in (prodEquiv n).symm '' s, g (prodEquiv n z) := by
  let e : ESum n ≃ᵐ E2 n := (prodEquiv n).toHomeomorph.toMeasurableEquiv
  have heq := MeasureTheory.setIntegral_map_equiv e.symm
    (fun z ↦ g (prodEquiv n z)) (e.symm '' s) (μ := volume.prod volume)
  rw [((measurePreserving_sumEquivProd n).symm e).map_eq, e.symm.preimage_image] at heq
  rw [Measure.volume_eq_prod]; simpa [e] using heq.symm

private lemma setIntegral_image_sumEquivProd_symm {n : ℕ} (t : Set (E2 n)) (h : ESum n → ℝ) :
    ∫ u in (prodEquiv n).symm '' t, h u = ∫ p in t, h ((prodEquiv n).symm p) := by
  have h1 := setIntegral_sumEquivProd_symm t (fun p ↦ h ((prodEquiv n).symm p))
  simp_rw [(prodEquiv n).symm_apply_apply] at h1; exact h1.symm

private lemma integrable_sumEquivProd_iff {n : ℕ} (g : E2 n → ℝ) :
    Integrable g ↔ Integrable (fun z : ESum n ↦ g (prodEquiv n z)) := by
  let e : ESum n ≃ᵐ E2 n := (prodEquiv n).toHomeomorph.toMeasurableEquiv
  have hiff := ((measurePreserving_sumEquivProd n).symm e).integrable_comp_emb
    e.symm.measurableEmbedding (g := fun z : ESum n ↦ g (prodEquiv n z))
  have hcomp : (fun z : ESum n ↦ g (prodEquiv n z)) ∘ e.symm = g := by
    ext p; exact congrArg g ((prodEquiv n).apply_symm_apply p)
  rwa [hcomp, ← Measure.volume_eq_prod] at hiff

private lemma trace_prodHessianMatrix_coeff {n : ℕ} {f : E2 n → ℝ} {hBar : E n → ℝ}
    (hSbar : (hessianMatrix hBar 0).PosDef) :
    let S := diagBlock (hessianMatrix hBar 0)
    ((CFC.sqrt S)⁻¹ * prodHessianMatrix f (0, 0) * (CFC.sqrt S)⁻¹).trace =
      (S⁻¹ * prodHessianMatrix f (0, 0)).trace := by
  intro S; have hS : S.PosDef := fromBlocks_posDef hSbar
  have hR_unit : IsUnit (CFC.sqrt S).det := isUnit_iff_ne_zero.mpr (sqrt_posDef_det_ne_zero hS)
  have hRR : (CFC.sqrt S)⁻¹ * (CFC.sqrt S)⁻¹ = S⁻¹ := by
    refine (Matrix.inv_eq_right_inv ?_).symm
    nth_rw 1 [← CFC.sqrt_mul_sqrt_self S hS.posSemidef.nonneg]
    rw [Matrix.mul_assoc]; conv_lhs => arg 2; rw [← Matrix.mul_assoc]
    rw [Matrix.mul_nonsing_inv _ hR_unit, Matrix.one_mul, Matrix.mul_nonsing_inv _ hR_unit]
  rw [Matrix.trace_mul_comm ((CFC.sqrt S)⁻¹ * prodHessianMatrix f (0, 0)) (CFC.sqrt S)⁻¹,
    ← Matrix.mul_assoc, hRR]

/-- Explicit positive noise threshold
$\bar{\sigma}_2(\eta, C) = \bar{\sigma}(\eta / \sqrt{2}, 2\sqrt{2}\,C)$ guaranteeing
$\sigma \in (0, 1)$, $\sqrt{2}\,\sigma\lvert\log\sigma\rvert \le \eta$, and
$2\sqrt{2}\,C\sigma\lvert\log\sigma\rvert^3 \le \log 2$ for every
$\sigma \in (0, \bar{\sigma}_2(\eta, C))$. -/
def laplaceSecondSigmaBar (η C : ℝ) : ℝ :=
  laplaceSigmaBar (η / Real.sqrt 2) (2 * Real.sqrt 2 * C)

/-- Definitional unfolding of `laplaceSecondSigmaBar`. -/
theorem laplaceSecondSigmaBar_def (η C : ℝ) :
    laplaceSecondSigmaBar η C = laplaceSigmaBar (η / Real.sqrt 2) (2 * Real.sqrt 2 * C) := by rfl

/-- For $\eta > 0$ and $C > 0$, `laplaceSecondSigmaBar η C > 0`. -/
theorem laplaceSecondSigmaBar_pos {η C : ℝ} (hη : 0 < η) (hC : 0 < C) :
    0 < laplaceSecondSigmaBar η C := by
  rw [laplaceSecondSigmaBar_def]
  exact laplaceSigmaBar_pos (div_pos hη (Real.sqrt_pos.mpr zero_lt_two)) (by positivity)

/-- Every $\sigma \in (0, \bar{\sigma}_2(\eta, C))$ satisfies $\sigma \in (0, 1)$,
$\sqrt{2}\,\sigma\lvert\log\sigma\rvert \le \eta$, and
$2\sqrt{2}\,C\sigma\lvert\log\sigma\rvert^3 \le \log 2$. -/
theorem mem_Ioo_laplaceSecondSigmaBar {η C σ : ℝ} (hη : 0 < η) (hC : 0 < C)
    (hσ : σ ∈ Ioo 0 (laplaceSecondSigmaBar η C)) :
    σ ∈ Ioo (0 : ℝ) 1 ∧
      Real.sqrt 2 * (σ * |Real.log σ|) ≤ η ∧
      2 * Real.sqrt 2 * C * σ * |Real.log σ| ^ 3 ≤ Real.log 2 := by
  rw [laplaceSecondSigmaBar_def] at hσ
  have hsqrt2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
  obtain ⟨h01, hη', hC'⟩ := mem_Ioo_laplaceSigmaBar (div_pos hη hsqrt2) (by positivity) hσ
  exact ⟨h01, (mul_le_mul_of_nonneg_left hη' hsqrt2.le).trans_eq (mul_div_cancel₀ η hsqrt2.ne'),
    by linarith⟩

private lemma norm_sq_sumEquivProd_symm {n : ℕ} (p : E2 n) :
    ‖(prodEquiv n).symm p‖ ^ 2 = ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 := by
  set z := (prodEquiv n).symm p; have hp : prodEquiv n z = p := (prodEquiv n).apply_symm_apply p
  simp only [← hp, EuclideanSpace.real_norm_sq_eq, Fintype.sum_sum_type]; rfl

private lemma sumEquivProd_sqrt_fromBlocks_apply {n : ℕ} {Sbar : Matrix (Fin n) (Fin n) ℝ}
    (hSbar : Sbar.PosDef) (hdetS : (CFC.sqrt (diagBlock Sbar)).det ≠ 0)
    (hdetSbar : (CFC.sqrt Sbar).det ≠ 0) (u : ESum n) :
    prodEquiv n (Matrix.toEuclideanCLE (CFC.sqrt (diagBlock Sbar)) hdetS u) =
      (Matrix.toEuclideanCLE (CFC.sqrt Sbar) hdetSbar (prodEquiv n u).1,
        Matrix.toEuclideanCLE (CFC.sqrt Sbar) hdetSbar (prodEquiv n u).2) := by
  rw [Matrix.toEuclideanCLE_apply, Matrix.toEuclideanCLE_apply, Matrix.toEuclideanCLE_apply,
    sqrt_fromBlocks_self hSbar.posSemidef]
  apply Prod.ext <;> ext i <;>
    simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]

private lemma image_sqrt_fromBlocks_prod {n : ℕ} {Sbar : Matrix (Fin n) (Fin n) ℝ}
    (hSbar : Sbar.PosDef) (hdetS : (CFC.sqrt (diagBlock Sbar)).det ≠ 0)
    (hdetSbar : (CFC.sqrt Sbar).det ≠ 0) (s : Set (E n)) :
    let A := Matrix.toEuclideanCLE (CFC.sqrt (diagBlock Sbar)) hdetS
    let Abar := Matrix.toEuclideanCLE (CFC.sqrt Sbar) hdetSbar
    A '' ((prodEquiv n).symm '' (s ×ˢ s)) = (prodEquiv n).symm '' ((Abar '' s) ×ˢ (Abar '' s)) := by
  intro A Abar; ext v; simp only [Set.mem_image, Set.mem_prod, exists_exists_and_eq_and]
  have heq : ∀ x y : E n, (prodEquiv n).symm (Abar x, Abar y) = A ((prodEquiv n).symm (x, y)) :=
    fun x y ↦ (prodEquiv n).injective (by
      rw [(prodEquiv n).apply_symm_apply, sumEquivProd_sqrt_fromBlocks_apply hSbar hdetS hdetSbar,
        (prodEquiv n).apply_symm_apply])
  exact ⟨fun ⟨⟨w₁, w₂⟩, h, hw⟩ ↦ hw ▸ ⟨(Abar w₁, Abar w₂), ⟨⟨w₁, h.1, rfl⟩, ⟨w₂, h.2, rfl⟩⟩,
      heq w₁ w₂⟩,
    fun ⟨p, ⟨⟨w₁, h₁, e₁⟩, ⟨w₂, h₂, e₂⟩⟩, hv⟩ ↦
      ⟨(w₁, w₂), ⟨h₁, h₂⟩, by
        rw [← hv, show p = (Abar w₁, Abar w₂) from Prod.ext e₁.symm e₂.symm, ← heq]⟩⟩

private lemma stdGaussian_norm_sq_prod_split {n : ℕ} {s₁ s₂ : Set (E n)}
    (hs₁ : MeasurableSet s₁) (hs₂ : MeasurableSet s₂) :
    (2 * Real.pi) ^ (-(n : ℝ)) *
      (∫ u in (prodEquiv n).symm '' (s₁ ×ˢ s₂), ‖u‖ ^ 2 * stdWt u) =
      ((2 * Real.pi) ^ (-(n : ℝ) / 2) * ∫ x in s₁, ‖x‖ ^ 2 * stdWt x) *
        ((2 * Real.pi) ^ (-(n : ℝ) / 2) * ∫ y in s₂, stdWt y) +
      ((2 * Real.pi) ^ (-(n : ℝ) / 2) * ∫ x in s₁, stdWt x) *
        ((2 * Real.pi) ^ (-(n : ℝ) / 2) * ∫ y in s₂, ‖y‖ ^ 2 * stdWt y) := by
  let g₁ : E n → ℝ := stdWt; let g₂ : E n → ℝ := fun x ↦ ‖x‖ ^ 2 * stdWt x
  have hg₁ : Integrable g₁ := integrable_exp_neg_norm_sq_div_two
  have hg₂ : Integrable g₂ := integrable_norm_sq_mul_exp_neg_norm_sq_div_two
  have heq_int : (∫ u in (prodEquiv n).symm '' (s₁ ×ˢ s₂), ‖u‖ ^ 2 * stdWt u) =
      ∫ p in s₁ ×ˢ s₂, (g₂ p.1 * g₁ p.2 + g₁ p.1 * g₂ p.2) := by
    rw [setIntegral_image_sumEquivProd_symm]
    refine setIntegral_congr_fun (hs₁.prod hs₂) fun p _ ↦ ?_
    dsimp only [g₁, g₂, stdWt]
    rw [norm_sq_sumEquivProd_symm p, neg_add, add_div, Real.exp_add]; ring
  rw [heq_int, integral_add (by rw [Measure.volume_eq_prod]; exact (hg₂.mul_prod hg₁).integrableOn)
    (by rw [Measure.volume_eq_prod]; exact (hg₁.mul_prod hg₂).integrableOn),
    Measure.volume_eq_prod, MeasureTheory.setIntegral_prod_mul, MeasureTheory.setIntegral_prod_mul,
    show (2 * Real.pi) ^ (-(n : ℝ)) =
      (2 * Real.pi) ^ (-(n : ℝ) / 2) * (2 * Real.pi) ^ (-(n : ℝ) / 2) by
      rw [← Real.rpow_add (by positivity)]; congr 1; ring]; ring

private lemma stdGaussian_norm_sq_compl_prod_bounds (n : ℕ) (R : ℝ) :
    2 * gaussianTailG2 n R + gaussianTailG0 n R * ((n : ℝ) - gaussianTailG2 n R) ≤
        (2 * Real.pi) ^ (-(n : ℝ)) *
          (∫ u in ((prodEquiv n).symm '' BBall n R)ᶜ, ‖u‖ ^ 2 * stdWt u) ∧
      (2 * Real.pi) ^ (-(n : ℝ)) *
          (∫ u in ((prodEquiv n).symm '' BBall n R)ᶜ, ‖u‖ ^ 2 * stdWt u) ≤
        2 * (gaussianTailG2 n R + (n : ℝ) * gaussianTailG0 n R) := by
  let s : Set (E n) := Metric.ball 0 R
  have hf_int : Integrable (fun p : E2 n ↦ ‖(prodEquiv n).symm p‖ ^ 2 *
      stdWt ((prodEquiv n).symm p)) := by
    rw [integrable_sumEquivProd_iff]
    exact (integrable_norm_sq_mul_exp_neg_norm_sq_div_two (ι := Fin n ⊕ Fin n)).congr
      (Eventually.of_forall fun z ↦ by dsimp only [stdWt]; rw [(prodEquiv n).symm_apply_apply])
  have hI_set : (∫ u in ((prodEquiv n).symm '' (s ×ˢ s))ᶜ, ‖u‖ ^ 2 * stdWt u) =
      (∫ u in (prodEquiv n).symm '' (sᶜ ×ˢ (Set.univ : Set (E n))), ‖u‖ ^ 2 * stdWt u) +
        (∫ u in (prodEquiv n).symm '' (s ×ˢ sᶜ), ‖u‖ ^ 2 * stdWt u) := by
    have hset : (s ×ˢ s)ᶜ = (sᶜ ×ˢ (Set.univ : Set (E n))) ∪ (s ×ˢ sᶜ) := by
      ext ⟨x, y⟩; simp only [Set.mem_compl_iff, Set.mem_prod, Set.mem_union, Set.mem_univ,
        and_true]; tauto
    have hdisj : Disjoint (sᶜ ×ˢ (Set.univ : Set (E n))) (s ×ˢ sᶜ) :=
      Set.disjoint_iff.mpr fun ⟨_, _⟩ ⟨⟨hx1, _⟩, ⟨hx2, _⟩⟩ ↦ hx1 hx2
    rw [← Set.image_compl_eq (prodEquiv n).symm.bijective, setIntegral_image_sumEquivProd_symm,
      setIntegral_image_sumEquivProd_symm, setIntegral_image_sumEquivProd_symm, hset,
      setIntegral_union hdisj (measurableSet_ball.prod measurableSet_ball.compl)
        hf_int.integrableOn hf_int.integrableOn]
  have h1 : (2 * Real.pi) ^ (-(n : ℝ) / 2) * (∫ y : E n, stdWt y) = 1 := by
    simpa [Fintype.card_fin] using integral_stdGaussian_density_eq_one (ι := Fin n)
  have h2 : (2 * Real.pi) ^ (-(n : ℝ) / 2) * (∫ y : E n, ‖y‖ ^ 2 * stdWt y) = n := by
    simpa [Fintype.card_fin] using integral_norm_sq_stdGaussian_density (ι := Fin n)
  have hleft : (2 * Real.pi) ^ (-(n : ℝ)) *
      (∫ u in (prodEquiv n).symm '' (sᶜ ×ˢ (Set.univ : Set (E n))), ‖u‖ ^ 2 * stdWt u) =
      gaussianTailG2 n R + (n : ℝ) * gaussianTailG0 n R := by
    rw [stdGaussian_norm_sq_prod_split measurableSet_ball.compl MeasurableSet.univ,
      ← gaussianTailG2_def, ← gaussianTailG0_def, setIntegral_univ, setIntegral_univ, h1, h2]; ring
  have hright_eq := stdGaussian_norm_sq_prod_split (s₁ := s) (s₂ := sᶜ)
    measurableSet_ball measurableSet_ball.compl
  rw [← gaussianTailG2_def, ← gaussianTailG0_def] at hright_eq
  have hg1_ball : (2 * Real.pi) ^ (-(n : ℝ) / 2) * (∫ x in s, stdWt x) =
      1 - gaussianTailG0 n R := by
    have hu := setIntegral_union (μ := volume) disjoint_compl_right measurableSet_ball.compl
      (integrable_exp_neg_norm_sq_div_two (ι := Fin n)).integrableOn
      (integrable_exp_neg_norm_sq_div_two (ι := Fin n)).integrableOn (s := s)
    rw [union_compl_self, setIntegral_univ] at hu; rw [gaussianTailG0_def, ← h1, hu, mul_add]; ring
  have hpi_nn : 0 ≤ (2 * Real.pi) ^ (-(n : ℝ) / 2) := Real.rpow_nonneg (by positivity) _
  have hg2_ball_le : (2 * Real.pi) ^ (-(n : ℝ) / 2) * (∫ x in s, ‖x‖ ^ 2 * stdWt x) ≤ n :=
    (mul_le_mul_of_nonneg_left (setIntegral_le_integral (s := s)
      (integrable_norm_sq_mul_exp_neg_norm_sq_div_two (ι := Fin n))
      (Eventually.of_forall fun _ ↦ by positivity)) hpi_nn).trans_eq h2
  have hg2_ball_nn : 0 ≤ (2 * Real.pi) ^ (-(n : ℝ) / 2) * (∫ x in s, ‖x‖ ^ 2 * stdWt x) :=
    mul_nonneg hpi_nn (setIntegral_nonneg measurableSet_ball fun _ _ ↦ by positivity)
  dsimp only [s] at hI_set hleft hright_eq hg1_ball hg2_ball_le hg2_ball_nn
  rw [hI_set, mul_add, hleft, hright_eq, hg1_ball]
  constructor
  · nlinarith [hg2_ball_nn, gaussianTailG0_nonneg n R]
  · nlinarith [hg2_ball_le, gaussianTailG0_nonneg n R, gaussianTailG2_nonneg n R]

private lemma abs_inner_matrix_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) (v : EuclideanSpace ℝ ι) :
    |⟪v, M.toEuclideanLin v⟫| ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) M‖ * ‖v‖ ^ 2 := by
  rw [← Matrix.toEuclideanCLM_apply]
  exact ((abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
    (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg v))).trans_eq (by ring)

private lemma whitened_prod_integral {n : ℕ} {Sbar : Matrix (Fin n) (Fin n) ℝ}
    (hSbar : Sbar.PosDef) (hdetS : (CFC.sqrt (diagBlock Sbar)).det ≠ 0)
    (s : Set (E2 n)) (g : ESum n → ℝ) :
    Sbar.det * (2 * Real.pi) ^ (-(n : ℝ)) *
        ∫ w in s, g ((prodEquiv n).symm w) * prodGauss (diagBlock Sbar) w =
      (2 * Real.pi) ^ (-(n : ℝ)) *
        ∫ v in Matrix.toEuclideanCLE (CFC.sqrt (diagBlock Sbar)) hdetS '' ((prodEquiv n).symm '' s),
          g ((Matrix.toEuclideanCLE (CFC.sqrt (diagBlock Sbar)) hdetS).symm v) * stdWt v := by
  set S := diagBlock Sbar; have hS : S.PosDef := fromBlocks_posDef hSbar
  have hSdet : Real.sqrt S.det = Sbar.det := by
    rw [show S.det = Sbar.det * Sbar.det from Matrix.det_fromBlocks_zero₂₁ Sbar 0 Sbar,
      Real.sqrt_mul_self hSbar.det_pos.le]
  have hset := setIntegral_sumEquivProd_symm s (fun w ↦ g ((prodEquiv n).symm w) * prodGauss S w)
  have hset' : (∫ w in s, g ((prodEquiv n).symm w) * prodGauss S w) =
      ∫ u in (prodEquiv n).symm '' s, g u * Real.exp (-(1 / 2 : ℝ) * ⟪u, S.toEuclideanLin u⟫) := by
    rw [hset]; congr 1; funext u; dsimp only [prodGauss]; rw [(prodEquiv n).symm_apply_apply]
  have hchg := setIntegral_posDef_sqrt hS ((prodEquiv n).symm '' s) g
  rw [hSdet] at hchg
  rw [mul_assoc, hset', ← mul_assoc Sbar.det _ _, mul_comm Sbar.det _, mul_assoc _ Sbar.det _, hchg]

private lemma stdGaussian_prod_integral_eq_one {n : ℕ} {Sbar : Matrix (Fin n) (Fin n) ℝ}
    (hSbar : Sbar.PosDef) :
    Sbar.det * (2 * Real.pi) ^ (-(n : ℝ)) * ∫ w : E2 n, prodGauss (diagBlock Sbar) w = 1 := by
  have hw := whitened_prod_integral hSbar (sqrt_posDef_det_ne_zero (fromBlocks_posDef hSbar))
    Set.univ (fun _ ↦ 1)
  simp only [setIntegral_univ, one_mul, Set.image_univ, EquivLike.range_eq_univ] at hw
  have h1 := integral_stdGaussian_density_eq_one (ι := Fin n ⊕ Fin n)
  rw [Fintype.card_sum, Fintype.card_fin,
    show -(((n + n : ℕ) : ℝ)) / 2 = -(n : ℝ) by push_cast; ring] at h1
  rw [hw, h1]

private lemma whitened_prod_quad_setup {n : ℕ} (f : E2 n → ℝ) {hBar : E n → ℝ}
    (hdetS : (CFC.sqrt (diagBlock (hessianMatrix hBar 0))).det ≠ 0) :
    let S := diagBlock (hessianMatrix hBar 0); let Hf := prodHessianMatrix f (0, 0)
    let A := Matrix.toEuclideanCLE (CFC.sqrt S) hdetS
    let MH := (CFC.sqrt S)⁻¹ * Hf * (CFC.sqrt S)⁻¹
    (∀ v : ESum n, ⟪A.symm v, Hf.toEuclideanLin (A.symm v)⟫ = ⟪v, MH.toEuclideanLin v⟫) ∧
    (∀ v : ESum n, (1 / 2 : ℝ) * |⟪v, MH.toEuclideanLin v⟫| * stdWt v ≤
      ((1 / 2 : ℝ) * whitenedProdHessianNorm f hBar) * (‖v‖ ^ 2 * stdWt v)) ∧
    Integrable (fun v : ESum n ↦ (1 / 2 : ℝ) * |⟪v, MH.toEuclideanLin v⟫| * stdWt v) := by
  intro S Hf A MH
  have hR_herm : (CFC.sqrt S).IsHermitian :=
    (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg S)).isHermitian
  have hinner : ∀ v, ⟪A.symm v, Hf.toEuclideanLin (A.symm v)⟫ = ⟪v, MH.toEuclideanLin v⟫ :=
    fun v ↦ by
      rw [Matrix.toEuclideanCLE_symm_apply, Matrix.inner_toEuclideanLin_toEuclideanLin,
        Matrix.conjTranspose_nonsing_inv, hR_herm.eq]
  have hpt : ∀ v : ESum n, (1 / 2 : ℝ) * |⟪v, MH.toEuclideanLin v⟫| * stdWt v ≤
      ((1 / 2 : ℝ) * whitenedProdHessianNorm f hBar) * (‖v‖ ^ 2 * stdWt v) := fun v ↦ by
    have hle : |⟪v, MH.toEuclideanLin v⟫| ≤ whitenedProdHessianNorm f hBar * ‖v‖ ^ 2 := by
      rw [whitenedProdHessianNorm_def]; exact abs_inner_matrix_le MH v
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hle (by norm_num))
      (Real.exp_pos _).le).trans_eq (by ring)
  refine ⟨hinner, hpt, ((integrable_norm_sq_mul_exp_neg_norm_sq_div_two
      (ι := Fin n ⊕ Fin n)).const_mul ((1 / 2 : ℝ) * whitenedProdHessianNorm f hBar)).mono'
    (by fun_prop) (Eventually.of_forall fun v ↦ ?_)⟩
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
    abs_abs, abs_of_pos (Real.exp_pos _)]
  exact hpt v

private abbrev prodQuad {n : ℕ} (f : E2 n → ℝ) (hBar : E n → ℝ) (w : E2 n) : ℝ :=
  (1 / 2 : ℝ) * ⟪(prodEquiv n).symm w,
    (prodHessianMatrix f (0, 0)).toEuclideanLin ((prodEquiv n).symm w)⟫ *
    prodGauss (diagBlock (hessianMatrix hBar 0)) w
private abbrev prodQuadAbs {n : ℕ} (f : E2 n → ℝ) (hBar : E n → ℝ) (w : E2 n) : ℝ :=
  (1 / 2 : ℝ) * |⟪(prodEquiv n).symm w,
    (prodHessianMatrix f (0, 0)).toEuclideanLin ((prodEquiv n).symm w)⟫| *
    prodGauss (diagBlock (hessianMatrix hBar 0)) w

private lemma whitened_prodQuad_map_setIntegral {n : ℕ} (f : E2 n → ℝ) {hBar : E n → ℝ}
    (hSbar : (hessianMatrix hBar 0).PosDef)
    (hdetS : (CFC.sqrt (diagBlock (hessianMatrix hBar 0))).det ≠ 0)
    (φ : ℝ → ℝ) (s : Set (E2 n)) :
    ((hessianMatrix hBar 0).det * (2 * Real.pi) ^ (-(n : ℝ))) *
        ∫ w in s, (1 / 2 : ℝ) * φ ⟪(prodEquiv n).symm w,
          (prodHessianMatrix f (0, 0)).toEuclideanLin ((prodEquiv n).symm w)⟫ *
          prodGauss (diagBlock (hessianMatrix hBar 0)) w =
      (2 * Real.pi) ^ (-(n : ℝ)) *
        ∫ v in Matrix.toEuclideanCLE (CFC.sqrt (diagBlock (hessianMatrix hBar 0))) hdetS ''
            ((prodEquiv n).symm '' s),
          (1 / 2 : ℝ) * φ ⟪v, ((CFC.sqrt (diagBlock (hessianMatrix hBar 0)))⁻¹ *
            prodHessianMatrix f (0, 0) *
            (CFC.sqrt (diagBlock (hessianMatrix hBar 0)))⁻¹).toEuclideanLin v⟫ *
            stdWt v := by
  have hw := whitened_prod_integral hSbar hdetS s
    (fun u ↦ (1 / 2 : ℝ) * φ ⟪u, (prodHessianMatrix f (0, 0)).toEuclideanLin u⟫)
  have hinner := (whitened_prod_quad_setup f hdetS).1
  rw [hw]; congr 2; funext v; exact congrArg (fun x ↦ (1 / 2 : ℝ) * φ x * stdWt v) (hinner v)

private lemma stdGaussian_whitened_quad_full {n : ℕ} (f : E2 n → ℝ) {hBar : E n → ℝ}
    (hSbar : (hessianMatrix hBar 0).PosDef) :
    let K₂ := (hessianMatrix hBar 0).det * (2 * Real.pi) ^ (-(n : ℝ))
    Integrable (prodQuad f hBar) ∧ Integrable (prodQuadAbs f hBar) ∧
      K₂ * (∫ w, prodQuad f hBar w) = laplaceSecondOrderCoeff f hBar ∧
      K₂ * (∫ w, prodQuadAbs f hBar w) ≤ whitenedProdHessianNorm f hBar * (n : ℝ) := by
  intro K₂; set Sbar := hessianMatrix hBar 0; set S := diagBlock Sbar
  set Hf := prodHessianMatrix f (0, 0); have hS : S.PosDef := fromBlocks_posDef hSbar
  have hdetS := sqrt_posDef_det_ne_zero hS
  let A := Matrix.toEuclideanCLE (CFC.sqrt S) hdetS
  let MH := (CFC.sqrt S)⁻¹ * Hf * (CFC.sqrt S)⁻¹
  obtain ⟨hinner, hpt, hint_MH⟩ := whitened_prod_quad_setup f hdetS
  have hv_int : Integrable (fun v : ESum n ↦ (1 / 2 : ℝ) * ⟪v, MH.toEuclideanLin v⟫ * stdWt v) :=
    hint_MH.mono' (by fun_prop) (Eventually.of_forall fun v ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
        abs_of_pos (Real.exp_pos _)])
  have hu_int : Integrable (fun u : ESum n ↦ (1 / 2 : ℝ) * ⟪u, Hf.toEuclideanLin u⟫ *
      Real.exp (-(1 / 2 : ℝ) * ⟪u, S.toEuclideanLin u⟫)) := by
    have hsm := hv_int.smul_measure (c := ENNReal.ofReal
      |(LinearMap.det (A : ESum n →ₗ[ℝ] ESum n))⁻¹|) ENNReal.ofReal_ne_top
    rw [← Measure.map_linearMap_addHaar_eq_smul_addHaar (μ := volume)
      (f := (A : ESum n →ₗ[ℝ] ESum n)) A.toLinearEquiv.isUnit_det'.ne_zero] at hsm
    refine ((integrable_map_equiv A.toHomeomorph.toMeasurableEquiv _).mp hsm).congr
      (Eventually.of_forall fun u ↦ ?_)
    have h1 := hinner (A u); rw [A.symm_apply_apply] at h1
    have h2 : ⟪u, S.toEuclideanLin u⟫ = ‖A u‖ ^ 2 := by
      rw [show A u = Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S) u by
        rw [Matrix.toEuclideanCLE_apply, Matrix.toEuclideanCLM_apply]]
      exact (norm_sqrt_toEuclideanCLM_sq hS.posSemidef u).symm
    dsimp only [Function.comp_apply, stdWt]
    rw [show A.toHomeomorph.toMeasurableEquiv u = A u from rfl, ← h1, h2]; congr 2; ring
  have hq_int : Integrable (prodQuad f hBar) := by
    rw [integrable_sumEquivProd_iff]
    exact hu_int.congr (Eventually.of_forall fun z ↦ by
      dsimp only [prodQuad, prodGauss]; rw [(prodEquiv n).symm_apply_apply])
  have hqAbs_int : Integrable (prodQuadAbs f hBar) := hq_int.abs.congr (Eventually.of_forall
    fun w ↦ by simp [prodQuad, prodQuadAbs, prodGauss, abs_mul, abs_of_pos (Real.exp_pos _)])
  have hcard : (2 * Real.pi) ^ (-(Fintype.card (Fin n ⊕ Fin n) : ℝ) / 2) =
      (2 * Real.pi) ^ (-(n : ℝ)) := by
    rw [Fintype.card_sum, Fintype.card_fin]; congr 1; push_cast; ring
  have hK₂_eq : K₂ * (∫ w, prodQuad f hBar w) = laplaceSecondOrderCoeff f hBar := by
    have hw := whitened_prodQuad_map_setIntegral f hSbar hdetS id Set.univ
    simp only [id_eq, setIntegral_univ, Set.image_univ, EquivLike.range_eq_univ] at hw
    have htr := integral_inner_stdGaussian_density (ι := Fin n ⊕ Fin n) MH; rw [hcard] at htr
    dsimp only [K₂, prodQuad]; rw [hw]; simp_rw [mul_assoc (1 / 2 : ℝ), integral_const_mul]
    rw [mul_left_comm ((2 * Real.pi) ^ (-(n : ℝ))), htr, laplaceSecondOrderCoeff_def,
      trace_prodHessianMatrix_coeff hSbar]
  have hfullAbs : K₂ * (∫ w, prodQuadAbs f hBar w) ≤ whitenedProdHessianNorm f hBar * (n : ℝ) := by
    have hw := whitened_prodQuad_map_setIntegral f hSbar hdetS abs Set.univ
    simp only [setIntegral_univ, Set.image_univ, EquivLike.range_eq_univ] at hw
    have hnorm2 : (2 * Real.pi) ^ (-(n : ℝ)) * ∫ v : ESum n, ‖v‖ ^ 2 * stdWt v = 2 * n := by
      have h0 := integral_norm_sq_stdGaussian_density (ι := Fin n ⊕ Fin n)
      rw [hcard, Fintype.card_sum, Fintype.card_fin] at h0; simpa [two_mul, Nat.cast_add] using h0
    have hint_le := integral_mono hint_MH ((integrable_norm_sq_mul_exp_neg_norm_sq_div_two
      (ι := Fin n ⊕ Fin n)).const_mul _) hpt
    rw [integral_const_mul] at hint_le; dsimp only [K₂, prodQuadAbs]; rw [hw]
    exact (mul_le_mul_of_nonneg_left hint_le (Real.rpow_nonneg (by positivity) _)).trans_eq
      (by rw [← mul_assoc, mul_comm ((2 * Real.pi) ^ (-(n : ℝ))) _, mul_assoc, hnorm2]; ring)
  exact ⟨hq_int, hqAbs_int, hK₂_eq, hfullAbs⟩

private lemma stdGaussian_whitened_quad_compl {n : ℕ} (f : E2 n → ℝ) {hBar : E n → ℝ}
    (hSbar : (hessianMatrix hBar 0).PosDef) {lamMin β : ℝ} (hlamMin : 0 < lamMin) (hβ : 0 < β)
    (hlam : ∀ u : E n, lamMin * ‖u‖ ^ 2 ≤ ⟪u, (hessianMatrix hBar 0).toEuclideanLin u⟫) :
    ((hessianMatrix hBar 0).det * (2 * Real.pi) ^ (-(n : ℝ))) *
        ∫ w in (BBall n β)ᶜ, prodQuadAbs f hBar w ≤
      whitenedProdHessianNorm f hBar * (gaussianTailG2 n (Real.sqrt lamMin * β) +
        (n : ℝ) * gaussianTailG0 n (Real.sqrt lamMin * β)) := by
  set Sbar := hessianMatrix hBar 0; set S := diagBlock Sbar; set R : ℝ := Real.sqrt lamMin * β
  have hdetS := sqrt_posDef_det_ne_zero (fromBlocks_posDef hSbar)
  have hdetSbar := sqrt_posDef_det_ne_zero hSbar
  let A := Matrix.toEuclideanCLE (CFC.sqrt S) hdetS
  let Abar := Matrix.toEuclideanCLE (CFC.sqrt Sbar) hdetSbar
  let MH := (CFC.sqrt S)⁻¹ * prodHessianMatrix f (0, 0) * (CFC.sqrt S)⁻¹
  obtain ⟨_, hpt, hint_MH⟩ := whitened_prod_quad_setup f hdetS
  have hsub_compl := image_compl_ball_subset_of_le_inner hSbar hlamMin hβ hlam hdetSbar
  have hsub_ball : Metric.ball (0 : E n) R ⊆ Abar '' Metric.ball (0 : E n) β := fun y hy ↦
    ⟨Abar.symm y, by by_contra hc; exact hsub_compl ⟨Abar.symm y, hc, Abar.apply_symm_apply y⟩ hy,
      Abar.apply_symm_apply y⟩
  have hsub_prod :
      (A '' ((prodEquiv n).symm '' BBall n β))ᶜ ⊆ ((prodEquiv n).symm '' BBall n R)ᶜ := by
    rw [image_sqrt_fromBlocks_prod hSbar hdetS hdetSbar (Metric.ball 0 β)]
    rintro v hv ⟨⟨y₁, y₂⟩, ⟨hy₁, hy₂⟩, hveq⟩
    exact hv ⟨(y₁, y₂), ⟨hsub_ball hy₁, hsub_ball hy₂⟩, hveq⟩
  have hBR_meas : MeasurableSet ((prodEquiv n).symm '' BBall n R)ᶜ :=
    ((prodEquiv n).symm.toHomeomorph.toMeasurableEquiv.measurableEmbedding.measurableSet_image.mpr
      (measurableSet_ball.prod measurableSet_ball)).compl
  have hw : (Sbar.det * (2 * Real.pi) ^ (-(n : ℝ))) * ∫ w in (BBall n β)ᶜ, prodQuadAbs f hBar w =
      (2 * Real.pi) ^ (-(n : ℝ)) * ∫ v in (A '' ((prodEquiv n).symm '' BBall n β))ᶜ,
        (1 / 2 : ℝ) * |⟪v, MH.toEuclideanLin v⟫| * stdWt v := by
    rw [← Set.image_compl_eq A.bijective, ← Set.image_compl_eq (prodEquiv n).symm.bijective]
    exact whitened_prodQuad_map_setIntegral f hSbar hdetS abs (BBall n β)ᶜ
  have hpi_nn : 0 ≤ (2 * Real.pi) ^ (-(n : ℝ)) := Real.rpow_nonneg (by positivity) _
  have hMH_nn : 0 ≤ (1 / 2 : ℝ) * whitenedProdHessianNorm f hBar :=
    mul_nonneg (by positivity) (by rw [whitenedProdHessianNorm_def]; exact norm_nonneg _)
  rw [hw]
  have hint_le : ∫ v in (A '' ((prodEquiv n).symm '' BBall n β))ᶜ,
        (1 / 2 : ℝ) * |⟪v, MH.toEuclideanLin v⟫| * stdWt v ≤
      ((1 / 2 : ℝ) * whitenedProdHessianNorm f hBar) *
        ∫ v in ((prodEquiv n).symm '' BBall n R)ᶜ, ‖v‖ ^ 2 * stdWt v := by
    rw [← integral_const_mul]
    exact (setIntegral_mono_set hint_MH.integrableOn (Eventually.of_forall fun _ ↦ by positivity)
      (Eventually.of_forall fun _ hv ↦ hsub_prod hv)).trans (setIntegral_mono_on
      hint_MH.integrableOn ((integrable_norm_sq_mul_exp_neg_norm_sq_div_two
        (ι := Fin n ⊕ Fin n)).const_mul _).integrableOn hBR_meas fun v _ ↦ hpt v)
  exact (mul_le_mul_of_nonneg_left hint_le hpi_nn).trans (by
    rw [mul_left_comm]; exact (mul_le_mul_of_nonneg_left
      (stdGaussian_norm_sq_compl_prod_bounds n R).2 hMH_nn).trans_eq (by ring))

private lemma laplaceSecondOrder_scaled_bounds {n : ℕ} {V : Set (E n)} (hV_open : IsOpen V)
    {r : ℝ} (hr : 0 < r) (hball_sub : Metric.ball (0 : E n) r ⊆ V) {hBar : E n → ℝ} {f : E2 n → ℝ}
    (hhBar : ContDiffOn ℝ 3 hBar V) (hgrad_h : ∇ hBar 0 = 0) {η C σ : ℝ} (hηr : η ≤ r) (hC : 0 < C)
    (hrem_f : ∀ z : E2 n, Real.sqrt (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2) < η →
      |laplaceSecondRemainder f z| ≤ C * (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2) ^ ((3 : ℝ) / 2))
    (hrem_h : ∀ z ∈ Metric.ball (0 : E n) η, |laplaceSecondRemainder hBar z| ≤ C * ‖z‖ ^ 3)
    (hσ : σ ∈ Ioo (0 : ℝ) 1) (hσα : Real.sqrt 2 * (σ * |Real.log σ|) ≤ η)
    (hσC : 2 * Real.sqrt 2 * C * σ * |Real.log σ| ^ 3 ≤ Real.log 2) :
    (∀ w ∈ BBall n |Real.log σ|, σ • w ∈ V ×ˢ V) ∧
    (∀ w ∈ BBall n |Real.log σ|,
      |Real.exp (-remH hBar σ w) - 1| ≤ 4 * Real.sqrt 2 * C * σ * |Real.log σ| ^ 3) ∧
    (∀ w ∈ BBall n |Real.log σ|,
      |laplaceSecondRemainder f (σ • w) / σ ^ 2| ≤ 2 * Real.sqrt 2 * C * σ * |Real.log σ| ^ 3) ∧
    (∀ w ∈ BBall n |Real.log σ|,
      -((hBar (σ • w).1 + hBar (σ • w).2) - (hBar 0 + hBar 0)) / σ ^ 2 =
        -(1 / 2 : ℝ) * ⟪(prodEquiv n).symm w,
          (diagBlock (hessianMatrix hBar 0)).toEuclideanLin ((prodEquiv n).symm w)⟫ +
          -remH hBar σ w) := by
  set Sbar := hessianMatrix hBar 0; set β : ℝ := |Real.log σ|; set α : ℝ := σ * β
  have hσ_pos : 0 < σ := hσ.1
  have hβ_pos : 0 < β := abs_pos.mpr (Real.log_neg hσ.1 hσ.2).ne
  have h0V : (0 : E n) ∈ V := hball_sub (Metric.mem_ball_self hr)
  have hσα_le_η : α ≤ η := (le_mul_of_one_le_left (mul_nonneg hσ_pos.le hβ_pos.le)
    ((Real.le_sqrt zero_le_one zero_le_two).mpr (by norm_num))).trans hσα
  have hsw_mem : ∀ w ∈ BBall n β,
      σ • w ∈ (V ∩ Metric.ball 0 η) ×ˢ (V ∩ Metric.ball 0 η) := fun w hw ↦ by
    have hm : ∀ u ∈ Metric.ball (0 : E n) β, σ • u ∈ Metric.ball (0 : E n) η := fun u hu ↦ by
      rw [mem_ball_zero_iff] at hu ⊢; rw [norm_smul, Real.norm_of_nonneg hσ_pos.le]
      exact (mul_lt_mul_of_pos_left hu hσ_pos).trans_le hσα_le_η
    exact ⟨⟨hball_sub (Metric.ball_subset_ball hηr (hm w.1 hw.1)), hm w.1 hw.1⟩,
      ⟨hball_sub (Metric.ball_subset_ball hηr (hm w.2 hw.2)), hm w.2 hw.2⟩⟩
  have hsw_sum_le : ∀ w ∈ BBall n β,
      ‖(σ • w).1‖ ^ 2 + ‖(σ • w).2‖ ^ 2 < (Real.sqrt 2 * α) ^ 2 := fun w hw ↦ by
    have hs2 : ‖w.1‖ ^ 2 + ‖w.2‖ ^ 2 < 2 * β ^ 2 := by
      nlinarith [mem_ball_zero_iff.mp hw.1, mem_ball_zero_iff.mp hw.2,
        norm_nonneg w.1, norm_nonneg w.2]
    rw [Prod.smul_fst, Prod.smul_snd, norm_smul, norm_smul, Real.norm_of_nonneg hσ_pos.le,
      mul_pow, mul_pow, ← mul_add, mul_pow, Real.sq_sqrt zero_le_two]
    exact (mul_lt_mul_of_pos_left hs2 (sq_pos_of_pos hσ_pos)).trans_eq (by dsimp only [α]; ring)
  have hsw_rpow_le : ∀ w ∈ BBall n β,
      (‖(σ • w).1‖ ^ 2 + ‖(σ • w).2‖ ^ 2) ^ ((3 : ℝ) / 2) ≤ 2 * Real.sqrt 2 * σ ^ 3 * β ^ 3 :=
    fun w hw ↦ (Real.rpow_le_rpow (by positivity) (hsw_sum_le w hw).le (by positivity)).trans_eq
      (by rw [← Real.rpow_natCast (Real.sqrt 2 * α) 2, ← Real.rpow_mul (by positivity),
        Nat.cast_ofNat, show (2 : ℝ) * ((3 : ℝ) / 2) = (3 : ℕ) by norm_num, Real.rpow_natCast,
        mul_pow, pow_succ (Real.sqrt 2) 2, Real.sq_sqrt zero_le_two]; simp only [α]; ring)
  refine ⟨fun w hw ↦ ⟨(hsw_mem w hw).1.1, (hsw_mem w hw).2.1⟩, ?_, ?_, ?_⟩
  · intro w hw
    have h1 : |remH hBar σ w| ≤ 2 * Real.sqrt 2 * C * σ * β ^ 3 := by
      dsimp only [remH]
      rw [abs_div, abs_of_pos (sq_pos_of_pos hσ_pos), div_le_iff₀ (sq_pos_of_pos hσ_pos)]
      exact ((laplaceSecondRemainder_add_prod_le hV_open h0V
        (hhBar.of_le (by norm_num : (2 : ℕ∞ω) ≤ 3)) hC.le hrem_h (σ • w) (hsw_mem w hw)).trans
        (mul_le_mul_of_nonneg_left (hsw_rpow_le w hw) hC.le)).trans_eq (by ring)
    exact (abs_exp_neg_sub_one_le_two_mul (h1.trans hσC)).trans (by linarith)
  · intro w hw
    have hl2 : Real.sqrt (‖(σ • w).1‖ ^ 2 + ‖(σ • w).2‖ ^ 2) < η :=
      (Real.sqrt_lt_sqrt (by positivity) (hsw_sum_le w hw)).trans_le
        ((Real.sqrt_sq (by positivity)).le.trans hσα)
    rw [abs_div, abs_of_pos (sq_pos_of_pos hσ_pos), div_le_iff₀ (sq_pos_of_pos hσ_pos)]
    exact ((hrem_f (σ • w) hl2).trans (mul_le_mul_of_nonneg_left (hsw_rpow_le w hw) hC.le)).trans_eq
      (by ring)
  · intro w _
    have hadd := laplaceSecondRemainder_add_prod hV_open h0V
      (hhBar.of_le (by norm_num : (2 : ℕ∞ω) ≤ 3)) (σ • w)
    have h1 := laplaceSecondRemainder_eq_inner_gradient hBar (σ • w.1)
    have h2 := laplaceSecondRemainder_eq_inner_gradient hBar (σ • w.2)
    rw [hgrad_h, inner_zero_left, sub_zero, ← inner_hessianMatrix_toEuclideanLin] at h1 h2
    simp only [map_smul, inner_smul_left, inner_smul_right, conj_trivial] at h1 h2
    dsimp only [remH]
    rw [show -((hBar (σ • w).1 + hBar (σ • w).2) - (hBar 0 + hBar 0)) =
        -(1 / 2 : ℝ) * ⟪(prodEquiv n).symm w,
          (diagBlock Sbar).toEuclideanLin ((prodEquiv n).symm w)⟫ * σ ^ 2 -
          laplaceSecondRemainder (fun p : E2 n ↦ hBar p.1 + hBar p.2) (σ • w) by
      simp only [Prod.smul_fst, Prod.smul_snd] at hadd ⊢
      rw [hadd, h1, h2, inner_diagBlock_toEuclideanLin]; ring,
      sub_div, mul_div_cancel_right₀ _ (sq_pos_of_pos hσ_pos).ne', sub_eq_add_neg]

private lemma laplaceSecondOrder_inner_integrable_and_mass {n : ℕ} {V : Set (E n)}
    {hBar : E n → ℝ} {f : E2 n → ℝ} (hhBar : ContDiffOn ℝ 3 hBar V)
    (hf : ContDiffOn ℝ 2 f (V ×ˢ V)) (hSbar : (hessianMatrix hBar 0).PosDef)
    {σ β ε₁ ε₂ : ℝ} (hε₁ : 0 ≤ ε₁) (hsw_V_prod : ∀ w ∈ BBall n β, σ • w ∈ V ×ˢ V)
    (hexp_chi_le : ∀ w ∈ BBall n β, |Real.exp (-remH hBar σ w) - 1| ≤ ε₁)
    (hchi_f_le : ∀ w ∈ BBall n β, |laplaceSecondRemainder f (σ • w) / σ ^ 2| ≤ ε₂)
    (hh_decomp : ∀ w ∈ BBall n β,
      -((hBar (σ • w).1 + hBar (σ • w).2) - (hBar 0 + hBar 0)) / σ ^ 2 =
        -(1 / 2 : ℝ) * ⟪(prodEquiv n).symm w,
          (diagBlock (hessianMatrix hBar 0)).toEuclideanLin ((prodEquiv n).symm w)⟫ +
          -remH hBar σ w) :
    let K₂ := (hessianMatrix hBar 0).det * (2 * Real.pi) ^ (-(n : ℝ))
    IntegrableOn (fun w : E2 n ↦ prodExp hBar σ (σ • w)) (BBall n β) ∧
      K₂ * (∫ w in BBall n β, prodExp hBar σ (σ • w)) ≤ 1 + ε₁ ∧
      IntegrableOn (fun w : E2 n ↦ fderiv ℝ f (0, 0) w * prodExp hBar σ (σ • w)) (BBall n β) ∧
      IntegrableOn (fun w : E2 n ↦ (1 / 2 : ℝ) * fderiv ℝ (fderiv ℝ f) (0, 0) w w *
        prodExp hBar σ (σ • w)) (BBall n β) ∧
      IntegrableOn (fun w : E2 n ↦ (laplaceSecondRemainder f (σ • w) / σ ^ 2) *
        prodExp hBar σ (σ • w)) (BBall n β) := by
  intro K₂; set Sbar := hessianMatrix hBar 0; set S := diagBlock Sbar
  have hS : S.PosDef := fromBlocks_posDef hSbar
  have hK₂_pos : 0 < K₂ := mul_pos hSbar.det_pos (Real.rpow_pos_of_pos (by positivity) _)
  have hBβ_meas : MeasurableSet (BBall n β) := measurableSet_ball.prod measurableSet_ball
  have hint_gauss_E : Integrable (prodGauss S) := by
    rw [integrable_sumEquivProd_iff]
    exact (integrable_exp_neg_half_quad hS).congr (Eventually.of_forall fun z ↦ by
      dsimp only [prodGauss]; rw [(prodEquiv n).symm_apply_apply])
  have hpt_hscale : ∀ w ∈ BBall n β, prodExp hBar σ (σ • w) ≤ prodGauss S w * (1 + ε₁) :=
    fun w hw ↦ by
      dsimp only [prodExp, prodGauss]; rw [hh_decomp w hw, Real.exp_add]
      exact mul_le_mul_of_nonneg_left (by linarith [(abs_le.mp (hexp_chi_le w hw)).2])
        (Real.exp_pos _).le
  have hint_hscale : IntegrableOn (fun w : E2 n ↦ prodExp hBar σ (σ • w)) (BBall n β) := by
    have hcont : ContinuousOn (fun w : E2 n ↦ prodExp hBar σ (σ • w)) (BBall n β) :=
      Real.continuous_exp.comp_continuousOn (((((hhBar.continuousOn.comp
        (continuous_fst.continuousOn (s := V ×ˢ V)) fun _ hz ↦ hz.1).add
        (hhBar.continuousOn.comp (continuous_snd.continuousOn (s := V ×ˢ V))
          fun _ hz ↦ hz.2)).comp (continuous_const_smul σ).continuousOn hsw_V_prod).sub
        continuousOn_const).neg.div_const (σ ^ 2))
    refine (hint_gauss_E.mul_const (1 + ε₁)).integrableOn.mono'
      (hcont.aestronglyMeasurable hBβ_meas) (ae_restrict_of_forall_mem hBβ_meas fun w hw ↦ ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]; exact hpt_hscale w hw
  have hmass : K₂ * (∫ w in BBall n β, prodExp hBar σ (σ • w)) ≤ 1 + ε₁ := by
    have h1 := setIntegral_mono_on hint_hscale (hint_gauss_E.integrableOn.mul_const _)
      hBβ_meas hpt_hscale
    rw [integral_mul_const] at h1
    have h2 := mul_le_mul_of_nonneg_right (setIntegral_le_integral (s := BBall n β) hint_gauss_E
      (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)) (by linarith : 0 ≤ 1 + ε₁)
    exact (mul_le_mul_of_nonneg_left (h1.trans h2) hK₂_pos.le).trans_eq
      (by rw [← mul_assoc, stdGaussian_prod_integral_eq_one hSbar, one_mul])
  have hint_lin : IntegrableOn
      (fun w : E2 n ↦ fderiv ℝ f (0, 0) w * prodExp hBar σ (σ • w)) (BBall n β) := by
    refine (hint_hscale.const_mul (‖fderiv ℝ f (0, 0)‖ * β)).mono'
      ((Continuous.aestronglyMeasurable (ContinuousLinearMap.continuous _)).mul
        hint_hscale.aestronglyMeasurable) (ae_restrict_of_forall_mem hBβ_meas fun w hw ↦ ?_)
    rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact mul_le_mul_of_nonneg_right ((ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_left (max_le (mem_ball_zero_iff.mp hw.1).le
        (mem_ball_zero_iff.mp hw.2).le) (norm_nonneg _))) (Real.exp_pos _).le
  have hint_quad_hscale : IntegrableOn (fun w : E2 n ↦
      (1 / 2 : ℝ) * fderiv ℝ (fderiv ℝ f) (0, 0) w w * prodExp hBar σ (σ • w)) (BBall n β) := by
    have hcont_q : Continuous (fun w : E2 n ↦ (1 / 2 : ℝ) * fderiv ℝ (fderiv ℝ f) (0, 0) w w) :=
      continuous_const.mul ((fderiv ℝ (fderiv ℝ f) (0, 0)).continuous₂.comp
        (continuous_id.prodMk continuous_id))
    refine ((stdGaussian_whitened_quad_full f hSbar).2.1.const_mul (1 + ε₁)).integrableOn.mono'
      (hcont_q.aestronglyMeasurable.mul hint_hscale.aestronglyMeasurable)
      (ae_restrict_of_forall_mem hBβ_meas fun w hw ↦ ?_)
    dsimp only [prodExp, prodQuadAbs, prodGauss, prodEquiv]
    rw [← inner_prodHessianMatrix_toEuclideanLin f (0, 0) w w, norm_mul,
      Real.norm_of_nonneg (Real.exp_pos _).le, hh_decomp w hw, Real.exp_add, Real.norm_eq_abs,
      abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have hexp_le : Real.exp (-remH hBar σ w) ≤ 1 + ε₁ := by
      linarith [(abs_le.mp (hexp_chi_le w hw)).2]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp_le (Real.exp_pos _).le)
      (by positivity)).trans_eq (by dsimp only [S, remH]; ring)
  have hint_fscale : IntegrableOn (fun w : E2 n ↦
      (laplaceSecondRemainder f (σ • w) / σ ^ 2) * prodExp hBar σ (σ • w)) (BBall n β) := by
    have hcont_rem : ContinuousOn (fun w : E2 n ↦ laplaceSecondRemainder f (σ • w) / σ ^ 2)
        (BBall n β) := by
      simp_rw [laplaceSecondRemainder_def]
      exact (((hf.continuousOn.comp (continuous_const_smul σ).continuousOn hsw_V_prod).sub
        continuousOn_const).sub ((fderiv ℝ f (0, 0)).continuous.comp
        (continuous_const_smul σ)).continuousOn |>.sub (continuous_const.mul
        ((fderiv ℝ (fderiv ℝ f) (0, 0)).continuous₂.comp ((continuous_const_smul σ).prodMk
        (continuous_const_smul σ)))).continuousOn).div_const (σ ^ 2)
    refine (hint_hscale.const_mul ε₂).mono'
      ((hcont_rem.aestronglyMeasurable hBβ_meas).mul hint_hscale.aestronglyMeasurable)
      (ae_restrict_of_forall_mem hBβ_meas fun w hw ↦ ?_)
    rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact mul_le_mul_of_nonneg_right (hchi_f_le w hw) (Real.exp_pos _).le
  exact ⟨hint_hscale, hmass, hint_lin, hint_quad_hscale, hint_fscale⟩

private lemma laplaceSecondOrder_inner_algebra {n : ℕ} {hBar : E n → ℝ} {f : E2 n → ℝ}
    (hf0 : f (0, 0) = 0) {qVec : E n}
    (hgrad_f : ∀ w : E2 n, fderiv ℝ f (0, 0) w = ⟪qVec, w.1⟫ - ⟪qVec, w.2⟫)
    (hSbar : (hessianMatrix hBar 0).PosDef) {σ β : ℝ} (hσ_pos : 0 < σ)
    (hh_decomp : ∀ w ∈ BBall n β,
      -((hBar (σ • w).1 + hBar (σ • w).2) - (hBar 0 + hBar 0)) / σ ^ 2 =
        -(1 / 2 : ℝ) * ⟪(prodEquiv n).symm w,
          (diagBlock (hessianMatrix hBar 0)).toEuclideanLin ((prodEquiv n).symm w)⟫ +
          -remH hBar σ w)
    (hint_lin : IntegrableOn (fun w : E2 n ↦
      fderiv ℝ f (0, 0) w * prodExp hBar σ (σ • w)) (BBall n β))
    (hint_quad : IntegrableOn (fun w : E2 n ↦
      (1 / 2 : ℝ) * fderiv ℝ (fderiv ℝ f) (0, 0) w w * prodExp hBar σ (σ • w)) (BBall n β))
    (hint_fscale : IntegrableOn (fun w : E2 n ↦
      (laplaceSecondRemainder f (σ • w) / σ ^ 2) * prodExp hBar σ (σ • w)) (BBall n β)) :
    let K₂ := (hessianMatrix hBar 0).det * (2 * Real.pi) ^ (-(n : ℝ))
    K₂ * (∫ w in BBall n β, f (σ • w) * prodExp hBar σ (σ • w)) -
        σ ^ 2 * laplaceSecondOrderCoeff f hBar =
      σ ^ 2 * ((K₂ * (∫ w in BBall n β, prodQuad f hBar w * (Real.exp (-remH hBar σ w) - 1))) -
        K₂ * (∫ w in (BBall n β)ᶜ, prodQuad f hBar w) + K₂ * (∫ w in BBall n β,
          (laplaceSecondRemainder f (σ • w) / σ ^ 2) * prodExp hBar σ (σ • w))) := by
  intro K₂; have hBβ_meas : MeasurableSet (BBall n β) := measurableSet_ball.prod measurableSet_ball
  obtain ⟨hq_int, _, hK₂_eq, _⟩ := stdGaussian_whitened_quad_full f hSbar
  have hlin_zero := laplaceSecondOrder_linear_vanish (hBar := hBar) (Metric.ball 0 β)
    measurableSet_ball hgrad_f (σ := σ)
  have hf_expand : ∀ w : E2 n, f (σ • w) * prodExp hBar σ (σ • w) =
      σ * (fderiv ℝ f (0, 0) w * prodExp hBar σ (σ • w)) +
        (σ ^ 2 * ((1 / 2 : ℝ) * fderiv ℝ (fderiv ℝ f) (0, 0) w w * prodExp hBar σ (σ • w)) +
          σ ^ 2 * ((laplaceSecondRemainder f (σ • w) / σ ^ 2) * prodExp hBar σ (σ • w))) :=
    fun w ↦ by
      have hrem := laplaceSecondRemainder_def f (σ • w)
      rw [show (0 : E2 n) = (0, 0) from rfl, hf0, sub_zero] at hrem
      simp only [map_smul, smul_apply, smul_eq_mul] at hrem
      have hf_eq : f (σ • w) = σ * fderiv ℝ f (0, 0) w + σ ^ 2 * ((1 / 2 : ℝ) *
          fderiv ℝ (fderiv ℝ f) (0, 0) w w + laplaceSecondRemainder f (σ • w) / σ ^ 2) := by
        field_simp [(sq_pos_of_pos hσ_pos).ne']; linarith
      rw [hf_eq]; ring
  have hq_add : IntegrableOn (fun w : E2 n ↦
      σ ^ 2 * ((1 / 2 : ℝ) * fderiv ℝ (fderiv ℝ f) (0, 0) w w * prodExp hBar σ (σ • w)) +
      σ ^ 2 * ((laplaceSecondRemainder f (σ • w) / σ ^ 2) * prodExp hBar σ (σ • w)))
      (BBall n β) := (hint_quad.const_mul (σ ^ 2)).add (hint_fscale.const_mul (σ ^ 2))
  have hinner_eq : (∫ w in BBall n β, f (σ • w) * prodExp hBar σ (σ • w)) =
      σ ^ 2 * (∫ w in BBall n β, (1 / 2 : ℝ) * fderiv ℝ (fderiv ℝ f) (0, 0) w w *
        prodExp hBar σ (σ • w)) + σ ^ 2 * (∫ w in BBall n β,
        (laplaceSecondRemainder f (σ • w) / σ ^ 2) * prodExp hBar σ (σ • w)) := by
    rw [setIntegral_congr_fun hBβ_meas fun w _ ↦ hf_expand w, integral_add (hint_lin.const_mul σ)
      hq_add, integral_add (hint_quad.const_mul (σ ^ 2)) (hint_fscale.const_mul (σ ^ 2)),
      integral_const_mul, integral_const_mul, integral_const_mul, hlin_zero, mul_zero, zero_add]
  have hq_full : (∫ w : E2 n, prodQuad f hBar w) =
      (∫ w in BBall n β, prodQuad f hBar w) + (∫ w in (BBall n β)ᶜ, prodQuad f hBar w) := by
    rw [← setIntegral_union disjoint_compl_right hBβ_meas.compl hq_int.integrableOn
      hq_int.integrableOn, union_compl_self, setIntegral_univ]
  have hsub_in : (∫ w in BBall n β, prodQuad f hBar w * (Real.exp (-remH hBar σ w) - 1)) =
      (∫ w in BBall n β, (1 / 2 : ℝ) * fderiv ℝ (fderiv ℝ f) (0, 0) w w *
        prodExp hBar σ (σ • w)) - (∫ w in BBall n β, prodQuad f hBar w) := by
    rw [← integral_sub hint_quad hq_int.integrableOn]
    refine setIntegral_congr_fun hBβ_meas fun w hw ↦ ?_
    dsimp only [Pi.sub_apply, prodQuad, prodGauss, prodExp, prodEquiv]
    rw [← inner_prodHessianMatrix_toEuclideanLin f (0, 0) w w, hh_decomp w hw, Real.exp_add]; ring
  rw [hinner_eq, ← hK₂_eq, hq_full, hsub_in]; ring

private lemma laplaceSecondOrder_inner_bound {n : ℕ} {V : Set (E n)} {hBar : E n → ℝ}
    {f : E2 n → ℝ} (hhBar : ContDiffOn ℝ 3 hBar V) (hf : ContDiffOn ℝ 2 f (V ×ˢ V))
    (hf0 : f (0, 0) = 0) {qVec : E n}
    (hgrad_f : ∀ w : E2 n, fderiv ℝ f (0, 0) w = ⟪qVec, w.1⟫ - ⟪qVec, w.2⟫)
    (hSbar : (hessianMatrix hBar 0).PosDef) {lamMin σ β ε₁ ε₂ : ℝ} (hlamMin : 0 < lamMin)
    (hσ_pos : 0 < σ) (hβ_pos : 0 < β) (hε₁ : 0 ≤ ε₁) (hε₂ : 0 ≤ ε₂)
    (hlam : ∀ u : E n, lamMin * ‖u‖ ^ 2 ≤ ⟪u, (hessianMatrix hBar 0).toEuclideanLin u⟫)
    (hsw_V_prod : ∀ w ∈ BBall n β, σ • w ∈ V ×ˢ V)
    (hexp_chi_le : ∀ w ∈ BBall n β, |Real.exp (-remH hBar σ w) - 1| ≤ ε₁)
    (hchi_f_le : ∀ w ∈ BBall n β, |laplaceSecondRemainder f (σ • w) / σ ^ 2| ≤ ε₂)
    (hh_decomp : ∀ w ∈ BBall n β,
      -((hBar (σ • w).1 + hBar (σ • w).2) - (hBar 0 + hBar 0)) / σ ^ 2 =
        -(1 / 2 : ℝ) * ⟪(prodEquiv n).symm w,
          (diagBlock (hessianMatrix hBar 0)).toEuclideanLin ((prodEquiv n).symm w)⟫ +
          -remH hBar σ w) :
    |(hessianMatrix hBar 0).det * (2 * Real.pi) ^ (-(n : ℝ)) *
        (∫ w in BBall n β, f (σ • w) * prodExp hBar σ (σ • w)) -
        σ ^ 2 * laplaceSecondOrderCoeff f hBar| ≤
      σ ^ 2 * (whitenedProdHessianNorm f hBar * ((n : ℝ) * ε₁ +
          gaussianTailG2 n (Real.sqrt lamMin * β) +
          (n : ℝ) * gaussianTailG0 n (Real.sqrt lamMin * β)) + ε₂ * (1 + ε₁)) := by
  set Sbar := hessianMatrix hBar 0; set K₂ : ℝ := Sbar.det * (2 * Real.pi) ^ (-(n : ℝ))
  have hK₂_pos : 0 < K₂ := mul_pos hSbar.det_pos (Real.rpow_pos_of_pos (by positivity) _)
  have hBβ_meas : MeasurableSet (BBall n β) := measurableSet_ball.prod measurableSet_ball
  obtain ⟨hq_int, hqAbs_int, _, hfullAbs⟩ := stdGaussian_whitened_quad_full f hSbar
  have hcomplAbs := stdGaussian_whitened_quad_compl f hSbar hlamMin hβ_pos hlam
  obtain ⟨hint_hscale, hmass, hint_lin, hint_quad, hint_fscale⟩ :=
    laplaceSecondOrder_inner_integrable_and_mass hhBar hf hSbar hε₁
      hsw_V_prod hexp_chi_le hchi_f_le hh_decomp
  have hq_abs : ∀ w, |prodQuad f hBar w| = prodQuadAbs f hBar w := fun w ↦ by
    simp [prodQuad, prodQuadAbs, prodGauss, abs_mul, abs_of_pos (Real.exp_pos _)]
  have hq_nn : ∀ w, 0 ≤ prodQuadAbs f hBar w := fun w ↦ by simp only [prodQuadAbs]; positivity
  have hI1_bound : |K₂ * (∫ w in BBall n β,
      prodQuad f hBar w * (Real.exp (-remH hBar σ w) - 1))| ≤
      whitenedProdHessianNorm f hBar * ((n : ℝ) * ε₁) := by
    have hint_diff : IntegrableOn (fun w : E2 n ↦
        prodQuad f hBar w * (Real.exp (-remH hBar σ w) - 1)) (BBall n β) := by
      refine (hint_quad.sub hq_int.integrableOn).congr_fun (fun w hw ↦ ?_) hBβ_meas
      dsimp only [Pi.sub_apply, prodQuad, prodGauss, prodExp, prodEquiv]
      rw [← inner_prodHessianMatrix_toEuclideanLin f (0, 0) w w, hh_decomp w hw, Real.exp_add]; ring
    have h1 := MeasureTheory.abs_integral_le_integral_abs.trans
      (setIntegral_mono_on hint_diff.abs (hqAbs_int.integrableOn.mul_const _) hBβ_meas
        fun w hw ↦ by
          rw [abs_mul, hq_abs]; exact mul_le_mul_of_nonneg_left (hexp_chi_le w hw) (hq_nn w))
    have h2 := mul_le_mul_of_nonneg_right (setIntegral_le_integral (s := BBall n β) hqAbs_int
      (Eventually.of_forall hq_nn)) hε₁
    rw [integral_mul_const] at h1; rw [abs_mul, abs_of_pos hK₂_pos]
    exact (mul_le_mul_of_nonneg_left (h1.trans h2) hK₂_pos.le).trans
      (by rw [← mul_assoc]; exact (mul_le_mul_of_nonneg_right hfullAbs hε₁).trans_eq (by ring))
  have hI2_bound : |K₂ * (∫ w in (BBall n β)ᶜ, prodQuad f hBar w)| ≤
      whitenedProdHessianNorm f hBar * (gaussianTailG2 n (Real.sqrt lamMin * β) +
        (n : ℝ) * gaussianTailG0 n (Real.sqrt lamMin * β)) := by
    rw [abs_mul, abs_of_pos hK₂_pos]
    exact (mul_le_mul_of_nonneg_left (MeasureTheory.abs_integral_le_integral_abs.trans_eq
      (setIntegral_congr_fun hBβ_meas.compl fun w _ ↦ hq_abs w)) hK₂_pos.le).trans hcomplAbs
  have hJ_bound : |K₂ * (∫ w in BBall n β,
      (laplaceSecondRemainder f (σ • w) / σ ^ 2) * prodExp hBar σ (σ • w))| ≤ ε₂ * (1 + ε₁) := by
    have h1 := MeasureTheory.abs_integral_le_integral_abs.trans
      (setIntegral_mono_on hint_fscale.abs (hint_hscale.const_mul _) hBβ_meas fun w hw ↦ by
        rw [abs_mul, abs_of_pos (Real.exp_pos _)]
        exact mul_le_mul_of_nonneg_right (hchi_f_le w hw) (Real.exp_pos _).le)
    rw [integral_const_mul] at h1; rw [abs_mul, abs_of_pos hK₂_pos]
    exact (mul_le_mul_of_nonneg_left h1 hK₂_pos.le).trans
      (by rw [mul_left_comm]; exact mul_le_mul_of_nonneg_left hmass hε₂)
  rw [laplaceSecondOrder_inner_algebra hf0 hgrad_f hSbar hσ_pos hh_decomp hint_lin hint_quad
    hint_fscale, abs_mul, abs_of_nonneg (sq_nonneg σ)]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg σ)
  have h12 := (abs_sub _ _).trans (add_le_add hI1_bound hI2_bound)
  linarith [(abs_add_le _ _).trans (add_le_add h12 hJ_bound)]

private lemma setIntegral_prod_ball_smul {n : ℕ} {σ β : ℝ} (hσ : 0 < σ) (g : E2 n → ℝ) :
    (σ ^ (2 * n))⁻¹ * (∫ z in BBall n (σ * β), g z) = ∫ w in BBall n β, g (σ • w) := by
  have himg_smul : (prodEquiv n).symm '' BBall n (σ * β) =
      σ • ((prodEquiv n).symm '' BBall n β) := by
    rw [show BBall n (σ * β) = σ • BBall n β by
      rw [Set.smul_set_prod, smul_ball hσ.ne', smul_zero, Real.norm_of_nonneg hσ.le]]
    ext u; simp only [Set.mem_image, Set.mem_smul_set]
    exact ⟨fun ⟨_, ⟨w, hw, rfl⟩, hu⟩ ↦ ⟨_, ⟨w, hw, rfl⟩, by rw [← hu, map_smul]⟩,
      fun ⟨_, ⟨w, hw, rfl⟩, hu⟩ ↦ ⟨σ • w, ⟨w, hw, rfl⟩, by rw [← hu, map_smul]⟩⟩
  have h0 := Measure.setIntegral_comp_smul_of_pos (μ := (volume : Measure (ESum n)))
    (fun u ↦ g (prodEquiv n u)) ((prodEquiv n).symm '' BBall n β) hσ
  rw [finrank_euclideanSpace, Fintype.card_sum, Fintype.card_fin, ← two_mul,
    ← himg_smul, smul_eq_mul] at h0
  rw [setIntegral_sumEquivProd_symm, ← h0, setIntegral_sumEquivProd_symm]; congr 1

/-- Nonasymptotic second-order Laplace method estimate: for $\bar{h} \in C^3(V)$ with
$\nabla\bar{h}(0) = 0$ and $f \in C^2(V \times V) \cap L^1(V \times V)$ with $f(0, 0) = 0$ and
$\nabla f(0, 0) = (q, -q)$ on an open neighborhood $V \supseteq B_r(0) \subseteq \mathbb{R}^n$
satisfying third-order remainder bounds, local quadratic growth, and outside separation, every
$\sigma \in (0, 1)$ with $\sqrt{2}\,\sigma\lvert\log\sigma\rvert \le \eta$ and
$2\sqrt{2}\,C\sigma\lvert\log\sigma\rvert^3 \le \log 2$ satisfies
$\lvert e^{(2\bar{h}(0))/\sigma^2}\frac{\det\bar{\Sigma}}{Z_\sigma^{(2n)}}
\int_{V \times V} f(z) e^{-(\bar{h}(z_1) + \bar{h}(z_2))/\sigma^2}\,\mathrm{d}z -
\sigma^2 A_2(f, \bar{h})\rvert \le E_2(\sigma)$. -/
theorem laplaceSecondOrder_nonasymptotic {n : ℕ} {V : Set (EuclideanSpace ℝ (Fin n))}
    (hV_open : IsOpen V) {r : ℝ} (hr : 0 < r)
    (hball_sub : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r ⊆ V)
    {hBar : EuclideanSpace ℝ (Fin n) → ℝ}
    {f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ}
    (hhBar : ContDiffOn ℝ 3 hBar V) (hf : ContDiffOn ℝ 2 f (V ×ˢ V))
    (hf_int : IntegrableOn f (V ×ˢ V)) (hf0 : f (0, 0) = 0)
    (hgrad_h : ∇ hBar 0 = 0)
    {q : EuclideanSpace ℝ (Fin n)}
    (hgrad_f : ∀ w : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n),
      fderiv ℝ f (0, 0) w = ⟪q, w.1⟫ - ⟪q, w.2⟫)
    {η C c Δ lamMin : ℝ} (hη : 0 < η) (hηr : η ≤ r)
    (hC : 0 < C) (hc : 0 < c) (hΔ : 0 < Δ) (hlamMin : 0 < lamMin)
    (hlam : ∀ w : EuclideanSpace ℝ (Fin n),
      lamMin * ‖w‖ ^ 2 ≤ ⟪w, (hessianMatrix hBar 0).toEuclideanLin w⟫)
    (hrem_f : ∀ z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n),
      Real.sqrt (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2) < η →
      |laplaceSecondRemainder f z| ≤ C * (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2) ^ ((3 : ℝ) / 2))
    (hrem_h : ∀ z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) η,
      |laplaceSecondRemainder hBar z| ≤ C * ‖z‖ ^ 3)
    (hquad : ∀ z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) η, c * ‖z‖ ^ 2 ≤ hBar z - hBar 0)
    (hsep : ∀ z ∈ V \ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) η, Δ ≤ hBar z - hBar 0)
    {σ : ℝ} (hσ : σ ∈ Ioo (0 : ℝ) 1)
    (hσα : Real.sqrt 2 * (σ * |Real.log σ|) ≤ η)
    (hσC : 2 * Real.sqrt 2 * C * σ * |Real.log σ| ^ 3 ≤ Real.log 2) :
    |Real.exp ((hBar 0 + hBar 0) / σ ^ 2) *
        ((hessianMatrix hBar 0).det / gaussianNormConst (2 * n) σ) *
        (∫ z in V ×ˢ V, f z * Real.exp (-(hBar z.1 + hBar z.2) / σ ^ 2)) -
      σ ^ 2 * laplaceSecondOrderCoeff f hBar| ≤
      laplaceSecondOrderError n (hessianMatrix hBar 0).det r c Δ C lamMin
        (whitenedProdHessianNorm f hBar) (∫ z in V ×ˢ V, ‖f z‖) σ := by
  set Sbar := hessianMatrix hBar 0; have hσ_pos : 0 < σ := hσ.1
  have hh2 : ContDiffAt ℝ 2 hBar 0 := (hhBar.of_le (by norm_num : (2 : ℕ∞ω) ≤ 3)).contDiffAt
    (hV_open.mem_nhds (hball_sub (Metric.mem_ball_self hr)))
  have hSbar : Sbar.PosDef :=
    (posDef_hessianMatrix_of_quadraticGrowth hh2 hgrad_h hη hC.le hc hrem_h hquad).2
  set β : ℝ := |Real.log σ|; set α : ℝ := σ * β
  have hβ_pos : 0 < β := abs_pos.mpr (Real.log_neg hσ.1 hσ.2).ne
  have hσα_le_η : α ≤ η := (le_mul_of_one_le_left (mul_nonneg hσ_pos.le hβ_pos.le)
    ((Real.le_sqrt zero_le_one zero_le_two).mpr (by norm_num))).trans hσα
  have hmin_r : min (r / σ) β = β :=
    min_eq_right ((le_div_iff₀ hσ_pos).mpr (by linarith [hσα_le_η.trans hηr]))
  have hr_sub := (Metric.ball_subset_ball (hσα_le_η.trans hηr)).trans hball_sub
  have hBB_sub_VV : BBall n α ⊆ V ×ˢ V := Set.prod_mono hr_sub hr_sub
  have hpull : Real.exp ((hBar 0 + hBar 0) / σ ^ 2) *
        (∫ z in V ×ˢ V, f z * Real.exp (-(hBar z.1 + hBar z.2) / σ ^ 2)) =
      ∫ z in V ×ˢ V, f z * prodExp hBar σ z := by
    rw [← integral_const_mul]; refine setIntegral_congr_fun (hV_open.prod hV_open).measurableSet
      fun z _ ↦ by dsimp only [prodExp]; rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
  have hint_VV : IntegrableOn (fun z : E2 n ↦ f z * prodExp hBar σ z) (V ×ˢ V) := by
    have hh_cont : ContinuousOn (fun z : E2 n ↦ prodExp hBar σ z) (V ×ˢ V) :=
      Real.continuous_exp.comp_continuousOn ((((hhBar.continuousOn.comp
        (continuous_fst.continuousOn (s := V ×ˢ V)) fun _ hz ↦ hz.1).add (hhBar.continuousOn.comp
          (continuous_snd.continuousOn (s := V ×ˢ V)) fun _ hz ↦ hz.2)).sub
        continuousOn_const).neg.div_const (σ ^ 2))
    refine hf_int.norm.mono' (hf_int.aestronglyMeasurable.mul
      (hh_cont.aestronglyMeasurable (hV_open.prod hV_open).measurableSet))
      (ae_restrict_of_forall_mem (hV_open.prod hV_open).measurableSet fun z hz ↦ ?_)
    have hnn := fun u hu ↦ sub_zero_nonneg_of_mem hc.le hΔ.le hquad hsep (u := u) hu
    rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact mul_le_of_le_one_right (norm_nonneg (f z)) (Real.exp_le_one_iff.mpr
      (div_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr (by linarith [hnn z.1 hz.1, hnn z.2 hz.2])) (sq_nonneg σ)))
  have hsplit_int : (∫ z in V ×ˢ V, f z * prodExp hBar σ z) =
      (∫ z in (V ×ˢ V) \ BBall n α, f z * prodExp hBar σ z) +
        ∫ z in BBall n α, f z * prodExp hBar σ z := by
    rw [← setIntegral_union disjoint_sdiff_left (measurableSet_ball.prod measurableSet_ball)
      (hint_VV.mono_set sdiff_subset) (hint_VV.mono_set hBB_sub_VV),
      sdiff_union_of_subset hBB_sub_VV]
  have houter := laplaceSecondOrder_outer_bound hV_open hf_int hint_VV hc hΔ hσ hquad hsep
  set K₂ : ℝ := Sbar.det * (2 * Real.pi) ^ (-(n : ℝ))
  have hZ_scale : Sbar.det / gaussianNormConst (2 * n) σ = K₂ * (σ ^ (2 * n))⁻¹ := by
    rw [gaussianNormConst_eq_pow_mul (2 * n) hσ_pos,
      show (((2 * n : ℕ) : ℝ) / 2) = (n : ℝ) by push_cast; ring,
      div_eq_mul_inv, mul_inv, ← Real.rpow_neg (by positivity)]; dsimp only [K₂]; ring
  obtain ⟨hsw_V_prod, hexp_chi_le, hchi_f_le, hh_decomp⟩ := laplaceSecondOrder_scaled_bounds
    hV_open hr hball_sub hhBar hgrad_h hηr hC hrem_f hrem_h hσ hσα hσC
  have hinner_bound := laplaceSecondOrder_inner_bound hhBar hf hf0 hgrad_f hSbar hlamMin hσ_pos
    hβ_pos (by positivity) (by positivity) hlam hsw_V_prod hexp_chi_le hchi_f_le hh_decomp
  have htotal : Real.exp ((hBar 0 + hBar 0) / σ ^ 2) *
        (Sbar.det / gaussianNormConst (2 * n) σ) *
        (∫ z in V ×ˢ V, f z * Real.exp (-(hBar z.1 + hBar z.2) / σ ^ 2)) -
      σ ^ 2 * laplaceSecondOrderCoeff f hBar =
      (Sbar.det / gaussianNormConst (2 * n) σ) *
          (∫ z in (V ×ˢ V) \ BBall n α, f z * prodExp hBar σ z) +
        (K₂ * (∫ w in BBall n β, f (σ • w) * prodExp hBar σ (σ • w)) -
          σ ^ 2 * laplaceSecondOrderCoeff f hBar) := by
    rw [mul_assoc, mul_left_comm (Real.exp _) (Sbar.det / _), hpull, hsplit_int, mul_add]
    conv_lhs => arg 1; arg 2; rw [hZ_scale, mul_assoc, setIntegral_prod_ball_smul hσ_pos]
    ring
  rw [htotal, laplaceSecondOrderError_def, hmin_r]
  have hZ_nn : 0 ≤ Sbar.det / gaussianNormConst (2 * n) σ :=
    div_nonneg hSbar.det_pos.le (gaussianNormConst_pos (2 * n) hσ_pos.ne').le
  dsimp only [K₂, β] at hinner_bound
  have houter' := (abs_mul _ _).trans_le ((mul_le_mul_of_nonneg_left houter
    (abs_nonneg _)).trans_eq (by rw [abs_of_nonneg hZ_nn]))
  exact ((abs_add_le _ _).trans (add_le_add houter' hinner_bound)).trans_eq (by ring)

/-- Specialization of `laplaceSecondOrder_nonasymptotic` to
$\sigma \in (0, \bar{\sigma}_2(\eta, C))$ and
$\lambda_{\min} = \mathrm{minEigenvalue}(\nabla^2\bar{h}(0))$ in dimension $n \ge 1$. -/
theorem laplaceSecondOrder_minEig {n : ℕ} (hn : 1 ≤ n) {V : Set (EuclideanSpace ℝ (Fin n))}
    (hV_open : IsOpen V) {r : ℝ} (hr : 0 < r)
    (hball_sub : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r ⊆ V)
    {hBar : EuclideanSpace ℝ (Fin n) → ℝ}
    {f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ}
    (hhBar : ContDiffOn ℝ 3 hBar V) (hf : ContDiffOn ℝ 2 f (V ×ˢ V))
    (hf_int : IntegrableOn f (V ×ˢ V)) (hf0 : f (0, 0) = 0)
    (hgrad_h : ∇ hBar 0 = 0)
    {q : EuclideanSpace ℝ (Fin n)}
    (hgrad_f : ∀ w : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n),
      fderiv ℝ f (0, 0) w = ⟪q, w.1⟫ - ⟪q, w.2⟫)
    {η C c Δ : ℝ} (hη : 0 < η) (hηr : η ≤ r)
    (hC : 0 < C) (hc : 0 < c) (hΔ : 0 < Δ)
    (hrem_f : ∀ z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n),
      Real.sqrt (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2) < η →
      |laplaceSecondRemainder f z| ≤ C * (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2) ^ ((3 : ℝ) / 2))
    (hrem_h : ∀ z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) η,
      |laplaceSecondRemainder hBar z| ≤ C * ‖z‖ ^ 3)
    (hquad : ∀ z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) η, c * ‖z‖ ^ 2 ≤ hBar z - hBar 0)
    (hsep : ∀ z ∈ V \ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) η, Δ ≤ hBar z - hBar 0)
    {σ : ℝ} (hσ : σ ∈ Ioo 0 (laplaceSecondSigmaBar η C)) :
    have hh2 : ContDiffAt ℝ 2 hBar 0 :=
      (hhBar.of_le (by norm_num : (2 : ℕ∞ω) ≤ 3)).contDiffAt
        (hV_open.mem_nhds (hball_sub (Metric.mem_ball_self hr)))
    |Real.exp ((hBar 0 + hBar 0) / σ ^ 2) *
        ((hessianMatrix hBar 0).det / gaussianNormConst (2 * n) σ) *
        (∫ z in V ×ˢ V, f z * Real.exp (-(hBar z.1 + hBar z.2) / σ ^ 2)) -
      σ ^ 2 * laplaceSecondOrderCoeff f hBar| ≤
      laplaceSecondOrderError n (hessianMatrix hBar 0).det r c Δ C
        (minEigenvalue hn (isHermitian_hessianMatrix hh2))
        (whitenedProdHessianNorm f hBar) (∫ z in V ×ˢ V, ‖f z‖) σ := by
  intro hh2
  have hSbar := (posDef_hessianMatrix_of_quadraticGrowth hh2 hgrad_h hη hC.le hc hrem_h hquad).2
  obtain ⟨hσ01, hσα, hσC⟩ := mem_Ioo_laplaceSecondSigmaBar hη hC hσ
  exact laplaceSecondOrder_nonasymptotic hV_open hr hball_sub hhBar hf hf_int hf0 hgrad_h
    hgrad_f hη hηr hC hc hΔ (minEigenvalue_pos_of_posDef hn hSbar)
    (minEigenvalue_mul_norm_sq_le hn (isHermitian_hessianMatrix hh2))
    hrem_f hrem_h hquad hsep hσ01 hσα hσC

/-- Asymptotic order $E_2(\sigma) / \sigma^2 = O(\sigma\lvert\log\sigma\rvert^3)$ as
$\sigma \to 0^+$. -/
theorem laplaceSecondOrderError_div_sq_isBigO (n : ℕ)
    (detSbar r c Δ C lamMin normMH normF1 : ℝ)
    (hr : 0 < r) (hc : 0 < c) (hΔ : 0 < Δ) (hlamMin : 0 < lamMin) :
    (fun σ : ℝ ↦ laplaceSecondOrderError n detSbar r c Δ C lamMin normMH normF1 σ / σ ^ 2)
      =O[𝓝[>] (0 : ℝ)] (fun σ : ℝ ↦ σ * |Real.log σ| ^ 3) := by
  have h1 : (fun σ : ℝ ↦ (detSbar / gaussianNormConst (2 * n) σ) *
      Real.exp (-min (c * Real.log σ ^ 2) (Δ / σ ^ 2)) * normF1 / σ ^ 2) =O[𝓝[>] (0 : ℝ)]
      (fun σ : ℝ ↦ σ * |Real.log σ| ^ 3) :=
    ((inv_pow_mul_exp_neg_min_isBigO (2 * n + 2) hc hΔ).const_mul_left
      (detSbar * ((2 * Real.pi) ^ (n : ℝ))⁻¹ * normF1)).congr'
      (by filter_upwards [self_mem_nhdsWithin] with σ hσ
          rw [gaussianNormConst_eq_pow_mul (2 * n) (mem_Ioi.mp hσ),
            show (((2 * n : ℕ) : ℝ) / 2) = (n : ℝ) by push_cast; ring, pow_add]; field_simp)
      EventuallyEq.rfl
  have hsub1 : (fun σ : ℝ ↦ σ ^ 1) =O[𝓝[>] (0 : ℝ)] (fun σ : ℝ ↦ σ * |Real.log σ| ^ 3) := by
    refine Asymptotics.IsBigO.of_bound 1 ?_
    filter_upwards [Ioo_mem_nhdsGT (Real.exp_pos (-1))] with σ hσ
    have hlog : Real.log σ < -1 := by simpa using Real.log_lt_log hσ.1 hσ.2
    rw [pow_one, Real.norm_of_nonneg hσ.1.le, one_mul,
      Real.norm_of_nonneg (mul_nonneg hσ.1.le (pow_nonneg (abs_nonneg _) 3))]
    exact le_mul_of_one_le_right hσ.1.le
      (by rw [abs_of_neg (by linarith)]; exact one_le_pow₀ (by linarith))
  have hmin_ev : ∀ᶠ σ : ℝ in 𝓝[>] (0 : ℝ), min (r / σ) |Real.log σ| = |Real.log σ| := by
    filter_upwards [Ioo_mem_nhdsGT (lt_min (by norm_num : (0 : ℝ) < 1 / 2)
      (sq_pos_of_pos (half_pos hr)))] with σ hσ
    have hσ1 : σ < 1 := (hσ.2.trans_le (min_le_left _ _)).trans (by norm_num)
    have hle : σ * |Real.log σ| ≤ r := (mul_abs_log_le_two_sqrt hσ.1 hσ1).trans
      ((mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hσ.2.le.trans (min_le_right _ _)))
        zero_le_two).trans_eq (by rw [Real.sqrt_sq (half_pos hr).le]; ring))
    exact min_eq_right ((le_div_iff₀ hσ.1).mpr (by linarith))
  have hg2 : (fun σ : ℝ ↦ gaussianTailG2 n (Real.sqrt lamMin * min (r / σ) |Real.log σ|))
      =O[𝓝[>] (0 : ℝ)] (fun σ : ℝ ↦ σ * |Real.log σ| ^ 3) :=
    ((gaussianTailG2_mul_abs_log_isBigO n
      (Real.sqrt_pos.mpr hlamMin) 1).trans hsub1).congr'
      (hmin_ev.mono fun σ hσ ↦ by dsimp only; rw [hσ]) EventuallyEq.rfl
  have hg0 : (fun σ : ℝ ↦ gaussianTailG0 n (Real.sqrt lamMin * min (r / σ) |Real.log σ|))
      =O[𝓝[>] (0 : ℝ)] (fun σ : ℝ ↦ σ * |Real.log σ| ^ 3) :=
    ((gaussianTailG0_mul_abs_log_isBigO n
      (Real.sqrt_pos.mpr hlamMin) 1).trans hsub1).congr'
      (hmin_ev.mono fun σ hσ ↦ by dsimp only; rw [hσ]) EventuallyEq.rfl
  have h2a : (fun σ : ℝ ↦ 4 * Real.sqrt 2 * (n : ℝ) * C * σ * |Real.log σ| ^ 3) =O[𝓝[>] (0 : ℝ)]
      (fun σ : ℝ ↦ σ * |Real.log σ| ^ 3) := by
    simpa [mul_assoc] using (Asymptotics.isBigO_refl (fun σ : ℝ ↦ σ * |Real.log σ| ^ 3)
      (𝓝[>] 0)).const_mul_left (4 * Real.sqrt 2 * (n : ℝ) * C)
  have h3 : (fun σ : ℝ ↦ 2 * Real.sqrt 2 * C * σ * |Real.log σ| ^ 3 *
      (1 + 4 * Real.sqrt 2 * C * σ * |Real.log σ| ^ 3)) =O[𝓝[>] (0 : ℝ)]
      (fun σ : ℝ ↦ σ * |Real.log σ| ^ 3) := by
    refine Asymptotics.IsBigO.of_bound
      (2 * Real.sqrt 2 * |C| * (1 + 4 * Real.sqrt 2 * |C| * 64)) ?_
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with σ hσ
    have hnn : 0 ≤ σ * |Real.log σ| ^ 3 := mul_nonneg hσ.1.le (pow_nonneg (abs_nonneg _) 3)
    have hcube : σ * |Real.log σ| ^ 3 ≤ 64 := (mul_abs_log_cube_le_rpow_quarter hσ.1 hσ.2).trans
      (by linarith [Real.rpow_le_one hσ.1.le hσ.2.le (by positivity : (0 : ℝ) ≤ 1 / 4)])
    have habs : ∀ a : ℝ, 0 ≤ a → |a * Real.sqrt 2 * C * σ * |Real.log σ| ^ 3| =
        a * Real.sqrt 2 * |C| * (σ * |Real.log σ| ^ 3) := fun a ha ↦ by
      simp only [abs_mul, abs_of_nonneg ha, abs_of_nonneg (Real.sqrt_nonneg 2),
        abs_of_pos hσ.1, abs_pow, abs_abs]; ring
    have htri : |1 + 4 * Real.sqrt 2 * C * σ * |Real.log σ| ^ 3| ≤
        1 + 4 * Real.sqrt 2 * |C| * 64 :=
      (abs_add_le 1 _).trans (by rw [abs_one, habs 4 (by norm_num)]; gcongr)
    rw [Real.norm_eq_abs, Real.norm_of_nonneg hnn, abs_mul, habs 2 zero_le_two]
    exact (mul_le_mul_of_nonneg_left htri (by positivity)).trans_eq (by ring)
  have h2 := ((h2a.add (hg2.add (hg0.const_mul_left (n : ℝ)))).const_mul_left normMH).add h3
  refine (h1.add h2).congr' ?_ EventuallyEq.rfl
  filter_upwards [self_mem_nhdsWithin] with σ hσ
  rw [laplaceSecondOrderError_def, add_div,
    mul_div_cancel_left₀ _ (sq_pos_of_pos (mem_Ioi.mp hσ)).ne']; ring

/-- Asymptotic order $E_2(\sigma) = O(\sigma^3\lvert\log\sigma\rvert^3)$ as $\sigma \to 0^+$. -/
theorem laplaceSecondOrderError_isBigO (n : ℕ)
    (detSbar r c Δ C lamMin normMH normF1 : ℝ)
    (hr : 0 < r) (hc : 0 < c) (hΔ : 0 < Δ) (hlamMin : 0 < lamMin) :
    laplaceSecondOrderError n detSbar r c Δ C lamMin normMH normF1 =O[𝓝[>] (0 : ℝ)]
      (fun σ : ℝ ↦ σ ^ 3 * |Real.log σ| ^ 3) :=
  ((Asymptotics.isBigO_refl (fun σ : ℝ ↦ σ ^ 2) (𝓝[>] 0)).mul
    (laplaceSecondOrderError_div_sq_isBigO n detSbar r c Δ C lamMin normMH normF1
      hr hc hΔ hlamMin)).congr'
    (by filter_upwards [self_mem_nhdsWithin] with σ hσ
        rw [mul_div_cancel₀ _ (sq_pos_of_pos (mem_Ioi.mp hσ)).ne'])
    (Eventually.of_forall fun σ ↦ by ring)

/-! ### 4. Source Discrepancy Witness -/

/-- Counterexample ($n = 1$, $R = 2$) showing that the complement-square Gaussian integral over
$\mathbb{R}^2 \setminus (B_2(0) \times B_2(0))$ strictly exceeds $2\,\mathrm{G}_2(2)$ by the
missing cross-term $(1 - \mathrm{G}_2(2))\,\mathrm{G}_0(2) > 0$, accounting for the
$n\,\mathrm{G}_0(R)$ term in `laplaceSecondOrderError`. -/
theorem erratum_laplaceSecondOrder_crossTerm :
    let equiv := EuclideanSpace.sumEquivProd (𝕜 := ℝ) (ι := Fin 1) (κ := Fin 1)
    let R : ℝ := 2
    2 * gaussianTailG2 1 R <
      (2 * Real.pi) ^ (-(1 : ℝ)) *
        ∫ u in (equiv.symm '' (Metric.ball 0 R ×ˢ Metric.ball 0 R))ᶜ,
          ‖u‖ ^ 2 * Real.exp (-‖u‖ ^ 2 / 2) := by
  intro equiv R
  have hlow := (stdGaussian_norm_sq_compl_prod_bounds 1 R).1
  simp only [Nat.cast_one] at hlow
  have hG2_lt : gaussianTailG2 1 R < 1 := by
    have hle := gaussianTailG2_le (n := 1) (R := R) le_rfl (by norm_num [R])
    rw [Nat.cast_one, show (2 : ℝ) ^ (2 - (1 : ℝ) / 2) = 2 * Real.sqrt 2 by
      rw [show (2 : ℝ) - 1 / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add zero_lt_two,
        Real.rpow_one, ← Real.sqrt_eq_rpow], Real.Gamma_one_half_eq,
      show Real.exp (-(1 / 4 : ℝ) * R ^ 2) = (Real.exp 1)⁻¹ by
        rw [show -(1 / 4 : ℝ) * R ^ 2 = -1 by norm_num [R], Real.exp_neg], mul_div_assoc] at hle
    have hsqrt2 : Real.sqrt 2 / Real.sqrt Real.pi ≤ 1 :=
      div_le_one_of_le₀ (Real.sqrt_le_sqrt Real.two_le_pi) (Real.sqrt_nonneg _)
    have hexp_inv : (Real.exp 1)⁻¹ < 1 / 2 := by
      rw [one_div]; exact inv_strictAnti₀ zero_lt_two Real.exp_one_gt_two
    nlinarith [inv_pos.mpr (Real.exp_pos 1)]
  have hG0_pos : 0 < gaussianTailG0 1 R := by
    rw [gaussianTailG0_def]; refine mul_pos (Real.rpow_pos_of_pos (by positivity) _) ?_
    let c₀ : E 1 := (3 : ℝ) • EuclideanSpace.single 0 1
    have hc₀_norm : ‖c₀‖ = 3 := by simp [c₀, norm_smul]
    have hsub : Metric.ball c₀ (1 / 2 : ℝ) ⊆ (Metric.ball (0 : E 1) R)ᶜ := fun x hx ↦ by
      rw [Set.mem_compl_iff, mem_ball_zero_iff, not_lt]
      have htri : ‖c₀‖ ≤ ‖x‖ + ‖x - c₀‖ := by
        simpa [add_sub_cancel, norm_sub_rev] using norm_add_le x (c₀ - x)
      linarith [mem_ball_iff_norm.mp hx]
    have hvol_pos : 0 < volume.real (Metric.ball c₀ (1 / 2 : ℝ)) :=
      ENNReal.toReal_pos (Metric.measure_ball_pos volume c₀ (by norm_num)).ne'
        Metric.isBounded_ball.measure_lt_top.ne
    have hlow_ball : Real.exp (-8 : ℝ) * volume.real (Metric.ball c₀ (1 / 2 : ℝ)) ≤
        ∫ u in Metric.ball c₀ (1 / 2 : ℝ), Real.exp (-‖u‖ ^ 2 / 2) := by
      rw [mul_comm, ← smul_eq_mul, ← setIntegral_const]
      refine setIntegral_mono_on (integrableOn_const Metric.isBounded_ball.measure_lt_top.ne)
        (integrable_exp_neg_norm_sq_div_two (ι := Fin 1)).integrableOn
        measurableSet_ball fun u hu ↦ ?_
      have hu4 : ‖u‖ ≤ 4 := by
        have := norm_add_le (u - c₀) c₀; rw [sub_add_cancel] at this
        linarith [mem_ball_iff_norm.mp hu]
      exact Real.exp_le_exp.mpr (by nlinarith [norm_nonneg u])
    have hle_set := setIntegral_mono_set
      (integrable_exp_neg_norm_sq_div_two (ι := Fin 1)).integrableOn
      (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le) (Eventually.of_forall fun _ hu ↦ hsub hu)
    exact (mul_pos (Real.exp_pos (-8)) hvol_pos).trans_le (hlow_ball.trans hle_set)
  dsimp only [equiv, R, stdWt] at *; nlinarith

end

end Papers.arxiv_2509_23357

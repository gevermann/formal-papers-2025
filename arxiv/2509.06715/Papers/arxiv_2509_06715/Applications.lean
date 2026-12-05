module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Debraj Banerjee, Kunal Narayan Chaudhury,
   "On the Schur Stability of Some Image Reconstruction Operators", arXiv:2509.06715v1,
   https://arxiv.org/abs/2509.06715v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convex.DoublyStochasticMatrix
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.Circulant
public import Mathlib.LinearAlgebra.Matrix.IsDiag
public import Papers.arxiv_2509_06715.Defs

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Papers.arxiv_2509_06715.EigenvaluePerturbation
import Papers.arxiv_2509_06715.Inpainting

/-!
# Plug-and-Play Image Reconstruction Applications (`arXiv:2509.06715`, Section 2)

This module formalizes Section 2 of Banerjee and Chaudhury (`arXiv:2509.06715`) under standard
Lean axioms:

* Quadratic regression loss `quadraticLoss`, its gradient `gradQuadraticLoss`, and rigorous
  differentiability proofs `hasGradientAt_quadraticLoss` (on `EuclideanSpace ℝ ι`) and
  `hasFDerivAt_quadraticLoss` (on `ι → ℝ`).
* Plug-and-play proximal gradient iteration `pnpStep` / `pnpIter`, its affine form
  `pnpStep_eq_opP_mulVec_add`, and global convergence `affineIter_tendsto_of_isSchurStable`
  directly from `Matrix.IsSchurStable`.
* Row-normalized kernel denoisers `rowNormalize`
  (`rowNormalize_mem_rowStochastic_and_isPrimitive`).
* Canonical imaging forward operators: `IsInpaintingMatrix`, circulant-based
  `IsDeblurringMatrix` (proving `circulant_rowStochastic_mem_doublyStochastic`),
  `subsamplingMatrix` and `IsSuperresolutionMatrix`, `IsImagingForwardMatrix`, and properties of
  `B = Aᵀ * A` (`inpainting_ata_props`, `deblurring_ata_props`, `superresolution_ata_props`).
* Convergence guarantees: Corollary 2.1 (`pnpIter_tendsto_of_kernelDenoiser`), Corollary 2.2
  (`pnpIter_tendsto_of_inpainting`), and Remark 2.4
  (`pnpIter_tendsto_of_deblurring_of_conjecture`) conditional on `SchurStabilityConjecture`
  without any extra doubly-stochastic assumption.
-/

namespace Papers.arxiv_2509_06715

open Matrix Complex Filter Topology
open scoped RealInnerProductSpace

universe u

public section

/-! ### Quadratic Loss, Gradient, and Plug-and-Play Iteration -/

section QuadraticLossAndPnP

/-- Quadratic regression loss `J(x) = (1 / 2) ‖A x - b‖₂²` (`eq:loss`, `arXiv:2509.06715`). -/
noncomputable def quadraticLoss {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : Matrix κ ι ℝ) (b : κ → ℝ) (x : ι → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ i, ((A *ᵥ x - b) i) ^ 2

lemma quadraticLoss_def {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : Matrix κ ι ℝ) (b : κ → ℝ) (x : ι → ℝ) :
    quadraticLoss A b x = (1 / 2 : ℝ) * ∑ i, ((A *ᵥ x - b) i) ^ 2 := by
  rw [quadraticLoss]

lemma quadraticLoss_eq_half_norm_sq {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : Matrix κ ι ℝ) (b : κ → ℝ) (x : ι → ℝ) :
    quadraticLoss A b x = (1 / 2 : ℝ) * ‖WithLp.toLp 2 (A *ᵥ x - b)‖ ^ 2 := by
  rw [quadraticLoss_def, PiLp.norm_sq_eq_of_L2]
  simp [Real.norm_eq_abs, sq_abs]

/-- Gradient `∇J(x) = Aᵀ (A x - b)` of the quadratic objective `quadraticLoss`. -/
def gradQuadraticLoss {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : Matrix κ ι ℝ) (b : κ → ℝ) (x : ι → ℝ) : ι → ℝ :=
  Aᵀ *ᵥ (A *ᵥ x - b)

lemma gradQuadraticLoss_def {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : Matrix κ ι ℝ) (b : κ → ℝ) (x : ι → ℝ) :
    gradQuadraticLoss A b x = Aᵀ *ᵥ (A *ᵥ x - b) := by
  rw [gradQuadraticLoss]

private noncomputable def mulVecEuclideanCLM {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : Matrix κ ι ℝ) : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ κ :=
  ((WithLp.linearEquiv 2 ℝ (κ → ℝ)).symm.toLinearMap.comp
    (A.mulVecLin.comp (WithLp.linearEquiv 2 ℝ (ι → ℝ)).toLinearMap)).toContinuousLinearMap

/-- The quadratic objective `x ↦ (1 / 2) ‖A x - b‖₂²` has genuine Euclidean gradient
`Aᵀ (A x - b)` on `EuclideanSpace ℝ ι` (`eq:GD`, `arXiv:2509.06715`). -/
theorem hasGradientAt_quadraticLoss {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : Matrix κ ι ℝ) (b : κ → ℝ) (x : EuclideanSpace ℝ ι) :
    HasGradientAt (fun y : EuclideanSpace ℝ ι ↦ quadraticLoss A b y.ofLp)
      (WithLp.toLp 2 (gradQuadraticLoss A b x.ofLp)) x := by
  let L : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ κ := mulVecEuclideanCLM A
  let f : EuclideanSpace ℝ ι → EuclideanSpace ℝ κ := fun y ↦ L y - WithLp.toLp 2 b
  have hf : HasFDerivAt f L x := by
    simpa [f, sub_eq_add_neg] using L.hasFDerivAt.add_const (-WithLp.toLp 2 b)
  have hnorm : HasFDerivAt (fun y ↦ (1 / 2 : ℝ) * ‖f y‖ ^ 2)
      ((1 / 2 : ℝ) • (2 • (innerSL ℝ (f x)).comp L)) x :=
    hf.norm_sq.const_mul (1 / 2 : ℝ)
  have hfun : (fun y : EuclideanSpace ℝ ι ↦ (1 / 2 : ℝ) * ‖f y‖ ^ 2) =
      fun y : EuclideanSpace ℝ ι ↦ quadraticLoss A b y.ofLp := by
    ext y
    have hfy : f y = WithLp.toLp 2 (A *ᵥ y.ofLp - b) := rfl
    rw [hfy, ← quadraticLoss_eq_half_norm_sq]
  have hderiv : ((1 / 2 : ℝ) • (2 • (innerSL ℝ (f x)).comp L)) =
      InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι)
        (WithLp.toLp 2 (gradQuadraticLoss A b x.ofLp)) := by
    ext h
    have hsmul : ((1 / 2 : ℝ) • (2 • (innerSL ℝ (f x)).comp L)) h = ⟪f x, L h⟫ := by
      simp
    rw [hsmul, InnerProductSpace.toDual_apply_apply]
    have h1 : ⟪f x, L h⟫ = (A *ᵥ x.ofLp - b) ⬝ᵥ (A *ᵥ h.ofLp) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      have hfx : (f x).ofLp = A *ᵥ x.ofLp - b := rfl
      have hLh : (L h).ofLp = A *ᵥ h.ofLp := rfl
      rw [hfx, hLh, star_trivial, dotProduct_comm]
    have h2 : ⟪WithLp.toLp 2 (gradQuadraticLoss A b x.ofLp), h⟫ =
        gradQuadraticLoss A b x.ofLp ⬝ᵥ h.ofLp := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp [star_trivial, dotProduct_comm]
    rw [h1, h2, gradQuadraticLoss_def, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
  rw [hfun, hderiv] at hnorm
  exact hasGradientAt_iff_hasFDerivAt.mpr hnorm

/-- The quadratic objective `x ↦ (1 / 2) ‖A x - b‖₂²` has Fréchet derivative
`h ↦ gradQuadraticLoss A b x ⬝ᵥ h` on `ι → ℝ`. -/
theorem hasFDerivAt_quadraticLoss {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : Matrix κ ι ℝ) (b : κ → ℝ) (x : ι → ℝ) :
    HasFDerivAt (quadraticLoss A b)
      ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι)
        (WithLp.toLp 2 (gradQuadraticLoss A b x))).comp
        (EuclideanSpace.equiv ι ℝ).symm.toContinuousLinearMap) x := by
  let φ : (ι → ℝ) →L[ℝ] EuclideanSpace ℝ ι :=
    (EuclideanSpace.equiv ι ℝ).symm.toContinuousLinearMap
  have hgrad := (hasGradientAt_quadraticLoss A b (φ x)).hasFDerivAt
  have hcomp := hgrad.comp x φ.hasFDerivAt
  have hfun :
      (fun y : EuclideanSpace ℝ ι ↦ quadraticLoss A b y.ofLp) ∘ φ = quadraticLoss A b := rfl
  have hx : (φ x).ofLp = x := rfl
  simpa only [hfun, hx] using hcomp

/-- Evaluation of the Fréchet derivative of `quadraticLoss A b` as
`gradQuadraticLoss A b x ⬝ᵥ h`. -/
lemma fderiv_quadraticLoss_apply {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : Matrix κ ι ℝ) (b : κ → ℝ) (x h : ι → ℝ) :
    fderiv ℝ (quadraticLoss A b) x h = gradQuadraticLoss A b x ⬝ᵥ h := by
  rw [(hasFDerivAt_quadraticLoss A b x).fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_eq_star_dotProduct]
  change (WithLp.toLp 2 h).ofLp ⬝ᵥ star (WithLp.toLp 2 (gradQuadraticLoss A b x)).ofLp = _
  simp [star_trivial, dotProduct_comm]

/-- One step `x ↦ W (x - t ∇J(x))` of the plug-and-play proximal gradient iteration (`eq:PnP`). -/
noncomputable def pnpStep {ι κ : Type*} [Fintype ι] [Fintype κ]
    (W : Matrix ι ι ℝ) (A : Matrix κ ι ℝ) (b : κ → ℝ) (t : ℝ) (x : ι → ℝ) : ι → ℝ :=
  W *ᵥ (x - t • gradQuadraticLoss A b x)

lemma pnpStep_def {ι κ : Type*} [Fintype ι] [Fintype κ]
    (W : Matrix ι ι ℝ) (A : Matrix κ ι ℝ) (b : κ → ℝ) (t : ℝ) (x : ι → ℝ) :
    pnpStep W A b t x = W *ᵥ (x - t • gradQuadraticLoss A b x) := by
  rw [pnpStep]

/-- The plug-and-play proximal gradient sequence `x^{(k)}` generated from `x₀` (`eq:PnP`). -/
noncomputable def pnpIter {ι κ : Type*} [Fintype ι] [Fintype κ]
    (W : Matrix ι ι ℝ) (A : Matrix κ ι ℝ) (b : κ → ℝ) (t : ℝ) (x₀ : ι → ℝ) : ℕ → ι → ℝ :=
  fun k ↦ (fun x ↦ pnpStep W A b t x)^[k] x₀

lemma pnpIter_def {ι κ : Type*} [Fintype ι] [Fintype κ]
    (W : Matrix ι ι ℝ) (A : Matrix κ ι ℝ) (b : κ → ℝ) (t : ℝ) (x₀ : ι → ℝ) (k : ℕ) :
    pnpIter W A b t x₀ k = (fun x ↦ pnpStep W A b t x)^[k] x₀ := by
  rw [pnpIter]

/-- Algebraic affine form `W (x - t ∇J(x)) = P(t) x + t W Aᵀ b` in `eq:PnP`. -/
lemma pnpStep_eq_opP_mulVec_add {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    (W : Matrix ι ι ℝ) (A : Matrix κ ι ℝ) (b : κ → ℝ) (t : ℝ) (x : ι → ℝ) :
    pnpStep W A b t x = opP W (Aᵀ * A) t *ᵥ x + (t • (W * Aᵀ)) *ᵥ b := by
  rw [pnpStep_def, gradQuadraticLoss_def, opP_def]
  simp only [Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul, Matrix.sub_mulVec,
    Matrix.smul_mulVec, Matrix.mulVec_sub, Matrix.mulVec_smul, ← Matrix.mulVec_mulVec]
  ext i
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- Convergence of affine iterations `x^{(k+1)} = M x^{(k)} + c` when `M` is Schur stable
(`manuscript.tex:431`), proved directly from `Matrix.IsSchurStable` without `[Nonempty ι]`. -/
theorem affineIter_tendsto_of_isSchurStable {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : M.IsSchurStable) (c x₀ : ι → ℝ) :
    IsUnit (1 - M) ∧
      Filter.Tendsto (fun k ↦ (fun x ↦ M *ᵥ x + c)^[k] x₀) Filter.atTop
        (nhds ((1 - M)⁻¹ *ᵥ c)) := by
  have hUnit : IsUnit (1 - M) := by
    have hnot : (1 : ℂ) ∉ spectrum ℂ (M.map Complex.ofRealHom) := by
      intro hmem
      have hlt := (isSchurStable_iff_forall_mem_spectrum M).mp hM 1 hmem
      simp at hlt
    rw [spectrum.mem_iff, not_not] at hnot
    have hmap : algebraMap ℂ (Matrix ι ι ℂ) 1 - M.map Complex.ofRealHom =
        Complex.ofRealHom.mapMatrix (1 - M) := by
      ext i j
      by_cases hij : i = j <;> simp [Matrix.algebraMap_eq_diagonal, hij]
    rw [hmap, Matrix.isUnit_iff_isUnit_det, ← Complex.ofRealHom.map_det, isUnit_iff_ne_zero]
      at hnot
    have hdet : (1 - M).det ≠ 0 := fun h0 ↦ hnot (by simp [h0])
    exact (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet)
  refine ⟨hUnit, ?_⟩
  have hdet : IsUnit (1 - M).det := (Matrix.isUnit_iff_isUnit_det _).mp hUnit
  let xStar : ι → ℝ := (1 - M)⁻¹ *ᵥ c
  have hfix : M *ᵥ xStar + c = xStar := by
    have h1M : (1 - M) *ᵥ xStar = c := by
      dsimp only [xStar]
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
    ext i
    have hi := congrFun h1M i
    simp only [Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply] at hi
    simp only [Pi.add_apply]
    linarith
  have hiter : ∀ k : ℕ, (fun x ↦ M *ᵥ x + c)^[k] x₀ = xStar + (M ^ k) *ᵥ (x₀ - xStar) := by
    intro k
    induction k with
    | zero =>
      ext i
      simp
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih, pow_succ', ← Matrix.mulVec_mulVec,
        Matrix.mulVec_add]
      ext i
      have hi := congrFun hfix i
      simp only [Pi.add_apply] at hi ⊢
      linarith
  have hpow : Tendsto (fun k : ℕ ↦ M ^ k) atTop (𝓝 0) := Matrix.isSchurStable_iff.mp hM
  have hvec : Tendsto (fun k : ℕ ↦ (M ^ k) *ᵥ (x₀ - xStar)) atTop (𝓝 0) := by
    have hcont : Continuous (fun N : Matrix ι ι ℝ ↦ N *ᵥ (x₀ - xStar)) := by fun_prop
    have hlim0 := (hcont.tendsto 0).comp hpow
    rw [Matrix.zero_mulVec] at hlim0
    exact hlim0
  have hlim : Tendsto (fun k ↦ xStar + (M ^ k) *ᵥ (x₀ - xStar)) atTop (𝓝 xStar) := by
    simpa using tendsto_const_nhds.add hvec
  exact hlim.congr fun k ↦ (hiter k).symm

end QuadraticLossAndPnP

/-! ### Kernel Denoiser Construction (`rmk:constructionW`) -/

section KernelDenoiser

/-- Row-normalized kernel denoiser `W_{ij} = K_{ij} / (K e)_i` (`rmk:constructionW`). -/
noncomputable def rowNormalize {ι : Type*} [Fintype ι] (K : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun i j ↦ K i j / (K *ᵥ (1 : ι → ℝ)) i

lemma rowNormalize_def {ι : Type*} [Fintype ι] (K : Matrix ι ι ℝ) :
    rowNormalize K = Matrix.of fun i j ↦ K i j / (K *ᵥ (1 : ι → ℝ)) i := by
  rw [rowNormalize]

@[simp]
lemma rowNormalize_apply {ι : Type*} [Fintype ι] (K : Matrix ι ι ℝ) (i j : ι) :
    rowNormalize K i j = K i j / (K *ᵥ (1 : ι → ℝ)) i := by
  rw [rowNormalize]; rfl

/-- Remark 2.2 (`rmk:constructionW`): row-normalizing an entrywise nonnegative primitive matrix
`K` yields a row-stochastic primitive denoiser `W = rowNormalize K`. In particular, a kernel
matrix `K` that is nonnegative, primitive, and positive semidefinite satisfies these hypotheses
a fortiori. -/
theorem rowNormalize_mem_rowStochastic_and_isPrimitive
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {K : Matrix ι ι ℝ} (hKnn : MatNonneg K) (hKprim : K.IsPrimitive) :
    rowNormalize K ∈ Matrix.rowStochastic ℝ ι ∧ (rowNormalize K).IsPrimitive := by
  have hKnn' := matNonneg_iff.mp hKnn
  have hr_pos : ∀ i : ι, 0 < (K *ᵥ (1 : ι → ℝ)) i := by
    intro i
    rcases subsingleton_or_nontrivial ι with hsub | hnt
    · obtain ⟨m, hm, hKpos⟩ := hKprim.exists_pos_pow
      have hpow_diag : ∀ k : ℕ, (K ^ k) i i = K i i ^ k := by
        intro k
        induction k with
        | zero => simp
        | succ k ih =>
          rw [pow_succ, Matrix.mul_apply,
            Finset.sum_eq_single i (fun j _ hji ↦ absurd (Subsingleton.elim j i) hji)
              (fun hi ↦ absurd (Finset.mem_univ i) hi), ih, pow_succ]
      have hpos_pow : 0 < K i i ^ m := by
        rw [← hpow_diag m]
        exact hKpos i i
      have hKii : 0 < K i i := by
        by_contra hle
        push Not at hle
        have h0 : K i i = 0 := le_antisymm hle (hKnn' i i)
        rw [h0, zero_pow (by omega)] at hpos_pow
        exact lt_irrefl 0 hpos_pow
      have hsum_i : ∑ x : ι, K i x = K i i :=
        Finset.sum_eq_single i (fun j _ hji ↦ absurd (Subsingleton.elim j i) hji)
          (fun hi ↦ absurd (Finset.mem_univ i) hi)
      simpa [Matrix.mulVec, dotProduct, hsum_i] using hKii
    · obtain ⟨j₀, hj₀⟩ := hKprim.isIrreducible.exists_pos i
      simp only [Matrix.mulVec, dotProduct, Pi.one_apply, mul_one]
      exact lt_of_lt_of_le hj₀
        (Finset.single_le_sum (fun j _ ↦ hKnn' i j) (Finset.mem_univ j₀))
  have hWnn' : ∀ i j, 0 ≤ rowNormalize K i j := fun i j ↦ by
    rw [rowNormalize_apply]
    exact div_nonneg (hKnn' i j) (le_of_lt (hr_pos i))
  have hStoch : rowNormalize K ∈ Matrix.rowStochastic ℝ ι := by
    refine Matrix.mem_rowStochastic.mpr ⟨hWnn', ?_⟩
    ext i
    simp only [Matrix.mulVec, dotProduct, rowNormalize_apply, Pi.one_apply, mul_one,
      ← Finset.sum_div]
    have hsum : ∑ j : ι, K i j = (K *ᵥ (1 : ι → ℝ)) i := by simp [Matrix.mulVec, dotProduct]
    rw [hsum, div_self (ne_of_gt (hr_pos i))]
  have hpow_pos : ∀ (k : ℕ) (i j : ι), 0 < (K ^ k) i j → 0 < ((rowNormalize K) ^ k) i j := by
    intro k
    induction k with
    | zero => intro i j hij; simpa using hij
    | succ k ih =>
      intro i j hij
      rw [pow_succ, Matrix.mul_apply] at hij ⊢
      have hex : ∃ l ∈ Finset.univ, 0 < (K ^ k) i l * K l j := by
        by_contra hall
        push Not at hall
        have hle : ∑ l : ι, (K ^ k) i l * K l j ≤ 0 := Finset.sum_nonpos hall
        linarith
      obtain ⟨l₀, _, hl₀⟩ := hex
      have hKpow_nn : ∀ a b, 0 ≤ (K ^ k) a b := fun a b ↦ Matrix.pow_apply_nonneg hKnn' k a b
      have hWpow_nn : ∀ a b, 0 ≤ ((rowNormalize K) ^ k) a b :=
        fun a b ↦ Matrix.pow_apply_nonneg hWnn' k a b
      have hpos1 : 0 < (K ^ k) i l₀ := by
        by_contra hle
        push Not at hle
        have h0 : (K ^ k) i l₀ = 0 := le_antisymm hle (hKpow_nn i l₀)
        rw [h0, zero_mul] at hl₀
        exact lt_irrefl 0 hl₀
      have hpos2 : 0 < K l₀ j := by
        by_contra hle
        push Not at hle
        have h0 : K l₀ j = 0 := le_antisymm hle (hKnn' l₀ j)
        rw [h0, mul_zero] at hl₀
        exact lt_irrefl 0 hl₀
      have hW_pos : 0 < ((rowNormalize K) ^ k) i l₀ * rowNormalize K l₀ j := by
        rw [rowNormalize_apply]
        exact mul_pos (ih i l₀ hpos1) (div_pos hpos2 (hr_pos l₀))
      exact lt_of_lt_of_le hW_pos
        (Finset.single_le_sum (fun l _ ↦ mul_nonneg (hWpow_nn i l) (hWnn' l j))
          (Finset.mem_univ l₀))
  obtain ⟨m, hm, hKpos⟩ := hKprim.exists_pos_pow
  exact ⟨hStoch, ⟨hWnn', m, hm, fun i j ↦ hpow_pos m i j (hKpos i j)⟩⟩

end KernelDenoiser

/-! ### Forward Operators (`rmk:propertiesA`, `rmk:propertiesB`) -/

section ForwardOperators

/-- Inpainting forward operator: nonzero diagonal matrix with `{0, 1}` entries
(`rmk:propertiesA`). -/
def IsInpaintingMatrix {ι : Type*} (A : Matrix ι ι ℝ) : Prop :=
  A.IsDiag ∧ (∀ i, A i i = 0 ∨ A i i = 1) ∧ A ≠ 0

/-- Bridge characterizing `IsInpaintingMatrix A` as `A = Matrix.diagonal a` with `{0, 1}`
diagonal entries and `a ≠ 0`. -/
lemma isInpaintingMatrix_iff_diagonal {ι : Type*} [DecidableEq ι] {A : Matrix ι ι ℝ} :
    IsInpaintingMatrix A ↔
      ∃ a : ι → ℝ, A = Matrix.diagonal a ∧ (∀ i, a i = 0 ∨ a i = 1) ∧ a ≠ 0 := by
  constructor
  · rintro ⟨hdiag, h01, hne⟩
    refine ⟨Matrix.diag A, hdiag.diagonal_diag.symm, h01, ?_⟩
    intro ha
    apply hne
    rw [← hdiag.diagonal_diag, ha]
    simp
  · rintro ⟨a, rfl, ha01, hane⟩
    refine ⟨Matrix.isDiag_diagonal a, fun i ↦ by simpa using ha01 i, ?_⟩
    intro h0
    apply hane
    ext i
    simpa using congrFun (congrFun h0 i) i

/-- Deblurring forward operator: circulant row-stochastic blur matrix (`rmk:propertiesA`). -/
def IsDeblurringMatrix {ι : Type*} [Fintype ι] [DecidableEq ι] [Sub ι]
    (A : Matrix ι ι ℝ) : Prop :=
  (∃ v : ι → ℝ, A = Matrix.circulant v) ∧ A ∈ Matrix.rowStochastic ℝ ι

/-- Every circulant row-stochastic matrix over a finite additive group is doubly stochastic. -/
theorem circulant_rowStochastic_mem_doublyStochastic {ι : Type*} [Fintype ι] [DecidableEq ι]
    [AddGroup ι] {A : Matrix ι ι ℝ} (hA : IsDeblurringMatrix A) :
    A ∈ doublyStochastic ℝ ι := by
  obtain ⟨⟨v, rfl⟩, hStoch⟩ := hA
  obtain ⟨hnn, hrow⟩ := Matrix.mem_rowStochastic_iff_sum.mp hStoch
  rw [mem_doublyStochastic_iff_sum]
  refine ⟨hnn, hrow, fun j ↦ ?_⟩
  have hsum_v : ∑ u : ι, v u = 1 := by
    have h0 := hrow 0
    simp only [Matrix.circulant_apply] at h0
    rw [← h0]
    exact (Fintype.sum_equiv (Equiv.subLeft (0 : ι)) (fun k ↦ v (0 - k)) v fun _ ↦ rfl).symm
  calc
    ∑ i : ι, Matrix.circulant v i j = ∑ i : ι, v (i - j) := by
      simp only [Matrix.circulant_apply]
    _ = ∑ u : ι, v u := Fintype.sum_equiv (Equiv.subRight j) (fun i ↦ v (i - j)) v fun _ ↦ rfl
    _ = 1 := hsum_v

/-- `Fin n` version of `circulant_rowStochastic_mem_doublyStochastic`, handling `n = 0` and
`n + 1`. -/
theorem Fin.circulant_rowStochastic_mem_doublyStochastic {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : IsDeblurringMatrix A) : A ∈ doublyStochastic ℝ (Fin n) := by
  cases n with
  | zero =>
    rw [mem_doublyStochastic_iff_sum]
    exact ⟨fun i ↦ i.elim0, fun i ↦ i.elim0, fun j ↦ j.elim0⟩
  | succ m =>
    exact Papers.arxiv_2509_06715.circulant_rowStochastic_mem_doublyStochastic hA

/-- Subsampling matrix `S ∈ ℝ^{m × ι}` selecting the rows indexed by `s : Fin m → ι` from the
identity matrix `I ∈ ℝ^{ι × ι}` (`rmk:propertiesA`). -/
def subsamplingMatrix {ι : Type*} [DecidableEq ι] {m : ℕ} (s : Fin m → ι) :
    Matrix (Fin m) ι ℝ :=
  (1 : Matrix ι ι ℝ).submatrix s id

lemma subsamplingMatrix_def {ι : Type*} [DecidableEq ι] {m : ℕ} (s : Fin m → ι) :
    subsamplingMatrix s = (1 : Matrix ι ι ℝ).submatrix s id := by
  rw [subsamplingMatrix]

@[simp]
lemma subsamplingMatrix_apply {ι : Type*} [DecidableEq ι] {m : ℕ} (s : Fin m → ι)
    (r : Fin m) (j : ι) :
    subsamplingMatrix s r j = if s r = j then 1 else 0 := by
  simp [subsamplingMatrix_def, Matrix.submatrix_apply, Matrix.one_apply]

/-- Left multiplication by `subsamplingMatrix s` selects the `s`-indexed rows of `H`. -/
lemma subsamplingMatrix_mul {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ}
    (s : Fin m → ι) (H : Matrix ι ι ℝ) :
    subsamplingMatrix s * H = H.submatrix s id := by
  ext r j
  simp [Matrix.mul_apply]

/-- Superresolution forward operator `A = S H` formed from a circulant row-stochastic blur matrix
`H` and an injective row-selection subsampling matrix `S = subsamplingMatrix s`
(`rmk:propertiesA`). -/
def IsSuperresolutionMatrix {ι : Type*} [Fintype ι] [DecidableEq ι] [Sub ι] {m : ℕ}
    (A : Matrix (Fin m) ι ℝ) : Prop :=
  ∃ (H : Matrix ι ι ℝ) (s : Fin m → ι),
    IsDeblurringMatrix H ∧ Function.Injective s ∧ A = subsamplingMatrix s * H

/-- Forward operator `A : Matrix κ ι ℝ` corresponding to inpainting, deblurring, or
superresolution (`rmk:propertiesA`). -/
def IsImagingForwardMatrix {ι κ : Type*} [Fintype ι]
    (A : Matrix κ ι ℝ) : Prop :=
  (∃ e : κ ≃ ι, IsInpaintingMatrix (A.submatrix e.symm id)) ∨
  (∃ (e₁ : κ ≃ Fin (Fintype.card ι)) (e₂ : ι ≃ Fin (Fintype.card ι)),
    IsDeblurringMatrix (A.submatrix e₁.symm e₂.symm)) ∨
  (∃ (m : ℕ) (_ : NeZero m) (e₁ : κ ≃ Fin m) (e₂ : ι ≃ Fin (Fintype.card ι)),
    IsSuperresolutionMatrix (A.submatrix e₁.symm e₂.symm))

private lemma posSemidef_transpose_mul_self_real {ι κ : Type*} [Finite ι] [Fintype κ]
    (A : Matrix κ ι ℝ) :
    (Aᵀ * A).PosSemidef := by
  let _ := Fintype.ofFinite ι
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.posSemidef_conjTranspose_mul_self A

/-- Properties of `B = Aᵀ A` for inpainting (`rmk:propertiesA`, `rmk:propertiesB`,
`corr:convergenceInp`). -/
theorem inpainting_ata_props {ι : Type*} [Fintype ι]
    {A : Matrix ι ι ℝ} (hA : IsInpaintingMatrix A) :
    Aᵀ * A = A ∧
      MatNonneg (Aᵀ * A) ∧
      (Aᵀ * A) *ᵥ (1 : ι → ℝ) ≠ 0 ∧
      (Aᵀ * A).realSpectralRadius = 1 := by
  classical
  obtain ⟨a, rfl, ha01, hane⟩ := isInpaintingMatrix_iff_diagonal.mp hA
  have hdiag_sq : (Matrix.diagonal a)ᵀ * Matrix.diagonal a = Matrix.diagonal a := by
    rw [Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal]
    congr 1
    ext i
    rcases ha01 i with h0 | h1
    · simp [h0]
    · simp [h1]
  have hann : ∀ i, 0 ≤ a i := fun i ↦ by rcases ha01 i with h0 | h1 <;> linarith
  have hMatnn : MatNonneg (Matrix.diagonal a) := matNonneg_iff.mpr fun i j ↦ by
    by_cases hij : i = j
    · subst hij; simpa using hann i
    · simp [hij]
  obtain ⟨i₀, hi₀_ne⟩ := Function.ne_iff.mp hane
  have hi₀_one : a i₀ = 1 := (ha01 i₀).resolve_left hi₀_ne
  have hBe_ne : Matrix.diagonal a *ᵥ (1 : ι → ℝ) ≠ 0 := by
    intro h0
    have := congrFun h0 i₀
    simp [Matrix.mulVec_diagonal, hi₀_one] at this
  have hρ : (Matrix.diagonal a).realSpectralRadius = 1 := by
    apply le_antisymm
    · refine realSpectralRadius_le_of_forall_mem_spectrum zero_le_one fun μ hμ ↦ ?_
      rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not,
        Matrix.algebraMap_eq_diagonal] at hμ
      have hsub :
          Matrix.diagonal (algebraMap ℂ (ι → ℂ) μ) -
            (Matrix.diagonal a).map Complex.ofRealHom =
            Matrix.diagonal (fun i ↦ μ - (a i : ℂ)) := by
        ext i j
        simp only [Matrix.sub_apply, Matrix.diagonal_apply, Matrix.map_apply]
        split_ifs <;> simp
      rw [hsub, Matrix.det_diagonal, Finset.prod_eq_zero_iff] at hμ
      obtain ⟨i, _, hi⟩ := hμ
      rw [sub_eq_zero.mp hi, Complex.norm_real, Real.norm_of_nonneg (hann i)]
      rcases ha01 i with h0 | h1 <;> linarith
    · have hmem : (1 : ℂ) ∈ spectrum ℂ ((Matrix.diagonal a).map Complex.ofRealHom) := by
        refine mem_spectrum_of_mulVec_eq_smul (v := Pi.single i₀ (1 : ℂ)) ?_ ?_
        · intro h0
          have := congrFun h0 i₀
          simp at this
        · rw [Matrix.mulVec_single]
          ext i
          by_cases hi : i = i₀
          · subst hi
            simp [hi₀_one]
          · simp [hi]
      simpa using norm_le_realSpectralRadius hmem
  rw [hdiag_sq]
  exact ⟨rfl, hMatnn, hBe_ne, hρ⟩

/-- Properties of `B = Aᵀ A` for deblurring (`rmk:propertiesA`, `rmk:propertiesB`, Remark 2.4),
derived unconditionally from `IsDeblurringMatrix A` via
`circulant_rowStochastic_mem_doublyStochastic`. -/
theorem deblurring_ata_props {ι : Type*} [Fintype ι] [DecidableEq ι] [AddGroup ι]
    {A : Matrix ι ι ℝ} (hA : IsDeblurringMatrix A) :
    A ∈ doublyStochastic ℝ ι ∧
      (Aᵀ * A).PosSemidef ∧
      MatNonneg (Aᵀ * A) ∧
      (Aᵀ * A) *ᵥ (1 : ι → ℝ) = 1 ∧
      (Aᵀ * A) *ᵥ (1 : ι → ℝ) ≠ 0 ∧
      ∀ i, ((Aᵀ * A) *ᵥ (1 : ι → ℝ)) i ≤ (Aᵀ * A).realSpectralRadius := by
  have hDS : A ∈ doublyStochastic ℝ ι := circulant_rowStochastic_mem_doublyStochastic hA
  obtain ⟨hAnn, hAe, hATe⟩ := mem_doublyStochastic.mp hDS
  have hPSD : (Aᵀ * A).PosSemidef := posSemidef_transpose_mul_self_real A
  have hMatnn : MatNonneg (Aᵀ * A) := matNonneg_iff.mpr fun i j ↦ by
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
    exact Finset.sum_nonneg fun k _ ↦ mul_nonneg (hAnn k i) (hAnn k j)
  have hATe' : Aᵀ *ᵥ (1 : ι → ℝ) = 1 := by
    rw [Matrix.mulVec_transpose]
    exact hATe
  have hBe1 : (Aᵀ * A) *ᵥ (1 : ι → ℝ) = 1 := by
    rw [← Matrix.mulVec_mulVec, hAe, hATe']
  have hBe_ne : (Aᵀ * A) *ᵥ (1 : ι → ℝ) ≠ 0 := by
    intro h0
    have h0' := congrFun h0 0
    simp [hBe1] at h0'
  have h1le : 1 ≤ (Aᵀ * A).realSpectralRadius := by
    have hmem : (1 : ℂ) ∈ spectrum ℂ ((Aᵀ * A).map Complex.ofRealHom) := by
      refine mem_spectrum_of_mulVec_eq_smul (v := (1 : ι → ℂ)) ?_ ?_
      · intro h0
        simpa using congrFun h0 0
      · ext i
        have hi := congrArg Complex.ofReal (congrFun hBe1 i)
        simpa [Matrix.mulVec, dotProduct] using hi
    simpa using norm_le_realSpectralRadius hmem
  refine ⟨hDS, hPSD, hMatnn, hBe1, hBe_ne, fun i ↦ ?_⟩
  simpa [hBe1] using h1le

/-- Properties of `B = Aᵀ A` for superresolution (`rmk:propertiesA`, `rmk:propertiesB`). -/
theorem superresolution_ata_props {ι : Type*} [Fintype ι] [DecidableEq ι] [Sub ι]
    {m : ℕ} [NeZero m] {A : Matrix (Fin m) ι ℝ} (hA : IsSuperresolutionMatrix A) :
    (Aᵀ * A).PosSemidef ∧
      MatNonneg (Aᵀ * A) ∧
      (Aᵀ * A) *ᵥ (1 : ι → ℝ) ≠ 0 := by
  obtain ⟨H, s, ⟨_, hH⟩, _, rfl⟩ := hA
  rw [subsamplingMatrix_mul]
  obtain ⟨hHnn, hHe⟩ := Matrix.mem_rowStochastic.mp hH
  have hPSD : ((H.submatrix s id)ᵀ * H.submatrix s id).PosSemidef :=
    posSemidef_transpose_mul_self_real _
  have hMatnn : MatNonneg ((H.submatrix s id)ᵀ * H.submatrix s id) :=
    matNonneg_iff.mpr fun i j ↦ by
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq]
      exact Finset.sum_nonneg fun r _ ↦ mul_nonneg (hHnn (s r) i) (hHnn (s r) j)
  have hAe : (H.submatrix s id) *ᵥ (1 : ι → ℝ) = 1 := by
    ext r
    have hr := congrFun hHe (s r)
    simpa [Matrix.mulVec, dotProduct, Matrix.submatrix_apply] using hr
  have hBe_ne : ((H.submatrix s id)ᵀ * H.submatrix s id) *ᵥ (1 : ι → ℝ) ≠ 0 := by
    intro h0
    have hdot :
        (1 : ι → ℝ) ⬝ᵥ (((H.submatrix s id)ᵀ * H.submatrix s id) *ᵥ (1 : ι → ℝ)) = 0 := by
      rw [h0, dotProduct_zero]
    have hm_eq :
        (1 : ι → ℝ) ⬝ᵥ (((H.submatrix s id)ᵀ * H.submatrix s id) *ᵥ (1 : ι → ℝ)) = (m : ℝ) := by
      rw [← Matrix.mulVec_mulVec, hAe, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, hAe]
      simp [dotProduct]
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne m))
    linarith
  exact ⟨hPSD, hMatnn, hBe_ne⟩

end ForwardOperators

/-! ### Convergence Corollaries (Corollaries 2.1–2.2 and Remark 2.4) -/

section ConvergenceCorollaries

private lemma pnpIter_tendsto_of_isSchurStable
    {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    {W : Matrix ι ι ℝ} {A : Matrix κ ι ℝ} {t : ℝ}
    (hPstab : (opP W (Aᵀ * A) t).IsSchurStable) (b : κ → ℝ) (x₀ : ι → ℝ) :
    IsUnit (1 - opP W (Aᵀ * A) t) ∧
      Filter.Tendsto (pnpIter W A b t x₀) Filter.atTop
        (nhds ((1 - opP W (Aᵀ * A) t)⁻¹ *ᵥ ((t • (W * Aᵀ)) *ᵥ b))) := by
  have hstep : (fun x ↦ pnpStep W A b t x) =
      fun x ↦ opP W (Aᵀ * A) t *ᵥ x + (t • (W * Aᵀ)) *ᵥ b := by
    funext x
    exact pnpStep_eq_opP_mulVec_add W A b t x
  change IsUnit (1 - opP W (Aᵀ * A) t) ∧
    Filter.Tendsto (fun k ↦ (fun x ↦ pnpStep W A b t x)^[k] x₀) Filter.atTop
      (nhds ((1 - opP W (Aᵀ * A) t)⁻¹ *ᵥ ((t • (W * Aᵀ)) *ᵥ b)))
  rw [hstep]
  exact affineIter_tendsto_of_isSchurStable hPstab ((t • (W * Aᵀ)) *ᵥ b) x₀

private lemma pnpIter_tendsto_of_ata_matNonneg_ne_zero
    {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    {K : Matrix ι ι ℝ} (hKnn : MatNonneg K) (hKprim : K.IsPrimitive)
    {A : Matrix κ ι ℝ} (hBnn : MatNonneg (Aᵀ * A)) (hBe_ne : (Aᵀ * A) *ᵥ (1 : ι → ℝ) ≠ 0) :
    let W : Matrix ι ι ℝ := rowNormalize K
    ∃ T : ℝ, 0 < T ∧ ∀ t ∈ Set.Ioo 0 T, ∀ (b : κ → ℝ) (x₀ : ι → ℝ),
      IsUnit (1 - opP W (Aᵀ * A) t) ∧
        Filter.Tendsto (pnpIter W A b t x₀) Filter.atTop
          (nhds ((1 - opP W (Aᵀ * A) t)⁻¹ *ᵥ ((t • (W * Aᵀ)) *ᵥ b))) := by
  dsimp only
  obtain ⟨hWstoch, hWprim⟩ := rowNormalize_mem_rowStochastic_and_isPrimitive hKnn hKprim
  have hB_ne : Aᵀ * A ≠ 0 := fun h0 ↦ hBe_ne (by simp [h0])
  obtain ⟨T, hT_pos, hT⟩ :=
    exists_isSchurStable_opP_opR_of_matNonneg_ne_zero hWprim hWstoch hBnn hB_ne
  refine ⟨T, hT_pos, fun t ht b x₀ ↦ ?_⟩
  obtain ⟨_, hPstab, _⟩ := hT t ht
  exact pnpIter_tendsto_of_isSchurStable hPstab b x₀

private lemma submatrix_equiv_transpose_mul_self
    {ι κ ι' κ' : Type*} [Fintype κ] [Fintype κ']
    (A : Matrix κ ι ℝ) (e₁ : κ ≃ κ') (e₂ : ι ≃ ι') :
    (A.submatrix e₁.symm e₂.symm)ᵀ * (A.submatrix e₁.symm e₂.symm) =
      (Aᵀ * A).submatrix e₂.symm e₂.symm := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply]
  exact Equiv.sum_comp e₁.symm fun k ↦ A k (e₂.symm i) * A k (e₂.symm j)

private lemma submatrix_equiv_id_transpose_mul_self
    {ι κ κ' : Type*} [Fintype κ] [Fintype κ']
    (A : Matrix κ ι ℝ) (e : κ ≃ κ') :
    (A.submatrix e.symm id)ᵀ * (A.submatrix e.symm id) = Aᵀ * A := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq]
  exact Equiv.sum_comp e.symm fun k ↦ A k i * A k j

private lemma matNonneg_of_submatrix_equiv {ι ι' : Type*} {B : Matrix ι ι ℝ} {e : ι ≃ ι'}
    (h : MatNonneg (B.submatrix e.symm e.symm)) : MatNonneg B :=
  matNonneg_iff.mpr fun i j ↦ by
    simpa [Matrix.submatrix_apply] using matNonneg_iff.mp h (e i) (e j)

private lemma mulVec_one_ne_zero_of_submatrix_equiv {ι ι' : Type*} [Fintype ι] [Fintype ι']
    {B : Matrix ι ι ℝ} {e : ι ≃ ι'}
    (h : (B.submatrix e.symm e.symm) *ᵥ (1 : ι' → ℝ) ≠ 0) :
    B *ᵥ (1 : ι → ℝ) ≠ 0 := by
  intro h0
  apply h
  ext i'
  have hi := congrFun h0 (e.symm i')
  simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, Pi.one_apply, mul_one,
    Pi.zero_apply] at hi ⊢
  rw [Equiv.sum_comp e.symm (fun j ↦ B (e.symm i') j)]
  exact hi

/-- Corollary 2.1 (`corr:convergencePnP`, `arXiv:2509.06715`): if `W` is a kernel denoiser
obtained by row-normalizing a nonnegative primitive kernel `K`, and `A` corresponds to
inpainting, deblurring, or superresolution, then there exists `T > 0` such that for all
`0 < t < T` and all `b, x₀`, the PnP iteration converges to `(I - P(t))⁻¹ (t W Aᵀ b)`. -/
theorem pnpIter_tendsto_of_kernelDenoiser
    {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [Nonempty ι]
    {K : Matrix ι ι ℝ} (hKnn : MatNonneg K) (hKprim : K.IsPrimitive)
    {A : Matrix κ ι ℝ} (hA : IsImagingForwardMatrix A) :
    let W : Matrix ι ι ℝ := rowNormalize K
    ∃ T : ℝ, 0 < T ∧ ∀ t ∈ Set.Ioo 0 T, ∀ (b : κ → ℝ) (x₀ : ι → ℝ),
      IsUnit (1 - opP W (Aᵀ * A) t) ∧
        Filter.Tendsto (pnpIter W A b t x₀) Filter.atTop
          (nhds ((1 - opP W (Aᵀ * A) t)⁻¹ *ᵥ ((t • (W * Aᵀ)) *ᵥ b))) := by
  rcases hA with ⟨e, hInp⟩ | ⟨e₁, e₂, hDeb⟩ | ⟨m, hm, e₁, e₂, hSup⟩
  · obtain ⟨_, hnn, hne, _⟩ := inpainting_ata_props hInp
    rw [submatrix_equiv_id_transpose_mul_self A e] at hnn hne
    exact pnpIter_tendsto_of_ata_matNonneg_ne_zero hKnn hKprim hnn hne
  · have : NeZero (Fintype.card ι) := ⟨Fintype.card_ne_zero⟩
    obtain ⟨_, _, hnn, _, hne, _⟩ := deblurring_ata_props hDeb
    rw [submatrix_equiv_transpose_mul_self A e₁ e₂] at hnn hne
    exact pnpIter_tendsto_of_ata_matNonneg_ne_zero hKnn hKprim
      (matNonneg_of_submatrix_equiv hnn) (mulVec_one_ne_zero_of_submatrix_equiv hne)
  · obtain ⟨_, hnn, hne⟩ := superresolution_ata_props hSup
    rw [submatrix_equiv_transpose_mul_self A e₁ e₂] at hnn hne
    exact pnpIter_tendsto_of_ata_matNonneg_ne_zero hKnn hKprim
      (matNonneg_of_submatrix_equiv hnn) (mulVec_one_ne_zero_of_submatrix_equiv hne)

/-- Corollary 2.2 (`corr:convergenceInp`, `arXiv:2509.06715`): if `W` is a kernel denoiser and `A`
corresponds to inpainting, then the PnP iteration converges for all step sizes `0 < t < 2`. -/
theorem pnpIter_tendsto_of_inpainting
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {K : Matrix ι ι ℝ} (hKnn : MatNonneg K) (hKprim : K.IsPrimitive)
    {A : Matrix ι ι ℝ} (hA : IsInpaintingMatrix A) :
    let W : Matrix ι ι ℝ := rowNormalize K
    ∀ t ∈ Set.Ioo (0 : ℝ) 2, ∀ (b x₀ : ι → ℝ),
      IsUnit (1 - opP W (Aᵀ * A) t) ∧
        Filter.Tendsto (pnpIter W A b t x₀) Filter.atTop
          (nhds ((1 - opP W (Aᵀ * A) t)⁻¹ *ᵥ ((t • (W * Aᵀ)) *ᵥ b))) := by
  dsimp only
  obtain ⟨hWstoch, hWprim⟩ := rowNormalize_mem_rowStochastic_and_isPrimitive hKnn hKprim
  obtain ⟨hATA, hBnn, _, hρ⟩ := inpainting_ata_props hA
  have hBdiag : (Aᵀ * A).IsDiag := hATA.symm ▸ hA.1
  have hBne : Aᵀ * A ≠ 0 := hATA.symm ▸ hA.2.2
  obtain ⟨_, hstab⟩ := inpainting_schurStable hWprim.isIrreducible hWstoch hBdiag hBnn hBne
  intro t ht b x₀
  have ht2 : t < 2 / (Aᵀ * A).realSpectralRadius := by
    rw [hρ]
    linarith [ht.2]
  obtain ⟨_, hPstab, _⟩ := hstab t ht.1 ht2
  exact pnpIter_tendsto_of_isSchurStable hPstab b x₀

/-- Remark 2.4 (`arXiv:2509.06715`, Section 2): assuming Conjecture 1.1
(`SchurStabilityConjecture`), if `W` is a kernel denoiser and `A` is a circulant row-stochastic
deblurring operator, then `A` is doubly stochastic and the PnP iteration converges for all step
sizes `0 < t < 2 / ϱ(Aᵀ A)`. -/
theorem pnpIter_tendsto_of_deblurring_of_conjecture
    (hConj : SchurStabilityConjecture.{u})
    {ι : Type u} [Fintype ι] [DecidableEq ι] [AddGroup ι]
    {K : Matrix ι ι ℝ} (hKnn : MatNonneg K) (hKprim : K.IsPrimitive)
    {A : Matrix ι ι ℝ} (hA : IsDeblurringMatrix A) :
    let W : Matrix ι ι ℝ := rowNormalize K
    ∀ t ∈ Set.Ioo (0 : ℝ) (2 / (Aᵀ * A).realSpectralRadius), ∀ (b x₀ : ι → ℝ),
      IsUnit (1 - opP W (Aᵀ * A) t) ∧
        Filter.Tendsto (pnpIter W A b t x₀) Filter.atTop
          (nhds ((1 - opP W (Aᵀ * A) t)⁻¹ *ᵥ ((t • (W * Aᵀ)) *ᵥ b))) := by
  dsimp only
  have : Nonempty ι := ⟨0⟩
  obtain ⟨hWstoch, hWprim⟩ := rowNormalize_mem_rowStochastic_and_isPrimitive hKnn hKprim
  obtain ⟨_, hPSD, _, hBe1, _, hBe_le⟩ := deblurring_ata_props hA
  have hπBe : 0 < leftPerronVec hWprim.isIrreducible hWstoch ⬝ᵥ ((Aᵀ * A) *ᵥ (1 : ι → ℝ)) := by
    rw [hBe1, dotProduct_leftPerronVec_one]
    exact zero_lt_one
  intro t ht b x₀
  obtain ⟨_, hPstab, _⟩ :=
    (schurStabilityConjecture_iff.mp hConj) (rowNormalize K) (Aᵀ * A) hWprim hWstoch hPSD
      hBe_le hπBe t ht.1 ht.2
  exact pnpIter_tendsto_of_isSchurStable hPstab b x₀

end ConvergenceCorollaries

end

end Papers.arxiv_2509_06715

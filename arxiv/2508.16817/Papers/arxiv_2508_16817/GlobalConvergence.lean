module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Xavier Gonzalez, Leo Kozachkov, David M. Zoltowski, Kenneth L. Clarkson, and Scott W. Linderman,
"Predictability Enables Parallelization of Nonlinear State Space Models", arXiv:2508.16817
(2026-02-07 source snapshot), https://arxiv.org/abs/2508.16817. Original paper copyright (c)
2025-2026 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2508_16817.Defs

import PaperLib.Analysis.Matrix.Cholesky
import Mathlib.Analysis.Calculus.Deriv.AffineMap
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Global Linear Convergence of DEER

This module formalizes Section 4 and Appendix E of `arXiv:2508.16817`, proving
Theorem 3: under finite-time Largest Lyapunov
Exponent (LLE) regularity, the DEER (Gauss--Newton) iteration converges globally at a linear rate.

## Main declarations

- **Mean Value Theorem & error recurrence (`Papers.arxiv_2508_16817`)**: `avgJacobian`,
  `avgJacobian_def`, `continuous_residualJacobian`, `residual_sub_eq_avgJacobian_mulVec`,
  `prodBlock_residualJacobian_sub_avgJacobian`, `residualJacobian_sub_avgJacobian_eq_subdiagMatrix`,
  `deerStep_sub_trueTrajectory_eq`.
- **Weighted diagonal norm `W` & operator bounds (`Papers.arxiv_2508_16817`)**: `diagWeightHalf`,
  `weightedTrajNorm`, `weightedMatOpNorm`, `weightedTrajNorm_mulVec_le`,
  `weightedTrajNorm_two_sided`, `norm_le_cond_mul_weightedTrajNorm`,
  `weightedTrajNorm_le_cond_mul_norm`, `weightedMatOpNorm_subdiagMatrix_le`,
  `weightedMatOpNorm_residualJacobian_sub_avgJacobian_le`, `weightedMatOpNorm_jacMatrix_inv_le`.
- **Global linear convergence (`Papers.arxiv_2508_16817`)**: `deer_converges_globally_of_beta`,
  `deer_converges_globally`, `deer_converges_no_overshoot_of_le_log`.

## Source correspondence

- `04_rates.tex`, `\label{theorem:deer_converges_globally}`: `deer_converges_globally`.
- `07_appendix.tex`, Appendix E:
  - Mean Value Theorem & error expansion: `avgJacobian`, `residual_sub_eq_avgJacobian_mulVec`,
    `deerStep_sub_trueTrajectory_eq`.
  - Diagonal weighted norm:
    `diagWeightHalf`, `weightedTrajNorm`, `weightedMatOpNorm`, `weightedTrajNorm_two_sided`,
    `norm_le_cond_mul_weightedTrajNorm`.
  - Weighted bounds:
    `weightedMatOpNorm_residualJacobian_sub_avgJacobian_le`, `weightedMatOpNorm_jacMatrix_inv_le`,
    `deer_converges_globally_of_beta`.
  - Strong-contraction zero-overshoot regime (Remark 5): `deer_converges_no_overshoot_of_le_log`.

## Formalization notes

In `07_appendix.tex` (`\label{eq:W}` and `\label{eq:general_DEER_convergence}`), the diagonal
weight matrix is written with exponents up to $w^{2T}$ and the conditioning prefactor as
$(w^{-1})^T$. For a $T$-block trajectory $(s_1, \dots, s_T)$, the half-weight
$\mathrm{Diag}(I_D, w I_D, \dots, w^{T-1} I_D)$ has Euclidean condition number
$(\max(w, w^{-1}))^{T-1} \ge 1$, which is bounded by $(w^{-1})^T$ when $w \le 1$, whereas for
$w > 1$ one has $(w^{-1})^T < 1$ (and Remark 5 switches to $w = 1$). Both the unconditional
$(\max(w, w^{-1}))^{T-1}$ bound and the $w \le 1$ comparison to $(w^{-1})^T$ are proved in
`deer_converges_globally_of_beta`.
-/

@[expose] public section

open scoped Matrix Matrix.Norms.L2Operator InnerProductSpace

namespace Papers.arxiv_2508_16817

noncomputable section MeanValueTheorem

variable {T D : ℕ}

private lemma continuous_prevState_zero (t : Fin T) :
    Continuous (fun s : EuclideanSpace ℝ (Fin T × Fin D) ↦ prevState 0 s t) := by
  by_cases ht : t.val = 0
  · have hconst : (fun s : EuclideanSpace ℝ (Fin T × Fin D) ↦ prevState 0 s t) = fun _ ↦ 0 := by
      ext1 s; rw [prevState_of_val_eq_zero 0 s ht]
    rw [hconst]
    exact continuous_const
  · have hpos : 0 < t.val := Nat.pos_of_ne_zero ht
    have hclm : (fun s : EuclideanSpace ℝ (Fin T × Fin D) ↦ prevState 0 s t) =
        prevStateCLM t hpos := by
      ext1 s; rw [prevStateCLM_eq_prevState]
    rw [hclm]
    exact (prevStateCLM (T := T) (D := D) t hpos).continuous

private def toEuclideanMatCLM (D : ℕ) :
    (EuclideanSpace ℝ (Fin D) →L[ℝ] EuclideanSpace ℝ (Fin D)) →L[ℝ]
      Matrix (Fin D) (Fin D) ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun L ↦ Matrix.toEuclideanLin.symm (L : _ →ₗ[ℝ] _)
      map_add' := fun L₁ L₂ ↦ by simp [map_add]
      map_smul' := fun c L ↦ by simp [map_smul] }

private def subdiagMatrixCLM (T D : ℕ) :
    (Fin T → Matrix (Fin D) (Fin D) ℝ) →L[ℝ] Matrix (Fin T × Fin D) (Fin T × Fin D) ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := subdiagMatrix
      map_add' := fun J₁ J₂ ↦ by
        ext p q
        by_cases h : q.1.val + 1 = p.1.val <;> simp [subdiagMatrix_apply, h]
      map_smul' := fun c J ↦ by
        ext p q
        by_cases h : q.1.val + 1 = p.1.val <;> simp [subdiagMatrix_apply, h] }

/-- Continuity of `residualJacobian f` when each transition map `f t` is `C¹`. -/
theorem continuous_residualJacobian
    (f : Fin T → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D))
    (hf : ∀ t : Fin T, ContDiff ℝ 1 (f t)) :
    Continuous (residualJacobian f) := by
  have hstep : ∀ t : Fin T,
      Continuous (fun s : EuclideanSpace ℝ (Fin T × Fin D) ↦
        stepJacobian f t (prevState 0 s t)) := fun t ↦ by
    have hfun : (fun s : EuclideanSpace ℝ (Fin T × Fin D) ↦
        stepJacobian f t (prevState 0 s t)) =
        fun s ↦ toEuclideanMatCLM D (fderiv ℝ (f t) (prevState 0 s t)) := by
      ext1 s; rw [stepJacobian_def]; rfl
    rw [hfun]
    exact (toEuclideanMatCLM D).continuous.comp
      (((hf t).continuous_fderiv one_ne_zero).comp (continuous_prevState_zero t))
  have hsub : Continuous (fun s : EuclideanSpace ℝ (Fin T × Fin D) ↦
      subdiagMatrix (fun t ↦ stepJacobian f t (prevState 0 s t))) :=
    (subdiagMatrixCLM T D).continuous.comp (continuous_pi hstep)
  have hjac : residualJacobian f = fun s ↦
      1 - subdiagMatrix (fun t ↦ stepJacobian f t (prevState 0 s t)) := by
    ext1 s; rw [residualJacobian_def, jacMatrix_def]
  rw [hjac]
  exact continuous_const.sub hsub

/-- Segment-averaged residual Jacobian `∫₀¹ J(s₂ + τ (s₁ - s₂)) dτ`. -/
def avgJacobian (f : Fin T → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D))
    (s₂ s₁ : EuclideanSpace ℝ (Fin T × Fin D)) : Matrix (Fin T × Fin D) (Fin T × Fin D) ℝ :=
  ∫ τ in (0 : ℝ)..1, residualJacobian f (s₂ + τ • (s₁ - s₂))

/-- Definitional expansion of `Papers.arxiv_2508_16817.avgJacobian`. -/
theorem avgJacobian_def (f : Fin T → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D))
    (s₂ s₁ : EuclideanSpace ℝ (Fin T × Fin D)) :
    avgJacobian f s₂ s₁ = ∫ τ in (0 : ℝ)..1, residualJacobian f (s₂ + τ • (s₁ - s₂)) := rfl

private def evalMatVecCLM (v : EuclideanSpace ℝ (Fin T × Fin D)) :
    Matrix (Fin T × Fin D) (Fin T × Fin D) ℝ →L[ℝ] EuclideanSpace ℝ (Fin T × Fin D) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun A ↦ A.toEuclideanLin v
      map_add' := fun A B ↦ by simp [map_add]
      map_smul' := fun c A ↦ by simp [map_smul] }

private lemma continuous_lineSegment (s₂ s₁ : EuclideanSpace ℝ (Fin T × Fin D)) :
    Continuous (fun τ : ℝ ↦ s₂ + τ • (s₁ - s₂)) :=
  continuous_const.add (continuous_id.smul continuous_const)

/-- **Fundamental Theorem of Calculus (Mean Value Theorem)** for the stacked residual:
`r(s₁) - r(s₂) = (∫₀¹ J(s₂ + τ (s₁ - s₂)) dτ) (s₁ - s₂)` whenever every `f t` is `C¹`. -/
theorem residual_sub_eq_avgJacobian_mulVec
    (f : Fin T → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D))
    (hf : ∀ t : Fin T, ContDiff ℝ 1 (f t))
    (s₀ : EuclideanSpace ℝ (Fin D)) (s₁ s₂ : EuclideanSpace ℝ (Fin T × Fin D)) :
    residual f s₀ s₁ - residual f s₀ s₂ = (avgJacobian f s₂ s₁).toEuclideanLin (s₁ - s₂) := by
  let γ : ℝ → EuclideanSpace ℝ (Fin T × Fin D) := fun τ ↦ s₂ + τ • (s₁ - s₂)
  let g : ℝ → EuclideanSpace ℝ (Fin T × Fin D) := fun τ ↦ residual f s₀ (γ τ)
  let L := evalMatVecCLM (s₁ - s₂)
  have hγ_eq : γ = AffineMap.lineMap s₂ s₁ := by
    ext τ p; simp [γ, AffineMap.lineMap_apply_module]; ring
  have hγ_deriv : ∀ τ : ℝ, HasDerivAt γ (s₁ - s₂) τ := fun τ ↦ by
    rw [hγ_eq]
    exact AffineMap.hasDerivAt_lineMap
  have hJ_cont : Continuous (fun τ : ℝ ↦ residualJacobian f (γ τ)) :=
    (continuous_residualJacobian f hf).comp (continuous_lineSegment s₂ s₁)
  have hJ_int : IntervalIntegrable (fun τ : ℝ ↦ residualJacobian f (γ τ))
      MeasureTheory.volume 0 1 := hJ_cont.intervalIntegrable 0 1
  have hLg_int : IntervalIntegrable (fun τ : ℝ ↦ L (residualJacobian f (γ τ)))
      MeasureTheory.volume 0 1 := (L.continuous.comp hJ_cont).intervalIntegrable 0 1
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := g)
    (f' := fun τ ↦ L (residualJacobian f (γ τ))) (fun τ _ ↦ by
      have hr := hasFDerivAt_residual f s₀ (γ τ)
        (fun t ↦ (hf t).differentiable one_ne_zero _)
      have hcomp := hr.comp_hasDerivAt τ (hγ_deriv τ)
      convert hcomp using 1 <;> rfl)
    hLg_int
  have hcomm := L.intervalIntegral_comp_comm hJ_int
  have hg1 : g 1 = residual f s₀ s₁ := by simp [g, γ]
  have hg0 : g 0 = residual f s₀ s₂ := by simp [g, γ]
  rw [hg1, hg0] at hftc
  rw [← hftc, hcomm]
  rfl

private def coordMatCLM (T D : ℕ) (t : Fin T) :
    (Fin T → Matrix (Fin D) (Fin D) ℝ) →L[ℝ] Matrix (Fin D) (Fin D) ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun J ↦ J t
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }

/-- Difference between `residualJacobian f s₁` and `avgJacobian f s₂ s₁` expressed as a
strictly block-subdiagonal matrix of averaged transition-Jacobian differences (since
`jacMatrix J = 1 - subdiagMatrix J`, `jacMatrix J₁ - jacMatrix J₂ = subdiagMatrix (J₂ - J₁)`). -/
theorem residualJacobian_sub_avgJacobian_eq_subdiagMatrix
    (f : Fin T → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D))
    (hf : ∀ t : Fin T, ContDiff ℝ 1 (f t))
    (s₂ s₁ : EuclideanSpace ℝ (Fin T × Fin D)) :
    residualJacobian f s₁ - avgJacobian f s₂ s₁ =
      subdiagMatrix (fun t ↦ ∫ τ in (0 : ℝ)..1,
        stepJacobian f t (prevState 0 (s₂ + τ • (s₁ - s₂)) t) -
          stepJacobian f t (prevState 0 s₁ t)) := by
  let γ : ℝ → EuclideanSpace ℝ (Fin T × Fin D) := fun τ ↦ s₂ + τ • (s₁ - s₂)
  let G : ℝ → Fin T → Matrix (Fin D) (Fin D) ℝ := fun τ t ↦
    stepJacobian f t (prevState 0 (γ τ) t) - stepJacobian f t (prevState 0 s₁ t)
  have hG_cont : Continuous G := by
    refine continuous_pi fun t ↦ ?_
    have hfun : (fun τ : ℝ ↦ stepJacobian f t (prevState 0 (γ τ) t)) =
        fun τ ↦ toEuclideanMatCLM D (fderiv ℝ (f t) (prevState 0 (γ τ) t)) := by
      ext1 τ; rw [stepJacobian_def]; rfl
    have h1 : Continuous (fun τ : ℝ ↦ stepJacobian f t (prevState 0 (γ τ) t)) := by
      rw [hfun]
      exact (toEuclideanMatCLM D).continuous.comp
        (((hf t).continuous_fderiv one_ne_zero).comp
          ((continuous_prevState_zero t).comp (continuous_lineSegment s₂ s₁)))
    exact h1.sub continuous_const
  have hG_int : IntervalIntegrable G MeasureTheory.volume 0 1 := hG_cont.intervalIntegrable 0 1
  have hJ1_int : IntervalIntegrable (fun _ : ℝ ↦ residualJacobian f s₁)
      MeasureTheory.volume 0 1 := continuous_const.intervalIntegrable 0 1
  have hJγ_int : IntervalIntegrable (fun τ : ℝ ↦ residualJacobian f (γ τ))
      MeasureTheory.volume 0 1 :=
    ((continuous_residualJacobian f hf).comp (continuous_lineSegment s₂ s₁)).intervalIntegrable
      0 1
  have hconst : residualJacobian f s₁ = ∫ _ in (0 : ℝ)..1, residualJacobian f s₁ := by
    simp [intervalIntegral.integral_const]
  have hdiff : residualJacobian f s₁ - avgJacobian f s₂ s₁ =
      ∫ τ in (0 : ℝ)..1, (residualJacobian f s₁ - residualJacobian f (γ τ)) := by
    rw [avgJacobian_def]
    conv_lhs => rw [hconst]
    exact (intervalIntegral.integral_sub hJ1_int hJγ_int).symm
  have hintegrand : (fun τ : ℝ ↦ residualJacobian f s₁ - residualJacobian f (γ τ)) =
      fun τ ↦ subdiagMatrixCLM T D (G τ) := by
    ext1 τ
    rw [residualJacobian_def, residualJacobian_def, jacMatrix_sub]
    rfl
  rw [hdiff, hintegrand, (subdiagMatrixCLM T D).intervalIntegral_comp_comm hG_int]
  change subdiagMatrix (∫ τ in (0 : ℝ)..1, G τ) =
    subdiagMatrix (fun t ↦ ∫ τ in (0 : ℝ)..1, G τ t)
  congr 1
  ext1 t
  have hcoord := (coordMatCLM T D t).intervalIntegral_comp_comm hG_int
  simpa only [coordMatCLM, LinearMap.coe_toContinuousLinearMap',
    LinearMap.coe_mk, AddHom.coe_mk] using hcoord.symm

/-- Blockwise `Matrix.prodBlock` characterization of `residualJacobian f s₁ - avgJacobian f s₂ s₁`.
-/
theorem prodBlock_residualJacobian_sub_avgJacobian
    (f : Fin T → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D))
    (hf : ∀ t : Fin T, ContDiff ℝ 1 (f t))
    (s₂ s₁ : EuclideanSpace ℝ (Fin T × Fin D)) (i j : Fin T) :
    Matrix.prodBlock (residualJacobian f s₁ - avgJacobian f s₂ s₁) i j =
      if j.val + 1 = i.val then
        ∫ τ in (0 : ℝ)..1,
          stepJacobian f i (prevState 0 (s₂ + τ • (s₁ - s₂)) i) -
            stepJacobian f i (prevState 0 s₁ i)
      else 0 := by
  rw [residualJacobian_sub_avgJacobian_eq_subdiagMatrix f hf s₂ s₁, prodBlock_subdiagMatrix]

/-- **DEER error recurrence identity**: when every `f t` is `C¹`,
`deerStep f s₀ s - trueTrajectory f s₀ =
  ((residualJacobian f s)⁻¹ * (residualJacobian f s - avgJacobian f (trueTrajectory f s₀) s))
    (s - trueTrajectory f s₀)`. -/
theorem deerStep_sub_trueTrajectory_eq
    (f : Fin T → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D))
    (hf : ∀ t : Fin T, ContDiff ℝ 1 (f t))
    (s₀ : EuclideanSpace ℝ (Fin D)) (s : EuclideanSpace ℝ (Fin T × Fin D)) :
    deerStep f s₀ s - trueTrajectory f s₀ =
      ((residualJacobian f s)⁻¹ *
        (residualJacobian f s - avgJacobian f (trueTrajectory f s₀) s)).toEuclideanLin
          (s - trueTrajectory f s₀) := by
  let sStar := trueTrajectory f s₀
  let e := s - sStar
  have hres : residual f s₀ s = (avgJacobian f sStar s).toEuclideanLin e := by
    have hsub := residual_sub_eq_avgJacobian_mulVec f hf s₀ s sStar
    simpa only [sStar, residual_trueTrajectory, sub_zero] using hsub
  have hdet : IsUnit (residualJacobian f s).det :=
    (residualJacobian f s).isUnit_iff_isUnit_det.mp (isUnit_residualJacobian f s)
  have hinv_self : ((residualJacobian f s)⁻¹ * residualJacobian f s).toEuclideanLin e = e := by
    rw [Matrix.nonsing_inv_mul _ hdet]
    exact WithLp.ofLp_injective 2 (by simp)
  calc
    deerStep f s₀ s - sStar
      = e - (residualJacobian f s)⁻¹.toEuclideanLin (residual f s₀ s) := by
          rw [deerStep_def]; dsimp only [e]; abel
    _ = ((residualJacobian f s)⁻¹ * residualJacobian f s).toEuclideanLin e -
          ((residualJacobian f s)⁻¹ * avgJacobian f sStar s).toEuclideanLin e := by
          rw [hinv_self, hres, ← Matrix.mul_toEuclideanLin_apply]
    _ = ((residualJacobian f s)⁻¹ * (residualJacobian f s - avgJacobian f sStar s)).toEuclideanLin
          e := by
          rw [Matrix.mul_sub, ← LinearMap.sub_apply, ← map_sub]

end MeanValueTheorem

noncomputable section WeightedNorm

variable {T D : ℕ}

/-- Diagonal half-weight matrix `W^{1/2}` placing `w ^ t.val • 1` on diagonal block `(t, t)`. -/
def diagWeightHalf (T D : ℕ) (w : ℝ) : Matrix (Fin T × Fin D) (Fin T × Fin D) ℝ :=
  Matrix.diagonal fun p : Fin T × Fin D ↦ w ^ p.1.val

/-- Definitional expansion of `Papers.arxiv_2508_16817.diagWeightHalf`. -/
theorem diagWeightHalf_def (T D : ℕ) (w : ℝ) :
    diagWeightHalf T D w = Matrix.diagonal fun p : Fin T × Fin D ↦ w ^ p.1.val := rfl

@[simp, grind =] theorem diagWeightHalf_apply (T D : ℕ) (w : ℝ) (p q : Fin T × Fin D) :
    diagWeightHalf T D w p q = if p = q then w ^ p.1.val else 0 := by
  by_cases h : p = q
  · subst h; simp [diagWeightHalf_def]
  · simp [diagWeightHalf_def, Matrix.diagonal_apply_ne, h]

@[simp, grind =] theorem prodBlock_diagWeightHalf (T D : ℕ) (w : ℝ) (i j : Fin T) :
    Matrix.prodBlock (diagWeightHalf T D w) i j =
      if i = j then w ^ i.val • (1 : Matrix (Fin D) (Fin D) ℝ) else 0 := by
  ext a b
  by_cases hij : i = j
  · subst hij
    by_cases hab : a = b <;> simp [Matrix.prodBlock_apply, hab]
  · simp [Matrix.prodBlock_apply, hij]

@[simp, grind =] theorem diagWeightHalf_one (T D : ℕ) :
    diagWeightHalf T D 1 = 1 := by
  ext p q
  by_cases h : p = q <;> simp [Matrix.one_apply, h]

/-- Multiplication law for `diagWeightHalf`:
`diagWeightHalf T D w₁ * diagWeightHalf T D w₂ = diagWeightHalf T D (w₁ * w₂)`. -/
theorem diagWeightHalf_mul_diagWeightHalf (T D : ℕ) (w₁ w₂ : ℝ) :
    diagWeightHalf T D w₁ * diagWeightHalf T D w₂ = diagWeightHalf T D (w₁ * w₂) := by
  rw [diagWeightHalf_def, diagWeightHalf_def, diagWeightHalf_def, Matrix.diagonal_mul_diagonal]
  congr 1; ext1 p; exact (mul_pow w₁ w₂ p.1.val).symm

/-- Cancellation `diagWeightHalf T D w * diagWeightHalf T D w⁻¹ = 1` for `w ≠ 0`. -/
theorem diagWeightHalf_mul_inv (T D : ℕ) {w : ℝ} (hw : w ≠ 0) :
    diagWeightHalf T D w * diagWeightHalf T D w⁻¹ = 1 := by
  rw [diagWeightHalf_mul_diagWeightHalf, mul_inv_cancel₀ hw, diagWeightHalf_one]

/-- Left cancellation `diagWeightHalf T D w⁻¹ * diagWeightHalf T D w = 1` for `w ≠ 0`. -/
theorem diagWeightHalf_inv_mul (T D : ℕ) {w : ℝ} (hw : w ≠ 0) :
    diagWeightHalf T D w⁻¹ * diagWeightHalf T D w = 1 := by
  rw [diagWeightHalf_mul_diagWeightHalf, inv_mul_cancel₀ hw, diagWeightHalf_one]

/-- Weighted Euclidean trajectory norm `‖v‖_W := ‖W^{1/2} v‖₂`. -/
def weightedTrajNorm (w : ℝ) (v : EuclideanSpace ℝ (Fin T × Fin D)) : ℝ :=
  ‖(diagWeightHalf T D w).toEuclideanLin v‖

/-- Definitional expansion of `Papers.arxiv_2508_16817.weightedTrajNorm`. -/
theorem weightedTrajNorm_def (w : ℝ) (v : EuclideanSpace ℝ (Fin T × Fin D)) :
    weightedTrajNorm w v = ‖(diagWeightHalf T D w).toEuclideanLin v‖ := rfl

/-- Nonnegativity of `Papers.arxiv_2508_16817.weightedTrajNorm`. -/
theorem weightedTrajNorm_nonneg (w : ℝ) (v : EuclideanSpace ℝ (Fin T × Fin D)) :
    0 ≤ weightedTrajNorm w v := norm_nonneg _

@[simp, grind =] theorem weightedTrajNorm_zero (w : ℝ) :
    weightedTrajNorm w (0 : EuclideanSpace ℝ (Fin T × Fin D)) = 0 := by
  simp [weightedTrajNorm_def]

@[simp, grind =] theorem weightedTrajNorm_one (v : EuclideanSpace ℝ (Fin T × Fin D)) :
    weightedTrajNorm 1 v = ‖v‖ := by
  rw [weightedTrajNorm_def, diagWeightHalf_one,
    show (1 : Matrix (Fin T × Fin D) (Fin T × Fin D) ℝ).toEuclideanLin v = v from
      WithLp.ofLp_injective 2 (by simp)]

/-- Weighted operator norm `‖A‖_W := ‖W^{1/2} A W^{-1/2}‖₂`. -/
def weightedMatOpNorm (w : ℝ) (A : Matrix (Fin T × Fin D) (Fin T × Fin D) ℝ) : ℝ :=
  ‖diagWeightHalf T D w * A * diagWeightHalf T D w⁻¹‖

/-- Definitional expansion of `Papers.arxiv_2508_16817.weightedMatOpNorm`. -/
theorem weightedMatOpNorm_def (w : ℝ) (A : Matrix (Fin T × Fin D) (Fin T × Fin D) ℝ) :
    weightedMatOpNorm w A = ‖diagWeightHalf T D w * A * diagWeightHalf T D w⁻¹‖ := rfl

/-- Nonnegativity of `Papers.arxiv_2508_16817.weightedMatOpNorm`. -/
theorem weightedMatOpNorm_nonneg (w : ℝ) (A : Matrix (Fin T × Fin D) (Fin T × Fin D) ℝ) :
    0 ≤ weightedMatOpNorm w A := norm_nonneg _

@[simp, grind =] theorem weightedMatOpNorm_one_weight
    (A : Matrix (Fin T × Fin D) (Fin T × Fin D) ℝ) :
    weightedMatOpNorm 1 A = ‖A‖ := by
  rw [weightedMatOpNorm_def, inv_one, diagWeightHalf_one, Matrix.one_mul, Matrix.mul_one]

/-- Submultiplicativity of `weightedMatOpNorm w` for `0 < w`. -/
theorem weightedMatOpNorm_mul_le {w : ℝ} (hw : 0 < w)
    (A B : Matrix (Fin T × Fin D) (Fin T × Fin D) ℝ) :
    weightedMatOpNorm w (A * B) ≤ weightedMatOpNorm w A * weightedMatOpNorm w B := by
  rw [weightedMatOpNorm_def, weightedMatOpNorm_def, weightedMatOpNorm_def]
  have hsplit : diagWeightHalf T D w * (A * B) * diagWeightHalf T D w⁻¹ =
      (diagWeightHalf T D w * A * diagWeightHalf T D w⁻¹) *
        (diagWeightHalf T D w * B * diagWeightHalf T D w⁻¹) := by
    calc diagWeightHalf T D w * (A * B) * diagWeightHalf T D w⁻¹
      _ = diagWeightHalf T D w * A * (1 * B) * diagWeightHalf T D w⁻¹ := by
          simp only [Matrix.one_mul, Matrix.mul_assoc]
      _ = diagWeightHalf T D w * A * ((diagWeightHalf T D w⁻¹ * diagWeightHalf T D w) * B) *
            diagWeightHalf T D w⁻¹ := by
          rw [diagWeightHalf_inv_mul T D hw.ne']
      _ = (diagWeightHalf T D w * A * diagWeightHalf T D w⁻¹) *
            (diagWeightHalf T D w * B * diagWeightHalf T D w⁻¹) := by
          simp only [Matrix.mul_assoc]
  rw [hsplit]
  exact Matrix.l2_opNorm_mul _ _

/-- Induced operator-norm inequality
`weightedTrajNorm w (A.toEuclideanLin v) ≤ weightedMatOpNorm w A * weightedTrajNorm w v`
for `0 < w`. -/
theorem weightedTrajNorm_mulVec_le {w : ℝ} (hw : 0 < w)
    (A : Matrix (Fin T × Fin D) (Fin T × Fin D) ℝ)
    (v : EuclideanSpace ℝ (Fin T × Fin D)) :
    weightedTrajNorm w (A.toEuclideanLin v) ≤ weightedMatOpNorm w A * weightedTrajNorm w v := by
  rw [weightedTrajNorm_def, weightedTrajNorm_def, weightedMatOpNorm_def]
  have hact : (diagWeightHalf T D w).toEuclideanLin (A.toEuclideanLin v) =
      (diagWeightHalf T D w * A * diagWeightHalf T D w⁻¹).toEuclideanLin
        ((diagWeightHalf T D w).toEuclideanLin v) := by
    rw [← Matrix.mul_toEuclideanLin_apply, ← Matrix.mul_toEuclideanLin_apply, Matrix.mul_assoc,
      diagWeightHalf_inv_mul T D hw.ne', Matrix.mul_one]
  rw [hact]
  exact Matrix.norm_toEuclideanLin_le _ _

private lemma l2_opNorm_diagWeightHalf_le {w : ℝ} (hw : 0 < w) :
    ‖diagWeightHalf T D w‖ ≤ max 1 (w ^ (T - 1)) := by
  rw [diagWeightHalf_def, Matrix.l2_opNorm_diagonal]
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun p ↦ ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hw.le _)]
  by_cases hw1 : w ≤ 1
  · exact (pow_le_one₀ hw.le hw1).trans (le_max_left 1 _)
  · have hwge : 1 ≤ w := le_of_not_ge hw1
    have hp : p.1.val ≤ T - 1 := Nat.le_pred_of_lt p.1.isLt
    exact (pow_le_pow_right₀ hwge hp).trans (le_max_right 1 _)

private lemma one_le_max_self_inv {w : ℝ} (hw : 0 < w) : 1 ≤ max w w⁻¹ := by
  by_cases hw1 : w ≤ 1
  · exact le_trans ((one_le_inv₀ hw).mpr hw1) (le_max_right w w⁻¹)
  · exact le_trans (le_of_not_ge hw1) (le_max_left w w⁻¹)

private lemma max_one_inv_pow_mul_max_one_pow (w : ℝ) (n : ℕ) (hw : 0 < w) :
    max 1 ((w⁻¹) ^ n) * max 1 (w ^ n) = (max w w⁻¹) ^ n := by
  by_cases hw1 : w ≤ 1
  · have hwinv : 1 ≤ w⁻¹ := (one_le_inv₀ hw).mpr hw1
    have hmax : max w w⁻¹ = w⁻¹ := max_eq_right (hw1.trans hwinv)
    rw [max_eq_left (pow_le_one₀ hw.le hw1), mul_one,
      max_eq_right (one_le_pow₀ hwinv), hmax]
  · have hwge : 1 ≤ w := le_of_not_ge hw1
    have hwinv : w⁻¹ ≤ 1 := (inv_le_one_iff₀).mpr (Or.inr hwge)
    have hmax : max w w⁻¹ = w := max_eq_left (hwinv.trans hwge)
    rw [max_eq_left (pow_le_one₀ (inv_nonneg.mpr hw.le) hwinv), one_mul,
      max_eq_right (one_le_pow₀ hwge), hmax]

/-- Two-sided norm equivalence between Euclidean norm and `weightedTrajNorm w` for `0 < w`. -/
theorem weightedTrajNorm_two_sided {w : ℝ} (hw : 0 < w)
    (v : EuclideanSpace ℝ (Fin T × Fin D)) :
    weightedTrajNorm w v ≤ max 1 (w ^ (T - 1)) * ‖v‖ ∧
      ‖v‖ ≤ max 1 ((w⁻¹) ^ (T - 1)) * weightedTrajNorm w v := by
  refine ⟨?_, ?_⟩
  · rw [weightedTrajNorm_def]
    exact (Matrix.norm_toEuclideanLin_le _ _).trans
      (mul_le_mul_of_nonneg_right (l2_opNorm_diagWeightHalf_le hw) (norm_nonneg v))
  · have hact : v = (diagWeightHalf T D w⁻¹).toEuclideanLin
        ((diagWeightHalf T D w).toEuclideanLin v) := by
      rw [← Matrix.mul_toEuclideanLin_apply, diagWeightHalf_inv_mul T D hw.ne']
      exact (WithLp.ofLp_injective 2 (by simp)).symm
    conv_lhs => rw [hact]
    rw [weightedTrajNorm_def]
    exact (Matrix.norm_toEuclideanLin_le _ _).trans
      (mul_le_mul_of_nonneg_right (l2_opNorm_diagWeightHalf_le (inv_pos.mpr hw)) (norm_nonneg _))

/-- Condition-number conversion `‖v‖ ≤ (max w w⁻¹) ^ (T - 1) * weightedTrajNorm w v` for `0 < w`.
-/
theorem norm_le_cond_mul_weightedTrajNorm {w : ℝ} (hw : 0 < w)
    (v : EuclideanSpace ℝ (Fin T × Fin D)) :
    ‖v‖ ≤ (max w w⁻¹) ^ (T - 1) * weightedTrajNorm w v := by
  have h := (weightedTrajNorm_two_sided hw v).2
  have hcond : max 1 ((w⁻¹) ^ (T - 1)) ≤ (max w w⁻¹) ^ (T - 1) := by
    refine max_le (one_le_pow₀ (one_le_max_self_inv hw)) ?_
    exact pow_le_pow_left₀ (inv_nonneg.mpr hw.le) (le_max_right w w⁻¹) _
  exact h.trans (mul_le_mul_of_nonneg_right hcond (weightedTrajNorm_nonneg w v))

/-- Condition-number conversion `weightedTrajNorm w v ≤ (max w w⁻¹) ^ (T - 1) * ‖v‖` for `0 < w`.
-/
theorem weightedTrajNorm_le_cond_mul_norm {w : ℝ} (hw : 0 < w)
    (v : EuclideanSpace ℝ (Fin T × Fin D)) :
    weightedTrajNorm w v ≤ (max w w⁻¹) ^ (T - 1) * ‖v‖ := by
  have h := (weightedTrajNorm_two_sided hw v).1
  have hcond : max 1 (w ^ (T - 1)) ≤ (max w w⁻¹) ^ (T - 1) := by
    refine max_le (one_le_pow₀ (one_le_max_self_inv hw)) ?_
    exact pow_le_pow_left₀ hw.le (le_max_left w w⁻¹) _
  exact h.trans (mul_le_mul_of_nonneg_right hcond (norm_nonneg v))

private lemma diagWeightHalf_conj_subdiagMatrix {w : ℝ} (hw : w ≠ 0)
    (J : Fin T → Matrix (Fin D) (Fin D) ℝ) :
    diagWeightHalf T D w * subdiagMatrix J * diagWeightHalf T D w⁻¹ =
      subdiagMatrix (fun t ↦ w • J t) := by
  ext p q
  rw [diagWeightHalf_def, diagWeightHalf_def, Matrix.mul_assoc, Matrix.diagonal_mul,
    Matrix.mul_diagonal]
  by_cases h : q.1.val + 1 = p.1.val
  · simp only [subdiagMatrix_apply, h, ↓reduceIte, Matrix.smul_apply, smul_eq_mul]
    have hw_pow : w ^ p.1.val * (w⁻¹) ^ q.1.val = w := by
      rw [← h, pow_succ', mul_assoc, ← mul_pow, mul_inv_cancel₀ hw, one_pow, mul_one]
    rw [← mul_assoc, mul_comm (w ^ p.1.val) (J p.1 p.2 q.2), mul_assoc, hw_pow, mul_comm]
  · simp [subdiagMatrix_apply, h]

private lemma diagWeightHalf_conj_subdiagMatrix_pow {w : ℝ} (hw : w ≠ 0)
    (J : Fin T → Matrix (Fin D) (Fin D) ℝ) (k : ℕ) :
    diagWeightHalf T D w * (subdiagMatrix J) ^ k * diagWeightHalf T D w⁻¹ =
      (subdiagMatrix (fun t ↦ w • J t)) ^ k := by
  induction k with
  | zero =>
    rw [pow_zero, pow_zero, Matrix.mul_one, diagWeightHalf_mul_inv T D hw]
  | succ k ih =>
    rw [pow_succ, pow_succ, ← ih]
    calc diagWeightHalf T D w * ((subdiagMatrix J) ^ k * subdiagMatrix J) *
          diagWeightHalf T D w⁻¹
      _ = (diagWeightHalf T D w * (subdiagMatrix J) ^ k * 1) *
            (subdiagMatrix J * diagWeightHalf T D w⁻¹) := by
          simp only [Matrix.mul_one, Matrix.mul_assoc]
      _ = (diagWeightHalf T D w * (subdiagMatrix J) ^ k *
            (diagWeightHalf T D w⁻¹ * diagWeightHalf T D w)) *
            (subdiagMatrix J * diagWeightHalf T D w⁻¹) := by
          rw [diagWeightHalf_inv_mul T D hw]
      _ = (diagWeightHalf T D w * (subdiagMatrix J) ^ k * diagWeightHalf T D w⁻¹) *
            (diagWeightHalf T D w * subdiagMatrix J * diagWeightHalf T D w⁻¹) := by
          simp only [Matrix.mul_assoc]
      _ = (diagWeightHalf T D w * (subdiagMatrix J) ^ k * diagWeightHalf T D w⁻¹) *
            subdiagMatrix (fun t ↦ w • J t) := by
          rw [diagWeightHalf_conj_subdiagMatrix hw J]

private lemma chainProd_smul (w : ℝ) (J : Fin T → Matrix (Fin D) (Fin D) ℝ) (t k : ℕ) :
    chainProd (fun j ↦ w • J j) t k = w ^ k • chainProd J t k := by
  induction k generalizing t with
  | zero => simp
  | succ k ih =>
    rw [chainProd_succ, ih (t - 1), chainProd_succ, pow_succ']
    by_cases ht : t < T
    · simp only [ht, ↓reduceDIte, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        mul_comm (w ^ k) w]
    · simp [ht]

private lemma l2_opNorm_subdiagMatrix_pow_le (K : Fin T → Matrix (Fin D) (Fin D) ℝ) (k : ℕ)
    {M : ℝ} (hM : 0 ≤ M)
    (hbound : ∀ i j : Fin T, j.val + k = i.val → ‖chainProd K i.val k‖ ≤ M) :
    ‖(subdiagMatrix K) ^ k‖ ≤ M := by
  classical
  refine (Matrix.l2_opNorm_le_mul_of_prodBlock_symm ((subdiagMatrix K) ^ k) (γ := 1) (M := M)
    (fun i ↦ ?_) (fun j ↦ ?_) zero_le_one hM (fun i j ↦ ?_)).trans_eq (one_mul M)
  · by_cases hi : k ≤ i.val
    · let j₀ : Fin T := ⟨i.val - k, by omega⟩
      have hsub : (Set.toFinite
          {j : Fin T | Matrix.prodBlock ((subdiagMatrix K) ^ k) i j ≠ 0}).toFinset ⊆ {j₀} := by
        intro j hj
        rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, prodBlock_subdiagMatrix_pow] at hj
        have heq : j.val + k = i.val := by
          by_contra hne
          simp [hne] at hj
        exact Finset.mem_singleton.mpr (Fin.ext (by simp [j₀]; omega))
      exact (Nat.cast_le.mpr
        ((Finset.card_le_card hsub).trans_eq (Finset.card_singleton j₀))).trans_eq Nat.cast_one
    · have hemp : (Set.toFinite
          {j : Fin T | Matrix.prodBlock ((subdiagMatrix K) ^ k) i j ≠ 0}).toFinset = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro j hj
        rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, prodBlock_subdiagMatrix_pow] at hj
        have hne : j.val + k ≠ i.val := by omega
        simp [hne] at hj
      rw [hemp, Finset.card_empty, Nat.cast_zero]
      exact zero_le_one
  · by_cases hj : j.val + k < T
    · let i₀ : Fin T := ⟨j.val + k, hj⟩
      have hsub : (Set.toFinite
          {i : Fin T | Matrix.prodBlock ((subdiagMatrix K) ^ k) i j ≠ 0}).toFinset ⊆ {i₀} := by
        intro i hi
        rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, prodBlock_subdiagMatrix_pow] at hi
        have heq : j.val + k = i.val := by
          by_contra hne
          simp [hne] at hi
        exact Finset.mem_singleton.mpr (Fin.ext heq.symm)
      exact (Nat.cast_le.mpr
        ((Finset.card_le_card hsub).trans_eq (Finset.card_singleton i₀))).trans_eq Nat.cast_one
    · have hemp : (Set.toFinite
          {i : Fin T | Matrix.prodBlock ((subdiagMatrix K) ^ k) i j ≠ 0}).toFinset = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro i hi
        rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, prodBlock_subdiagMatrix_pow] at hi
        have hne : j.val + k ≠ i.val := by omega
        simp [hne] at hi
      rw [hemp, Finset.card_empty, Nat.cast_zero]
      exact zero_le_one
  · rw [prodBlock_subdiagMatrix_pow]
    by_cases h : j.val + k = i.val
    · simp only [h, ↓reduceIte]
      exact hbound i j h
    · simp [h, hM]

/-- Weighted operator-norm bound for strictly block-subdiagonal matrices:
for `0 < w`, if `∀ t, ‖J t‖ ≤ M` (`0 ≤ M`), then `weightedMatOpNorm w (subdiagMatrix J) ≤ w * M`. -/
theorem weightedMatOpNorm_subdiagMatrix_le {w : ℝ} (hw : 0 < w)
    (J : Fin T → Matrix (Fin D) (Fin D) ℝ) {M : ℝ} (hM : 0 ≤ M)
    (hJ : ∀ t : Fin T, ‖J t‖ ≤ M) :
    weightedMatOpNorm w (subdiagMatrix J) ≤ w * M := by
  rw [weightedMatOpNorm_def, diagWeightHalf_conj_subdiagMatrix hw.ne']
  rw [← pow_one (subdiagMatrix (fun t ↦ w • J t))]
  refine l2_opNorm_subdiagMatrix_pow_le (fun t ↦ w • J t) 1 (mul_nonneg hw.le hM) fun i j hij ↦ ?_
  rw [chainProd_one, dite_eq_left_of_eq_true (eq_true i.isLt), Fin.eta, norm_smul,
    Real.norm_eq_abs, abs_of_nonneg hw.le]
  exact mul_le_mul_of_nonneg_left (hJ i) hw.le

/-- Weighted operator-norm bound on `residualJacobian f s₁ - avgJacobian f s₂ s₁`:
`weightedMatOpNorm w (residualJacobian f s₁ - avgJacobian f s₂ s₁) ≤ 2 * w * ρ`. -/
theorem weightedMatOpNorm_residualJacobian_sub_avgJacobian_le
    (f : Fin T → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D))
    (hf : ∀ t : Fin T, ContDiff ℝ 1 (f t))
    {ρ w : ℝ} (hρ : 0 ≤ ρ) (hw : 0 < w)
    (hstep : ∀ (t : Fin T) (s : EuclideanSpace ℝ (Fin T × Fin D)),
      0 < t.val → ‖stepJacobian f t (prevState 0 s t)‖ ≤ ρ)
    (s₂ s₁ : EuclideanSpace ℝ (Fin T × Fin D)) :
    weightedMatOpNorm w (residualJacobian f s₁ - avgJacobian f s₂ s₁) ≤ 2 * w * ρ := by
  rw [residualJacobian_sub_avgJacobian_eq_subdiagMatrix f hf s₂ s₁]
  let G : Fin T → Matrix (Fin D) (Fin D) ℝ := fun t ↦
    if 0 < t.val then
      ∫ τ in (0 : ℝ)..1,
        stepJacobian f t (prevState 0 (s₂ + τ • (s₁ - s₂)) t) -
          stepJacobian f t (prevState 0 s₁ t)
    else 0
  have hsub : subdiagMatrix (fun t ↦ ∫ τ in (0 : ℝ)..1,
      stepJacobian f t (prevState 0 (s₂ + τ • (s₁ - s₂)) t) -
        stepJacobian f t (prevState 0 s₁ t)) = subdiagMatrix G := by
    ext p q
    by_cases h : q.1.val + 1 = p.1.val
    · have hp : 0 < p.1.val := by omega
      simp [subdiagMatrix_apply, G, h, hp]
    · simp [subdiagMatrix_apply, h]
  rw [hsub]
  refine (weightedMatOpNorm_subdiagMatrix_le hw G (mul_nonneg zero_le_two hρ) fun t ↦ ?_).trans_eq
    (by ring)
  by_cases ht : 0 < t.val
  · simp only [G, ht, ↓reduceIte]
    have hnorm : ∀ τ ∈ Set.uIoc (0 : ℝ) 1,
        ‖stepJacobian f t (prevState 0 (s₂ + τ • (s₁ - s₂)) t) -
          stepJacobian f t (prevState 0 s₁ t)‖ ≤ 2 * ρ := fun τ _ ↦ by
      calc ‖stepJacobian f t (prevState 0 (s₂ + τ • (s₁ - s₂)) t) -
            stepJacobian f t (prevState 0 s₁ t)‖
        _ ≤ ‖stepJacobian f t (prevState 0 (s₂ + τ • (s₁ - s₂)) t)‖ +
              ‖stepJacobian f t (prevState 0 s₁ t)‖ := norm_sub_le _ _
        _ ≤ ρ + ρ := add_le_add (hstep t _ ht) (hstep t s₁ ht)
        _ = 2 * ρ := (two_mul ρ).symm
    simpa only [sub_zero, abs_one, mul_one] using
      intervalIntegral.norm_integral_le_of_norm_le_const hnorm
  · simp only [G, ht, ↓reduceIte, norm_zero]
    positivity

/-- Weighted operator-norm bound on `(jacMatrix J)⁻¹`:
if `0 < w`, `1 ≤ a`, `0 ≤ r`, `w * r < 1`, and `‖chainProd J t k‖ ≤ a * r ^ k` for `k ≤ t < T`,
then `weightedMatOpNorm w (jacMatrix J)⁻¹ ≤ a * (1 - (w * r) ^ T) / (1 - w * r)`. -/
theorem weightedMatOpNorm_jacMatrix_inv_le {w a r : ℝ}
    (hw : 0 < w) (ha : 1 ≤ a) (hr : 0 ≤ r) (hwr : w * r < 1)
    (J : Fin T → Matrix (Fin D) (Fin D) ℝ)
    (hchain : ∀ t k : ℕ, k ≤ t → t < T → ‖chainProd J t k‖ ≤ a * r ^ k) :
    weightedMatOpNorm w (jacMatrix J)⁻¹ ≤ a * (1 - (w * r) ^ T) / (1 - w * r) := by
  rw [weightedMatOpNorm_def, jacMatrix_inv_eq_sum_pow, Matrix.mul_sum, Matrix.sum_mul]
  simp_rw [diagWeightHalf_conj_subdiagMatrix_pow hw.ne' J]
  have hterm : ∀ k ∈ Finset.range T,
      ‖(subdiagMatrix (fun t ↦ w • J t)) ^ k‖ ≤ a * (w * r) ^ k := fun k _ ↦ by
    refine l2_opNorm_subdiagMatrix_pow_le (fun t ↦ w • J t) k
      (mul_nonneg (zero_le_one.trans ha) (pow_nonneg (mul_nonneg hw.le hr) k)) fun i j hij ↦ ?_
    rw [chainProd_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hw.le k)]
    have hk : k ≤ i.val := by omega
    have hle := hchain i.val k hk i.isLt
    calc w ^ k * ‖chainProd J i.val k‖
      _ ≤ w ^ k * (a * r ^ k) := mul_le_mul_of_nonneg_left hle (pow_nonneg hw.le k)
      _ = a * (w * r) ^ k := by rw [mul_pow]; ring
  calc ‖∑ k ∈ Finset.range T, (subdiagMatrix (fun t ↦ w • J t)) ^ k‖
    _ ≤ ∑ k ∈ Finset.range T, ‖(subdiagMatrix (fun t ↦ w • J t)) ^ k‖ := norm_sum_le _ _
    _ ≤ ∑ k ∈ Finset.range T, a * (w * r) ^ k := Finset.sum_le_sum hterm
    _ = a * ∑ k ∈ Finset.range T, (w * r) ^ k := (Finset.mul_sum _ _ _).symm
    _ = a * (((w * r) ^ T - 1) / (w * r - 1)) := by rw [geom_sum_eq hwr.ne]
    _ = a * (1 - (w * r) ^ T) / (1 - w * r) := by
        have h1 : w * r - 1 = -(1 - w * r) := by ring
        have h2 : (w * r) ^ T - 1 = -(1 - (w * r) ^ T) := by ring
        rw [h1, h2, neg_div_neg_eq, mul_div_assoc]

end WeightedNorm

noncomputable section Convergence

variable {T D : ℕ}

private lemma deer_weighted_contraction_of_bounds
    (f : Fin T → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D))
    (hf : ∀ t : Fin T, ContDiff ℝ 1 (f t))
    {w a ρ r β : ℝ} (hw : 0 < w) (ha : 1 ≤ a) (hρ : 0 ≤ ρ) (hr : 0 ≤ r)
    (hwr : w * r < 1) (hβ_nonneg : 0 ≤ β)
    (hstep : ∀ (t : Fin T) (s : EuclideanSpace ℝ (Fin T × Fin D)),
      0 < t.val → ‖stepJacobian f t (prevState 0 s t)‖ ≤ ρ)
    (hchain : ∀ (s : EuclideanSpace ℝ (Fin T × Fin D)) (t k : ℕ),
      k ≤ t → t < T → ‖chainProd (fun j ↦ stepJacobian f j (prevState 0 s j)) t k‖ ≤ a * r ^ k)
    (hcontract : a * (1 - (w * r) ^ T) / (1 - w * r) * (2 * w * ρ) ≤ β)
    (s₀ : EuclideanSpace ℝ (Fin D)) (sInit : EuclideanSpace ℝ (Fin T × Fin D)) (i : ℕ) :
    ‖deerIter f s₀ sInit i - trueTrajectory f s₀‖ ≤
      (max w w⁻¹) ^ (T - 1) * β ^ i * ‖sInit - trueTrajectory f s₀‖ := by
  have hstep_w : ∀ s : EuclideanSpace ℝ (Fin T × Fin D),
      weightedTrajNorm w (deerStep f s₀ s - trueTrajectory f s₀) ≤
        β * weightedTrajNorm w (s - trueTrajectory f s₀) := fun s ↦ by
    rw [deerStep_sub_trueTrajectory_eq f hf s₀ s]
    have hmulVec := weightedTrajNorm_mulVec_le hw
      ((residualJacobian f s)⁻¹ * (residualJacobian f s - avgJacobian f (trueTrajectory f s₀) s))
      (s - trueTrajectory f s₀)
    have hmat := weightedMatOpNorm_mul_le hw
      (residualJacobian f s)⁻¹ (residualJacobian f s - avgJacobian f (trueTrajectory f s₀) s)
    have hJinv : weightedMatOpNorm w (residualJacobian f s)⁻¹ ≤
        a * (1 - (w * r) ^ T) / (1 - w * r) := by
      rw [residualJacobian_def]
      exact weightedMatOpNorm_jacMatrix_inv_le hw ha hr hwr _ (hchain s)
    have hJsub :
        weightedMatOpNorm w (residualJacobian f s - avgJacobian f (trueTrajectory f s₀) s) ≤
          2 * w * ρ :=
      weightedMatOpNorm_residualJacobian_sub_avgJacobian_le f hf hρ hw hstep (trueTrajectory f s₀) s
    have hprod : weightedMatOpNorm w ((residualJacobian f s)⁻¹ *
        (residualJacobian f s - avgJacobian f (trueTrajectory f s₀) s)) ≤ β :=
      hmat.trans ((mul_le_mul hJinv hJsub (weightedMatOpNorm_nonneg _ _)
        (div_nonneg (mul_nonneg (zero_le_one.trans ha)
          (sub_nonneg.mpr (pow_le_one₀ (mul_nonneg hw.le hr) hwr.le)))
          (sub_pos.mpr hwr).le)).trans hcontract)
    exact hmulVec.trans (mul_le_mul_of_nonneg_right hprod (weightedTrajNorm_nonneg w _))
  have hiter_w : ∀ k : ℕ,
      weightedTrajNorm w (deerIter f s₀ sInit k - trueTrajectory f s₀) ≤
        β ^ k * weightedTrajNorm w (sInit - trueTrajectory f s₀) := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [deerIter_succ, pow_succ']
      exact (hstep_w (deerIter f s₀ sInit k)).trans
        ((mul_le_mul_of_nonneg_left ih hβ_nonneg).trans_eq (mul_assoc _ _ _).symm)
  have htwo := (weightedTrajNorm_two_sided hw (sInit - trueTrajectory f s₀)).1
  have htwo_i :=
    (weightedTrajNorm_two_sided hw (deerIter f s₀ sInit i - trueTrajectory f s₀)).2
  calc ‖deerIter f s₀ sInit i - trueTrajectory f s₀‖
    _ ≤ max 1 ((w⁻¹) ^ (T - 1)) *
          weightedTrajNorm w (deerIter f s₀ sInit i - trueTrajectory f s₀) := htwo_i
    _ ≤ max 1 ((w⁻¹) ^ (T - 1)) * (β ^ i * weightedTrajNorm w (sInit - trueTrajectory f s₀)) :=
        mul_le_mul_of_nonneg_left (hiter_w i) (le_trans zero_le_one (le_max_left 1 _))
    _ ≤ max 1 ((w⁻¹) ^ (T - 1)) *
          (β ^ i * (max 1 (w ^ (T - 1)) * ‖sInit - trueTrajectory f s₀‖)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left htwo (pow_nonneg hβ_nonneg i))
          (le_trans zero_le_one (le_max_left 1 _))
    _ = (max 1 ((w⁻¹) ^ (T - 1)) * max 1 (w ^ (T - 1))) * β ^ i *
          ‖sInit - trueTrajectory f s₀‖ := by ring
    _ = (max w w⁻¹) ^ (T - 1) * β ^ i * ‖sInit - trueTrajectory f s₀‖ := by
        rw [max_one_inv_pow_mul_max_one_pow w (T - 1) hw]

/-- Explicit-rate global linear convergence of DEER:
for any `β ∈ (0, 1)`, taking `ρ := a * Real.exp lam` and
`w := β / (2 * ρ * a + β * Real.exp lam)` yields `0 < w`, `w * Real.exp lam < 1`,
`2 * a * w * ρ / (1 - w * Real.exp lam) = β`, `1 ≤ (max w w⁻¹) ^ (T - 1)`, and global linear
convergence with overshoot `(max w w⁻¹) ^ (T - 1)` and rate `β`; whenever `w ≤ 1`, the overshoot
is bounded by `(w⁻¹) ^ T = ((2 * ρ * a + β * Real.exp lam) / β) ^ T`. -/
theorem deer_converges_globally_of_beta
    (hT : 0 < T) (hD : 0 < D)
    (f : Fin T → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D))
    (hf : ∀ t : Fin T, ContDiff ℝ 1 (f t))
    {a b lam β : ℝ} (hlle : HasLLERegularity f a b lam)
    (hβ : β ∈ Set.Ioo (0 : ℝ) 1) :
    let ρ : ℝ := a * Real.exp lam
    let w : ℝ := β / (2 * ρ * a + β * Real.exp lam)
    0 < w ∧ w * Real.exp lam < 1 ∧
      2 * a * w * ρ / (1 - w * Real.exp lam) = β ∧
      1 ≤ (max w w⁻¹) ^ (T - 1) ∧
      (∀ (s₀ : EuclideanSpace ℝ (Fin D)) (sInit : EuclideanSpace ℝ (Fin T × Fin D)) (i : ℕ),
        ‖deerIter f s₀ sInit i - trueTrajectory f s₀‖ ≤
          (max w w⁻¹) ^ (T - 1) * β ^ i * ‖sInit - trueTrajectory f s₀‖) ∧
      (w ≤ 1 → (max w w⁻¹) ^ (T - 1) ≤ (w⁻¹) ^ T ∧
        (w⁻¹) ^ T = ((2 * ρ * a + β * Real.exp lam) / β) ^ T) := by
  dsimp only
  have hbound := (hasLLERegularity_iff.mp hlle).2.2.2
  have ha : 1 ≤ a := by
    have h00 := (hbound 0 0 (Nat.zero_le 0) hT 0).2
    rw [chainProd_zero, Nat.cast_zero, mul_zero, Real.exp_zero, mul_one] at h00
    have h1 : 1 ≤ ‖(1 : Matrix (Fin D) (Fin D) ℝ)‖ := by
      simpa only [Matrix.one_apply_eq, norm_one] using
        Matrix.norm_apply_le_l2_opNorm (1 : Matrix (Fin D) (Fin D) ℝ) ⟨0, hD⟩ ⟨0, hD⟩
    exact h1.trans h00
  have hβ_pos : 0 < β := hβ.1
  set ρ : ℝ := a * Real.exp lam
  set denom : ℝ := 2 * ρ * a + β * Real.exp lam
  set w : ℝ := β / denom
  have hexp_pos : 0 < Real.exp lam := Real.exp_pos lam
  have hρ_pos : 0 < ρ := mul_pos (lt_of_lt_of_le zero_lt_one ha) hexp_pos
  have h2ρa_pos : 0 < 2 * ρ * a :=
    mul_pos (mul_pos zero_lt_two hρ_pos) (lt_of_lt_of_le zero_lt_one ha)
  have hdenom_pos : 0 < denom := add_pos h2ρa_pos (mul_pos hβ_pos hexp_pos)
  have hw_pos : 0 < w := div_pos hβ_pos hdenom_pos
  have hwr_lt : w * Real.exp lam < 1 := by
    rw [show w * Real.exp lam = (β * Real.exp lam) / denom by simp [w]; ring]
    exact (div_lt_one hdenom_pos).mpr (lt_add_of_pos_left _ h2ρa_pos)
  have hcons : 2 * a * w * ρ / (1 - w * Real.exp lam) = β := by
    have h1 : 1 - w * Real.exp lam = (2 * ρ * a) / denom := by
      simp only [w]
      field_simp [hdenom_pos.ne']
      simp [denom]
    rw [h1]
    simp only [w]
    field_simp [hdenom_pos.ne', h2ρa_pos.ne']
  have hcond_ge_one : 1 ≤ (max w w⁻¹) ^ (T - 1) := one_le_pow₀ (one_le_max_self_inv hw_pos)
  have hstep : ∀ (t : Fin T) (s : EuclideanSpace ℝ (Fin T × Fin D)),
      0 < t.val → ‖stepJacobian f t (prevState 0 s t)‖ ≤ ρ := fun t s ht ↦ by
    have h1 := (hbound t.val 1 ht t.isLt s).2
    rw [chainProd_one, dite_eq_left_of_eq_true (eq_true t.isLt), Fin.eta, Nat.cast_one,
      mul_one] at h1
    exact h1
  have hchain : ∀ (s : EuclideanSpace ℝ (Fin T × Fin D)) (t k : ℕ),
      k ≤ t → t < T → ‖chainProd (fun j ↦ stepJacobian f j (prevState 0 s j)) t k‖ ≤
        a * (Real.exp lam) ^ k := fun s t k hkt htT ↦ by
    have h1 := (hbound t k hkt htT s).2
    rwa [mul_comm lam (k : ℝ), Real.exp_nat_mul] at h1
  have hcontract :
      a * (1 - (w * Real.exp lam) ^ T) / (1 - w * Real.exp lam) * (2 * w * ρ) ≤ β := by
    have hpow_nonneg : 0 ≤ (w * Real.exp lam) ^ T := pow_nonneg (mul_nonneg hw_pos.le hexp_pos.le) T
    calc a * (1 - (w * Real.exp lam) ^ T) / (1 - w * Real.exp lam) * (2 * w * ρ)
      _ = (2 * a * w * ρ / (1 - w * Real.exp lam)) * (1 - (w * Real.exp lam) ^ T) := by ring
      _ = β * (1 - (w * Real.exp lam) ^ T) := by rw [hcons]
      _ ≤ β * 1 := mul_le_mul_of_nonneg_left (sub_le_self 1 hpow_nonneg) hβ_pos.le
      _ = β := mul_one β
  refine ⟨hw_pos, hwr_lt, hcons, hcond_ge_one, fun s₀ sInit i ↦ ?_, fun hw1 ↦ ?_⟩
  · exact deer_weighted_contraction_of_bounds f hf hw_pos ha hρ_pos.le hexp_pos.le hwr_lt
      hβ_pos.le hstep hchain hcontract s₀ sInit i
  · have hwinv_ge : 1 ≤ w⁻¹ := (one_le_inv₀ hw_pos).mpr hw1
    have hmax : max w w⁻¹ = w⁻¹ := max_eq_right (hw1.trans hwinv_ge)
    refine ⟨?_, by simp [w, inv_div]⟩
    rw [hmax, ← Nat.sub_add_cancel hT, pow_succ]
    exact le_mul_of_one_le_right (pow_nonneg (inv_nonneg.mpr hw_pos.le) _) hwinv_ge

/-- **Global linear convergence of DEER**:
under `0 < T`, `0 < D`, `C¹` transition maps, and finite-time LLE regularity
`HasLLERegularity f a b lam`, there exist constants `1 ≤ χ` and `0 < β < 1` (independent of
`s₀`, `sInit`, and `i`) such that for all initial conditions `s₀`, initial trajectories `sInit`,
and iterations `i`,
`‖deerIter f s₀ sInit i - trueTrajectory f s₀‖ ≤ χ * β ^ i * ‖sInit - trueTrajectory f s₀‖`. -/
theorem deer_converges_globally
    (hT : 0 < T) (hD : 0 < D)
    (f : Fin T → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D))
    (hf : ∀ t : Fin T, ContDiff ℝ 1 (f t))
    {a b lam : ℝ} (hlle : HasLLERegularity f a b lam) :
    ∃ (χ : ℝ) (β : ℝ), 1 ≤ χ ∧ 0 < β ∧ β < 1 ∧
      ∀ (s₀ : EuclideanSpace ℝ (Fin D)) (sInit : EuclideanSpace ℝ (Fin T × Fin D)) (i : ℕ),
        ‖deerIter f s₀ sInit i - trueTrajectory f s₀‖ ≤
          χ * β ^ i * ‖sInit - trueTrajectory f s₀‖ := by
  let β : ℝ := 1 / 2
  have hβ : β ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hres := deer_converges_globally_of_beta hT hD f hf hlle hβ
  dsimp only at hres
  rcases hres with ⟨_, _, _, hχ, hconv, _⟩
  exact ⟨_, β, hχ, hβ.1, hβ.2, hconv⟩

/-- **Zero-overshoot strong-contraction regime**:
if every `f t` is `C¹`, `0 < β < 1`, `‖stepJacobian f t (prevState 0 s t)‖ ≤ Real.exp lam` for all
`0 < t.val`, and `lam ≤ Real.log (β / (2 + β))`, then `lam < -Real.log 3`, the weight `w = 1`
yields contraction rate `≤ β`, and DEER converges globally with zero overshoot:
`‖deerIter f s₀ sInit i - trueTrajectory f s₀‖ ≤ β ^ i * ‖sInit - trueTrajectory f s₀‖`. -/
theorem deer_converges_no_overshoot_of_le_log
    (f : Fin T → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D))
    (hf : ∀ t : Fin T, ContDiff ℝ 1 (f t))
    {lam β : ℝ} (hβ₀ : 0 < β) (hβ₁ : β < 1)
    (hstep : ∀ (t : Fin T) (s : EuclideanSpace ℝ (Fin T × Fin D)),
      0 < t.val → ‖stepJacobian f t (prevState 0 s t)‖ ≤ Real.exp lam)
    (hlam : lam ≤ Real.log (β / (2 + β))) :
    lam < -Real.log 3 ∧
      (1 : ℝ) * Real.exp lam < 1 ∧
      2 * (1 : ℝ) * 1 * (Real.exp lam) / (1 - 1 * Real.exp lam) ≤ β ∧
      ∀ (s₀ : EuclideanSpace ℝ (Fin D)) (sInit : EuclideanSpace ℝ (Fin T × Fin D)) (i : ℕ),
        ‖deerIter f s₀ sInit i - trueTrajectory f s₀‖ ≤
          β ^ i * ‖sInit - trueTrajectory f s₀‖ := by
  have h2β_pos : 0 < 2 + β := by linarith
  have hfrac_pos : 0 < β / (2 + β) := div_pos hβ₀ h2β_pos
  have hfrac_lt : β / (2 + β) < 1 / 3 := by
    rw [div_lt_div_iff₀ h2β_pos (by norm_num)]
    linarith
  have hlam_lt : lam < -Real.log 3 := by
    have hlog := Real.log_lt_log hfrac_pos hfrac_lt
    rw [one_div, Real.log_inv] at hlog
    exact hlam.trans_lt hlog
  have hexp_le : Real.exp lam ≤ β / (2 + β) := by
    calc Real.exp lam ≤ Real.exp (Real.log (β / (2 + β))) := Real.exp_le_exp.mpr hlam
      _ = β / (2 + β) := Real.exp_log hfrac_pos
  have hexp_lt : Real.exp lam < 1 := hexp_le.trans_lt (hfrac_lt.trans (by norm_num))
  have h1_exp_lt : (1 : ℝ) * Real.exp lam < 1 := by simpa only [one_mul] using hexp_lt
  have hden_pos : 0 < 1 - Real.exp lam := sub_pos.mpr hexp_lt
  have hrate : 2 * (1 : ℝ) * 1 * (Real.exp lam) / (1 - 1 * Real.exp lam) ≤ β := by
    rw [one_mul, mul_one, mul_one, div_le_iff₀ hden_pos]
    have hmul : (2 + β) * Real.exp lam ≤ β := by
      have := mul_le_mul_of_nonneg_left hexp_le h2β_pos.le
      rwa [mul_div_cancel₀ _ h2β_pos.ne'] at this
    linarith
  have hchain : ∀ (s : EuclideanSpace ℝ (Fin T × Fin D)) (t k : ℕ),
      k ≤ t → t < T → ‖chainProd (fun j ↦ stepJacobian f j (prevState 0 s j)) t k‖ ≤
        (1 : ℝ) * (Real.exp lam) ^ k := fun s t k hkt htT ↦ by
    induction k generalizing t with
    | zero =>
      rw [chainProd_zero, pow_zero, mul_one]
      exact Matrix.l2_opNorm_one_le
    | succ k ih =>
      have ht_pos : 0 < t := by omega
      have ht_sub : t - 1 < T := by omega
      have hk_sub : k ≤ t - 1 := by omega
      rw [chainProd_succ, dite_eq_left_of_eq_true (eq_true htT), pow_succ', one_mul]
      refine (Matrix.l2_opNorm_mul _ _).trans ?_
      have h1 := hstep ⟨t, htT⟩ s ht_pos
      have h2 := ih (t - 1) hk_sub ht_sub
      rw [one_mul] at h2
      exact mul_le_mul h1 h2 (norm_nonneg _) (Real.exp_pos lam).le
  have hcontract : (1 : ℝ) * (1 - ((1 : ℝ) * Real.exp lam) ^ T) / (1 - 1 * Real.exp lam) *
      (2 * 1 * Real.exp lam) ≤ β := by
    have hpow_nonneg : 0 ≤ ((1 : ℝ) * Real.exp lam) ^ T :=
      pow_nonneg (mul_nonneg zero_le_one (Real.exp_pos lam).le) T
    have hrhs : (1 : ℝ) * (1 - ((1 : ℝ) * Real.exp lam) ^ T) / (1 - 1 * Real.exp lam) *
        (2 * 1 * Real.exp lam) =
        (2 * (1 : ℝ) * 1 * Real.exp lam / (1 - 1 * Real.exp lam)) *
          (1 - ((1 : ℝ) * Real.exp lam) ^ T) := by ring
    rw [hrhs]
    calc (2 * (1 : ℝ) * 1 * Real.exp lam / (1 - 1 * Real.exp lam)) *
          (1 - ((1 : ℝ) * Real.exp lam) ^ T)
      _ ≤ β * 1 := mul_le_mul hrate (sub_le_self 1 hpow_nonneg)
          (sub_nonneg.mpr (pow_le_one₀ (mul_nonneg zero_le_one (Real.exp_pos lam).le) h1_exp_lt.le))
          hβ₀.le
      _ = β := mul_one β
  refine ⟨hlam_lt, h1_exp_lt, hrate, fun s₀ sInit i ↦ ?_⟩
  have hconv := deer_weighted_contraction_of_bounds f hf (w := 1) (a := 1) (ρ := Real.exp lam)
    (r := Real.exp lam) zero_lt_one le_rfl (Real.exp_pos lam).le (Real.exp_pos lam).le
    h1_exp_lt hβ₀.le hstep hchain hcontract s₀ sInit i
  simpa only [inv_one, max_self, one_pow, one_mul] using hconv

end Convergence

end Papers.arxiv_2508_16817

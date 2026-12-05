module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lahcen El Bourkhissi, Ion Necoara,
   "Convergence rates for an inexact linearized ADMM for nonsmooth nonconvex optimization with
   nonlinear equality constraints", arXiv:2503.01060v1, https://arxiv.org/abs/2503.01060v1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_01060.Defs

import PaperLib.Optimization.NonlinearProgramming.MeritFunction
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Dual

/-!
# Smooth Coupling Gradients, Lipschitz Constants, and Quadratic Majorization (`arXiv:2503.01060v1`)

Uniform gradient and Jacobian bounds on compact sets, exact total and partial derivatives of the
smooth augmented-Lagrangian coupling term `ψ_ρ`, the explicit Lipschitz constant `L_ψ` of `∇ψ_ρ`,
and the quadratic majorization bounds justifying dynamic proximal parameters `β ≤ 2 L_ψ` and
`θ ≤ 2 L_h` in iL-ADMM.

## Main declarations

- `Papers.arxiv_2503_01060.ConstrainedOptProblem.exists_grad_bounds_of_smoothAssump`:
  uniform gradient and Jacobian norm bounds on compact sets under `SatisfiesSmoothAssump`.
- `Papers.arxiv_2503_01060.ConstrainedOptProblem.hasFDerivAt_psiRho`,
  `Papers.arxiv_2503_01060.ConstrainedOptProblem.hasGradientAt_psiRho`,
  `Papers.arxiv_2503_01060.ConstrainedOptProblem.hasGradientAt_psiRho_x`,
  `Papers.arxiv_2503_01060.ConstrainedOptProblem.hasGradientAt_psiRho_y`,
  `Papers.arxiv_2503_01060.ConstrainedOptProblem.hasGradientAt_psiRho_lam`:
  exact Fréchet derivative and partial gradients of `ψ_ρ`.
- `Papers.arxiv_2503_01060.ConstrainedOptProblem.psiLipConst`,
  `Papers.arxiv_2503_01060.ConstrainedOptProblem.lipschitz_gradPsiRho`,
  `Papers.arxiv_2503_01060.ConstrainedOptProblem.norm_gradXPsiRho_sub_le`,
  `Papers.arxiv_2503_01060.ConstrainedOptProblem.norm_gradXPsiRho_sub_le_same`:
  explicit Lipschitz constant `L_ψ` for `∇ψ_ρ` and `∇_x ψ_ρ`.
- `Papers.arxiv_2503_01060.ConstrainedOptProblem.h_sub_linearize_le`,
  `Papers.arxiv_2503_01060.ConstrainedOptProblem.psiRho_sub_linearize_le`,
  `Papers.arxiv_2503_01060.ConstrainedOptProblem.psiRho_sub_linearize_le_of_smoothAssump`:
  segment quadratic upper bounds for dynamic proximal parameters via `PaperLib`'s descent lemma.

## Source correspondence

Formalizes Section 2 (`assump_conseq`, gradients of `ψ_ρ`, Remark 1) and Section 3 Remark 2
(`strange_assum`, `bounds_beta_theta`) of `arXiv:2503.01060v1`
(`revision1.tex`).

## Formalization Notes

See `README.md#formalization-notes`.
-/

namespace Papers.arxiv_2503_01060

open Filter Set
open scoped Topology RealInnerProductSpace

public section

private lemma toDual_eq_innerSL {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (v : H) :
    InnerProductSpace.toDual ℝ H v = innerSL ℝ v := by
  ext w; rfl

namespace ConstrainedOptProblem

variable {n p m : ℕ} (P : ConstrainedOptProblem n p m)

/-! ### Gradient and Jacobian Norm Bounds on Compact Sets -/

/-- Uniform bounds `‖∇h(y)‖ ≤ M_h` and `‖∇F(x)‖ ≤ M_F` on compact sets `Sy`, `Sx`
under `SatisfiesSmoothAssump`. -/
theorem exists_grad_bounds_of_smoothAssump
    {Sx : Set (EuclideanSpace ℝ (Fin n))} {Sy : Set (EuclideanSpace ℝ (Fin p))}
    {σ Lf Lh LF : ℝ} (hsmooth : P.SatisfiesSmoothAssump Sx Sy σ Lf Lh LF) :
    ∃ Mh > (0 : ℝ), ∃ MF > (0 : ℝ),
      (∀ y ∈ Sy, ‖gradient P.h y‖ ≤ Mh) ∧ (∀ x ∈ Sx, ‖fderiv ℝ P.F x‖ ≤ MF) := by
  have hMh : ∃ Mh > (0 : ℝ), ∀ y ∈ Sy, ‖gradient P.h y‖ ≤ Mh := by
    rcases Sy.eq_empty_or_nonempty with rfl | ⟨y₀, hy₀⟩
    · exact ⟨1, zero_lt_one, fun _ h ↦ False.elim h⟩
    · obtain ⟨R, hR⟩ := hsmooth.compact_Sy.isBounded.subset_closedBall y₀
      refine ⟨‖gradient P.h y₀‖ + Lh * max R 0 + 1,
        by have := hsmooth.Lh_pos; positivity, fun y hy ↦ ?_⟩
      have hdist : ‖y - y₀‖ ≤ max R 0 := by
        have hmem := Metric.mem_closedBall.1 (hR hy)
        rw [dist_eq_norm] at hmem
        exact hmem.trans (le_max_left R 0)
      have htri := norm_sub_norm_le (gradient P.h y) (gradient P.h y₀)
      have hlip := hsmooth.lip_grad_h y hy y₀ hy₀
      nlinarith [hsmooth.Lh_pos]
  have hMF : ∃ MF > (0 : ℝ), ∀ x ∈ Sx, ‖fderiv ℝ P.F x‖ ≤ MF := by
    rcases Sx.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
    · exact ⟨1, zero_lt_one, fun _ h ↦ False.elim h⟩
    · obtain ⟨R, hR⟩ := hsmooth.compact_Sx.isBounded.subset_closedBall x₀
      refine ⟨‖fderiv ℝ P.F x₀‖ + LF * max R 0 + 1,
        by have := hsmooth.LF_pos; positivity, fun x hx ↦ ?_⟩
      have hdist : ‖x - x₀‖ ≤ max R 0 := by
        have hmem := Metric.mem_closedBall.1 (hR hx)
        rw [dist_eq_norm] at hmem
        exact hmem.trans (le_max_left R 0)
      have htri := norm_sub_norm_le (fderiv ℝ P.F x) (fderiv ℝ P.F x₀)
      have hlip := hsmooth.lip_fderiv_F x hx x₀ hx₀
      nlinarith [hsmooth.LF_pos]
  obtain ⟨Mh, hMh_pos, hMh_bd⟩ := hMh
  obtain ⟨MF, hMF_pos, hMF_bd⟩ := hMF
  exact ⟨Mh, hMh_pos, MF, hMF_pos, hMh_bd, hMF_bd⟩

/-! ### Gradients of `ψ_ρ` and Explicit Lipschitz Constant `L_ψ` -/

private noncomputable def pdXCLM {n p m : ℕ} :
    PrimalDualSpace n p m →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin n))
    (WithLp 2 (EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin m)))).comp
    (WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ (Fin n))
      (WithLp 2 (EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin m)))).toContinuousLinearMap

private noncomputable def pdYCLM {n p m : ℕ} :
    PrimalDualSpace n p m →L[ℝ] EuclideanSpace ℝ (Fin p) :=
  (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin p)) (EuclideanSpace ℝ (Fin m))).comp
    ((WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ (Fin p))
      (EuclideanSpace ℝ (Fin m))).toContinuousLinearMap.comp
      ((ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin n))
        (WithLp 2 (EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin m)))).comp
        (WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ (Fin n))
          (WithLp 2 (EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin m)))).toContinuousLinearMap))

private noncomputable def pdLamCLM {n p m : ℕ} :
    PrimalDualSpace n p m →L[ℝ] EuclideanSpace ℝ (Fin m) :=
  (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin p)) (EuclideanSpace ℝ (Fin m))).comp
    ((WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ (Fin p))
      (EuclideanSpace ℝ (Fin m))).toContinuousLinearMap.comp
      ((ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin n))
        (WithLp 2 (EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin m)))).comp
        (WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ (Fin n))
          (WithLp 2 (EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin m)))).toContinuousLinearMap))

private lemma pdXCLM_apply {n p m : ℕ} (z : PrimalDualSpace n p m) : pdXCLM z = pdX z := rfl

private lemma pdYCLM_apply {n p m : ℕ} (z : PrimalDualSpace n p m) : pdYCLM z = pdY z := rfl

private lemma pdLamCLM_apply {n p m : ℕ} (z : PrimalDualSpace n p m) : pdLamCLM z = pdLam z := rfl

/-- Exact Fréchet derivative of the smooth coupling function `ψ_ρ(x, y, λ)` on
`PrimalDualSpace n p m`. -/
theorem hasFDerivAt_psiRho (ρ : ℝ)
    {x : EuclideanSpace ℝ (Fin n)} {y : EuclideanSpace ℝ (Fin p)}
    {lam : EuclideanSpace ℝ (Fin m)}
    (hf : DifferentiableAt ℝ P.f x) (hF : DifferentiableAt ℝ P.F x) :
    HasFDerivAt (fun z : PrimalDualSpace n p m ↦ P.psiRho ρ (pdX z) (pdY z) (pdLam z))
      (innerSL ℝ (pdMk (P.gradXPsiRho ρ x y lam) (P.gradYPsiRho ρ x y lam) (P.residual x y)))
      (pdMk x y lam) := by
  let z₀ : PrimalDualSpace n p m := pdMk x y lam
  have h1 : HasFDerivAt (fun z : PrimalDualSpace n p m ↦ P.f (pdX z))
      ((fderiv ℝ P.f x).comp pdXCLM) z₀ :=
    hf.hasFDerivAt.comp z₀ pdXCLM.hasFDerivAt
  have hr : HasFDerivAt (fun z : PrimalDualSpace n p m ↦ P.residual (pdX z) (pdY z))
      ((fderiv ℝ P.F x).comp pdXCLM + (matrixCLM P.G).comp pdYCLM) z₀ := by
    simp_rw [residual_def]
    exact (hF.hasFDerivAt.comp z₀ pdXCLM.hasFDerivAt).fun_add
      ((matrixCLM P.G).comp pdYCLM).hasFDerivAt
  have h2 : HasFDerivAt (fun z : PrimalDualSpace n p m ↦
      ⟪pdLam z, P.residual (pdX z) (pdY z)⟫)
      ((innerSL ℝ (P.residual x y)).comp pdLamCLM +
        (innerSL ℝ lam).comp ((fderiv ℝ P.F x).comp pdXCLM + (matrixCLM P.G).comp pdYCLM)) z₀ := by
    simp_rw [← pdLamCLM_apply]
    refine (HasFDerivAt.inner ℝ pdLamCLM.hasFDerivAt hr).congr_fderiv ?_
    ext dz
    simp only [add_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
      fderivInnerCLM_apply, ContinuousLinearMap.prod_apply, pdLamCLM_apply, z₀,
      pdX_pdMk, pdY_pdMk, pdLam_pdMk]
    rw [real_inner_comm (fderiv ℝ P.F x (pdXCLM dz) + matrixCLM P.G (pdYCLM dz)) lam,
      real_inner_comm (pdLam dz) _, add_comm]
  have h3 : HasFDerivAt (fun z : PrimalDualSpace n p m ↦
      ρ / 2 * ‖P.residual (pdX z) (pdY z)‖ ^ 2)
      ((innerSL ℝ (ρ • P.residual x y)).comp
        ((fderiv ℝ P.F x).comp pdXCLM + (matrixCLM P.G).comp pdYCLM)) z₀ := by
    have hraw := ((hasStrictFDerivAt_norm_sq (P.residual x y)).hasFDerivAt.comp z₀ hr).const_mul
      (ρ / 2)
    refine hraw.congr_fderiv ?_
    ext dz
    simp only [smul_apply, ContinuousLinearMap.comp_apply, add_apply, nsmul_eq_mul,
      Nat.cast_ofNat, innerSL_apply_apply, inner_smul_left, smul_eq_mul, conj_trivial]
    ring
  simp_rw [psiRho_def]
  refine ((h1.fun_add h2).fun_add h3).congr_fderiv ?_
  ext dz
  have hfg : fderiv ℝ P.f x = innerSL ℝ (gradient P.f x) := by
    rw [← toDual_eq_innerSL]
    exact (hasGradientAt_iff_hasFDerivAt.1 hf.hasGradientAt).fderiv
  rw [innerSL_apply_apply, ← pdMk_eta dz, inner_pdMk, gradXPsiRho_def, gradYPsiRho_def]
  simp only [add_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply, hfg,
    pdXCLM_apply, pdYCLM_apply, pdLamCLM_apply, pdX_pdMk, pdY_pdMk, pdLam_pdMk]
  rw [inner_add_left, ContinuousLinearMap.adjoint_inner_left, ← adjoint_matrixCLM,
    ContinuousLinearMap.adjoint_inner_left, inner_add_left, inner_add_left,
    inner_add_right, inner_add_right]
  ring

/-- Exact gradient of the smooth coupling function `ψ_ρ(x, y, λ)` on `PrimalDualSpace n p m`. -/
theorem hasGradientAt_psiRho (ρ : ℝ)
    {x : EuclideanSpace ℝ (Fin n)} {y : EuclideanSpace ℝ (Fin p)}
    {lam : EuclideanSpace ℝ (Fin m)}
    (hf : DifferentiableAt ℝ P.f x) (hF : DifferentiableAt ℝ P.F x) :
    HasGradientAt (fun z : PrimalDualSpace n p m ↦ P.psiRho ρ (pdX z) (pdY z) (pdLam z))
      (pdMk (P.gradXPsiRho ρ x y lam) (P.gradYPsiRho ρ x y lam) (P.residual x y))
      (pdMk x y lam) := by
  rw [hasGradientAt_iff_hasFDerivAt, toDual_eq_innerSL]
  exact P.hasFDerivAt_psiRho ρ hf hF

/-- Exact partial gradient `∇_x ψ_ρ(x, y, λ) = ∇f(x) + ∇F(x)ᵀ(λ + ρ(F(x) + G y))`. -/
theorem hasGradientAt_psiRho_x (ρ : ℝ)
    {x : EuclideanSpace ℝ (Fin n)} (y : EuclideanSpace ℝ (Fin p))
    (lam : EuclideanSpace ℝ (Fin m))
    (hf : DifferentiableAt ℝ P.f x) (hF : DifferentiableAt ℝ P.F x) :
    HasGradientAt (fun x' ↦ P.psiRho ρ x' y lam) (P.gradXPsiRho ρ x y lam) x := by
  rw [hasGradientAt_iff_hasFDerivAt, toDual_eq_innerSL]
  let ι : EuclideanSpace ℝ (Fin n) → PrimalDualSpace n p m := fun x' ↦ pdMk x' y lam
  let ιL : EuclideanSpace ℝ (Fin n) →L[ℝ] PrimalDualSpace n p m :=
    ((WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ (Fin n))
      (WithLp 2 (EuclideanSpace ℝ (Fin p) ×
        EuclideanSpace ℝ (Fin m)))).symm : _ →L[ℝ] _).comp
      (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin n))
        (WithLp 2 (EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin m))))
  have hιL : ∀ dx, ιL dx = pdMk dx 0 0 := fun _ ↦ rfl
  have hι : HasFDerivAt ι ιL x := by
    have hadd : ι = fun x' ↦ ιL x' + pdMk 0 y lam := by
      ext x' : 1
      rw [hιL, pdMk_add_pdMk, add_zero, zero_add, zero_add]
    rw [hadd]
    have hraw := ιL.hasFDerivAt.fun_add
      (hasFDerivAt_const (pdMk (0 : EuclideanSpace ℝ (Fin n)) y lam) x)
    rwa [add_zero] at hraw
  have hcomp := (P.hasFDerivAt_psiRho ρ hf hF).comp x hι
  have hfun : ((fun z ↦ P.psiRho ρ (pdX z) (pdY z) (pdLam z)) ∘ ι) =
      fun x' ↦ P.psiRho ρ x' y lam := by
    ext x'; simp [ι]
  rw [hfun] at hcomp
  refine hcomp.congr_fderiv ?_
  ext dx
  simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply]
  rw [hιL, inner_pdMk]
  simp

/-- Exact partial gradient `∇_y ψ_ρ(x, y, λ) = Gᵀ(λ + ρ(F(x) + G y))`. -/
theorem hasGradientAt_psiRho_y (ρ : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin p))
    (lam : EuclideanSpace ℝ (Fin m)) :
    HasGradientAt (fun y' ↦ P.psiRho ρ x y' lam) (P.gradYPsiRho ρ x y lam) y := by
  rw [hasGradientAt_iff_hasFDerivAt, toDual_eq_innerSL]
  have hr : HasFDerivAt (fun y' : EuclideanSpace ℝ (Fin p) ↦ P.F x + matrixCLM P.G y')
      (matrixCLM P.G) y := by
    have hraw := (hasFDerivAt_const (P.F x) y).fun_add (matrixCLM P.G).hasFDerivAt
    rwa [zero_add] at hraw
  have h1 : HasFDerivAt (fun y' : EuclideanSpace ℝ (Fin p) ↦ ⟪lam, P.F x + matrixCLM P.G y'⟫)
      ((innerSL ℝ lam).comp (matrixCLM P.G)) y :=
    (innerSL ℝ lam).hasFDerivAt.comp y hr
  have h2 : HasFDerivAt (fun y' : EuclideanSpace ℝ (Fin p) ↦
      ρ / 2 * ‖P.F x + matrixCLM P.G y'‖ ^ 2)
      ((innerSL ℝ (ρ • P.residual x y)).comp (matrixCLM P.G)) y := by
    have hraw := ((hasStrictFDerivAt_norm_sq (P.F x + matrixCLM P.G y)).hasFDerivAt.comp
      y hr).const_mul (ρ / 2)
    refine hraw.congr_fderiv ?_
    ext dy
    rw [P.residual_def x y]
    simp only [smul_apply, ContinuousLinearMap.comp_apply, nsmul_eq_mul,
      Nat.cast_ofNat, innerSL_apply_apply, inner_smul_left, smul_eq_mul, conj_trivial]
    ring
  simp_rw [psiRho_def, residual_def]
  refine (((hasFDerivAt_const (P.f x) y).fun_add h1).fun_add h2).congr_fderiv ?_
  ext dy
  simp only [zero_add, add_apply, ContinuousLinearMap.comp_apply,
    innerSL_apply_apply, gradYPsiRho_def, ← adjoint_matrixCLM,
    ContinuousLinearMap.adjoint_inner_left, inner_add_left]

/-- Exact partial gradient `∇_λ ψ_ρ(x, y, λ) = F(x) + G y`. -/
theorem hasGradientAt_psiRho_lam (ρ : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin p))
    (lam : EuclideanSpace ℝ (Fin m)) :
    HasGradientAt (fun lam' ↦ P.psiRho ρ x y lam') (P.residual x y) lam := by
  rw [hasGradientAt_iff_hasFDerivAt, toDual_eq_innerSL]
  have hlin : HasFDerivAt (fun lam' : EuclideanSpace ℝ (Fin m) ↦ ⟪lam', P.residual x y⟫)
      (innerSL ℝ (P.residual x y)) lam := by
    have hfun : (fun lam' : EuclideanSpace ℝ (Fin m) ↦ ⟪lam', P.residual x y⟫) =
        fun lam' ↦ innerSL ℝ (P.residual x y) lam' := by
      ext lam'; simp [innerSL_apply_apply, real_inner_comm]
    rw [hfun]
    exact (innerSL ℝ (P.residual x y)).hasFDerivAt
  have htot := ((hasFDerivAt_const (P.f x) lam).fun_add hlin).fun_add
    (hasFDerivAt_const (ρ / 2 * ‖P.residual x y‖ ^ 2) lam)
  simp only [zero_add, add_zero] at htot
  simpa only [psiRho_def] using htot

/-- Explicit Lipschitz constant `L_ψ` for the gradient of `ψ_ρ`:
`L_ψ = L_f + L_F M_w + (M_F + ‖G‖)(2 + ρ (M_F + ‖G‖))`. -/
noncomputable def psiLipConst (Lf LF MF Mw ρ : ℝ) : ℝ :=
  Lf + LF * Mw + (MF + ‖matrixCLM P.G‖) * (2 + ρ * (MF + ‖matrixCLM P.G‖))

/-- Definitional unfolding of `psiLipConst`. -/
theorem psiLipConst_def (Lf LF MF Mw ρ : ℝ) :
    P.psiLipConst Lf LF MF Mw ρ =
      Lf + LF * Mw + (MF + ‖matrixCLM P.G‖) * (2 + ρ * (MF + ‖matrixCLM P.G‖)) := by rfl

/-- Under `SatisfiesSmoothAssump` on compact sets `Sx` and `Sy`, if `F` is `MF`-Lipschitz on
`Sx`, the gradient `∇ψ_ρ` is Lipschitz continuous on `Sx × Sy × closedBall 0 r` with constant
`P.psiLipConst Lf LF MF Mw ρ`. -/
theorem lipschitz_gradPsiRho
    {Sx : Set (EuclideanSpace ℝ (Fin n))} {Sy : Set (EuclideanSpace ℝ (Fin p))}
    {σ Lf Lh LF MF Mw ρ r : ℝ}
    (hsmooth : P.SatisfiesSmoothAssump Sx Sy σ Lf Lh LF)
    (hF_lip : ∀ x ∈ Sx, ∀ x' ∈ Sx, ‖P.F x - P.F x'‖ ≤ MF * ‖x - x'‖)
    (hMF : ∀ x ∈ Sx, ‖fderiv ℝ P.F x‖ ≤ MF)
    (hρ : 0 ≤ ρ)
    (hMw : ∀ x ∈ Sx, ∀ y ∈ Sy, ∀ lam ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin m)) r,
      ‖lam + ρ • P.residual x y‖ ≤ Mw)
    {x x' : EuclideanSpace ℝ (Fin n)} {y y' : EuclideanSpace ℝ (Fin p)}
    {lam lam' : EuclideanSpace ℝ (Fin m)}
    (hx : x ∈ Sx) (hx' : x' ∈ Sx) (hy : y ∈ Sy) (hy' : y' ∈ Sy)
    (hlam : lam ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin m)) r)
    (hlam' : lam' ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin m)) r) :
    ‖pdMk (P.gradXPsiRho ρ x y lam) (P.gradYPsiRho ρ x y lam) (P.residual x y) -
        pdMk (P.gradXPsiRho ρ x' y' lam') (P.gradYPsiRho ρ x' y' lam') (P.residual x' y')‖ ≤
      P.psiLipConst Lf LF MF Mw ρ * ‖pdMk x y lam - pdMk x' y' lam'‖ := by
  let dz : PrimalDualSpace n p m := pdMk x y lam - pdMk x' y' lam'
  have hdx : ‖x - x'‖ ≤ ‖dz‖ := norm_pdX_le dz
  have hdy : ‖y - y'‖ ≤ ‖dz‖ := norm_pdY_le dz
  have hdlam : ‖lam - lam'‖ ≤ ‖dz‖ := norm_pdLam_le dz
  have hMF_nn : 0 ≤ MF := (norm_nonneg _).trans (hMF x hx)
  have hMw_nn : 0 ≤ Mw := (norm_nonneg _).trans (hMw x hx y hy lam hlam)
  have hG_nn : 0 ≤ ‖matrixCLM P.G‖ := norm_nonneg _
  have hF_lip' : ‖P.F x - P.F x'‖ ≤ MF * ‖x - x'‖ := hF_lip x hx x' hx'
  have hres_diff : ‖P.residual x y - P.residual x' y'‖ ≤ (MF + ‖matrixCLM P.G‖) * ‖dz‖ := by
    have hsplit : P.residual x y - P.residual x' y' =
        (P.F x - P.F x') + matrixCLM P.G (y - y') := by
      simp [residual_def, map_sub]; abel
    rw [hsplit]
    calc ‖(P.F x - P.F x') + matrixCLM P.G (y - y')‖
        ≤ ‖P.F x - P.F x'‖ + ‖matrixCLM P.G (y - y')‖ := norm_add_le _ _
      _ ≤ MF * ‖x - x'‖ + ‖matrixCLM P.G‖ * ‖y - y'‖ :=
          add_le_add hF_lip' ((matrixCLM P.G).le_opNorm _)
      _ ≤ MF * ‖dz‖ + ‖matrixCLM P.G‖ * ‖dz‖ :=
          add_le_add (mul_le_mul_of_nonneg_left hdx hMF_nn)
            (mul_le_mul_of_nonneg_left hdy hG_nn)
      _ = (MF + ‖matrixCLM P.G‖) * ‖dz‖ := by ring
  let w : EuclideanSpace ℝ (Fin m) := lam + ρ • P.residual x y
  let w' : EuclideanSpace ℝ (Fin m) := lam' + ρ • P.residual x' y'
  have hw_mid : ‖(1 / 2 : ℝ) • (w + w')‖ ≤ Mw := by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
    have hadd := (norm_add_le w w').trans
      (add_le_add (hMw x hx y hy lam hlam) (hMw x' hx' y' hy' lam' hlam'))
    linarith
  have hw_diff : ‖w - w'‖ ≤ (1 + ρ * (MF + ‖matrixCLM P.G‖)) * ‖dz‖ := by
    have hsplit : w - w' = (lam - lam') + ρ • (P.residual x y - P.residual x' y') := by
      dsimp [w, w']; rw [smul_sub]; abel
    rw [hsplit]
    calc ‖(lam - lam') + ρ • (P.residual x y - P.residual x' y')‖
        ≤ ‖lam - lam'‖ + ‖ρ • (P.residual x y - P.residual x' y')‖ := norm_add_le _ _
      _ = ‖lam - lam'‖ + ρ * ‖P.residual x y - P.residual x' y'‖ := by
          rw [norm_smul, Real.norm_of_nonneg hρ]
      _ ≤ ‖dz‖ + ρ * ((MF + ‖matrixCLM P.G‖) * ‖dz‖) :=
          add_le_add hdlam (mul_le_mul_of_nonneg_left hres_diff hρ)
      _ = (1 + ρ * (MF + ‖matrixCLM P.G‖)) * ‖dz‖ := by ring
  have hx_comp : ‖P.gradXPsiRho ρ x y lam - P.gradXPsiRho ρ x' y' lam'‖ ≤
      (Lf + LF * Mw + MF * (1 + ρ * (MF + ‖matrixCLM P.G‖))) * ‖dz‖ := by
    have hsplit : P.gradXPsiRho ρ x y lam - P.gradXPsiRho ρ x' y' lam' =
        (gradient P.f x - gradient P.f x') +
        ContinuousLinearMap.adjoint (fderiv ℝ P.F x - fderiv ℝ P.F x')
          ((1 / 2 : ℝ) • (w + w')) +
        ContinuousLinearMap.adjoint ((1 / 2 : ℝ) • (fderiv ℝ P.F x + fderiv ℝ P.F x'))
          (w - w') := by
      dsimp [w, w']
      simp only [gradXPsiRho_def, map_sub, map_add, map_smul, smul_apply, add_apply, sub_apply,
        smul_add, smul_sub]
      module
    rw [hsplit]
    have h1 : ‖gradient P.f x - gradient P.f x'‖ ≤ Lf * ‖dz‖ :=
      (hsmooth.lip_grad_f x hx x' hx').trans (mul_le_mul_of_nonneg_left hdx hsmooth.Lf_pos.le)
    have h2 : ‖ContinuousLinearMap.adjoint (fderiv ℝ P.F x - fderiv ℝ P.F x')
          ((1 / 2 : ℝ) • (w + w'))‖ ≤ LF * Mw * ‖dz‖ := by
      calc ‖ContinuousLinearMap.adjoint (fderiv ℝ P.F x - fderiv ℝ P.F x') ((1 / 2 : ℝ) • (w + w'))‖
          ≤ ‖ContinuousLinearMap.adjoint (fderiv ℝ P.F x - fderiv ℝ P.F x')‖ *
              ‖(1 / 2 : ℝ) • (w + w')‖ := ContinuousLinearMap.le_opNorm _ _
        _ = ‖fderiv ℝ P.F x - fderiv ℝ P.F x'‖ * ‖(1 / 2 : ℝ) • (w + w')‖ := by
            rw [ContinuousLinearMap.adjoint.norm_map]
        _ ≤ (LF * ‖x - x'‖) * Mw :=
            mul_le_mul (hsmooth.lip_fderiv_F x hx x' hx') hw_mid (norm_nonneg _)
              (mul_nonneg hsmooth.LF_pos.le (norm_nonneg _))
        _ ≤ (LF * ‖dz‖) * Mw :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hdx hsmooth.LF_pos.le) hMw_nn
        _ = LF * Mw * ‖dz‖ := by ring
    have hF_mid : ‖(1 / 2 : ℝ) • (fderiv ℝ P.F x + fderiv ℝ P.F x')‖ ≤ MF := by
      rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
      have hadd := (norm_add_le (fderiv ℝ P.F x) (fderiv ℝ P.F x')).trans
        (add_le_add (hMF x hx) (hMF x' hx'))
      linarith
    have h3 : ‖ContinuousLinearMap.adjoint ((1 / 2 : ℝ) • (fderiv ℝ P.F x + fderiv ℝ P.F x'))
          (w - w')‖ ≤ MF * ((1 + ρ * (MF + ‖matrixCLM P.G‖)) * ‖dz‖) := by
      calc ‖ContinuousLinearMap.adjoint ((1 / 2 : ℝ) • (fderiv ℝ P.F x + fderiv ℝ P.F x')) (w - w')‖
          ≤ ‖ContinuousLinearMap.adjoint ((1 / 2 : ℝ) • (fderiv ℝ P.F x + fderiv ℝ P.F x'))‖ *
              ‖w - w'‖ := ContinuousLinearMap.le_opNorm _ _
        _ = ‖(1 / 2 : ℝ) • (fderiv ℝ P.F x + fderiv ℝ P.F x')‖ * ‖w - w'‖ := by
            rw [ContinuousLinearMap.adjoint.norm_map]
        _ ≤ MF * ((1 + ρ * (MF + ‖matrixCLM P.G‖)) * ‖dz‖) :=
            mul_le_mul hF_mid hw_diff (norm_nonneg _) hMF_nn
    have htri1 := norm_add_le
      ((gradient P.f x - gradient P.f x') +
        ContinuousLinearMap.adjoint (fderiv ℝ P.F x - fderiv ℝ P.F x') ((1 / 2 : ℝ) • (w + w')))
      (ContinuousLinearMap.adjoint ((1 / 2 : ℝ) • (fderiv ℝ P.F x + fderiv ℝ P.F x')) (w - w'))
    have htri2 := norm_add_le (gradient P.f x - gradient P.f x')
      (ContinuousLinearMap.adjoint (fderiv ℝ P.F x - fderiv ℝ P.F x') ((1 / 2 : ℝ) • (w + w')))
    linarith
  have hy_comp : ‖P.gradYPsiRho ρ x y lam - P.gradYPsiRho ρ x' y' lam'‖ ≤
      ‖matrixCLM P.G‖ * ((1 + ρ * (MF + ‖matrixCLM P.G‖)) * ‖dz‖) := by
    rw [gradYPsiRho_def, gradYPsiRho_def, ← map_sub]
    calc ‖matrixCLM P.G.transpose (w - w')‖
        ≤ ‖matrixCLM P.G.transpose‖ * ‖w - w'‖ := (matrixCLM P.G.transpose).le_opNorm _
      _ = ‖matrixCLM P.G‖ * ‖w - w'‖ := by
          rw [← adjoint_matrixCLM, ContinuousLinearMap.adjoint.norm_map]
      _ ≤ ‖matrixCLM P.G‖ * ((1 + ρ * (MF + ‖matrixCLM P.G‖)) * ‖dz‖) :=
          mul_le_mul_of_nonneg_left hw_diff hG_nn
  rw [pdMk_sub_pdMk]
  calc ‖pdMk (P.gradXPsiRho ρ x y lam - P.gradXPsiRho ρ x' y' lam')
          (P.gradYPsiRho ρ x y lam - P.gradYPsiRho ρ x' y' lam')
          (P.residual x y - P.residual x' y')‖
      ≤ ‖P.gradXPsiRho ρ x y lam - P.gradXPsiRho ρ x' y' lam'‖ +
        ‖P.gradYPsiRho ρ x y lam - P.gradYPsiRho ρ x' y' lam'‖ +
        ‖P.residual x y - P.residual x' y'‖ := norm_pdMk_le_add _ _ _
    _ ≤ (Lf + LF * Mw + MF * (1 + ρ * (MF + ‖matrixCLM P.G‖))) * ‖dz‖ +
        ‖matrixCLM P.G‖ * ((1 + ρ * (MF + ‖matrixCLM P.G‖)) * ‖dz‖) +
        (MF + ‖matrixCLM P.G‖) * ‖dz‖ := add_le_add (add_le_add hx_comp hy_comp) hres_diff
    _ = P.psiLipConst Lf LF MF Mw ρ * ‖dz‖ := by rw [psiLipConst_def]; ring

/-- Componentwise Lipschitz bound on `∇_x ψ_ρ` deduced from `lipschitz_gradPsiRho`. -/
theorem norm_gradXPsiRho_sub_le
    {Sx : Set (EuclideanSpace ℝ (Fin n))} {Sy : Set (EuclideanSpace ℝ (Fin p))}
    {σ Lf Lh LF MF Mw ρ r : ℝ}
    (hsmooth : P.SatisfiesSmoothAssump Sx Sy σ Lf Lh LF)
    (hF_lip : ∀ x ∈ Sx, ∀ x' ∈ Sx, ‖P.F x - P.F x'‖ ≤ MF * ‖x - x'‖)
    (hMF : ∀ x ∈ Sx, ‖fderiv ℝ P.F x‖ ≤ MF)
    (hρ : 0 ≤ ρ)
    (hMw : ∀ x ∈ Sx, ∀ y ∈ Sy, ∀ lam ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin m)) r,
      ‖lam + ρ • P.residual x y‖ ≤ Mw)
    {x x' : EuclideanSpace ℝ (Fin n)} {y y' : EuclideanSpace ℝ (Fin p)}
    {lam lam' : EuclideanSpace ℝ (Fin m)}
    (hx : x ∈ Sx) (hx' : x' ∈ Sx) (hy : y ∈ Sy) (hy' : y' ∈ Sy)
    (hlam : lam ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin m)) r)
    (hlam' : lam' ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin m)) r) :
    ‖P.gradXPsiRho ρ x y lam - P.gradXPsiRho ρ x' y' lam'‖ ≤
      P.psiLipConst Lf LF MF Mw ρ * ‖pdMk x y lam - pdMk x' y' lam'‖ := by
  have h := P.lipschitz_gradPsiRho hsmooth hF_lip hMF hρ hMw hx hx' hy hy' hlam hlam'
  exact (norm_pdX_le (pdMk (P.gradXPsiRho ρ x y lam) (P.gradYPsiRho ρ x y lam) (P.residual x y) -
    pdMk (P.gradXPsiRho ρ x' y' lam') (P.gradYPsiRho ρ x' y' lam') (P.residual x' y'))).trans h

/-- Fixed-`(y, λ)` Lipschitz bound on `x ↦ ∇_x ψ_ρ(x, y, λ)`. -/
theorem norm_gradXPsiRho_sub_le_same
    {Sx : Set (EuclideanSpace ℝ (Fin n))} {Sy : Set (EuclideanSpace ℝ (Fin p))}
    {σ Lf Lh LF MF Mw ρ r : ℝ}
    (hsmooth : P.SatisfiesSmoothAssump Sx Sy σ Lf Lh LF)
    (hF_lip : ∀ x ∈ Sx, ∀ x' ∈ Sx, ‖P.F x - P.F x'‖ ≤ MF * ‖x - x'‖)
    (hMF : ∀ x ∈ Sx, ‖fderiv ℝ P.F x‖ ≤ MF)
    (hρ : 0 ≤ ρ)
    (hMw : ∀ x ∈ Sx, ∀ y ∈ Sy, ∀ lam ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin m)) r,
      ‖lam + ρ • P.residual x y‖ ≤ Mw)
    {x x' : EuclideanSpace ℝ (Fin n)} {y : EuclideanSpace ℝ (Fin p)}
    {lam : EuclideanSpace ℝ (Fin m)}
    (hx : x ∈ Sx) (hx' : x' ∈ Sx) (hy : y ∈ Sy)
    (hlam : lam ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin m)) r) :
    ‖P.gradXPsiRho ρ x y lam - P.gradXPsiRho ρ x' y lam‖ ≤
      P.psiLipConst Lf LF MF Mw ρ * ‖x - x'‖ := by
  have h := P.norm_gradXPsiRho_sub_le hsmooth hF_lip hMF hρ hMw hx hx' hy hy hlam hlam
  have hnorm : ‖pdMk x y lam - pdMk x' y lam‖ = ‖x - x'‖ := by
    have hsq : ‖pdMk x y lam - pdMk x' y lam‖ ^ 2 = ‖x - x'‖ ^ 2 := by
      rw [pdMk_sub_pdMk, norm_pdMk_sq]; simp
    nlinarith [norm_nonneg (pdMk x y lam - pdMk x' y lam), norm_nonneg (x - x')]
  rwa [hnorm] at h

/-! ### Segment Quadratic Majorization via `PaperLib` Descent Lemma -/

/-- When `h` has `L_h`-Lipschitz gradient on `Sy`, `θ ≥ 2 L_h`, and the line segment between `y`
and `y'` lies in `Sy`, `h(y') - l_h(y'; y) ≤ (θ / 4) ‖y' - y‖²`. -/
theorem h_sub_linearize_le
    {Sy : Set (EuclideanSpace ℝ (Fin p))} {Lh θ : ℝ}
    (hh_diff : ∀ z ∈ Sy, DifferentiableAt ℝ P.h z)
    (hh_lip : ∀ z ∈ Sy, ∀ z' ∈ Sy, ‖gradient P.h z - gradient P.h z'‖ ≤ Lh * ‖z - z'‖)
    (hθ : 2 * Lh ≤ θ)
    {y y' : EuclideanSpace ℝ (Fin p)}
    (hseg : ∀ t ∈ Set.Icc (0 : ℝ) 1, y + t • (y' - y) ∈ Sy) :
    P.h y' - linearizeScalar P.h y' y ≤ θ / 4 * ‖y' - y‖ ^ 2 := by
  have hdesc := Optimization.descent_lemma_of_gradient_lipschitzOn_segment
    (f := P.h) (S := Sy) (x := y) (d := y' - y) (α := 1) (L := Lh)
    zero_le_one hseg hh_diff hh_lip
  simp only [one_smul, add_sub_cancel, one_mul, one_pow, mul_one] at hdesc
  rw [linearizeScalar_def]
  nlinarith [sq_nonneg ‖y' - y‖]

/-- When `x ↦ ∇_x ψ_ρ(x, y, λ)` is `L_ψ`-Lipschitz on `Sx`, `β ≥ 2 L_ψ`, and the line segment
between `x` and `x'` lies in `Sx`, `ψ_ρ(x', y, λ) - l_{ψ_ρ}(x', y, λ; x) ≤ (β / 4) ‖x' - x‖²`. -/
theorem psiRho_sub_linearize_le
    {Sx : Set (EuclideanSpace ℝ (Fin n))} {ρ Lψ β : ℝ}
    {y : EuclideanSpace ℝ (Fin p)} {lam : EuclideanSpace ℝ (Fin m)}
    (hf_diff : ∀ u ∈ Sx, DifferentiableAt ℝ P.f u)
    (hF_diff : ∀ u ∈ Sx, DifferentiableAt ℝ P.F u)
    (hψ_lip : ∀ u ∈ Sx, ∀ v ∈ Sx,
      ‖P.gradXPsiRho ρ u y lam - P.gradXPsiRho ρ v y lam‖ ≤ Lψ * ‖u - v‖)
    (hβ : 2 * Lψ ≤ β)
    {x x' : EuclideanSpace ℝ (Fin n)}
    (hseg : ∀ t ∈ Set.Icc (0 : ℝ) 1, x + t • (x' - x) ∈ Sx) :
    P.psiRho ρ x' y lam - P.linearizePsi ρ x' y lam x ≤ β / 4 * ‖x' - x‖ ^ 2 := by
  have hx : x ∈ Sx := by simpa using hseg 0 (Set.left_mem_Icc.mpr zero_le_one)
  have hgrad : ∀ u ∈ Sx, gradient (fun z ↦ P.psiRho ρ z y lam) u = P.gradXPsiRho ρ u y lam :=
    fun u hu ↦ (P.hasGradientAt_psiRho_x ρ y lam (hf_diff u hu) (hF_diff u hu)).gradient
  have hdiff : ∀ u ∈ Sx, DifferentiableAt ℝ (fun z ↦ P.psiRho ρ z y lam) u :=
    fun u hu ↦ (P.hasGradientAt_psiRho_x ρ y lam (hf_diff u hu) (hF_diff u hu)).differentiableAt
  have hlip : ∀ u ∈ Sx, ∀ v ∈ Sx,
      ‖gradient (fun z ↦ P.psiRho ρ z y lam) u - gradient (fun z ↦ P.psiRho ρ z y lam) v‖ ≤
        Lψ * ‖u - v‖ := fun u hu v hv ↦ by
    rw [hgrad u hu, hgrad v hv]; exact hψ_lip u hu v hv
  have hdesc := Optimization.descent_lemma_of_gradient_lipschitzOn_segment
    (f := fun z ↦ P.psiRho ρ z y lam) (S := Sx) (x := x) (d := x' - x) (α := 1) (L := Lψ)
    zero_le_one hseg hdiff hlip
  simp only [one_smul, add_sub_cancel, one_mul, one_pow, mul_one] at hdesc
  rw [hgrad x hx] at hdesc
  rw [linearizePsi_def]
  nlinarith [sq_nonneg ‖x' - x‖]

/-- For `β ≥ 2 L_ψ`, the quadratic majorization
`ψ_ρ(x', y, λ) - l_{ψ_ρ}(x', y, λ; x) ≤ (β / 4) ‖x' - x‖²` holds along segments in `Sx`
when `F` is `MF`-Lipschitz on `Sx`. -/
theorem psiRho_sub_linearize_le_of_smoothAssump
    {Sx : Set (EuclideanSpace ℝ (Fin n))} {Sy : Set (EuclideanSpace ℝ (Fin p))}
    {σ Lf Lh LF MF Mw ρ r β : ℝ}
    (hsmooth : P.SatisfiesSmoothAssump Sx Sy σ Lf Lh LF)
    (hf_diff : ∀ u ∈ Sx, DifferentiableAt ℝ P.f u)
    (hF_diff : ∀ u ∈ Sx, DifferentiableAt ℝ P.F u)
    (hMF : ∀ u ∈ Sx, ‖fderiv ℝ P.F u‖ ≤ MF)
    (hF_lip : ∀ u ∈ Sx, ∀ v ∈ Sx, ‖P.F u - P.F v‖ ≤ MF * ‖u - v‖)
    (hρ : 0 ≤ ρ)
    (hMw : ∀ u ∈ Sx, ∀ v ∈ Sy, ∀ w ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin m)) r,
      ‖w + ρ • P.residual u v‖ ≤ Mw)
    (hβ : 2 * P.psiLipConst Lf LF MF Mw ρ ≤ β)
    {x x' : EuclideanSpace ℝ (Fin n)} {y : EuclideanSpace ℝ (Fin p)}
    {lam : EuclideanSpace ℝ (Fin m)}
    (hseg : ∀ t ∈ Set.Icc (0 : ℝ) 1, x + t • (x' - x) ∈ Sx) (hy : y ∈ Sy)
    (hlam : lam ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin m)) r) :
    P.psiRho ρ x' y lam - P.linearizePsi ρ x' y lam x ≤ β / 4 * ‖x' - x‖ ^ 2 :=
  P.psiRho_sub_linearize_le hf_diff hF_diff
    (fun _ hu _ hv ↦ P.norm_gradXPsiRho_sub_le_same hsmooth hF_lip hMF hρ hMw hu hv hy hlam)
    hβ hseg

end ConstrainedOptProblem

end

end Papers.arxiv_2503_01060

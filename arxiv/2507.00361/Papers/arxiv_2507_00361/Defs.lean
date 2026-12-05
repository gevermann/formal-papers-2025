module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qiujiang Jin, Aryan Mokhtari,
   "Affine-Invariant Global Non-Asymptotic Convergence Analysis of BFGS under Self-Concordance",
   arXiv:2507.00361v2, https://arxiv.org/abs/2507.00361. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.Conic.SelfConcordant
public import PaperLib.Optimization.FirstOrder.QuasiNewton
public import PaperLib.Optimization.FirstOrder.WolfeLineSearch
public import PaperLib.Optimization.SelfConcordant.Defs
public import PaperLib.Optimization.SelfConcordant.Strong
public import TauCeti.Analysis.Matrix.Sqrt

import PaperLib.Analysis.Matrix.LogDet
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Core Definitions, Assumption, and Affine Invariance for Self-Concordant BFGS

Foundational definitions, structural invariants, and affine-invariance results for the global
non-asymptotic analysis of the BFGS quasi-Newton method under strict convexity and strong
self-concordance (`arXiv:2507.00361v2`, Section 2 and Appendix A):

1. **Quasi-Newton / BFGS iterates and Armijo-Wolfe line search**:
   search direction `qnDir`, BFGS trajectory `IsBFGSTrajectory`, Armijo-Wolfe trajectory
   `IsArmijoWolfeBFGS`, unit-step-first admissibility rule `IsUnitStepFirst`, step-size predicates
   `SatisfiesArmijoStep`, `SatisfiesCurvatureStep`, and `SatisfiesArmijoWolfeStep` (bridged to
   `Optimization.SatisfiesWeakWolfe`), positive-definiteness preservation of `B_t`, monotone
   objective decrease, and **Proposition 2.1** (`bfgs_affine_invariance`).
2. **Strict convexity and strong self-concordance assumption**:
   `IsStrictlyConvexStronglySelfConcordant` encoding Assumption 2.1 verbatim (twice Fréchet
   differentiability, global strict convexity, and the three-point Loewner bound), compatibility
   with `Optimization.IsStronglySelfConcordant`, and global-minimizer stationarity/uniqueness.
3. **Log-determinant potential, matrix reweighting, Nesterov inverse `ω⁻¹`, and rate constants**:
   potential `potentialPsi` (`Ψ(A) = Tr(A) - d - log det(A)`, bounded via
   `Matrix.log_det_le_trace_sub_card`), `P`-reweighted vectors/matrices (`weightedGrad`,
   `weightedStep`, `weightedGradDiff`, `weightedDir`, `weightedBFGSMat`) and reweighted BFGS
   update covariance, inverse function `nesterovOmegaInv` (`ω⁻¹` on `[0, ∞)` with monotonicity and
   concavity), suboptimality sequences `suboptimalityGap` (`C_t`) and `scaledGap` (`D_t`), initial
   matrices `barB0` and `tildeB0`,
   scaled-identity potentials `delta1Init` and `delta2Init`, curvature ratio `rhoSeq` (`ρ_t`),
   superlinear threshold constants `delta1`–`delta8` and `t0Threshold`, and Appendix A quantities
   `cosThetaSq`, `pHat`, `qHat`, `mHat`, `nHat`, `pointwiseJ`, and `pointwiseG`.

## Main declarations

* `Papers.arxiv_2507_00361.qnDir`, `Papers.arxiv_2507_00361.IsBFGSTrajectory`,
  `Papers.arxiv_2507_00361.SatisfiesArmijoStep`,
  `Papers.arxiv_2507_00361.SatisfiesCurvatureStep`,
  `Papers.arxiv_2507_00361.SatisfiesArmijoWolfeStep`,
  `Papers.arxiv_2507_00361.IsArmijoWolfeBFGS`,
  `Papers.arxiv_2507_00361.IsUnitStepFirst`,
  `Papers.arxiv_2507_00361.bfgs_affine_invariance`.
* `Papers.arxiv_2507_00361.IsStrictlyConvexStronglySelfConcordant`,
  `Papers.arxiv_2507_00361.IsStrictlyConvexStronglySelfConcordant.of_isStronglySelfConcordant`.
* `Papers.arxiv_2507_00361.potentialPsi`, `Papers.arxiv_2507_00361.weightedBFGSMat`,
  `Papers.arxiv_2507_00361.nesterovOmegaInv`, `Papers.arxiv_2507_00361.suboptimalityGap`,
  `Papers.arxiv_2507_00361.scaledGap`, `Papers.arxiv_2507_00361.barB0`,
  `Papers.arxiv_2507_00361.tildeB0`, `Papers.arxiv_2507_00361.delta1Init`,
  `Papers.arxiv_2507_00361.delta2Init`, `Papers.arxiv_2507_00361.rhoSeq`,
  `Papers.arxiv_2507_00361.delta1`–`Papers.arxiv_2507_00361.delta8`,
  `Papers.arxiv_2507_00361.t0Threshold`.

## Source correspondence

Read against `main.tex` (`arXiv:2507.00361v2`):

* Equations `\label{QN_update}`, `\label{curvature_condition}`: `qnDir`, `IsBFGSTrajectory`,
  `SatisfiesArmijoStep`, `SatisfiesCurvatureStep`, `SatisfiesArmijoWolfeStep`,
  `IsArmijoWolfeBFGS`, `IsUnitStepFirst`.
* Proposition `\label{BFGS_affine}` (proof `\label{proof_affine}`): `bfgs_affine_invariance`.
* Assumption `\label{ass_self_concodant}`: `IsStrictlyConvexStronglySelfConcordant`.
* Equations `\label{potential_function}`, `\label{def_G}`:
  `potentialPsi`, `weightedGrad`, `weightedStep`, `weightedGradDiff`, `weightedDir`,
  `weightedBFGSMat`, `nesterovOmegaInv`, `suboptimalityGap`, `scaledGap`, `barB0`, `tildeB0`,
  `delta1Init`, `delta2Init`, `tildeDir`, `rhoSeq`, `delta1`–`delta8`, `t0Threshold`,
  `cosThetaSq`, `pHat`, `qHat`, `mHat`, `nHat`, `tildeGrad`, `pointwiseJ`, `pointwiseG`.

## Formalization notes

None in this module.
-/

public section

open Filter InnerProductSpace Set
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator RealInnerProductSpace Topology

namespace Papers.arxiv_2507_00361

/-! ### 1. Weak Wolfe Line-Search Conditions, BFGS Updates, and Affine Invariance -/

section WolfeConditions

variable {ι : Type*} [Fintype ι]

/-- Armijo sufficient-decrease condition `0 < η` and `f(x + η d) ≤ f(x) + α η ⟪∇f(x), d⟫`
corresponding to `\label{sufficient_decrease}`. -/
def SatisfiesArmijoStep (f : EuclideanSpace ℝ ι → ℝ) (α : ℝ) (x d : EuclideanSpace ℝ ι)
    (η : ℝ) : Prop :=
  0 < η ∧ f (x + η • d) ≤ f x + α * η * ⟪gradient f x, d⟫_ℝ

theorem satisfiesArmijoStep_def (f : EuclideanSpace ℝ ι → ℝ) (α : ℝ) (x d : EuclideanSpace ℝ ι)
    (η : ℝ) :
    SatisfiesArmijoStep f α x d η =
      (0 < η ∧ f (x + η • d) ≤ f x + α * η * ⟪gradient f x, d⟫_ℝ) := by rfl

@[simp]
theorem satisfiesArmijoStep_iff {f : EuclideanSpace ℝ ι → ℝ} {α : ℝ} {x d : EuclideanSpace ℝ ι}
    {η : ℝ} :
    SatisfiesArmijoStep f α x d η ↔
      0 < η ∧ f (x + η • d) ≤ f x + α * η * ⟪gradient f x, d⟫_ℝ := by rfl

/-- Weak Wolfe curvature condition `β ⟪∇f(x), d⟫ ≤ ⟪∇f(x + η d), d⟫` corresponding to
`\label{curvature_condition}`. -/
def SatisfiesCurvatureStep (f : EuclideanSpace ℝ ι → ℝ) (β : ℝ) (x d : EuclideanSpace ℝ ι)
    (η : ℝ) : Prop :=
  β * ⟪gradient f x, d⟫_ℝ ≤ ⟪gradient f (x + η • d), d⟫_ℝ

theorem satisfiesCurvatureStep_def (f : EuclideanSpace ℝ ι → ℝ) (β : ℝ)
    (x d : EuclideanSpace ℝ ι) (η : ℝ) :
    SatisfiesCurvatureStep f β x d η =
      (β * ⟪gradient f x, d⟫_ℝ ≤ ⟪gradient f (x + η • d), d⟫_ℝ) := by rfl

@[simp]
theorem satisfiesCurvatureStep_iff {f : EuclideanSpace ℝ ι → ℝ} {β : ℝ}
    {x d : EuclideanSpace ℝ ι} {η : ℝ} :
    SatisfiesCurvatureStep f β x d η ↔
      β * ⟪gradient f x, d⟫_ℝ ≤ ⟪gradient f (x + η • d), d⟫_ℝ := by rfl

/-- Combined Armijo-Wolfe (weak Wolfe) step-size condition on `x + η • d`. -/
def SatisfiesArmijoWolfeStep (f : EuclideanSpace ℝ ι → ℝ) (α β : ℝ)
    (x d : EuclideanSpace ℝ ι) (η : ℝ) : Prop :=
  SatisfiesArmijoStep f α x d η ∧ SatisfiesCurvatureStep f β x d η

theorem satisfiesArmijoWolfeStep_def (f : EuclideanSpace ℝ ι → ℝ) (α β : ℝ)
    (x d : EuclideanSpace ℝ ι) (η : ℝ) :
    SatisfiesArmijoWolfeStep f α β x d η =
      (SatisfiesArmijoStep f α x d η ∧ SatisfiesCurvatureStep f β x d η) := by rfl

@[simp]
theorem satisfiesArmijoWolfeStep_iff {f : EuclideanSpace ℝ ι → ℝ} {α β : ℝ}
    {x d : EuclideanSpace ℝ ι} {η : ℝ} :
    SatisfiesArmijoWolfeStep f α β x d η ↔
      (0 < η ∧ f (x + η • d) ≤ f x + α * η * ⟪gradient f x, d⟫_ℝ) ∧
        β * ⟪gradient f x, d⟫_ℝ ≤ ⟪gradient f (x + η • d), d⟫_ℝ := by rfl

/-- Directional derivative of `s ↦ f (x + s • d)` in terms of `gradient f`. -/
theorem hasDerivAt_line_inner_gradient {f : EuclideanSpace ℝ ι → ℝ}
    (hf : Differentiable ℝ f) (x d : EuclideanSpace ℝ ι) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ f (x + s • d)) ⟪gradient f (x + t • d), d⟫_ℝ t := by
  have hγ : HasDerivAt (fun s : ℝ ↦ x + s • d) d t := by
    simpa using ((hasDerivAt_id t).smul_const d).const_add x
  have hfg := (hf.differentiableAt (x := x + t • d)).hasGradientAt
  rw [hasGradientAt_iff_hasFDerivAt] at hfg
  have hcomp := hfg.comp_hasDerivAt t hγ
  change HasDerivAt (fun s : ℝ ↦ f (x + s • d))
    ((toDual ℝ (EuclideanSpace ℝ ι) (gradient f (x + t • d))) d) t at hcomp
  rwa [toDual_apply_apply] at hcomp

/-- Equivalence between `SatisfiesArmijoWolfeStep` and `Optimization.SatisfiesWeakWolfe` along the
search ray `s ↦ f (x + s • d)`. -/
theorem satisfiesArmijoWolfeStep_iff_satisfiesWeakWolfe {f : EuclideanSpace ℝ ι → ℝ}
    (hf : Differentiable ℝ f) (α β : ℝ) (x d : EuclideanSpace ℝ ι) (η : ℝ) :
    SatisfiesArmijoWolfeStep f α β x d η ↔
      Optimization.SatisfiesWeakWolfe (fun s : ℝ ↦ f (x + s • d)) α β η := by
  have h0 := hasDerivAt_line_inner_gradient hf x d 0
  have h0' : HasDerivAt (fun s : ℝ ↦ f (x + s • d)) ⟪gradient f x, d⟫_ℝ 0 := by
    simpa only [zero_smul, add_zero] using h0
  have hη := hasDerivAt_line_inner_gradient hf x d η
  rw [Optimization.satisfiesWeakWolfe_iff_of_hasDerivAt h0' hη, satisfiesArmijoWolfeStep_iff]
  simp only [zero_smul, add_zero, and_assoc]

/-- Chain rule for the Euclidean gradient under linear pullback `z ↦ f(Az)`. -/
theorem gradient_comp_matrix {f : EuclideanSpace ℝ ι → ℝ} (hf : Differentiable ℝ f)
    (A : Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) :
    (gradient (fun z : EuclideanSpace ℝ ι ↦ f (WithLp.toLp 2 (A *ᵥ z.ofLp))) x).ofLp =
      Aᵀ *ᵥ (gradient f (WithLp.toLp 2 (A *ᵥ x.ofLp))).ofLp := by
  classical
  let L : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι := Matrix.toEuclideanCLM (𝕜 := ℝ) A
  have hL_apply : ∀ z : EuclideanSpace ℝ ι, L z = WithLp.toLp 2 (A *ᵥ z.ofLp) := fun z ↦ by
    simpa [L] using Matrix.toEuclideanCLM_toLp (𝕜 := ℝ) A z.ofLp
  have hfn : (fun z : EuclideanSpace ℝ ι ↦ f (WithLp.toLp 2 (A *ᵥ z.ofLp))) =
      fun z : EuclideanSpace ℝ ι ↦ f (L z) := by
    ext z; rw [hL_apply]
  have hfg := (hf.differentiableAt (x := L x)).hasGradientAt
  rw [hasGradientAt_iff_hasFDerivAt] at hfg
  have hφ : HasFDerivAt (fun z : EuclideanSpace ℝ ι ↦ f (L z))
      ((toDual ℝ (EuclideanSpace ℝ ι) (gradient f (L x))).comp L) x :=
    hfg.comp x L.hasFDerivAt
  have hgrad : HasGradientAt (fun z : EuclideanSpace ℝ ι ↦ f (L z))
      (WithLp.toLp 2 (Aᵀ *ᵥ (gradient f (L x)).ofLp)) x := by
    rw [hasGradientAt_iff_hasFDerivAt]
    refine hφ.congr_fderiv ?_
    ext u
    simp only [ContinuousLinearMap.comp_apply, toDual_apply_apply, hL_apply]
    rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
      star_trivial, star_trivial, WithLp.ofLp_toLp, Matrix.dotProduct_mulVec,
      ← Matrix.mulVec_transpose, Matrix.transpose_transpose]
  rw [hfn, hgrad.gradient, hL_apply]

/-- Invariance of `SatisfiesArmijoWolfeStep` under linear coordinate transformations
`φ(z) = f(Az)` (`x = A ẋ`, `d = A ḋ`). -/
theorem satisfiesArmijoWolfeStep_comp_matrix_iff {f : EuclideanSpace ℝ ι → ℝ}
    (hf : Differentiable ℝ f) (A : Matrix ι ι ℝ) (α β : ℝ) (x_dot d_dot : EuclideanSpace ℝ ι)
    (η : ℝ) :
    SatisfiesArmijoWolfeStep (fun z : EuclideanSpace ℝ ι ↦ f (WithLp.toLp 2 (A *ᵥ z.ofLp)))
        α β x_dot d_dot η ↔
      SatisfiesArmijoWolfeStep f α β (WithLp.toLp 2 (A *ᵥ x_dot.ofLp))
        (WithLp.toLp 2 (A *ᵥ d_dot.ofLp)) η := by
  have hlin : ∀ s : ℝ, WithLp.toLp 2 (A *ᵥ (x_dot + s • d_dot).ofLp) =
      WithLp.toLp 2 (A *ᵥ x_dot.ofLp) + s • WithLp.toLp 2 (A *ᵥ d_dot.ofLp) := fun s ↦ by
    ext i; simp [Matrix.mulVec_add, Matrix.mulVec_smul]
  have hinner : ∀ z : EuclideanSpace ℝ ι,
      ⟪gradient (fun w : EuclideanSpace ℝ ι ↦ f (WithLp.toLp 2 (A *ᵥ w.ofLp))) z, d_dot⟫_ℝ =
        ⟪gradient f (WithLp.toLp 2 (A *ᵥ z.ofLp)), WithLp.toLp 2 (A *ᵥ d_dot.ofLp)⟫_ℝ := fun z ↦ by
    rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
      star_trivial, star_trivial, gradient_comp_matrix hf A z, WithLp.ofLp_toLp,
      Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_transpose]
  simp only [satisfiesArmijoWolfeStep_iff, hinner, hlin η]

/-- At any global minimizer `x_*` of a function `f`, `gradient f x_* = 0`. -/
theorem gradient_eq_zero_of_isMinOn {f : EuclideanSpace ℝ ι → ℝ}
    {x_star : EuclideanSpace ℝ ι} (hx : IsMinOn f Set.univ x_star) :
    gradient f x_star = 0 := by
  have hloc : IsLocalMin f x_star := hx.isLocalMin Filter.univ_mem
  have hfd : fderiv ℝ f x_star = 0 := hloc.fderiv_eq_zero
  rw [gradient, hfd, map_zero]

end WolfeConditions

section MinimizerUniqueness

variable {ι : Type*}

/-- Under `StrictConvexOn ℝ Set.univ f`, a global minimizer `x_*` achieves a strictly smaller
objective value than every `x ≠ x_*`. -/
theorem sub_pos_of_isMinOn_of_ne {f : EuclideanSpace ℝ ι → ℝ}
    (hstrict : StrictConvexOn ℝ Set.univ f) {x_star x : EuclideanSpace ℝ ι}
    (hx_star : IsMinOn f Set.univ x_star) (hne : x ≠ x_star) :
    0 < f x - f x_star := by
  have hmid := hstrict.2 (mem_univ x) (mem_univ x_star) hne
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  have hmin : f x_star ≤ f ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • x_star) := hx_star (mem_univ _)
  simp only [smul_eq_mul] at hmid
  linarith

/-- Uniqueness of the global minimizer under `StrictConvexOn ℝ Set.univ f`. -/
theorem eq_of_isMinOn_of_strictConvexOn {f : EuclideanSpace ℝ ι → ℝ}
    (hstrict : StrictConvexOn ℝ Set.univ f) {x₁ x₂ : EuclideanSpace ℝ ι}
    (hx₁ : IsMinOn f Set.univ x₁) (hx₂ : IsMinOn f Set.univ x₂) : x₁ = x₂ := by
  by_contra hne
  have hpos := sub_pos_of_isMinOn_of_ne hstrict hx₂ hne
  have hle : f x₁ ≤ f x₂ := hx₁ (mem_univ x₂)
  linarith

end MinimizerUniqueness

section BFGSTrajectory

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Quasi-Newton search direction `d = -B⁻¹ ∇f(x)` on `EuclideanSpace ℝ ι`. -/
noncomputable def qnDir (f : EuclideanSpace ℝ ι → ℝ) (B : Matrix ι ι ℝ)
    (x : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  -WithLp.toLp 2 (B⁻¹ *ᵥ (gradient f x).ofLp)

theorem qnDir_def (f : EuclideanSpace ℝ ι → ℝ) (B : Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) :
    qnDir f B x = -WithLp.toLp 2 (B⁻¹ *ᵥ (gradient f x).ofLp) := by rfl

@[simp]
theorem qnDir_ofLp (f : EuclideanSpace ℝ ι → ℝ) (B : Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) :
    (qnDir f B x).ofLp = -(B⁻¹ *ᵥ (gradient f x).ofLp) := by rfl

/-- A sequence `(x, B, η)` is generated by the BFGS algorithm applied to `f` (`\label{QN_update}`
to `\label{eq:BFGS_update}`). -/
def IsBFGSTrajectory (f : EuclideanSpace ℝ ι → ℝ) (x : ℕ → EuclideanSpace ℝ ι)
    (B : ℕ → Matrix ι ι ℝ) (η : ℕ → ℝ) : Prop :=
  ∀ t : ℕ, 0 < η t ∧
    x (t + 1) = x t + η t • qnDir f (B t) (x t) ∧
    B (t + 1) = Optimization.bfgsUpdate (B t) (x (t + 1) - x t).ofLp
      (gradient f (x (t + 1)) - gradient f (x t)).ofLp

theorem isBFGSTrajectory_def (f : EuclideanSpace ℝ ι → ℝ) (x : ℕ → EuclideanSpace ℝ ι)
    (B : ℕ → Matrix ι ι ℝ) (η : ℕ → ℝ) :
    IsBFGSTrajectory f x B η = ∀ t : ℕ, 0 < η t ∧
      x (t + 1) = x t + η t • qnDir f (B t) (x t) ∧
      B (t + 1) = Optimization.bfgsUpdate (B t) (x (t + 1) - x t).ofLp
        (gradient f (x (t + 1)) - gradient f (x t)).ofLp := by rfl

/-- A BFGS trajectory whose step sizes satisfy the Armijo-Wolfe conditions at every iteration. -/
def IsArmijoWolfeBFGS (f : EuclideanSpace ℝ ι → ℝ) (α β : ℝ) (x : ℕ → EuclideanSpace ℝ ι)
    (B : ℕ → Matrix ι ι ℝ) (η : ℕ → ℝ) : Prop :=
  IsBFGSTrajectory f x B η ∧
    ∀ t : ℕ, SatisfiesArmijoWolfeStep f α β (x t) (qnDir f (B t) (x t)) (η t)

theorem isArmijoWolfeBFGS_def (f : EuclideanSpace ℝ ι → ℝ) (α β : ℝ)
    (x : ℕ → EuclideanSpace ℝ ι) (B : ℕ → Matrix ι ι ℝ) (η : ℕ → ℝ) :
    IsArmijoWolfeBFGS f α β x B η =
      (IsBFGSTrajectory f x B η ∧
        ∀ t : ℕ, SatisfiesArmijoWolfeStep f α β (x t) (qnDir f (B t) (x t)) (η t)) := by rfl

/-- Standard unit-step-first weak-Wolfe selection rule (`main.tex:358, 1044, 1162`): whenever the
initial trial step size `η = 1` satisfies the Armijo-Wolfe conditions at iteration `t`, the line
search selects `η_t = 1`. -/
def IsUnitStepFirst (f : EuclideanSpace ℝ ι → ℝ) (α β : ℝ) (x : ℕ → EuclideanSpace ℝ ι)
    (B : ℕ → Matrix ι ι ℝ) (η : ℕ → ℝ) : Prop :=
  ∀ t : ℕ, SatisfiesArmijoWolfeStep f α β (x t) (qnDir f (B t) (x t)) 1 → η t = 1

theorem isUnitStepFirst_def (f : EuclideanSpace ℝ ι → ℝ) (α β : ℝ)
    (x : ℕ → EuclideanSpace ℝ ι) (B : ℕ → Matrix ι ι ℝ) (η : ℕ → ℝ) :
    IsUnitStepFirst f α β x B η =
      (∀ t : ℕ, SatisfiesArmijoWolfeStep f α β (x t) (qnDir f (B t) (x t)) 1 → η t = 1) := by rfl

/-- Under `IsArmijoWolfeBFGS` with `β < 1` and `B₀.PosDef`, every Hessian approximation `B_t`
remains symmetric positive definite (even if `∇f(x_t) = 0`, where `bfgsUpdate B_t 0 0 = B_t`). -/
theorem IsArmijoWolfeBFGS.posDef_B {f : EuclideanSpace ℝ ι → ℝ} {α β : ℝ}
    {x : ℕ → EuclideanSpace ℝ ι} {B : ℕ → Matrix ι ι ℝ} {η : ℕ → ℝ}
    (htraj : IsArmijoWolfeBFGS f α β x B η) (hβ1 : β < 1) (hB0 : (B 0).PosDef) :
    ∀ t : ℕ, (B t).PosDef := by
  intro t
  induction t with
  | zero => exact hB0
  | succ k ih =>
    rcases htraj.1 k with ⟨hη, hx_next, hB_next⟩
    rw [hB_next]
    by_cases hg : (gradient f (x k)).ofLp = 0
    · have hd0 : qnDir f (B k) (x k) = 0 := by
        ext i; simp [qnDir_def, hg]
      have hs0 : (x (k + 1) - x k).ofLp = 0 := by
        rw [hx_next, hd0, smul_zero, add_zero, sub_self, WithLp.ofLp_zero]
      have hy0 : (gradient f (x (k + 1)) - gradient f (x k)).ofLp = 0 := by
        have hxeq : x (k + 1) = x k := by rw [hx_next, hd0, smul_zero, add_zero]
        rw [hxeq, sub_self, WithLp.ofLp_zero]
      rw [hs0, hy0, Optimization.bfgsUpdate_def]
      simpa using ih
    · have hgd : ⟪gradient f (x k), qnDir f (B k) (x k)⟫_ℝ < 0 := by
        rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, qnDir_ofLp, dotProduct_comm]
        exact Optimization.dotProduct_neg_inv_mulVec_lt_zero ih hg
      have hd_ne : (qnDir f (B k) (x k)).ofLp ≠ 0 := fun h0 ↦ by
        have hq0 : qnDir f (B k) (x k) = 0 := (WithLp.ofLp_eq_zero _).mp h0
        rw [hq0, inner_zero_right] at hgd
        exact lt_irrefl 0 hgd
      have hs_eq : x (k + 1) - x k = η k • qnDir f (B k) (x k) := by
        rw [hx_next, add_sub_cancel_left]
      have hs_ne : (x (k + 1) - x k).ofLp ≠ 0 := by
        rw [hs_eq, WithLp.ofLp_smul]
        exact smul_ne_zero hη.ne' hd_ne
      have hcurv := (htraj.2 k).2
      rw [satisfiesCurvatureStep_iff, ← hx_next] at hcurv
      have hys_pos : 0 < (gradient f (x (k + 1)) - gradient f (x k)).ofLp ⬝ᵥ
          (x (k + 1) - x k).ofLp := by
        have hinner : 0 < ⟪gradient f (x (k + 1)) - gradient f (x k), x (k + 1) - x k⟫_ℝ := by
          rw [hs_eq, inner_smul_right, inner_sub_left]
          have : (1 - β) * (-⟪gradient f (x k), qnDir f (B k) (x k)⟫_ℝ) ≤
              ⟪gradient f (x (k + 1)), qnDir f (B k) (x k)⟫_ℝ -
                ⟪gradient f (x k), qnDir f (B k) (x k)⟫_ℝ := by linarith
          have hpos1 : 0 < (1 - β) * (-⟪gradient f (x k), qnDir f (B k) (x k)⟫_ℝ) :=
            mul_pos (sub_pos.mpr hβ1) (neg_pos.mpr hgd)
          exact mul_pos hη (lt_of_lt_of_le hpos1 this)
        rwa [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm] at hinner
      exact Optimization.posDef_bfgsUpdate ih hs_ne hys_pos

/-- Monotone step-by-step objective decrease `f(x_{t+1}) ≤ f(x_t)` along any `IsArmijoWolfeBFGS`
trajectory with `0 ≤ α`, `β < 1`, and `(B 0).PosDef`. -/
theorem IsArmijoWolfeBFGS.apply_succ_le {f : EuclideanSpace ℝ ι → ℝ} {α β : ℝ}
    {x : ℕ → EuclideanSpace ℝ ι} {B : ℕ → Matrix ι ι ℝ} {η : ℕ → ℝ}
    (htraj : IsArmijoWolfeBFGS f α β x B η) (hα : 0 ≤ α) (hβ1 : β < 1) (hB0 : (B 0).PosDef)
    (t : ℕ) : f (x (t + 1)) ≤ f (x t) := by
  have hBt : (B t).PosDef := htraj.posDef_B hβ1 hB0 t
  have harm := (htraj.2 t).1
  rw [satisfiesArmijoStep_iff, ← (htraj.1 t).2.1] at harm
  have hgd_nonpos : ⟪gradient f (x t), qnDir f (B t) (x t)⟫_ℝ ≤ 0 := by
    by_cases hg : (gradient f (x t)).ofLp = 0
    · have hd0 : qnDir f (B t) (x t) = 0 := by ext i; simp [qnDir_def, hg]
      simp [hd0]
    · rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, qnDir_ofLp, dotProduct_comm]
      exact (Optimization.dotProduct_neg_inv_mulVec_lt_zero hBt hg).le
  have hmul : α * η t * ⟪gradient f (x t), qnDir f (B t) (x t)⟫_ℝ ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hα harm.1.le) hgd_nonpos
  linarith [harm.2]

/-- Objective monotonicity `f(x_t) ≤ f(x_s)` for `s ≤ t` along an `IsArmijoWolfeBFGS` trajectory. -/
theorem IsArmijoWolfeBFGS.apply_le_of_le {f : EuclideanSpace ℝ ι → ℝ} {α β : ℝ}
    {x : ℕ → EuclideanSpace ℝ ι} {B : ℕ → Matrix ι ι ℝ} {η : ℕ → ℝ}
    (htraj : IsArmijoWolfeBFGS f α β x B η) (hα : 0 ≤ α) (hβ1 : β < 1) (hB0 : (B 0).PosDef)
    {s t : ℕ} (hst : s ≤ t) : f (x t) ≤ f (x s) := by
  induction hst with
  | refl => exact le_rfl
  | step _ ih => exact (htraj.apply_succ_le hα hβ1 hB0 _).trans ih

/-- **Proposition 2.1 (`BFGS_affine`)**: Affine invariance of BFGS iterates and Hessian
approximations under nonsingular linear coordinate transformations `φ(x) = f(Ax)` when
initialized at `ẋ₀ = A⁻¹ x₀` and `Ḃ₀ = Aᵀ B₀ A`. -/
theorem bfgs_affine_invariance {f : EuclideanSpace ℝ ι → ℝ} (hf : Differentiable ℝ f)
    {A : Matrix ι ι ℝ} (hA : IsUnit A.det)
    {x x_dot : ℕ → EuclideanSpace ℝ ι} {B B_dot : ℕ → Matrix ι ι ℝ} {η : ℕ → ℝ}
    (htraj : IsBFGSTrajectory f x B η)
    (htraj_dot : IsBFGSTrajectory
      (fun z : EuclideanSpace ℝ ι ↦ f (WithLp.toLp 2 (A *ᵥ z.ofLp))) x_dot B_dot η)
    (hB_unit : ∀ t : ℕ, IsUnit (B t).det)
    (hx0 : x_dot 0 = WithLp.toLp 2 (A⁻¹ *ᵥ (x 0).ofLp))
    (hB0 : B_dot 0 = Aᵀ * B 0 * A) :
    ∀ t : ℕ, x_dot t = WithLp.toLp 2 (A⁻¹ *ᵥ (x t).ofLp) ∧ B_dot t = Aᵀ * B t * A ∧
      f (WithLp.toLp 2 (A *ᵥ (x_dot t).ofLp)) = f (x t) := by
  have hAT : IsUnit Aᵀ.det := by rwa [Matrix.det_transpose]
  have hA_mul_inv : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A hA
  have hinv_mul_AT : (Aᵀ)⁻¹ * Aᵀ = 1 := Matrix.nonsing_inv_mul Aᵀ hAT
  have hpair : ∀ t : ℕ,
      x_dot t = WithLp.toLp 2 (A⁻¹ *ᵥ (x t).ofLp) ∧ B_dot t = Aᵀ * B t * A := by
    intro t
    induction t with
    | zero => exact ⟨hx0, hB0⟩
    | succ k ih =>
      rcases ih with ⟨ihx, ihB⟩
      have hx_rec : x k = WithLp.toLp 2 (A *ᵥ (x_dot k).ofLp) := by
        ext i
        have := congrArg (fun v : EuclideanSpace ℝ ι ↦ (A *ᵥ v.ofLp) i) ihx
        simpa [Matrix.mulVec_mulVec, hA_mul_inv] using this.symm
      have hgrad_k : (gradient (fun z : EuclideanSpace ℝ ι ↦ f (WithLp.toLp 2 (A *ᵥ z.ofLp)))
          (x_dot k)).ofLp = Aᵀ *ᵥ (gradient f (x k)).ofLp := by
        rw [gradient_comp_matrix hf A (x_dot k), ← hx_rec]
      have hBk_inv : (B_dot k)⁻¹ = A⁻¹ * (B k)⁻¹ * (Aᵀ)⁻¹ := by
        rw [ihB]
        have h1 : IsUnit (Aᵀ * B k).det := by rw [Matrix.det_mul]; exact hAT.mul (hB_unit k)
        have hinv1 : (Aᵀ * B k * A)⁻¹ = A⁻¹ * (Aᵀ * B k)⁻¹ :=
          Matrix.mul_inv_rev (Aᵀ * B k) A
        have hinv2 : (Aᵀ * B k)⁻¹ = (B k)⁻¹ * (Aᵀ)⁻¹ :=
          Matrix.mul_inv_rev Aᵀ (B k)
        rw [hinv1, hinv2, Matrix.mul_assoc]
      have hd_rel : (qnDir (fun z : EuclideanSpace ℝ ι ↦ f (WithLp.toLp 2 (A *ᵥ z.ofLp)))
          (B_dot k) (x_dot k)).ofLp = A⁻¹ *ᵥ (qnDir f (B k) (x k)).ofLp := by
        rw [qnDir_ofLp, qnDir_ofLp, hBk_inv, hgrad_k, Matrix.mulVec_neg]
        congr 1
        simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc, hinv_mul_AT, Matrix.mul_one]
      have hx_step : x_dot (k + 1) = WithLp.toLp 2 (A⁻¹ *ᵥ (x (k + 1)).ofLp) := by
        rw [(htraj_dot k).2.1, (htraj k).2.1]
        ext i
        have h1 := congrFun (congrArg WithLp.ofLp ihx) i
        have h2 := congrFun hd_rel i
        simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply,
          Matrix.mulVec_add, Matrix.mulVec_smul] at h1 h2 ⊢
        rw [h1, h2]
      refine ⟨hx_step, ?_⟩
      have hx_succ_rec : x (k + 1) = WithLp.toLp 2 (A *ᵥ (x_dot (k + 1)).ofLp) := by
        ext i
        have := congrArg (fun v : EuclideanSpace ℝ ι ↦ (A *ᵥ v.ofLp) i) hx_step
        simpa [Matrix.mulVec_mulVec, hA_mul_inv] using this.symm
      have hs_rel : (x_dot (k + 1) - x_dot k).ofLp = A⁻¹ *ᵥ (x (k + 1) - x k).ofLp := by
        rw [WithLp.ofLp_sub, WithLp.ofLp_sub, hx_step, ihx, WithLp.ofLp_toLp, WithLp.ofLp_toLp,
          ← Matrix.mulVec_sub]
      have hy_rel : (gradient (fun z : EuclideanSpace ℝ ι ↦ f (WithLp.toLp 2 (A *ᵥ z.ofLp)))
          (x_dot (k + 1)) - gradient (fun z : EuclideanSpace ℝ ι ↦ f (WithLp.toLp 2 (A *ᵥ z.ofLp)))
          (x_dot k)).ofLp = Aᵀ *ᵥ (gradient f (x (k + 1)) - gradient f (x k)).ofLp := by
        rw [WithLp.ofLp_sub, WithLp.ofLp_sub, gradient_comp_matrix hf A (x_dot (k + 1)),
          gradient_comp_matrix hf A (x_dot k), ← hx_succ_rec, ← hx_rec, ← Matrix.mulVec_sub]
      rw [(htraj_dot k).2.2, (htraj k).2.2, Optimization.bfgsUpdate_def,
        Optimization.bfgsUpdate_def,
        ihB, hs_rel, hy_rel]
      set s := (x (k + 1) - x k).ofLp
      set y := (gradient f (x (k + 1)) - gradient f (x k)).ofLp
      have hBs : (Aᵀ * B k * A) *ᵥ (A⁻¹ *ᵥ s) = Aᵀ *ᵥ (B k *ᵥ s) := by
        simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc, hA_mul_inv, Matrix.mul_one]
      have hsBs' : (A⁻¹ *ᵥ s) ⬝ᵥ (Aᵀ *ᵥ (B k *ᵥ s)) = s ⬝ᵥ (B k *ᵥ s) := by
        rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, Matrix.mulVec_mulVec,
          hA_mul_inv, Matrix.one_mulVec]
      have hys : (Aᵀ *ᵥ y) ⬝ᵥ (A⁻¹ *ᵥ s) = y ⬝ᵥ s := by
        rw [dotProduct_comm, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose,
          Matrix.mulVec_mulVec, hA_mul_inv, Matrix.one_mulVec, dotProduct_comm]
      have houter : ∀ v : ι → ℝ,
          Matrix.vecMulVec (Aᵀ *ᵥ v) (Aᵀ *ᵥ v) = Aᵀ * Matrix.vecMulVec v v * A := fun v ↦ by
        ext i j
        simp only [Matrix.vecMulVec_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.mulVec,
          dotProduct, Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
      rw [hBs, hsBs', hys, houter (B k *ᵥ s), houter y]
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul,
        Matrix.mul_smul, Matrix.smul_mul]
  intro t
  rcases hpair t with ⟨hx_t, hB_t⟩
  refine ⟨hx_t, hB_t, ?_⟩
  congr 1
  ext i
  have := congrArg (fun v : EuclideanSpace ℝ ι ↦ (A *ᵥ v.ofLp) i) hx_t
  simpa [Matrix.mulVec_mulVec, hA_mul_inv] using this

end BFGSTrajectory

/-! ### 2. Assumption 2.1: Strict Convexity and Strong Self-Concordance -/

section SelfConcordantAssumption

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Assumption 2.1 (`ass_self_concodant`)**: `f` is twice differentiable, globally strictly
convex, and strongly self-concordant with parameter `M > 0`, i.e.,
`∇²f(x) - ∇²f(y) ≤ (M ‖x - y‖_z) ∇²f(y)` for all `x, y, z`. -/
def IsStrictlyConvexStronglySelfConcordant (f : EuclideanSpace ℝ ι → ℝ) (M : ℝ) : Prop :=
  Differentiable ℝ f ∧ Differentiable ℝ (fderiv ℝ f) ∧ StrictConvexOn ℝ Set.univ f ∧ 0 < M ∧
    ∀ x y z : EuclideanSpace ℝ ι,
      Optimization.hessianMat f x - Optimization.hessianMat f y ≤
        (M * Optimization.hessianLocalNorm f z (x - y)) • Optimization.hessianMat f y

theorem isStrictlyConvexStronglySelfConcordant_def (f : EuclideanSpace ℝ ι → ℝ) (M : ℝ) :
    IsStrictlyConvexStronglySelfConcordant f M =
      (Differentiable ℝ f ∧ Differentiable ℝ (fderiv ℝ f) ∧ StrictConvexOn ℝ Set.univ f ∧ 0 < M ∧
        ∀ x y z : EuclideanSpace ℝ ι,
          Optimization.hessianMat f x - Optimization.hessianMat f y ≤
            (M * Optimization.hessianLocalNorm f z (x - y)) • Optimization.hessianMat f y) := by rfl

@[simp]
theorem isStrictlyConvexStronglySelfConcordant_iff {f : EuclideanSpace ℝ ι → ℝ} {M : ℝ} :
    IsStrictlyConvexStronglySelfConcordant f M ↔
      Differentiable ℝ f ∧ Differentiable ℝ (fderiv ℝ f) ∧ StrictConvexOn ℝ Set.univ f ∧ 0 < M ∧
        ∀ x y z : EuclideanSpace ℝ ι,
          Optimization.hessianMat f x - Optimization.hessianMat f y ≤
            (M * Optimization.hessianLocalNorm f z (x - y)) • Optimization.hessianMat f y := by rfl

/-- First-order differentiability extracted from `IsStrictlyConvexStronglySelfConcordant`. -/
theorem IsStrictlyConvexStronglySelfConcordant.differentiable {f : EuclideanSpace ℝ ι → ℝ} {M : ℝ}
    (hf : IsStrictlyConvexStronglySelfConcordant f M) : Differentiable ℝ f := hf.1

/-- Second-order differentiability extracted from `IsStrictlyConvexStronglySelfConcordant`. -/
theorem IsStrictlyConvexStronglySelfConcordant.differentiable_fderiv
    {f : EuclideanSpace ℝ ι → ℝ} {M : ℝ}
    (hf : IsStrictlyConvexStronglySelfConcordant f M) : Differentiable ℝ (fderiv ℝ f) := hf.2.1

/-- Global strict convexity extracted from `IsStrictlyConvexStronglySelfConcordant`. -/
theorem IsStrictlyConvexStronglySelfConcordant.strictConvexOn
    {f : EuclideanSpace ℝ ι → ℝ} {M : ℝ}
    (hf : IsStrictlyConvexStronglySelfConcordant f M) : StrictConvexOn ℝ Set.univ f := hf.2.2.1

/-- Global convexity extracted from `IsStrictlyConvexStronglySelfConcordant`. -/
theorem IsStrictlyConvexStronglySelfConcordant.convexOn
    {f : EuclideanSpace ℝ ι → ℝ} {M : ℝ}
    (hf : IsStrictlyConvexStronglySelfConcordant f M) : ConvexOn ℝ Set.univ f :=
  hf.strictConvexOn.convexOn

/-- Positivity of `M` extracted from `IsStrictlyConvexStronglySelfConcordant`. -/
theorem IsStrictlyConvexStronglySelfConcordant.pos
    {f : EuclideanSpace ℝ ι → ℝ} {M : ℝ}
    (hf : IsStrictlyConvexStronglySelfConcordant f M) : 0 < M := hf.2.2.2.1

/-- Three-point Hessian Loewner bound extracted from `IsStrictlyConvexStronglySelfConcordant`. -/
theorem IsStrictlyConvexStronglySelfConcordant.hessianMat_sub_le
    {f : EuclideanSpace ℝ ι → ℝ} {M : ℝ}
    (hf : IsStrictlyConvexStronglySelfConcordant f M) (x y z : EuclideanSpace ℝ ι) :
    Optimization.hessianMat f x - Optimization.hessianMat f y ≤
      (M * Optimization.hessianLocalNorm f z (x - y)) • Optimization.hessianMat f y :=
  hf.2.2.2.2 x y z

/-- Any Rodomanov–Nesterov `Optimization.IsStronglySelfConcordant` function that is strictly convex
satisfies `IsStrictlyConvexStronglySelfConcordant`. -/
theorem IsStrictlyConvexStronglySelfConcordant.of_isStronglySelfConcordant
    {f : EuclideanSpace ℝ ι → ℝ} {M : ℝ} (hf : Optimization.IsStronglySelfConcordant f M)
    (hstrict : StrictConvexOn ℝ Set.univ f) :
    IsStrictlyConvexStronglySelfConcordant f M := by
  have hc2 : ContDiff ℝ ((1 : ℕ∞) + 1) f := hf.contDiff
  refine ⟨hf.contDiff.differentiable (by norm_num), ?_, hstrict, hf.pos, fun x y z ↦ ?_⟩
  · exact (contDiff_succ_iff_fderiv.mp hc2).2.2.differentiable (by norm_num)
  · simpa [Optimization.hessianLocalNorm_sub_comm] using hf.hessianMat_sub_le y x z y

end SelfConcordantAssumption

/-! ### 3. Potential `Ψ`, Matrix Reweighting, Nesterov Inverse `ω⁻¹`, and Rate Constants -/

section NesterovInverseAndGaps

private lemma exists_nonneg_nesterovOmega_eq {y : ℝ} (hy : 0 ≤ y) :
    ∃ x : ℝ, 0 ≤ x ∧ Conic.nesterovOmega x = y := by
  let b : ℝ := Real.sqrt (2 * y) + y
  have hb : 0 ≤ b := by positivity
  have hcont : ContinuousOn Conic.nesterovOmega (Set.Icc 0 b) := by
    intro x hx
    rw [show Conic.nesterovOmega = fun t : ℝ ↦ t - Real.log (1 + t) from
      funext Conic.nesterovOmega_def]
    refine ContinuousAt.continuousWithinAt ?_
    have hpos : (1 : ℝ) + x ≠ 0 := by linarith [hx.1]
    exact continuousAt_id.sub ((Real.continuousAt_log hpos).comp
      (continuousAt_const.add continuousAt_id))
  have hb_ge : y ≤ Conic.nesterovOmega b := by
    set s := Real.sqrt (2 * y)
    have hs : 0 ≤ s := Real.sqrt_nonneg _
    have hs2 : s ^ 2 / 2 = y := by rw [Real.sq_sqrt (by positivity)]; ring
    have hb_eq : b = s + s ^ 2 / 2 := by dsimp [b]; rw [hs2]
    rw [hb_eq, ← hs2]
    let g : ℝ → ℝ := fun u ↦ Conic.nesterovOmega (u + u ^ 2 / 2) - u ^ 2 / 2
    have hg0 : g 0 = 0 := by simp [g, Conic.nesterovOmega_zero]
    have hg_deriv : ∀ u ∈ Set.Ici (0 : ℝ),
        HasDerivAt g ((u + u ^ 2 / 2) / (1 + (u + u ^ 2 / 2)) * (1 + u) - u) u := fun u hu ↦ by
      have hu_nonneg : 0 ≤ u := hu
      have hinner : HasDerivAt (fun r : ℝ ↦ r + r ^ 2 / 2) (1 + u) u := by
        have hpow : HasDerivAt (fun r : ℝ ↦ r ^ 2 / 2) u u := by
          simpa using ((hasDerivAt_pow 2 u).div_const 2)
        exact (hasDerivAt_id u).add hpow
      have hgt : -1 < u + u ^ 2 / 2 := by nlinarith
      have hω := (Conic.hasDerivAt_nesterovOmega hgt).comp u hinner
      have hpow2 : HasDerivAt (fun r : ℝ ↦ r ^ 2 / 2) u u := by
        simpa using ((hasDerivAt_pow 2 u).div_const 2)
      exact hω.sub hpow2
    have hg_nonneg : ∀ u ∈ Set.Ici (0 : ℝ),
        0 ≤ (u + u ^ 2 / 2) / (1 + (u + u ^ 2 / 2)) * (1 + u) - u := fun u hu ↦ by
      have hu0 : 0 ≤ u := hu
      have hden : 0 < 1 + (u + u ^ 2 / 2) := by positivity
      have heq : (u + u ^ 2 / 2) / (1 + (u + u ^ 2 / 2)) * (1 + u) - u =
          (u ^ 2 / 2) / (1 + (u + u ^ 2 / 2)) := by
        field_simp [hden.ne']; ring
      rw [heq]; positivity
    have hmono : MonotoneOn g (Set.Ici 0) :=
      monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
        (fun u hu ↦ (hg_deriv u hu).continuousAt.continuousWithinAt)
        (fun u hu ↦ (hg_deriv u (interior_subset hu)).hasDerivWithinAt)
        (fun u hu ↦ hg_nonneg u (interior_subset hu))
    have hgs := hmono (le_refl (0 : ℝ)) hs hs
    rw [hg0] at hgs
    linarith [show g s = Conic.nesterovOmega (s + s ^ 2 / 2) - s ^ 2 / 2 from rfl]
  have hivt : y ∈ Conic.nesterovOmega '' Set.Icc 0 b :=
    intermediate_value_Icc hb hcont ⟨by rwa [Conic.nesterovOmega_zero], hb_ge⟩
  rcases hivt with ⟨x, hx, hxy⟩
  exact ⟨x, hx.1, hxy⟩

/-- Inverse `ω⁻¹ : ℝ → ℝ` of `Conic.nesterovOmega` on `[0, ∞)` (`0` for `y < 0`), satisfying
`ω(ω⁻¹(y)) = y` for `y ≥ 0` (`main.tex:222`). -/
noncomputable def nesterovOmegaInv (y : ℝ) : ℝ :=
  if hy : 0 ≤ y then Classical.choose (exists_nonneg_nesterovOmega_eq hy) else 0

theorem nesterovOmegaInv_nonneg (y : ℝ) : 0 ≤ nesterovOmegaInv y := by
  unfold nesterovOmegaInv
  split_ifs with hy
  · exact (Classical.choose_spec (exists_nonneg_nesterovOmega_eq hy)).1
  · exact le_rfl

@[simp]
theorem nesterovOmega_nesterovOmegaInv {y : ℝ} (hy : 0 ≤ y) :
    Conic.nesterovOmega (nesterovOmegaInv y) = y := by
  unfold nesterovOmegaInv
  split_ifs
  exact (Classical.choose_spec (exists_nonneg_nesterovOmega_eq hy)).2

@[simp]
theorem nesterovOmegaInv_nesterovOmega {x : ℝ} (hx : 0 ≤ x) :
    nesterovOmegaInv (Conic.nesterovOmega x) = x := by
  have hy : 0 ≤ Conic.nesterovOmega x := Conic.nesterovOmega_nonneg (by linarith)
  exact Conic.strictMonoOn_nesterovOmega.injOn (nesterovOmegaInv_nonneg _) hx
    (nesterovOmega_nesterovOmegaInv hy)

@[simp]
theorem nesterovOmegaInv_zero : nesterovOmegaInv 0 = 0 := by
  simpa [Conic.nesterovOmega_zero] using nesterovOmegaInv_nesterovOmega (le_refl (0 : ℝ))

/-- Strict monotonicity of `ω⁻¹` on `[0, ∞)`. -/
theorem strictMonoOn_nesterovOmegaInv : StrictMonoOn nesterovOmegaInv (Set.Ici 0) := by
  intro y₁ hy₁ y₂ hy₂ hlt
  by_contra! hle
  have hmono := Conic.nesterovOmega_mono (nesterovOmegaInv_nonneg y₂) hle
  rw [nesterovOmega_nesterovOmegaInv hy₂, nesterovOmega_nesterovOmegaInv hy₁] at hmono
  linarith

theorem nesterovOmegaInv_mono {y₁ y₂ : ℝ} (hy₁ : 0 ≤ y₁) (h : y₁ ≤ y₂) :
    nesterovOmegaInv y₁ ≤ nesterovOmegaInv y₂ := by
  rcases eq_or_lt_of_le h with rfl | hlt
  · exact le_rfl
  · exact (strictMonoOn_nesterovOmegaInv hy₁ (hy₁.trans h) hlt).le

theorem nesterovOmegaInv_pos {y : ℝ} (hy : 0 < y) : 0 < nesterovOmegaInv y := by
  simpa using strictMonoOn_nesterovOmegaInv (le_refl (0 : ℝ)) hy.le hy

/-- Concavity of `ω⁻¹` on `[0, ∞)` (`main.tex:222`). -/
theorem concaveOn_nesterovOmegaInv : ConcaveOn ℝ (Set.Ici 0) nesterovOmegaInv := by
  refine ⟨convex_Ici 0, fun y₁ hy₁ y₂ hy₂ a b ha hb hab ↦ ?_⟩
  set x₁ := nesterovOmegaInv y₁
  set x₂ := nesterovOmegaInv y₂
  have hx₁ : 0 ≤ x₁ := nesterovOmegaInv_nonneg y₁
  have hx₂ : 0 ≤ x₂ := nesterovOmegaInv_nonneg y₂
  have hx_comb : 0 ≤ a * x₁ + b * x₂ := add_nonneg (mul_nonneg ha hx₁) (mul_nonneg hb hx₂)
  have hω_mono : MonotoneOn (deriv Conic.nesterovOmega) (interior (Set.Ici (0 : ℝ))) := by
    intro u₁ hu₁ u₂ hu₂ hle
    have p1 : -1 < u₁ := by linarith [Set.mem_Ici.mp (interior_subset hu₁)]
    have p2 : -1 < u₂ := by linarith [Set.mem_Ici.mp (interior_subset hu₂)]
    rw [(Conic.hasDerivAt_nesterovOmega p1).deriv, (Conic.hasDerivAt_nesterovOmega p2).deriv,
      div_le_div_iff₀ (by linarith) (by linarith)]
    linarith
  have hω_conv : ConvexOn ℝ (Set.Ici (0 : ℝ)) Conic.nesterovOmega :=
    hω_mono.convexOn_of_deriv (convex_Ici 0)
      (fun u hu ↦ (Conic.hasDerivAt_nesterovOmega
        (by linarith [Set.mem_Ici.mp hu])).continuousAt.continuousWithinAt)
      (fun u hu ↦ by
        have hlt : -1 < u := by linarith [Set.mem_Ici.mp (interior_subset hu)]
        exact (Conic.hasDerivAt_nesterovOmega hlt).differentiableAt.differentiableWithinAt)
  have hle := hω_conv.2 hx₁ hx₂ ha hb hab
  simp only [smul_eq_mul] at hle
  rw [nesterovOmega_nesterovOmegaInv hy₁, nesterovOmega_nesterovOmegaInv hy₂] at hle
  have := nesterovOmegaInv_mono (Conic.nesterovOmega_nonneg (by linarith)) hle
  rwa [nesterovOmegaInv_nesterovOmega hx_comb] at this

variable {ι : Type*}

/-- Objective suboptimality gap `C_t := f(x_t) - f(x_*)` from `\label{suboptimality}`. -/
def suboptimalityGap (f : EuclideanSpace ℝ ι → ℝ) (x_star x : EuclideanSpace ℝ ι) : ℝ :=
  f x - f x_star

theorem suboptimalityGap_def (f : EuclideanSpace ℝ ι → ℝ) (x_star x : EuclideanSpace ℝ ι) :
    suboptimalityGap f x_star x = f x - f x_star := by rfl

@[simp]
theorem suboptimalityGap_self (f : EuclideanSpace ℝ ι → ℝ) (x_star : EuclideanSpace ℝ ι) :
    suboptimalityGap f x_star x_star = 0 := sub_self _

/-- Scaled self-concordant suboptimality `D_t := 2 ω⁻¹(M² C_t / 4)` from `\label{suboptimality}`. -/
noncomputable def scaledGap (f : EuclideanSpace ℝ ι → ℝ) (M : ℝ)
    (x_star x : EuclideanSpace ℝ ι) : ℝ :=
  2 * nesterovOmegaInv (M ^ 2 * suboptimalityGap f x_star x / 4)

theorem scaledGap_def (f : EuclideanSpace ℝ ι → ℝ) (M : ℝ)
    (x_star x : EuclideanSpace ℝ ι) :
    scaledGap f M x_star x =
      2 * nesterovOmegaInv (M ^ 2 * suboptimalityGap f x_star x / 4) := by rfl

theorem scaledGap_nonneg (f : EuclideanSpace ℝ ι → ℝ) (M : ℝ)
    (x_star x : EuclideanSpace ℝ ι) : 0 ≤ scaledGap f M x_star x :=
  mul_nonneg (by norm_num) (nesterovOmegaInv_nonneg _)

end NesterovInverseAndGaps

section PotentialAndReweighting

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Log-determinant potential `Ψ(A) := Tr(A) - d - log det(A)` from `\label{potential_function}`. -/
noncomputable def potentialPsi (A : Matrix ι ι ℝ) : ℝ :=
  A.trace - (Fintype.card ι : ℝ) - Real.log A.det

theorem potentialPsi_def (A : Matrix ι ι ℝ) :
    potentialPsi A = A.trace - (Fintype.card ι : ℝ) - Real.log A.det := by rfl

@[simp]
theorem potentialPsi_one : potentialPsi (1 : Matrix ι ι ℝ) = 0 := by
  simp [potentialPsi_def]

/-- For any positive-definite matrix `A`, `0 ≤ Ψ(A)`. -/
theorem potentialPsi_nonneg {A : Matrix ι ι ℝ} (hA : A.PosDef) : 0 ≤ potentialPsi A := by
  rw [potentialPsi_def]
  linarith [Matrix.log_det_le_trace_sub_card hA]

/-- For any positive-definite matrix `A`, `Ψ(A) = 0 ↔ A = 1`. -/
theorem potentialPsi_eq_zero_iff {A : Matrix ι ι ℝ} (hA : A.PosDef) :
    potentialPsi A = 0 ↔ A = 1 := by
  rw [potentialPsi_def, sub_eq_zero, eq_comm]
  exact Matrix.log_det_eq_trace_sub_card_iff hA

/-- Reweighted gradient vector `ĝ = P^(-1/2) g` from `\label{weighted_vector}`. -/
noncomputable def weightedGrad (P : Matrix ι ι ℝ) (g : EuclideanSpace ℝ ι) : ι → ℝ :=
  (CFC.sqrt P)⁻¹ *ᵥ g.ofLp

theorem weightedGrad_def (P : Matrix ι ι ℝ) (g : EuclideanSpace ℝ ι) :
    weightedGrad P g = (CFC.sqrt P)⁻¹ *ᵥ g.ofLp := by rfl

/-- Reweighted step vector `ŝ = P^(1/2) s` from `\label{weighted_vector}`. -/
noncomputable def weightedStep (P : Matrix ι ι ℝ) (s : EuclideanSpace ℝ ι) : ι → ℝ :=
  CFC.sqrt P *ᵥ s.ofLp

theorem weightedStep_def (P : Matrix ι ι ℝ) (s : EuclideanSpace ℝ ι) :
    weightedStep P s = CFC.sqrt P *ᵥ s.ofLp := by rfl

/-- Reweighted gradient-difference vector `ŷ = P^(-1/2) y` from `\label{weighted_vector}`. -/
noncomputable def weightedGradDiff (P : Matrix ι ι ℝ) (y : EuclideanSpace ℝ ι) : ι → ℝ :=
  (CFC.sqrt P)⁻¹ *ᵥ y.ofLp

theorem weightedGradDiff_def (P : Matrix ι ι ℝ) (y : EuclideanSpace ℝ ι) :
    weightedGradDiff P y = (CFC.sqrt P)⁻¹ *ᵥ y.ofLp := by rfl

/-- Reweighted search direction `d̂ = P^(1/2) d` from `\label{weighted_vector}`. -/
noncomputable def weightedDir (P : Matrix ι ι ℝ) (d : EuclideanSpace ℝ ι) : ι → ℝ :=
  CFC.sqrt P *ᵥ d.ofLp

theorem weightedDir_def (P : Matrix ι ι ℝ) (d : EuclideanSpace ℝ ι) :
    weightedDir P d = CFC.sqrt P *ᵥ d.ofLp := by rfl

/-- Reweighted Hessian approximation `B̂ = P^(-1/2) B P^(-1/2)` from `\label{weighted_vector}`. -/
noncomputable def weightedBFGSMat (P B : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  (CFC.sqrt P)⁻¹ * B * (CFC.sqrt P)⁻¹

theorem weightedBFGSMat_def (P B : Matrix ι ι ℝ) :
    weightedBFGSMat P B = (CFC.sqrt P)⁻¹ * B * (CFC.sqrt P)⁻¹ := by rfl

/-- Symmetry of `(CFC.sqrt P)⁻¹` for any real square matrix `P`. -/
theorem isSymm_inv_cfcSqrt (P : Matrix ι ι ℝ) : ((CFC.sqrt P)⁻¹).IsSymm := by
  have hsym : (CFC.sqrt P)ᵀ = CFC.sqrt P := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg P)).isHermitian.eq
  rw [Matrix.IsSymm, Matrix.transpose_nonsing_inv, hsym]

/-- Positive definiteness of `weightedBFGSMat P B` when `P.PosDef` and `B.PosDef`. -/
theorem posDef_weightedBFGSMat {P B : Matrix ι ι ℝ} (hP : P.PosDef) (hB : B.PosDef) :
    (weightedBFGSMat P B).PosDef := by
  rw [weightedBFGSMat_def]
  have hunit : IsUnit ((CFC.sqrt P)⁻¹ : Matrix ι ι ℝ) :=
    Matrix.isUnit_nonsing_inv_iff.mpr (hP.isStrictlyPositive.isUnit_cfcSqrt P)
  have hsym := isSymm_inv_cfcSqrt P
  nth_rw 1 [← hsym.eq]
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact (Matrix.IsUnit.posDef_star_left_conjugate_iff hunit).mpr hB

/-- Pairing invariance `ĝᵀ ŝ = gᵀ s` under `P`-reweighting (`P.PosDef`). -/
theorem dotProduct_weightedGrad_weightedStep {P : Matrix ι ι ℝ} (hP : P.PosDef)
    (g s : EuclideanSpace ℝ ι) :
    weightedGrad P g ⬝ᵥ weightedStep P s = g.ofLp ⬝ᵥ s.ofLp := by
  have hunit : IsUnit (CFC.sqrt P).det :=
    Matrix.isUnit_iff_isUnit_det _ |>.mp (hP.isStrictlyPositive.isUnit_cfcSqrt P)
  have hsym : (CFC.sqrt P)ᵀ = CFC.sqrt P := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg P)).isHermitian.eq
  rw [weightedGrad_def, weightedStep_def, Matrix.dotProduct_mulVec,
    ← Matrix.mulVec_transpose (CFC.sqrt P), hsym,
    Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hunit, Matrix.one_mulVec]

/-- Pairing invariance `ŷᵀ ŝ = yᵀ s` under `P`-reweighting (`P.PosDef`). -/
theorem dotProduct_weightedGradDiff_weightedStep {P : Matrix ι ι ℝ} (hP : P.PosDef)
    (y s : EuclideanSpace ℝ ι) :
    weightedGradDiff P y ⬝ᵥ weightedStep P s = y.ofLp ⬝ᵥ s.ofLp :=
  dotProduct_weightedGrad_weightedStep hP y s

/-- Reweighted BFGS update covariance: `P^(-1/2) (bfgsUpdate B s y) P^(-1/2)` equals
`bfgsUpdate (P^(-1/2) B P^(-1/2)) (P^(1/2) s) (P^(-1/2) y)` (`main.tex:218`). -/
theorem weightedBFGSMat_bfgsUpdate {P B : Matrix ι ι ℝ} (hP : P.PosDef)
    (s y : EuclideanSpace ℝ ι) :
    weightedBFGSMat P (Optimization.bfgsUpdate B s.ofLp y.ofLp) =
      Optimization.bfgsUpdate (weightedBFGSMat P B) (weightedStep P s)
        (weightedGradDiff P y) := by
  have hunit : IsUnit (CFC.sqrt P).det :=
    Matrix.isUnit_iff_isUnit_det _ |>.mp (hP.isStrictlyPositive.isUnit_cfcSqrt P)
  have hmul : (CFC.sqrt P)⁻¹ * CFC.sqrt P = 1 := Matrix.nonsing_inv_mul _ hunit
  have hsym_inv : ((CFC.sqrt P)⁻¹)ᵀ = (CFC.sqrt P)⁻¹ := isSymm_inv_cfcSqrt P
  rw [weightedBFGSMat_def, Optimization.bfgsUpdate_def, Optimization.bfgsUpdate_def,
    weightedBFGSMat_def, weightedStep_def, weightedGradDiff_def]
  have hBs : ((CFC.sqrt P)⁻¹ * B * (CFC.sqrt P)⁻¹) *ᵥ (CFC.sqrt P *ᵥ s.ofLp) =
      (CFC.sqrt P)⁻¹ *ᵥ (B *ᵥ s.ofLp) := by
    simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc, hmul, Matrix.mul_one]
  have hsBs' : (CFC.sqrt P *ᵥ s.ofLp) ⬝ᵥ ((CFC.sqrt P)⁻¹ *ᵥ (B *ᵥ s.ofLp)) =
      s.ofLp ⬝ᵥ (B *ᵥ s.ofLp) := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hsym_inv,
      Matrix.mulVec_mulVec, hmul, Matrix.one_mulVec]
  have hys : ((CFC.sqrt P)⁻¹ *ᵥ y.ofLp) ⬝ᵥ (CFC.sqrt P *ᵥ s.ofLp) = y.ofLp ⬝ᵥ s.ofLp :=
    dotProduct_weightedGradDiff_weightedStep hP y s
  have houter : ∀ v : ι → ℝ,
      Matrix.vecMulVec ((CFC.sqrt P)⁻¹ *ᵥ v) ((CFC.sqrt P)⁻¹ *ᵥ v) =
        (CFC.sqrt P)⁻¹ * Matrix.vecMulVec v v * (CFC.sqrt P)⁻¹ := fun v ↦ by
    ext i j
    nth_rw 2 [← hsym_inv]
    simp only [Matrix.vecMulVec_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.mulVec,
      dotProduct, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
  rw [hBs, hsBs', hys, houter (B *ᵥ s.ofLp), houter y.ofLp]
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.mul_smul, Matrix.smul_mul]

/-- Unscaled optimal-Hessian reweighted initial matrix
`B̃₀ := ∇²f(x_*)^(-1/2) B₀ ∇²f(x_*)^(-1/2)` from `\label{def_B_bar}`. -/
noncomputable def tildeB0 (f : EuclideanSpace ℝ ι → ℝ) (x_star : EuclideanSpace ℝ ι)
    (B0 : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  weightedBFGSMat (Optimization.hessianMat f x_star) B0

theorem tildeB0_def (f : EuclideanSpace ℝ ι → ℝ) (x_star : EuclideanSpace ℝ ι)
    (B0 : Matrix ι ι ℝ) :
    tildeB0 f x_star B0 = weightedBFGSMat (Optimization.hessianMat f x_star) B0 := by rfl

/-- Scaled optimal-Hessian reweighted initial matrix
`B̄₀ := (∇²f(x_*)^(-1/2) B₀ ∇²f(x_*)^(-1/2)) / (1 + D₀)` from `\label{def_B_bar}`. -/
noncomputable def barB0 (f : EuclideanSpace ℝ ι → ℝ) (M : ℝ)
    (x_star x0 : EuclideanSpace ℝ ι) (B0 : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  (1 / (1 + scaledGap f M x_star x0)) • tildeB0 f x_star B0

theorem barB0_def (f : EuclideanSpace ℝ ι → ℝ) (M : ℝ)
    (x_star x0 : EuclideanSpace ℝ ι) (B0 : Matrix ι ι ℝ) :
    barB0 f M x_star x0 B0 =
      (1 / (1 + scaledGap f M x_star x0)) • tildeB0 f x_star B0 := by rfl

/-- Scaled-identity initial potential `Δ₁ := Ψ(a ∇²f(x_*)⁻¹ / (1 + D₀))` from `\label{Delta_1}`. -/
noncomputable def delta1Init (f : EuclideanSpace ℝ ι → ℝ) (M : ℝ)
    (x_star x0 : EuclideanSpace ℝ ι) (a : ℝ) : ℝ :=
  potentialPsi ((a / (1 + scaledGap f M x_star x0)) • (Optimization.hessianMat f x_star)⁻¹)

theorem delta1Init_def (f : EuclideanSpace ℝ ι → ℝ) (M : ℝ)
    (x_star x0 : EuclideanSpace ℝ ι) (a : ℝ) :
    delta1Init f M x_star x0 a =
      potentialPsi ((a / (1 + scaledGap f M x_star x0)) •
        (Optimization.hessianMat f x_star)⁻¹) := by rfl

/-- Scaled-identity initial potential `Δ₂ := Ψ(a ∇²f(x_*)⁻¹)` from `\label{Delta_2}`. -/
noncomputable def delta2Init (f : EuclideanSpace ℝ ι → ℝ) (x_star : EuclideanSpace ℝ ι)
    (a : ℝ) : ℝ :=
  potentialPsi (a • (Optimization.hessianMat f x_star)⁻¹)

theorem delta2Init_def (f : EuclideanSpace ℝ ι → ℝ) (x_star : EuclideanSpace ℝ ι) (a : ℝ) :
    delta2Init f x_star a = potentialPsi (a • (Optimization.hessianMat f x_star)⁻¹) := by rfl

/-- When `B₀ = a • 1`, `tildeB0 f x_* (a • 1) = a • (∇²f(x_*))⁻¹` (`(∇²f(x_*)).PosDef`). -/
theorem tildeB0_smul_one {f : EuclideanSpace ℝ ι → ℝ} {x_star : EuclideanSpace ℝ ι}
    (hH : (Optimization.hessianMat f x_star).PosDef) (a : ℝ) :
    tildeB0 f x_star (a • (1 : Matrix ι ι ℝ)) = a • (Optimization.hessianMat f x_star)⁻¹ := by
  rw [tildeB0_def, weightedBFGSMat_def, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
  congr 1
  have hconj := hH.inv_sub_eq_conjugate 0
  simp only [sub_zero, Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_one] at hconj
  exact hconj.symm

/-- When `B₀ = a • 1`, `Ψ(B̃₀) = Δ₂` and `Ψ(B̄₀) = Δ₁`. -/
theorem potentialPsi_tildeB0_and_barB0_smul_one {f : EuclideanSpace ℝ ι → ℝ} {M : ℝ}
    {x_star x0 : EuclideanSpace ℝ ι} (hH : (Optimization.hessianMat f x_star).PosDef) (a : ℝ) :
    potentialPsi (tildeB0 f x_star (a • (1 : Matrix ι ι ℝ))) = delta2Init f x_star a ∧
      potentialPsi (barB0 f M x_star x0 (a • (1 : Matrix ι ι ℝ))) =
        delta1Init f M x_star x0 a := by
  refine ⟨by rw [tildeB0_smul_one hH, delta2Init_def], ?_⟩
  rw [barB0_def, tildeB0_smul_one hH, smul_smul, one_div_mul_eq_div, delta1Init_def]

/-- Optimal-Hessian weighted direction `d̃_t := ∇²f(x_*)^(1/2) d_t` from
`\label{definition_rho}`. -/
noncomputable def tildeDir (f : EuclideanSpace ℝ ι → ℝ) (x_star d : EuclideanSpace ℝ ι) :
    ι → ℝ :=
  weightedDir (Optimization.hessianMat f x_star) d

theorem tildeDir_def (f : EuclideanSpace ℝ ι → ℝ) (x_star d : EuclideanSpace ℝ ι) :
    tildeDir f x_star d = weightedDir (Optimization.hessianMat f x_star) d := by rfl

/-- Optimal-Hessian weighted gradient `g̃_t := ∇²f(x_*)^(-1/2) g_t` from `\label{definition_g}`. -/
noncomputable def tildeGrad (f : EuclideanSpace ℝ ι → ℝ) (x_star x : EuclideanSpace ℝ ι) :
    ι → ℝ :=
  weightedGrad (Optimization.hessianMat f x_star) (gradient f x)

theorem tildeGrad_def (f : EuclideanSpace ℝ ι → ℝ) (x_star x : EuclideanSpace ℝ ι) :
    tildeGrad f x_star x =
      weightedGrad (Optimization.hessianMat f x_star) (gradient f x) := by rfl

/-- Curvature ratio `ρ_t := (-g_tᵀ d_t) / ‖d̃_t‖²` from `\label{definition_rho}`. -/
noncomputable def rhoVal (f : EuclideanSpace ℝ ι → ℝ) (B : Matrix ι ι ℝ)
    (x_star x : EuclideanSpace ℝ ι) : ℝ :=
  (-⟪gradient f x, qnDir f B x⟫_ℝ) /
    (tildeDir f x_star (qnDir f B x) ⬝ᵥ tildeDir f x_star (qnDir f B x))

theorem rhoVal_def (f : EuclideanSpace ℝ ι → ℝ) (B : Matrix ι ι ℝ)
    (x_star x : EuclideanSpace ℝ ι) :
    rhoVal f B x_star x =
      (-⟪gradient f x, qnDir f B x⟫_ℝ) /
        (tildeDir f x_star (qnDir f B x) ⬝ᵥ tildeDir f x_star (qnDir f B x)) := by rfl

/-- Sequence form `ρ_t` along `(x_t, B_t)`. -/
noncomputable def rhoSeq (f : EuclideanSpace ℝ ι → ℝ) (x_star : EuclideanSpace ℝ ι)
    (x : ℕ → EuclideanSpace ℝ ι) (B : ℕ → Matrix ι ι ℝ) (t : ℕ) : ℝ :=
  rhoVal f (B t) x_star (x t)

theorem rhoSeq_def (f : EuclideanSpace ℝ ι → ℝ) (x_star : EuclideanSpace ℝ ι)
    (x : ℕ → EuclideanSpace ℝ ι) (B : ℕ → Matrix ι ι ℝ) (t : ℕ) :
    rhoSeq f x_star x B t = rhoVal f (B t) x_star (x t) := by rfl

/-- Constant `δ₁` from `\label{definition_delta_1_2_3}`. -/
noncomputable def delta1 (M α β : ℝ) : ℝ :=
  min (min (1 / 16) (4 / M ^ 2 * Conic.nesterovOmega (1 / 32)))
    (min (4 / M ^ 2 * Conic.nesterovOmega ((Real.sqrt (2 * (1 - α)) - 1) / 2))
      (4 / M ^ 2 * Conic.nesterovOmega ((1 / Real.sqrt (1 - β) - 1) / 2)))

theorem delta1_def (M α β : ℝ) :
    delta1 M α β =
      min (min (1 / 16) (4 / M ^ 2 * Conic.nesterovOmega (1 / 32)))
        (min (4 / M ^ 2 * Conic.nesterovOmega ((Real.sqrt (2 * (1 - α)) - 1) / 2))
          (4 / M ^ 2 * Conic.nesterovOmega ((1 / Real.sqrt (1 - β) - 1) / 2))) := by rfl

/-- Constant `δ₂` from `\label{definition_delta_1_2_3}`. -/
noncomputable def delta2 (α : ℝ) : ℝ :=
  max (15 / 16) (1 / Real.sqrt (2 * (1 - α)))

theorem delta2_def (α : ℝ) :
    delta2 α = max (15 / 16) (1 / Real.sqrt (2 * (1 - α))) := by rfl

/-- Constant `δ₃` from `\label{definition_delta_1_2_3}`. -/
noncomputable def delta3 (β : ℝ) : ℝ :=
  1 / Real.sqrt (1 - β)

theorem delta3_def (β : ℝ) : delta3 β = 1 / Real.sqrt (1 - β) := by rfl

/-- Constant `δ₄` from `\label{definition_delta_4}`. -/
noncomputable def delta4 (α β : ℝ) : ℝ :=
  1 / min (Conic.nesterovOmega (delta2 α - 1)) (Conic.nesterovOmega (delta3 β - 1))

theorem delta4_def (α β : ℝ) :
    delta4 α β =
      1 / min (Conic.nesterovOmega (delta2 α - 1)) (Conic.nesterovOmega (delta3 β - 1)) := by rfl

/-- Constant `δ₅` from `\label{def_delta_5678}`. -/
noncomputable def delta5 (α β : ℝ) : ℝ :=
  max ((2 + 2 / delta2 α) / (2 * delta2 α - 17 / 16))
    ((4 * delta3 β) / (2 * delta2 α - 17 / 16))

theorem delta5_def (α β : ℝ) :
    delta5 α β =
      max ((2 + 2 / delta2 α) / (2 * delta2 α - 17 / 16))
        ((4 * delta3 β) / (2 * delta2 α - 17 / 16)) := by rfl

/-- Constant `δ₆` from `\label{def_delta_5678}`. -/
noncomputable def delta6 (α β : ℝ) : ℝ :=
  Real.log (1 / (2 * α * (1 - β)))

theorem delta6_def (α β : ℝ) : delta6 α β = Real.log (1 / (2 * α * (1 - β))) := by rfl

/-- Constant `δ₇` from `\label{def_delta_5678}`. -/
noncomputable def delta7 (α β : ℝ) : ℝ :=
  1 + delta4 α β * delta6 α β + delta5 α β

theorem delta7_def (α β : ℝ) :
    delta7 α β = 1 + delta4 α β * delta6 α β + delta5 α β := by rfl

/-- Constant `δ₈` from `\label{def_delta_5678}`. -/
noncomputable def delta8 (α β : ℝ) : ℝ :=
  2 + 2 * delta4 α β * delta6 α β + 2 * delta5 α β +
    (2 * delta2 α - 1 / 16 - Real.log (delta2 α)) / (2 * delta2 α - 17 / 16)

theorem delta8_def (α β : ℝ) :
    delta8 α β = 2 + 2 * delta4 α β * delta6 α β + 2 * delta5 α β +
      (2 * delta2 α - 1 / 16 - Real.log (delta2 α)) / (2 * delta2 α - 17 / 16) := by rfl

/-- Threshold iteration count `t₀` from `\label{definition_t_0}`. -/
noncomputable def t0Threshold (f : EuclideanSpace ℝ ι → ℝ) (M α β : ℝ)
    (x_star x0 : EuclideanSpace ℝ ι) (B0 : Matrix ι ι ℝ) : ℝ :=
  max (potentialPsi (barB0 f M x_star x0 B0))
    (3 * (1 + scaledGap f M x_star x0) ^ 2 / (α * (1 - β)) *
      Real.log (suboptimalityGap f x_star x0 / delta1 M α β))

theorem t0Threshold_def (f : EuclideanSpace ℝ ι → ℝ) (M α β : ℝ)
    (x_star x0 : EuclideanSpace ℝ ι) (B0 : Matrix ι ι ℝ) :
    t0Threshold f M α β x_star x0 B0 =
      max (potentialPsi (barB0 f M x_star x0 B0))
        (3 * (1 + scaledGap f M x_star x0) ^ 2 / (α * (1 - β)) *
          Real.log (suboptimalityGap f x_star x0 / delta1 M α β)) := by rfl

/-- Appendix A squared cosine `cos²(θ̂_t) = (-ĝ_tᵀ ŝ_t)² / (‖ĝ_t‖² ‖ŝ_t‖²)` from
`\label{eq:theta}`. -/
noncomputable def cosThetaSq (P : Matrix ι ι ℝ) (g s : EuclideanSpace ℝ ι) : ℝ :=
  (-(weightedGrad P g ⬝ᵥ weightedStep P s)) ^ 2 /
    ((weightedGrad P g ⬝ᵥ weightedGrad P g) * (weightedStep P s ⬝ᵥ weightedStep P s))

theorem cosThetaSq_def (P : Matrix ι ι ℝ) (g s : EuclideanSpace ℝ ι) :
    cosThetaSq P g s =
      (-(weightedGrad P g ⬝ᵥ weightedStep P s)) ^ 2 /
        ((weightedGrad P g ⬝ᵥ weightedGrad P g) *
          (weightedStep P s ⬝ᵥ weightedStep P s)) := by rfl

/-- Appendix A normalized decrease `p̂_t := (f(x_t) - f(x_{t+1})) / (-ĝ_tᵀ ŝ_t)` from
`\label{eq:def_alpha_q_m}`. -/
noncomputable def pHat (f : EuclideanSpace ℝ ι → ℝ) (P : Matrix ι ι ℝ)
    (x x_next : EuclideanSpace ℝ ι) : ℝ :=
  (f x - f x_next) / (-(weightedGrad P (gradient f x) ⬝ᵥ weightedStep P (x_next - x)))

theorem pHat_def (f : EuclideanSpace ℝ ι → ℝ) (P : Matrix ι ι ℝ)
    (x x_next : EuclideanSpace ℝ ι) :
    pHat f P x x_next =
      (f x - f x_next) /
        (-(weightedGrad P (gradient f x) ⬝ᵥ weightedStep P (x_next - x))) := by rfl

/-- Appendix A normalized gradient norm `q̂_t := ‖ĝ_t‖² / (f(x_t) - f(x_*))` from
`\label{eq:def_alpha_q_m}`. -/
noncomputable def qHat (f : EuclideanSpace ℝ ι → ℝ) (P : Matrix ι ι ℝ)
    (x_star x : EuclideanSpace ℝ ι) : ℝ :=
  (weightedGrad P (gradient f x) ⬝ᵥ weightedGrad P (gradient f x)) / (f x - f x_star)

theorem qHat_def (f : EuclideanSpace ℝ ι → ℝ) (P : Matrix ι ι ℝ)
    (x_star x : EuclideanSpace ℝ ι) :
    qHat f P x_star x =
      (weightedGrad P (gradient f x) ⬝ᵥ weightedGrad P (gradient f x)) /
        (f x - f x_star) := by rfl

/-- Appendix A secant Rayleigh quotient `m̂_t := (ŷ_tᵀ ŝ_t) / ‖ŝ_t‖²` from
`\label{eq:def_alpha_q_m}`. -/
noncomputable def mHat (f : EuclideanSpace ℝ ι → ℝ) (P : Matrix ι ι ℝ)
    (x x_next : EuclideanSpace ℝ ι) : ℝ :=
  (weightedGradDiff P (gradient f x_next - gradient f x) ⬝ᵥ weightedStep P (x_next - x)) /
    (weightedStep P (x_next - x) ⬝ᵥ weightedStep P (x_next - x))

theorem mHat_def (f : EuclideanSpace ℝ ι → ℝ) (P : Matrix ι ι ℝ)
    (x x_next : EuclideanSpace ℝ ι) :
    mHat f P x x_next =
      (weightedGradDiff P (gradient f x_next - gradient f x) ⬝ᵥ
        weightedStep P (x_next - x)) /
        (weightedStep P (x_next - x) ⬝ᵥ weightedStep P (x_next - x)) := by rfl

/-- Appendix A curvature ratio `n̂_t := (ŷ_tᵀ ŝ_t) / (-ĝ_tᵀ ŝ_t)` from
`\label{eq:def_alpha_q_m}`. -/
noncomputable def nHat (f : EuclideanSpace ℝ ι → ℝ) (P : Matrix ι ι ℝ)
    (x x_next : EuclideanSpace ℝ ι) : ℝ :=
  (weightedGradDiff P (gradient f x_next - gradient f x) ⬝ᵥ weightedStep P (x_next - x)) /
    (-(weightedGrad P (gradient f x) ⬝ᵥ weightedStep P (x_next - x)))

theorem nHat_def (f : EuclideanSpace ℝ ι → ℝ) (P : Matrix ι ι ℝ)
    (x x_next : EuclideanSpace ℝ ι) :
    nHat f P x x_next =
      (weightedGradDiff P (gradient f x_next - gradient f x) ⬝ᵥ
        weightedStep P (x_next - x)) /
        (-(weightedGrad P (gradient f x) ⬝ᵥ weightedStep P (x_next - x))) := by rfl

/-- Pointwise Hessian `J_t(τ₁) := ∇²f(x_t + τ₁(x_{t+1} - x_t))` from `\label{def_J}`. -/
noncomputable def pointwiseJ (f : EuclideanSpace ℝ ι → ℝ) (x x_next : EuclideanSpace ℝ ι)
    (τ₁ : ℝ) : Matrix ι ι ℝ :=
  Optimization.hessianMat f (x + τ₁ • (x_next - x))

theorem pointwiseJ_def (f : EuclideanSpace ℝ ι → ℝ) (x x_next : EuclideanSpace ℝ ι) (τ₁ : ℝ) :
    pointwiseJ f x x_next τ₁ = Optimization.hessianMat f (x + τ₁ • (x_next - x)) := by rfl

/-- Pointwise Hessian `G_t(τ₂) := ∇²f(x_t + τ₂(x_* - x_t))` from `\label{def_G}`. -/
noncomputable def pointwiseG (f : EuclideanSpace ℝ ι → ℝ) (x_star x : EuclideanSpace ℝ ι)
    (τ₂ : ℝ) : Matrix ι ι ℝ :=
  Optimization.hessianMat f (x + τ₂ • (x_star - x))

theorem pointwiseG_def (f : EuclideanSpace ℝ ι → ℝ) (x_star x : EuclideanSpace ℝ ι) (τ₂ : ℝ) :
    pointwiseG f x_star x τ₂ = Optimization.hessianMat f (x + τ₂ • (x_star - x)) := by rfl

end PotentialAndReweighting

end Papers.arxiv_2507_00361

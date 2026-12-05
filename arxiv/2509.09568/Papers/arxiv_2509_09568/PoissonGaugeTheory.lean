module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. G. Kupriyanov, E. L. F. de Lima,
   "Symplectic realization of generalized Snyder-Poisson algebra", arXiv:2509.09568 (v1),
   https://arxiv.org/abs/2509.09568, DOI: https://doi.org/10.3390/universe11100339. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Order.Filter.Basic
public import Mathlib.Topology.Defs.Filter
public import Papers.arxiv_2509_09568.NonlinearAndUVSolutions
public import Papers.arxiv_2509_09568.SymplecticRealization
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Const
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Intrinsic SdS Bracket, Deformed Partial Derivative, and Poisson Gauge Theory

This module formalizes Section 4 (extended realization brackets, intrinsic Snyder-de Sitter
Poisson bracket, local `C^2` Jacobi identity, failure of the standard partial derivative Leibniz
rule, deformed partial derivative `\bar\partial_{\mathcal{N}}`, deformed Leibniz rule, and the
`\alpha = 0, \beta \to 0` limit) and Section 5 (Poisson gauge transformations, gauge algebra
closure, field strength, covariant transformation, and identically conserved currents) of
`arXiv:2509.09568v1` under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2509_09568.contDiffAt_vDepMap`,
  `Papers.arxiv_2509_09568.contDiffAt_extVDepMap`,
  `Papers.arxiv_2509_09568.contDiffAt_vDepInvMap`,
  `Papers.arxiv_2509_09568.contDiffAt_vDepGamma`: `C^\infty` regularity on nondegenerate charts.
- `Papers.arxiv_2509_09568.extBracket_extVDepCoord_extVDepCoord`,
  `Papers.arxiv_2509_09568.phaseGrad_phaseCoord_comp_vDepMap`,
  `Papers.arxiv_2509_09568.extBracket_extVDepCoord_extCoordXiAll`: extended `4N`-Darboux
  realization brackets `{X_{\mathcal{M}}, X_{\mathcal{N}}}_{ext}` and
  `{X_{\mathcal{M}}, \xi_{\mathcal{N}}}_{ext}`.
- `Papers.arxiv_2509_09568.sdsPhaseBracket`,
  `Papers.arxiv_2509_09568.extBracket_comp_extVDepMap`,
  `Papers.arxiv_2509_09568.sdsPhaseBracket_jacobiAt`,
  `Papers.arxiv_2509_09568.not_phaseGrad_leibniz_sdsPhaseBracket`: intrinsic SdS bracket,
  lifted evaluation, local `C^2` Jacobi identity, and failure of standard `phaseGrad` Leibniz.
- `Papers.arxiv_2509_09568.deformedPartial`,
  `Papers.arxiv_2509_09568.deformedPartial_vDepGamma_eq_extBracket`,
  `Papers.arxiv_2509_09568.deformedPartial_vDepGamma_comm`,
  `Papers.arxiv_2509_09568.deformedPartial_vDepGamma_sdsPhaseBracket`,
  `Papers.arxiv_2509_09568.tendsto_deformedPartial_vDepGamma_alpha_zero_beta_zero`: deformed
  partial derivative `\bar\partial_{\mathcal{N}}`, commutativity, deformed Leibniz rule, and
  iterated flat-then-commutative limit.
- `Papers.arxiv_2509_09568.poissonGaugeTransform`,
  `Papers.arxiv_2509_09568.sdsGaugeTransform`,
  `Papers.arxiv_2509_09568.poissonGaugeTransform_eq_extBracket`,
  `Papers.arxiv_2509_09568.sdsGaugeTransform_comm`,
  `Papers.arxiv_2509_09568.poissonFieldStrength`,
  `Papers.arxiv_2509_09568.sdsFieldStrength`,
  `Papers.arxiv_2509_09568.sdsFieldStrength_eq_extBracket`,
  `Papers.arxiv_2509_09568.sdsFieldStrength_covariant`,
  `Papers.arxiv_2509_09568.deformedDivergence`,
  `Papers.arxiv_2509_09568.deformedDivergence_vDepGamma_skew_potentials`: Poisson gauge theory.

## Source correspondence

- Section 4, Eqs.,,,,,: Sections 1–3 below.
- Section 5, Eqs., (5.2),, (5.5): Section 4 below.

## Formalization Notes

- In Section 4 (near `\label{dpd}`), the limit `\Gamma \to I` as `\alpha, \beta \to 0` holds as
  the iterated limit `\alpha = 0, \beta \to 0` (yielding metric-lowered position partials on
  `Sum.inl` and `phaseGrad` on `Sum.inr` in
  `tendsto_deformedPartial_vDepGamma_alpha_zero_beta_zero`), whereas along `\alpha = \beta \to 0`
  the bottom-left block approaches `-\eta`.
- In Section 5 (after `\label{pfs}`), the paper prints
  `\delta_f \mathcal{F}_{\mathcal{M}\mathcal{N}} = \{f, \mathcal{F}_{\mathcal{M}\mathcal{N}}\}`,
  whereas under `\delta_f A_{\mathcal{M}} = \{f, \xi_{\mathcal{M}} - A_{\mathcal{M}}\} =
  \bar\partial_{\mathcal{M}} f + \{A_{\mathcal{M}}, f\}` and
  `[\delta_f, \delta_g] = \delta_{\{f,g\}}`, the exact gauge variation is
  `\delta_f \mathcal{F}_{\mathcal{M}\mathcal{N}} = \{\mathcal{F}_{\mathcal{M}\mathcal{N}}, f\}
  = -\{f, \mathcal{F}_{\mathcal{M}\mathcal{N}}\}` (`sdsFieldStrength_covariant`).
-/

public section

namespace Papers.arxiv_2509_09568

open scoped BigOperators InnerProductSpace Topology

/-! ### 1. Smoothness and Extended Realization Brackets -/

section SmoothnessAndExtendedBrackets

variable {ι : Type*} [Fintype ι]

private theorem contDiff_euclidProj (μ : ι) :
    ContDiff ℝ ⊤ (fun v : EuclideanSpace ℝ ι ↦ v μ) := by
  have h : (fun v : EuclideanSpace ℝ ι ↦ v μ) = fun v ↦ coordY μ (v, 0) := by
    funext v; rw [coordY_apply]
  rw [h]
  exact (contDiff_coordY μ).comp (contDiff_id.prodMk contDiff_const)

private theorem contDiff_minkowskiNormSq (η : Matrix ι ι ℝ) :
    ContDiff ℝ ⊤ (fun v : EuclideanSpace ℝ ι ↦ minkowskiNormSq η v) := by
  rw [show (fun v : EuclideanSpace ℝ ι ↦ minkowskiNormSq η v) =
      fun v ↦ ∑ μ : ι, ∑ ν : ι, η μ ν * v μ * v ν by
    funext v; simp [minkowskiNormSq_def, minkowskiInner_def]]
  exact ContDiff.sum fun μ _ ↦ ContDiff.sum fun ν _ ↦
    (contDiff_const.mul (contDiff_euclidProj μ)).mul (contDiff_euclidProj ν)

private theorem contDiffAt_toLp_of {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ι → ℝ} {x : E} (hf : ∀ μ : ι, ContDiffAt ℝ ⊤ (fun y ↦ f y μ) x) :
    ContDiffAt ℝ ⊤ (fun y ↦ WithLp.toLp 2 (f y)) x :=
  (EuclideanSpace.equiv ι ℝ).symm.toContinuousLinearMap.contDiff.contDiffAt.comp x
    (contDiffAt_pi.2 hf)

private theorem contDiff_coordYCov (η : Matrix ι ι ℝ) (μ : ι) :
    ContDiff ℝ ⊤ (coordYCov η μ) := by
  rw [show coordYCov η μ = fun w ↦ ∑ ν, η μ ν * coordY ν w from funext (coordYCov_eq_sum η μ)]
  exact ContDiff.sum fun ν _ ↦ contDiff_const.mul (contDiff_coordY ν)

private theorem contDiff_raiseVec (η : Matrix ι ι ℝ) : ContDiff ℝ ⊤ (raiseVec η) := by
  rw [show raiseVec η = (EuclideanSpace.equiv ι ℝ).symm.toContinuousLinearMap ∘
      (fun (v : EuclideanSpace ℝ ι) (μ : ι) ↦ ∑ ν, η μ ν * v ν) by
    funext v; ext μ; simp [raiseVec_apply]]
  exact (EuclideanSpace.equiv ι ℝ).symm.toContinuousLinearMap.contDiff.comp
    (contDiff_pi.2 fun μ ↦ ContDiff.sum fun ν _ ↦ contDiff_const.mul (contDiff_euclidProj ν))

/-- Smoothness (`C^\infty`) of the `v`-dependent coordinate map `vDepMap η α β` on the open
domain `{w | 0 < 1 - β^2 ξ̄^2}`. -/
theorem contDiffAt_vDepMap (η : Matrix ι ι ℝ) (α β : ℝ) (w : PhaseSpace ι)
    (hdom : 0 < 1 - β ^ 2 * minkowskiNormSq η w.2) :
    ContDiffAt ℝ ⊤ (vDepMap η α β) w := by
  have hrad : ContDiff ℝ ⊤ (fun w' : PhaseSpace ι ↦ 1 - β ^ 2 * minkowskiNormSq η w'.2) :=
    contDiff_const.sub (contDiff_const.mul ((contDiff_minkowskiNormSq η).comp contDiff_snd))
  have hS := hrad.contDiffAt (x := w).sqrt hdom.ne'
  have hS_ne : Real.sqrt (1 - β ^ 2 * minkowskiNormSq η w.2) ≠ 0 :=
    (Real.sqrt_pos.mpr hdom).ne'
  rw [show vDepMap η α β = fun w' ↦
      (WithLp.toLp 2 fun μ ↦ vDepX η β μ w', WithLp.toLp 2 fun μ ↦ vDepP η α β μ w') from
    funext (vDepMap_def η α β)]
  refine (contDiffAt_toLp_of fun μ ↦ ?_).prodMk (contDiffAt_toLp_of fun μ ↦ ?_)
  · rw [show (fun w' ↦ vDepX η β μ w') = fun w' ↦
        coordYCov η μ w' * Real.sqrt (1 - β ^ 2 * minkowskiNormSq η w'.2) from
      funext (vDepX_apply η β μ)]
    exact (contDiff_coordYCov η μ).contDiffAt.mul hS
  · rw [show (fun w' ↦ vDepP η α β μ w') = fun w' ↦
        -(α / β) * coordYCov η μ w' * Real.sqrt (1 - β ^ 2 * minkowskiNormSq η w'.2) +
          coordXi μ w' / Real.sqrt (1 - β ^ 2 * minkowskiNormSq η w'.2) from
      funext (vDepP_apply η α β μ)]
    exact ((contDiffAt_const.mul (contDiff_coordYCov η μ).contDiffAt).mul hS).add
      ((contDiff_coordXi μ).contDiffAt.div hS hS_ne)

/-- Smoothness (`C^\infty`) of the extended realization map `extVDepMap η α β` on the open
domain `{z | 0 < 1 - β^2 (dc2nProj z).2^2}`. -/
theorem contDiffAt_extVDepMap (η : Matrix ι ι ℝ) (α β : ℝ) (z : ExtPhaseSpace ι)
    (hdom : 0 < 1 - β ^ 2 * minkowskiNormSq η (dc2nProj z).2) :
    ContDiffAt ℝ ⊤ (extVDepMap η α β) z := by
  rw [extVDepMap_def]
  exact (contDiffAt_vDepMap η α β (dc2nProj z) hdom).comp z contDiff_dc2nProj.contDiffAt

/-- Smoothness (`C^\infty`) of the inverse `v`-dependent map `vDepInvMap η α β` on `{X | 0 < 1 +
(\beta p + \alpha x)^2}`. -/
theorem contDiffAt_vDepInvMap (η : Matrix ι ι ℝ) (α β : ℝ) (X : PhaseSpace ι)
    (hdom : 0 < 1 + minkowskiNormSq η (β • X.2 + α • X.1)) :
    ContDiffAt ℝ ⊤ (vDepInvMap η α β) X := by
  have hu : ContDiff ℝ ⊤ (fun X' : PhaseSpace ι ↦ β • X'.2 + α • X'.1) :=
    ((contDiff_const (c := β)).smul contDiff_snd).add
      ((contDiff_const (c := α)).smul contDiff_fst)
  have hR := (contDiff_const.add ((contDiff_minkowskiNormSq η).comp hu)).contDiffAt (x := X).sqrt
    hdom.ne'
  have hR_ne : Real.sqrt (1 + minkowskiNormSq η (β • X.2 + α • X.1)) ≠ 0 :=
    (Real.sqrt_pos.mpr hdom).ne'
  rw [show vDepInvMap η α β = fun X' ↦
      (raiseVec η (vDepInvY η α β X'.1 X'.2), vDepInvXi η α β X'.1 X'.2) from
    funext (vDepInvMap_def η α β)]
  have hy : ContDiffAt ℝ ⊤ (fun X' : PhaseSpace ι ↦ vDepInvY η α β X'.1 X'.2) X := by
    rw [show (fun X' : PhaseSpace ι ↦ vDepInvY η α β X'.1 X'.2) = fun X' ↦ WithLp.toLp 2 fun μ ↦
        X'.1 μ * Real.sqrt (1 + minkowskiNormSq η (β • X'.2 + α • X'.1)) from
      funext fun X' ↦ vDepInvY_def η α β X'.1 X'.2]
    exact contDiffAt_toLp_of fun μ ↦ ((contDiff_euclidProj μ).comp contDiff_fst).contDiffAt.mul hR
  have hxi : ContDiffAt ℝ ⊤ (fun X' : PhaseSpace ι ↦ vDepInvXi η α β X'.1 X'.2) X := by
    rw [show (fun X' : PhaseSpace ι ↦ vDepInvXi η α β X'.1 X'.2) = fun X' ↦ WithLp.toLp 2 fun μ ↦
        (1 / β) * (β * X'.2 μ + α * X'.1 μ) /
          Real.sqrt (1 + minkowskiNormSq η (β • X'.2 + α • X'.1)) from
      funext fun X' ↦ vDepInvXi_def η α β X'.1 X'.2]
    refine contDiffAt_toLp_of fun μ ↦ ?_
    have hnum : ContDiff ℝ ⊤ (fun X' : PhaseSpace ι ↦ (1 / β) * (β * X'.2 μ + α * X'.1 μ)) :=
      (contDiff_const (c := 1 / β)).mul
        (((contDiff_const (c := β)).mul ((contDiff_euclidProj μ).comp contDiff_snd)).add
          ((contDiff_const (c := α)).mul ((contDiff_euclidProj μ).comp contDiff_fst)))
    exact hnum.contDiffAt.div hR hR_ne
  exact ((contDiff_raiseVec η).contDiffAt.comp X hy).prodMk hxi

/-- Smoothness (`C^\infty`) of every entry of the symplectic realization matrix
`vDepGamma η α β X' M N` on `{X | 0 < 1 + (\beta p + \alpha x)^2}`. -/
theorem contDiffAt_vDepGamma [DecidableEq ι] (η : Matrix ι ι ℝ) (α β : ℝ) (M N : Sum ι ι)
    (X : PhaseSpace ι) (hdom : 0 < 1 + minkowskiNormSq η (β • X.2 + α • X.1)) :
    ContDiffAt ℝ ⊤ (fun X' ↦ vDepGamma η α β X' M N) X := by
  have hu : ContDiff ℝ ⊤ (fun X' : PhaseSpace ι ↦ α • X'.1 + β • X'.2) :=
    ((contDiff_const (c := α)).smul contDiff_fst).add
      ((contDiff_const (c := β)).smul contDiff_snd)
  have hdom' : 0 < 1 + minkowskiNormSq η (α • X.1 + β • X.2) := by
    rwa [add_comm (α • X.1) (β • X.2)]
  have hR := (contDiff_const.add ((contDiff_minkowskiNormSq η).comp hu)).contDiffAt (x := X).sqrt
    hdom'.ne'
  have hR_ne : Real.sqrt (1 + minkowskiNormSq η (α • X.1 + β • X.2)) ≠ 0 :=
    (Real.sqrt_pos.mpr hdom').ne'
  have huCon : ∀ ν : ι, ContDiff ℝ ⊤
      (fun X' : PhaseSpace ι ↦ raiseVec η (α • X'.1 + β • X'.2) ν) := fun ν ↦
    (contDiff_euclidProj ν).comp ((contDiff_raiseVec η).comp hu)
  cases M with
  | inl μ =>
    cases N with
    | inl ν => simp only [vDepGamma_inl_inl]; exact contDiffAt_const.div hR hR_ne
    | inr ν =>
      simp only [vDepGamma_inl_inr]
      exact ((contDiffAt_const.mul ((contDiff_euclidProj μ).comp contDiff_fst).contDiffAt).mul
        (huCon ν).contDiffAt).mul hR
  | inr μ =>
    cases N with
    | inl ν => simp only [vDepGamma_inr_inl]; exact contDiffAt_const.div hR hR_ne
    | inr ν =>
      simp only [vDepGamma_inr_inr]
      have hlin : ContDiff ℝ ⊤ (fun X' : PhaseSpace ι ↦ 2 * α * X'.1 μ + β * X'.2 μ) :=
        ((contDiff_const (c := 2 * α)).mul ((contDiff_euclidProj μ).comp contDiff_fst)).add
          ((contDiff_const (c := β)).mul ((contDiff_euclidProj μ).comp contDiff_snd))
      exact (contDiffAt_const.add (hlin.contDiffAt.mul (huCon ν).contDiffAt)).mul hR

private theorem partialY_minkowskiNormSq_snd [DecidableEq ι] (η : Matrix ι ι ℝ) (ν : ι)
    (w : PhaseSpace ι) :
    partialY ν (fun w' : PhaseSpace ι ↦ minkowskiNormSq η w'.2) w = 0 := by
  rw [show (fun w' : PhaseSpace ι ↦ minkowskiNormSq η w'.2) =
      fun w' ↦ ∑ ρ : ι, ∑ σ : ι, η ρ σ * coordXi ρ w' * coordXi σ w' by
    funext w'; simp [minkowskiNormSq_def, minkowskiInner_def, coordXi_apply]]
  have hd : ∀ ρ σ : ι,
      DifferentiableAt ℝ (fun w' ↦ η ρ σ * coordXi ρ w' * coordXi σ w') w := fun ρ σ ↦
    ((differentiableAt_coordXi ρ w).const_mul _).fun_mul (differentiableAt_coordXi σ w)
  have hd1 : ∀ ρ : ι,
      DifferentiableAt ℝ (fun w' ↦ ∑ σ : ι, η ρ σ * coordXi ρ w' * coordXi σ w') w := fun ρ ↦
    DifferentiableAt.fun_sum fun σ _ ↦ hd ρ σ
  rw [partialY_finset_sum ν Finset.univ (fun ρ _ ↦ hd1 ρ)]
  refine Finset.sum_eq_zero fun ρ _ ↦ ?_
  rw [partialY_finset_sum ν Finset.univ (fun σ _ ↦ hd ρ σ)]
  refine Finset.sum_eq_zero fun σ _ ↦ ?_
  have h1 : partialY ν (fun w' ↦ η ρ σ * coordXi ρ w') w = 0 := by
    rw [partialY_const_mul ν (η ρ σ) (differentiableAt_coordXi ρ w), partialY_coordXi, mul_zero]
  rw [partialY_mul ν ((differentiableAt_coordXi ρ w).const_mul (η ρ σ))
    (differentiableAt_coordXi σ w), partialY_coordXi, h1]; ring

private theorem partialXi_minkowskiNormSq_snd [DecidableEq ι] {η : Matrix ι ι ℝ}
    (hη : IsMinkowskiMetric η) (ν : ι) (w : PhaseSpace ι) :
    partialXi ν (fun w' : PhaseSpace ι ↦ minkowskiNormSq η w'.2) w = 2 * coordXiCon η ν w := by
  rw [show (fun w' : PhaseSpace ι ↦ minkowskiNormSq η w'.2) =
      fun w' ↦ ∑ ρ : ι, ∑ σ : ι, η ρ σ * (coordXi ρ w' * coordXi σ w') by
    funext w'; simp only [minkowskiNormSq_def, minkowskiInner_def, coordXi_apply]
    exact Finset.sum_congr rfl fun ρ _ ↦ Finset.sum_congr rfl fun σ _ ↦ by ring]
  have hd : ∀ ρ σ : ι,
      DifferentiableAt ℝ (fun w' ↦ η ρ σ * (coordXi ρ w' * coordXi σ w')) w := fun ρ σ ↦
    ((differentiableAt_coordXi ρ w).fun_mul (differentiableAt_coordXi σ w)).const_mul _
  have hd1 : ∀ ρ : ι,
      DifferentiableAt ℝ (fun w' ↦ ∑ σ : ι, η ρ σ * (coordXi ρ w' * coordXi σ w')) w := fun ρ ↦
    DifferentiableAt.fun_sum fun σ _ ↦ hd ρ σ
  rw [partialXi_finset_sum ν Finset.univ (fun ρ _ ↦ hd1 ρ)]
  have hterm : ∀ ρ σ : ι,
      partialXi ν (fun w' ↦ η ρ σ * (coordXi ρ w' * coordXi σ w')) w =
        (if ρ = ν then η ρ σ * coordXi σ w else 0) +
          (if σ = ν then η ρ σ * coordXi ρ w else 0) := fun ρ σ ↦ by
    rw [partialXi_const_mul ν (η ρ σ)
        ((differentiableAt_coordXi ρ w).fun_mul (differentiableAt_coordXi σ w)),
      partialXi_mul ν (differentiableAt_coordXi ρ w) (differentiableAt_coordXi σ w),
      partialXi_coordXi, partialXi_coordXi]
    split_ifs <;> ring
  have hsplit : (∑ ρ : ι, partialXi ν (fun w' ↦ ∑ σ : ι,
      η ρ σ * (coordXi ρ w' * coordXi σ w')) w) =
      (∑ ρ : ι, ∑ σ : ι, if ρ = ν then η ρ σ * coordXi σ w else 0) +
        (∑ ρ : ι, ∑ σ : ι, if σ = ν then η ρ σ * coordXi ρ w else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ρ _ ↦ ?_
    rw [partialXi_finset_sum ν Finset.univ (fun σ _ ↦ hd ρ σ)]
    simp_rw [hterm, ← Finset.sum_add_distrib]
  have hs1 : (∑ ρ : ι, ∑ σ : ι, if ρ = ν then η ρ σ * coordXi σ w else 0) =
      coordXiCon η ν w := by simp [coordXiCon_eq_sum]
  have hs2 : (∑ ρ : ι, ∑ σ : ι, if σ = ν then η ρ σ * coordXi ρ w else 0) =
      coordXiCon η ν w := by
    rw [Finset.sum_comm]; simp [coordXiCon_eq_sum, hη.apply_symm _ ν]
  rw [hsplit, hs1, hs2]; ring

/-- Jacobian identity `\partial X_{\mathcal{M}} / \partial \bar Y^{\mathcal{N}} =
\Gamma^{\mathcal{M}}_{\mathcal{N}}(X)` on `PhaseSpace ι`
along `vDepMap η α β` whenever `β ≠ 0` and `0 < 1 - β^2 ξ̄^2`. -/
theorem phaseGrad_phaseCoord_comp_vDepMap [DecidableEq ι] {η : Matrix ι ι ℝ}
    (hη : IsMinkowskiMetric η) {α β : ℝ} (hβ : β ≠ 0) (M N : Sum ι ι) (w : PhaseSpace ι)
    (hdom : 0 < 1 - β ^ 2 * minkowskiNormSq η w.2) :
    phaseGrad N (phaseCoord M ∘ vDepMap η α β) w =
      vDepGamma η α β (vDepMap η α β w) M N := by
  let S : ℝ := Real.sqrt (1 - β ^ 2 * minkowskiNormSq η w.2)
  have hS_ne : S ≠ 0 := (Real.sqrt_pos.mpr hdom).ne'
  let fRad : PhaseSpace ι → ℝ := fun w' ↦ 1 - β ^ 2 * minkowskiNormSq η w'.2
  let fS : PhaseSpace ι → ℝ := fun w' ↦ Real.sqrt (fRad w')
  have hmn : DifferentiableAt ℝ (fun w' : PhaseSpace ι ↦ minkowskiNormSq η w'.2) w :=
    ((contDiff_minkowskiNormSq η).comp contDiff_snd).differentiable (by simp) w
  have hfRad_diff : DifferentiableAt ℝ fRad w :=
    (differentiableAt_const (1 : ℝ)).fun_sub (hmn.const_mul (β ^ 2))
  have hfS_diff : DifferentiableAt ℝ fS w := hfRad_diff.sqrt hdom.ne'
  have hpY_fS : ∀ ν, partialY ν fS w = 0 := fun ν ↦ by
    have hsub := partialY_sub ν (differentiableAt_const (1 : ℝ)) (hmn.const_mul (β ^ 2))
    rw [partialY_const, partialY_const_mul ν (β ^ 2) hmn, partialY_minkowskiNormSq_snd,
      mul_zero, sub_zero] at hsub
    rw [partialY_sqrt ν hfRad_diff hdom.ne', hsub, zero_div]
  have hpXi_fS : ∀ ν, partialXi ν fS w = -β ^ 2 * coordXiCon η ν w / S := fun ν ↦ by
    have hsub := partialXi_sub ν (differentiableAt_const (1 : ℝ)) (hmn.const_mul (β ^ 2))
    rw [partialXi_const, partialXi_const_mul ν (β ^ 2) hmn,
      partialXi_minkowskiNormSq_snd hη] at hsub
    rw [partialXi_sqrt ν hfRad_diff hdom.ne']
    change partialXi ν fRad w / (2 * S) = -β ^ 2 * coordXiCon η ν w / S
    rw [hsub]; field_simp; ring
  have hX1 : (vDepMap η α β w).1 = vDepXVec η β w := by ext ρ; simp
  have hX2 : (vDepMap η α β w).2 = vDepPVec η α β w := by ext ρ; simp
  have hu_eq : α • (vDepMap η α β w).1 + β • (vDepMap η α β w).2 = (β / S) • w.2 := by
    ext μ; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, vDepMap_fst_apply,
      vDepMap_snd_apply]
    simpa only [← coordXi_apply, add_comm] using vDep_linComb_cov η (α := α) hβ μ w hdom
  have hR_eq : Real.sqrt (1 + minkowskiNormSq η (α • (vDepMap η α β w).1 +
      β • (vDepMap η α β w).2)) = S⁻¹ := by
    rw [hX1, hX2, add_comm (α • vDepXVec η β w),
      vDep_one_add_normSq_linComb η (α := α) hβ w hdom, Real.sqrt_inv]
  have huCon_eq : ∀ ν, raiseVec η (α • (vDepMap η α β w).1 +
      β • (vDepMap η α β w).2) ν = (β / S) * coordXiCon η ν w := fun ν ↦ by
    rw [hu_eq, raiseVec_apply]
    simp only [PiLp.smul_apply, smul_eq_mul, coordXiCon_eq_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun ρ _ ↦ by rw [coordXi_apply]; ring
  have hcompX : ∀ μ, phaseCoord (Sum.inl μ) ∘ vDepMap η α β =
      fun w' ↦ coordYCov η μ w' * fS w' := fun μ ↦ by funext w'; simp [vDepX_apply, fS, fRad]
  have hcompP : ∀ μ, phaseCoord (Sum.inr μ) ∘ vDepMap η α β = fun w' ↦
      -(α / β) * coordYCov η μ w' * fS w' + coordXi μ w' / fS w' := fun μ ↦ by
    funext w'; simp [vDepP_apply, fS, fRad]
  cases M with
  | inl μ =>
    rw [hcompX μ]
    cases N with
    | inl ν =>
      rw [phaseGrad_inl, vDepGamma_inl_inl, hR_eq,
        partialY_mul ν (differentiableAt_coordYCov η μ w) hfS_diff, partialY_coordYCov, hpY_fS ν]
      change coordYCov η μ w * 0 + S * η μ ν = η μ ν / S⁻¹; field_simp; ring
    | inr ν =>
      rw [phaseGrad_inr, vDepGamma_inl_inr, hR_eq, huCon_eq ν,
        partialXi_mul ν (differentiableAt_coordYCov η μ w) hfS_diff,
        partialXi_coordYCov, hpXi_fS ν, vDepMap_fst_apply, vDepX_apply]
      change coordYCov η μ w * (-β ^ 2 * coordXiCon η ν w / S) + S * 0 =
        -β * (coordYCov η μ w * S) * ((β / S) * coordXiCon η ν w) * S⁻¹
      field_simp; ring
  | inr μ =>
    rw [hcompP μ]
    let t₁ : PhaseSpace ι → ℝ := fun w' ↦ -(α / β) * coordYCov η μ w' * fS w'
    let t₂ : PhaseSpace ι → ℝ := fun w' ↦ coordXi μ w' / fS w'
    have ht₁_diff : DifferentiableAt ℝ t₁ w :=
      ((differentiableAt_coordYCov η μ w).const_mul (-(α / β))).fun_mul hfS_diff
    have ht₂_diff : DifferentiableAt ℝ t₂ w :=
      (differentiableAt_coordXi μ w).fun_mul (hfS_diff.fun_inv hS_ne)
    cases N with
    | inl ν =>
      have hp1 : partialY ν t₁ w = -(α / β) * η μ ν * S := by
        rw [partialY_mul ν ((differentiableAt_coordYCov η μ w).const_mul (-(α / β))) hfS_diff,
          partialY_const_mul ν (-(α / β)) (differentiableAt_coordYCov η μ w),
          partialY_coordYCov, hpY_fS ν]
        change -(α / β) * coordYCov η μ w * 0 + S * (-(α / β) * η μ ν) = _; ring
      have hp2 : partialY ν t₂ w = 0 := by
        rw [partialY_div ν (differentiableAt_coordXi μ w) hfS_diff hS_ne,
          partialY_coordXi, hpY_fS ν]; ring
      rw [phaseGrad_inl, vDepGamma_inr_inl, hR_eq]
      change partialY ν (fun w' ↦ t₁ w' + t₂ w') w = -(α / β) * η μ ν / S⁻¹
      rw [partialY_add ν ht₁_diff ht₂_diff, hp1, hp2]; field_simp; ring
    | inr ν =>
      have hp1 : partialXi ν t₁ w =
          -(α / β) * coordYCov η μ w * (-β ^ 2 * coordXiCon η ν w / S) := by
        rw [partialXi_mul ν ((differentiableAt_coordYCov η μ w).const_mul (-(α / β))) hfS_diff,
          partialXi_const_mul ν (-(α / β)) (differentiableAt_coordYCov η μ w),
          partialXi_coordYCov, hpXi_fS ν]; ring
      have hp2 : partialXi ν t₂ w = ((if μ = ν then 1 else 0) * S -
          coordXi μ w * (-β ^ 2 * coordXiCon η ν w / S)) / S ^ 2 := by
        rw [partialXi_div ν (differentiableAt_coordXi μ w) hfS_diff hS_ne,
          partialXi_coordXi, hpXi_fS ν]
      rw [phaseGrad_inr, vDepGamma_inr_inr, hR_eq, huCon_eq ν]
      change partialXi ν (fun w' ↦ t₁ w' + t₂ w') w =
        ((if μ = ν then 1 else 0) +
          (2 * α * (vDepMap η α β w).1 μ + β * (vDepMap η α β w).2 μ) *
            ((β / S) * coordXiCon η ν w)) * S⁻¹
      rw [partialXi_add ν ht₁_diff ht₂_diff, hp1, hp2, vDepMap_fst_apply, vDepMap_snd_apply,
        vDepX_apply, vDepP_apply]
      change -(α / β) * coordYCov η μ w * (-β ^ 2 * coordXiCon η ν w / S) +
          ((if μ = ν then 1 else 0) * S -
            coordXi μ w * (-β ^ 2 * coordXiCon η ν w / S)) / S ^ 2 =
        ((if μ = ν then 1 else 0) +
          (2 * α * (coordYCov η μ w * S) +
            β * (-(α / β) * coordYCov η μ w * S + coordXi μ w / S)) *
          ((β / S) * coordXiCon η ν w)) * S⁻¹
      field_simp; ring

/-- Extended `4N`-Darboux realization bracket `{X_{\mathcal{M}}, X_{\mathcal{N}}}_{ext} =
\Theta^{\mathcal{M}\mathcal{N}}_{SdS}(X)` along `extVDepCoord`, lifting
`isSnyderDeSitterBrackets_vDep`. -/
theorem extBracket_extVDepCoord_extVDepCoord [DecidableEq ι] {η : Matrix ι ι ℝ}
    (hη : IsMinkowskiMetric η) {α β : ℝ} (hβ : β ≠ 0) (M N : Sum ι ι) (z : ExtPhaseSpace ι)
    (hdom : 0 < 1 - β ^ 2 * minkowskiNormSq η (dc2nProj z).2) :
    extBracket (extVDepCoord η α β M) (extVDepCoord η α β N) z =
      sdsTheta η α β (extVDepMap η α β z).1 (extVDepMap η α β z).2 M N := by
  rw [extVDepCoord_def, extVDepCoord_def, extBracket_comp_dc2nProj]
  have hsds := isSnyderDeSitterBrackets_vDep hη (α := α) hβ (dc2nProj z) hdom
  have hx : ∀ μ : ι, phaseCoord (Sum.inl μ) ∘ vDepMap η α β = vDepX η β μ := fun μ ↦ by
    funext w; simp
  have hp : ∀ μ : ι, phaseCoord (Sum.inr μ) ∘ vDepMap η α β = vDepP η α β μ := fun μ ↦ by
    funext w; simp
  cases M with
  | inl μ =>
    cases N with
    | inl ν => rw [hx μ, hx ν, hsds.xx μ ν, sdsTheta_inl_inl]; simp [extVDepMap_apply]
    | inr ν =>
      rw [hx μ, hp ν, hsds.xp μ ν, sdsTheta_inl_inr]
      simp only [extVDepMap_apply, vDepMap_fst_apply, vDepMap_snd_apply]; ring
  | inr μ =>
    cases N with
    | inl ν =>
      rw [hp μ, hx ν, canonicalBracket_symm, hsds.xp ν μ, sdsTheta_inr_inl, hη.apply_symm ν μ]
      simp only [extVDepMap_apply, vDepMap_fst_apply, vDepMap_snd_apply]; ring
    | inr ν => rw [hp μ, hp ν, hsds.pp μ ν, sdsTheta_inr_inr]; simp [extVDepMap_apply]

/-- Extended `4N`-Darboux realization bracket
`{X_{\mathcal{M}}, \xi_{\mathcal{N}}}_{ext} = \Gamma^{\mathcal{M}}_{\mathcal{N}}(X)` on all four
blocks (`inl`/`inr`). -/
theorem extBracket_extVDepCoord_extCoordXiAll [DecidableEq ι] {η : Matrix ι ι ℝ}
    (hη : IsMinkowskiMetric η) {α β : ℝ} (hβ : β ≠ 0) (M N : Sum ι ι) (z : ExtPhaseSpace ι)
    (hdom : 0 < 1 - β ^ 2 * minkowskiNormSq η (dc2nProj z).2) :
    extBracket (extVDepCoord η α β M) (extCoordXiAll N) z =
      vDepGamma η α β (extVDepMap η α β z) M N := by
  rw [extVDepCoord_def, extBracket_comp_dc2nProj_extCoordXiAll,
    phaseGrad_phaseCoord_comp_vDepMap hη hβ M N (dc2nProj z) hdom, extVDepMap_apply]

end SmoothnessAndExtendedBrackets

/-! ### 2. Intrinsic SdS Bracket, Lifting, and Local `C^2` Jacobi Identity -/

section IntrinsicSdSBracket

private theorem phaseGrad_const_mul_uncond {ι : Type*} [Finite ι] [DecidableEq ι]
    (M : Sum ι ι) (c : ℝ) (f : PhaseSpace ι → ℝ) (X : PhaseSpace ι) :
    phaseGrad M (fun X' ↦ c * f X') X = c * phaseGrad M f X := by
  have := Fintype.ofFinite ι
  by_cases hc : c = 0
  · subst hc; simp [phaseGrad_def]
  · by_cases hf : DifferentiableAt ℝ f X
    · exact phaseGrad_const_mul M c hf
    · have hnf : ¬DifferentiableAt ℝ (fun X' ↦ c * f X') X := by
        intro h; apply hf
        have h' := h.const_mul c⁻¹
        have hfun : (fun X' ↦ c⁻¹ * (c * f X')) = f := by funext X'; field_simp
        rwa [hfun] at h'
      rw [phaseGrad_def, phaseGrad_def, fderiv_zero_of_not_differentiableAt hnf,
        fderiv_zero_of_not_differentiableAt hf]
      simp

private theorem phaseGrad_const {ι : Type*} [DecidableEq ι] (M : Sum ι ι) (c : ℝ)
    (X : PhaseSpace ι) : phaseGrad M (fun _ ↦ c) X = 0 := by simp [phaseGrad_def]

private theorem contDiff_sdsTheta {ι : Type*} [Fintype ι] (η : Matrix ι ι ℝ) (α β : ℝ)
    (M N : Sum ι ι) :
    ContDiff ℝ ⊤ (fun X : PhaseSpace ι ↦ sdsTheta η α β X.1 X.2 M N) := by
  have h1 : ∀ μ : ι, ContDiff ℝ ⊤ (fun X : PhaseSpace ι ↦ X.1 μ) := fun μ ↦ by
    have heq : (fun X : PhaseSpace ι ↦ X.1 μ) = coordY μ := (coordY_def μ).symm
    rw [heq]; exact contDiff_coordY μ
  have h2 : ∀ μ : ι, ContDiff ℝ ⊤ (fun X : PhaseSpace ι ↦ X.2 μ) := fun μ ↦ by
    have heq : (fun X : PhaseSpace ι ↦ X.2 μ) = coordXi μ := (coordXi_def μ).symm
    rw [heq]; exact contDiff_coordXi μ
  cases M with
  | inl μ =>
    cases N with
    | inl ν =>
      simp only [sdsTheta_inl_inl]
      exact contDiff_const.mul (((h1 μ).mul (h2 ν)).sub ((h1 ν).mul (h2 μ)))
    | inr ν =>
      simp only [sdsTheta_inl_inr]
      exact (((contDiff_const.add ((contDiff_const.mul (h1 μ)).mul (h1 ν))).add
        ((contDiff_const.mul (h2 μ)).mul (h2 ν))).add
        ((contDiff_const.mul (h2 μ)).mul (h1 ν)))
  | inr μ =>
    cases N with
    | inl ν =>
      simp only [sdsTheta_inr_inl]
      exact (((contDiff_const.add ((contDiff_const.mul (h1 ν)).mul (h1 μ))).add
        ((contDiff_const.mul (h2 ν)).mul (h2 μ))).add
        ((contDiff_const.mul (h2 ν)).mul (h1 μ))).neg
    | inr ν =>
      simp only [sdsTheta_inr_inr]
      exact contDiff_const.mul (((h1 μ).mul (h2 ν)).sub ((h1 ν).mul (h2 μ)))

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Intrinsic Snyder-de Sitter Poisson bracket on `PhaseSpace ι`:
`{f, g}_{SdS}(X) = \sum_{\mathcal{M}, \mathcal{N}} \Theta^{\mathcal{M}\mathcal{N}}_{SdS}(X)\,
\partial_{\mathcal{M}} f(X)\, \partial_{\mathcal{N}} g(X)`. -/
noncomputable def sdsPhaseBracket (η : Matrix ι ι ℝ) (α β : ℝ) (f g : PhaseSpace ι → ℝ)
    (X : PhaseSpace ι) : ℝ :=
  ∑ M : Sum ι ι, ∑ N : Sum ι ι,
    sdsTheta η α β X.1 X.2 M N * phaseGrad M f X * phaseGrad N g X

theorem sdsPhaseBracket_def (η : Matrix ι ι ℝ) (α β : ℝ) (f g : PhaseSpace ι → ℝ)
    (X : PhaseSpace ι) :
    sdsPhaseBracket η α β f g X =
      ∑ M : Sum ι ι, ∑ N : Sum ι ι,
        sdsTheta η α β X.1 X.2 M N * phaseGrad M f X * phaseGrad N g X := by
  rw [sdsPhaseBracket]

/-- Skew-symmetry of `sdsPhaseBracket` under `IsMinkowskiMetric η`. -/
theorem sdsPhaseBracket_symm {η : Matrix ι ι ℝ} (hη : IsMinkowskiMetric η) (α β : ℝ)
    (f g : PhaseSpace ι → ℝ) (X : PhaseSpace ι) :
    sdsPhaseBracket η α β f g X = -sdsPhaseBracket η α β g f X := by
  rw [sdsPhaseBracket_def, sdsPhaseBracket_def, Finset.sum_comm]
  simp only [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun M _ ↦ Finset.sum_congr rfl fun N _ ↦ by
    rw [sdsTheta_skew hη α β X.1 X.2 N M]; ring

/-- Vanishing of the self-bracket `{f, f}_{SdS}(X) = 0` under `IsMinkowskiMetric η`. -/
@[simp] theorem sdsPhaseBracket_self {η : Matrix ι ι ℝ} (hη : IsMinkowskiMetric η) (α β : ℝ)
    (f : PhaseSpace ι → ℝ) (X : PhaseSpace ι) :
    sdsPhaseBracket η α β f f X = 0 := by
  have h := sdsPhaseBracket_symm hη α β f f X; linarith

/-- Local congruence of `sdsPhaseBracket` under eventual equality in `nhds X`. -/
theorem sdsPhaseBracket_congr_of_eventuallyEq (η : Matrix ι ι ℝ) (α β : ℝ)
    {f f' g g' : PhaseSpace ι → ℝ} {X : PhaseSpace ι}
    (hf : f =ᶠ[𝓝 X] f') (hg : g =ᶠ[𝓝 X] g') :
    sdsPhaseBracket η α β f g X = sdsPhaseBracket η α β f' g' X := by
  rw [sdsPhaseBracket_def, sdsPhaseBracket_def]
  exact Finset.sum_congr rfl fun M _ ↦ Finset.sum_congr rfl fun N _ ↦ by
    rw [phaseGrad_congr_of_eventuallyEq hf M, phaseGrad_congr_of_eventuallyEq hg N]

/-- Left vanishing on constants for `sdsPhaseBracket`. -/
@[simp] theorem sdsPhaseBracket_const_left (η : Matrix ι ι ℝ) (α β c : ℝ)
    (g : PhaseSpace ι → ℝ) (X : PhaseSpace ι) :
    sdsPhaseBracket η α β (fun _ ↦ c) g X = 0 := by
  simp [sdsPhaseBracket_def, phaseGrad_const]

/-- Right vanishing on constants for `sdsPhaseBracket`. -/
@[simp] theorem sdsPhaseBracket_const_right (η : Matrix ι ι ℝ) (α β c : ℝ)
    (f : PhaseSpace ι → ℝ) (X : PhaseSpace ι) :
    sdsPhaseBracket η α β f (fun _ ↦ c) X = 0 := by
  simp [sdsPhaseBracket_def, phaseGrad_const]

/-- Left additivity of `sdsPhaseBracket` at a point of differentiability. -/
theorem sdsPhaseBracket_add_left (η : Matrix ι ι ℝ) (α β : ℝ)
    {f₁ f₂ : PhaseSpace ι → ℝ} (g : PhaseSpace ι → ℝ) {X : PhaseSpace ι}
    (hf₁ : DifferentiableAt ℝ f₁ X) (hf₂ : DifferentiableAt ℝ f₂ X) :
    sdsPhaseBracket η α β (fun X' ↦ f₁ X' + f₂ X') g X =
      sdsPhaseBracket η α β f₁ g X + sdsPhaseBracket η α β f₂ g X := by
  simp only [sdsPhaseBracket_def, phaseGrad_add _ hf₁ hf₂, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun M _ ↦ Finset.sum_congr rfl fun N _ ↦ by ring

/-- Right additivity of `sdsPhaseBracket` at a point of differentiability. -/
theorem sdsPhaseBracket_add_right (η : Matrix ι ι ℝ) (α β : ℝ)
    (f : PhaseSpace ι → ℝ) {g₁ g₂ : PhaseSpace ι → ℝ} {X : PhaseSpace ι}
    (hg₁ : DifferentiableAt ℝ g₁ X) (hg₂ : DifferentiableAt ℝ g₂ X) :
    sdsPhaseBracket η α β f (fun X' ↦ g₁ X' + g₂ X') X =
      sdsPhaseBracket η α β f g₁ X + sdsPhaseBracket η α β f g₂ X := by
  simp only [sdsPhaseBracket_def, phaseGrad_add _ hg₁ hg₂, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun M _ ↦ Finset.sum_congr rfl fun N _ ↦ by ring

/-- Left subtraction linearity of `sdsPhaseBracket`. -/
theorem sdsPhaseBracket_sub_left (η : Matrix ι ι ℝ) (α β : ℝ)
    {f₁ f₂ : PhaseSpace ι → ℝ} (g : PhaseSpace ι → ℝ) {X : PhaseSpace ι}
    (hf₁ : DifferentiableAt ℝ f₁ X) (hf₂ : DifferentiableAt ℝ f₂ X) :
    sdsPhaseBracket η α β (fun X' ↦ f₁ X' - f₂ X') g X =
      sdsPhaseBracket η α β f₁ g X - sdsPhaseBracket η α β f₂ g X := by
  simp only [sdsPhaseBracket_def, phaseGrad_sub _ hf₁ hf₂, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun M _ ↦ Finset.sum_congr rfl fun N _ ↦ by ring

/-- Right subtraction linearity of `sdsPhaseBracket`. -/
theorem sdsPhaseBracket_sub_right (η : Matrix ι ι ℝ) (α β : ℝ)
    (f : PhaseSpace ι → ℝ) {g₁ g₂ : PhaseSpace ι → ℝ} {X : PhaseSpace ι}
    (hg₁ : DifferentiableAt ℝ g₁ X) (hg₂ : DifferentiableAt ℝ g₂ X) :
    sdsPhaseBracket η α β f (fun X' ↦ g₁ X' - g₂ X') X =
      sdsPhaseBracket η α β f g₁ X - sdsPhaseBracket η α β f g₂ X := by
  simp only [sdsPhaseBracket_def, phaseGrad_sub _ hg₁ hg₂, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun M _ ↦ Finset.sum_congr rfl fun N _ ↦ by ring

/-- Left scalar homogeneity of `sdsPhaseBracket`. -/
theorem sdsPhaseBracket_const_mul_left (η : Matrix ι ι ℝ) (α β c : ℝ)
    (f g : PhaseSpace ι → ℝ) (X : PhaseSpace ι) :
    sdsPhaseBracket η α β (fun X' ↦ c * f X') g X = c * sdsPhaseBracket η α β f g X := by
  simp only [sdsPhaseBracket_def, phaseGrad_const_mul_uncond, Finset.mul_sum]
  exact Finset.sum_congr rfl fun M _ ↦ Finset.sum_congr rfl fun N _ ↦ by ring

/-- Right scalar homogeneity of `sdsPhaseBracket`. -/
theorem sdsPhaseBracket_const_mul_right (η : Matrix ι ι ℝ) (α β c : ℝ)
    (f g : PhaseSpace ι → ℝ) (X : PhaseSpace ι) :
    sdsPhaseBracket η α β f (fun X' ↦ c * g X') X = c * sdsPhaseBracket η α β f g X := by
  simp only [sdsPhaseBracket_def, phaseGrad_const_mul_uncond, Finset.mul_sum]
  exact Finset.sum_congr rfl fun M _ ↦ Finset.sum_congr rfl fun N _ ↦ by ring

private theorem sdsPhaseBracket_neg_right (η : Matrix ι ι ℝ) (α β : ℝ)
    (f g : PhaseSpace ι → ℝ) (X : PhaseSpace ι) :
    sdsPhaseBracket η α β f (fun X' ↦ -g X') X = -sdsPhaseBracket η α β f g X := by
  rw [show (fun X' ↦ -g X') = fun X' ↦ (-1 : ℝ) * g X' from funext fun X' ↦ by ring,
    sdsPhaseBracket_const_mul_right]; ring

/-- Product Leibniz rule `{f, g · h}_{SdS}(X) = g(X) {f, h}_{SdS}(X) + h(X) {f, g}_{SdS}(X)`
for `sdsPhaseBracket`. -/
theorem sdsPhaseBracket_leibniz (η : Matrix ι ι ℝ) (α β : ℝ)
    (f : PhaseSpace ι → ℝ) {g h : PhaseSpace ι → ℝ} {X : PhaseSpace ι}
    (hg : DifferentiableAt ℝ g X) (hh : DifferentiableAt ℝ h X) :
    sdsPhaseBracket η α β f (fun X' ↦ g X' * h X') X =
      g X * sdsPhaseBracket η α β f h X + h X * sdsPhaseBracket η α β f g X := by
  simp only [sdsPhaseBracket_def, phaseGrad_mul _ hg hh, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun M _ ↦ Finset.sum_congr rfl fun N _ ↦ by ring

/-- Coordinate recovery `{X_{\mathcal{M}}, X_{\mathcal{N}}}_{SdS}(X) =
\Theta^{\mathcal{M}\mathcal{N}}_{SdS}(X)`. -/
@[simp] theorem sdsPhaseBracket_phaseCoord (η : Matrix ι ι ℝ) (α β : ℝ) (M N : Sum ι ι)
    (X : PhaseSpace ι) :
    sdsPhaseBracket η α β (phaseCoord M) (phaseCoord N) X = sdsTheta η α β X.1 X.2 M N := by
  simp only [sdsPhaseBracket_def, phaseGrad_phaseCoord, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

private theorem contDiffAt_phaseGrad (M : Sum ι ι) {f : PhaseSpace ι → ℝ} {X : PhaseSpace ι}
    (hf : ContDiffAt ℝ 2 f X) : ContDiffAt ℝ 1 (fun X' ↦ phaseGrad M f X') X := by
  rw [show (fun X' ↦ phaseGrad M f X') = fun X' ↦ fderiv ℝ f X' (phaseDir M) from
    funext fun X' ↦ phaseGrad_def M f X']
  exact (ContinuousLinearMap.apply ℝ ℝ (phaseDir M)).contDiff.contDiffAt.comp X
    (hf.fderiv_right (m := 1) (by norm_num))

/-- `C^1` regularity of `sdsPhaseBracket η α β f g` at `X` when `f` and `g` are `C^2` at `X`. -/
theorem contDiffAt_sdsPhaseBracket (η : Matrix ι ι ℝ) (α β : ℝ)
    {f g : PhaseSpace ι → ℝ} {X : PhaseSpace ι}
    (hf : ContDiffAt ℝ 2 f X) (hg : ContDiffAt ℝ 2 g X) :
    ContDiffAt ℝ 1 (sdsPhaseBracket η α β f g) X := by
  rw [show sdsPhaseBracket η α β f g = fun X' ↦ ∑ M : Sum ι ι, ∑ N : Sum ι ι,
      sdsTheta η α β X'.1 X'.2 M N * phaseGrad M f X' * phaseGrad N g X' from
    funext (sdsPhaseBracket_def η α β f g)]
  exact ContDiffAt.sum fun M _ ↦ ContDiffAt.sum fun N _ ↦
    (((contDiff_sdsTheta η α β M N).contDiffAt.of_le le_top).mul
      (contDiffAt_phaseGrad M hf)).mul (contDiffAt_phaseGrad N hg)

/-- Differentiability of `sdsPhaseBracket η α β f g` at `X` when `f` and `g` are `C^2` at `X`. -/
theorem differentiableAt_sdsPhaseBracket (η : Matrix ι ι ℝ) (α β : ℝ)
    {f g : PhaseSpace ι → ℝ} {X : PhaseSpace ι}
    (hf : ContDiffAt ℝ 2 f X) (hg : ContDiffAt ℝ 2 g X) :
    DifferentiableAt ℝ (sdsPhaseBracket η α β f g) X :=
  (contDiffAt_sdsPhaseBracket η α β hf hg).differentiableAt one_ne_zero

private theorem canonicalBracket_eq_sum_darbouxTheta0 (F G : PhaseSpace ι → ℝ)
    (w : PhaseSpace ι) :
    canonicalBracket F G w =
      ∑ K : Sum ι ι, ∑ L : Sum ι ι, darbouxTheta0 K L * phaseGrad K F w * phaseGrad L G w := by
  rw [canonicalBracket_eq_sum, Fintype.sum_sum_type]
  simp only [Fintype.sum_sum_type, darbouxTheta0_inl_inl, darbouxTheta0_inl_inr,
    darbouxTheta0_inr_inl, darbouxTheta0_inr_inr, phaseGrad_inl, phaseGrad_inr, zero_mul,
    neg_mul, ite_mul, one_mul, Finset.sum_const_zero, zero_add, add_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, sub_eq_add_neg, Finset.sum_add_distrib,
    Finset.sum_neg_distrib]

/-- Lifting identity `{f ∘ extVDepMap, g ∘ extVDepMap}_{ext} z =
{f, g}_{SdS}(extVDepMap z)` on `{z | 0 < 1 - β^2 (dc2nProj z).2^2}`. -/
theorem extBracket_comp_extVDepMap {η : Matrix ι ι ℝ} (hη : IsMinkowskiMetric η)
    {α β : ℝ} (hβ : β ≠ 0) {f g : PhaseSpace ι → ℝ} {z : ExtPhaseSpace ι}
    (hdom : 0 < 1 - β ^ 2 * minkowskiNormSq η (dc2nProj z).2)
    (hf : DifferentiableAt ℝ f (extVDepMap η α β z))
    (hg : DifferentiableAt ℝ g (extVDepMap η α β z)) :
    extBracket (f ∘ extVDepMap η α β) (g ∘ extVDepMap η α β) z =
      sdsPhaseBracket η α β f g (extVDepMap η α β z) := by
  rw [show f ∘ extVDepMap η α β = (f ∘ vDepMap η α β) ∘ dc2nProj from
      funext fun z' ↦ by simp [extVDepMap_apply],
    show g ∘ extVDepMap η α β = (g ∘ vDepMap η α β) ∘ dc2nProj from
      funext fun z' ↦ by simp [extVDepMap_apply],
    extBracket_comp_dc2nProj]
  set w := dc2nProj z
  have hX : vDepMap η α β w = extVDepMap η α β z := by simp [w, extVDepMap_apply]
  have hvdiff : DifferentiableAt ℝ (vDepMap η α β) w :=
    (contDiffAt_vDepMap η α β w hdom).differentiableAt (by simp)
  have hgrad : ∀ {u : PhaseSpace ι → ℝ}, DifferentiableAt ℝ u (vDepMap η α β w) →
      ∀ K : Sum ι ι, phaseGrad K (u ∘ vDepMap η α β) w =
        ∑ M : Sum ι ι, vDepGamma η α β (vDepMap η α β w) M K *
          phaseGrad M u (vDepMap η α β w) := fun hu K ↦ by
    rw [phaseGrad_comp K hu hvdiff]
    refine Finset.sum_congr rfl fun M _ ↦ ?_
    have hfn : (fun w' ↦ phaseCoord M (vDepMap η α β w')) = phaseCoord M ∘ vDepMap η α β := rfl
    rw [hfn, phaseGrad_phaseCoord_comp_vDepMap hη hβ M K w hdom]
  have hdomX : 0 < 1 + minkowskiNormSq η (α • (vDepMap η α β w).1 + β • (vDepMap η α β w).2) := by
    have hX1 : (vDepMap η α β w).1 = vDepXVec η β w := by ext μ; simp
    have hX2 : (vDepMap η α β w).2 = vDepPVec η α β w := by ext μ; simp
    rw [hX1, hX2, add_comm (α • vDepXVec η β w), vDep_one_add_normSq_linComb η hβ w hdom]
    exact inv_pos.mpr hdom
  have hmat := vDepGamma_mul_darbouxTheta0_mul_transpose hη (α := α) hβ (vDepMap η α β w) hdomX
  let Γ : Matrix (Sum ι ι) (Sum ι ι) ℝ := vDepGamma η α β (vDepMap η α β w)
  let df : Sum ι ι → ℝ := fun M ↦ phaseGrad M f (vDepMap η α β w)
  let dg : Sum ι ι → ℝ := fun N ↦ phaseGrad N g (vDepMap η α β w)
  have hmat_entry : ∀ M N : Sum ι ι,
      (Γ * darbouxTheta0 * Γ.transpose : Matrix (Sum ι ι) (Sum ι ι) ℝ) M N =
        sdsTheta η α β (vDepMap η α β w).1 (vDepMap η α β w).2 M N :=
    fun M N ↦ congr_fun (congr_fun hmat M) N
  rw [canonicalBracket_eq_sum_darbouxTheta0]
  simp_rw [hgrad (hX ▸ hf), hgrad (hX ▸ hg)]
  change (∑ K : Sum ι ι, ∑ L : Sum ι ι,
      darbouxTheta0 K L * (∑ M : Sum ι ι, Γ M K * df M) * (∑ N : Sum ι ι, Γ N L * dg N)) =
    sdsPhaseBracket η α β f g (extVDepMap η α β z)
  have hexp : ∀ K L : Sum ι ι,
      darbouxTheta0 K L * (∑ M : Sum ι ι, Γ M K * df M) * (∑ N : Sum ι ι, Γ N L * dg N) =
      ∑ M : Sum ι ι, ∑ N : Sum ι ι, (Γ M K * darbouxTheta0 K L * Γ N L) * df M * dg N :=
    fun K L ↦ by
      have hL : (darbouxTheta0 K L * ∑ M : Sum ι ι, Γ M K * df M) =
          ∑ M : Sum ι ι, darbouxTheta0 K L * (Γ M K * df M) := Finset.mul_sum _ _ _
      rw [hL, Finset.sum_mul]
      refine Finset.sum_congr rfl fun M _ ↦ ?_
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun N _ ↦ by ring
  have hrearr : (∑ K : Sum ι ι, ∑ L : Sum ι ι, ∑ M : Sum ι ι, ∑ N : Sum ι ι,
      (Γ M K * darbouxTheta0 K L * Γ N L) * df M * dg N) =
      ∑ M : Sum ι ι, ∑ N : Sum ι ι,
        sdsTheta η α β (vDepMap η α β w).1 (vDepMap η α β w).2 M N * df M * dg N := by
    calc (∑ K, ∑ L, ∑ M, ∑ N, (Γ M K * darbouxTheta0 K L * Γ N L) * df M * dg N)
        = ∑ K, ∑ M, ∑ L, ∑ N, (Γ M K * darbouxTheta0 K L * Γ N L) * df M * dg N :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ M, ∑ K, ∑ L, ∑ N, (Γ M K * darbouxTheta0 K L * Γ N L) * df M * dg N :=
          Finset.sum_comm
      _ = ∑ M, ∑ K, ∑ N, ∑ L, (Γ M K * darbouxTheta0 K L * Γ N L) * df M * dg N :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ M, ∑ N, ∑ K, ∑ L, (Γ M K * darbouxTheta0 K L * Γ N L) * df M * dg N :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ M, ∑ N,
          sdsTheta η α β (vDepMap η α β w).1 (vDepMap η α β w).2 M N * df M * dg N := by
          refine Finset.sum_congr rfl fun M _ ↦ Finset.sum_congr rfl fun N _ ↦ ?_
          rw [← hmat_entry M N]
          simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
          rw [Finset.sum_comm]
  simp_rw [hexp]; rw [hrearr]; dsimp only [df, dg]; rw [hX, sdsPhaseBracket_def]

private noncomputable def liftExtPt (η : Matrix ι ι ℝ) (α β : ℝ) (X : PhaseSpace ι) :
    ExtPhaseSpace ι :=
  (WithLp.toLp 2 (Sum.elim (vDepInvMap η α β X).1 (vDepInvMap η α β X).2), 0)

omit [DecidableEq ι] in
private theorem dc2nProj_liftExtPt (η : Matrix ι ι ℝ) (α β : ℝ) (X : PhaseSpace ι) :
    dc2nProj (liftExtPt η α β X) = vDepInvMap η α β X := by
  ext μ <;> simp [liftExtPt, dc2nProj_fst, dc2nProj_snd]

private theorem liftExtPt_props {η : Matrix ι ι ℝ} (hη : IsMinkowskiMetric η)
    {α β : ℝ} (hβ : β ≠ 0) (X : PhaseSpace ι)
    (hdom : 0 < 1 + minkowskiNormSq η (β • X.2 + α • X.1)) :
    0 < 1 - β ^ 2 * minkowskiNormSq η (dc2nProj (liftExtPt η α β X)).2 ∧
      extVDepMap η α β (liftExtPt η α β X) = X := by
  have hri := vDep_rightInv hη (α := α) hβ X.1 X.2 hdom
  have hproj : dc2nProj (liftExtPt η α β X) =
      (raiseVec η (vDepInvY η α β X.1 X.2), vDepInvXi η α β X.1 X.2) := by
    rw [dc2nProj_liftExtPt, vDepInvMap_def]
  refine ⟨by rw [hproj]; exact hri.1, ?_⟩
  rw [extVDepMap_apply, hproj]
  ext μ
  · rw [vDepMap_fst_apply, ← vDepXVec_apply, hri.2.1]
  · rw [vDepMap_snd_apply, ← vDepPVec_apply, hri.2.2]

private theorem eventually_dom_nhds_liftExtPt {η : Matrix ι ι ℝ} (hη : IsMinkowskiMetric η)
    {α β : ℝ} (hβ : β ≠ 0) (X : PhaseSpace ι)
    (hdom : 0 < 1 + minkowskiNormSq η (β • X.2 + α • X.1)) :
    ∀ᶠ z in 𝓝 (liftExtPt η α β X), 0 < 1 - β ^ 2 * minkowskiNormSq η (dc2nProj z).2 := by
  have hcont : Continuous (fun z : ExtPhaseSpace ι ↦
      1 - β ^ 2 * minkowskiNormSq η (dc2nProj z).2) :=
    continuous_const.sub (continuous_const.mul
      (((contDiff_minkowskiNormSq η).continuous.comp continuous_snd).comp
        contDiff_dc2nProj.continuous))
  exact (hcont.tendsto (liftExtPt η α β X)).eventually
    (Ioi_mem_nhds (liftExtPt_props hη hβ X hdom).1)

private theorem eventually_differentiableAt_comp_extVDepMap {η : Matrix ι ι ℝ}
    (hη : IsMinkowskiMetric η) {α β : ℝ} (hβ : β ≠ 0) {f : PhaseSpace ι → ℝ} {X : PhaseSpace ι}
    (hdom : 0 < 1 + minkowskiNormSq η (β • X.2 + α • X.1)) (hf : ContDiffAt ℝ 2 f X) :
    ∀ᶠ z in 𝓝 (liftExtPt η α β X), DifferentiableAt ℝ f (extVDepMap η α β z) := by
  have hp := liftExtPt_props hη hβ X hdom
  have hcont : ContinuousAt (extVDepMap η α β) (liftExtPt η α β X) :=
    (contDiffAt_extVDepMap η α β (liftExtPt η α β X) hp.1).continuousAt
  have hdiff_nhds : ∀ᶠ X' in 𝓝 X, DifferentiableAt ℝ f X' :=
    (hf.eventually (by simp)).mono fun X' hX' ↦ hX'.differentiableAt (by norm_num)
  rw [← hp.2] at hdiff_nhds
  exact hcont.eventually hdiff_nhds

private theorem extBracket_comp_extVDepMap_eventuallyEq {η : Matrix ι ι ℝ}
    (hη : IsMinkowskiMetric η) {α β : ℝ} (hβ : β ≠ 0) {f g : PhaseSpace ι → ℝ}
    {X : PhaseSpace ι} (hdom : 0 < 1 + minkowskiNormSq η (β • X.2 + α • X.1))
    (hf : ContDiffAt ℝ 2 f X) (hg : ContDiffAt ℝ 2 g X) :
    extBracket (f ∘ extVDepMap η α β) (g ∘ extVDepMap η α β) =ᶠ[𝓝 (liftExtPt η α β X)]
      (sdsPhaseBracket η α β f g) ∘ extVDepMap η α β := by
  filter_upwards [eventually_dom_nhds_liftExtPt hη hβ X hdom,
    eventually_differentiableAt_comp_extVDepMap hη hβ hdom hf,
    eventually_differentiableAt_comp_extVDepMap hη hβ hdom hg] with z hz hfz hgz
  exact extBracket_comp_extVDepMap hη hβ hz hfz hgz

/-- Local `C^2` Jacobi identity for `sdsPhaseBracket` on the chart `{X | 0 < 1 +
(\beta p + \alpha x)^2}` when `β ≠ 0` and `IsMinkowskiMetric η`. -/
theorem sdsPhaseBracket_jacobiAt {η : Matrix ι ι ℝ} (hη : IsMinkowskiMetric η)
    {α β : ℝ} (hβ : β ≠ 0) {f g k : PhaseSpace ι → ℝ} {X : PhaseSpace ι}
    (hdom : 0 < 1 + minkowskiNormSq η (β • X.2 + α • X.1))
    (hf : ContDiffAt ℝ 2 f X) (hg : ContDiffAt ℝ 2 g X) (hk : ContDiffAt ℝ 2 k X) :
    sdsPhaseBracket η α β f (sdsPhaseBracket η α β g k) X +
      sdsPhaseBracket η α β g (sdsPhaseBracket η α β k f) X +
      sdsPhaseBracket η α β k (sdsPhaseBracket η α β f g) X = 0 := by
  set z₀ := liftExtPt η α β X
  have hp := liftExtPt_props hη hβ X hdom
  have hPhi : ContDiffAt ℝ 2 (extVDepMap η α β) z₀ :=
    (contDiffAt_extVDepMap η α β z₀ hp.1).of_le le_top
  have hjac := extBracket_jacobiAt
    ((hp.2 ▸ hf).comp z₀ hPhi) ((hp.2 ▸ hg).comp z₀ hPhi) ((hp.2 ▸ hk).comp z₀ hPhi)
  have hstep : ∀ {u v w : PhaseSpace ι → ℝ}, ContDiffAt ℝ 2 u X → ContDiffAt ℝ 2 v X →
      ContDiffAt ℝ 2 w X →
      extBracket (u ∘ extVDepMap η α β)
        (extBracket (v ∘ extVDepMap η α β) (w ∘ extVDepMap η α β)) z₀ =
        sdsPhaseBracket η α β u (sdsPhaseBracket η α β v w) X := by
    intro u v w hu hv hw
    have hu_d : DifferentiableAt ℝ u (extVDepMap η α β z₀) := by
      rw [hp.2]; exact hu.differentiableAt (by norm_num)
    have hvw_d : DifferentiableAt ℝ (sdsPhaseBracket η α β v w) (extVDepMap η α β z₀) := by
      rw [hp.2]; exact differentiableAt_sdsPhaseBracket η α β hv hw
    rw [extBracket_congr_of_eventuallyEq Filter.EventuallyEq.rfl
        (extBracket_comp_extVDepMap_eventuallyEq hη hβ hdom hv hw),
      extBracket_comp_extVDepMap hη hβ hp.1 hu_d hvw_d, hp.2]
  rw [hstep hf hg hk, hstep hg hk hf, hstep hk hf hg] at hjac; exact hjac

/-- Failure of the undeformed partial derivative `phaseGrad` to satisfy the Leibniz rule with
respect to `sdsPhaseBracket` whenever `α ≠ 0` or `β ≠ 0` and `Nonempty ι`. -/
theorem not_phaseGrad_leibniz_sdsPhaseBracket [Nonempty ι] (η : Matrix ι ι ℝ)
    {α β : ℝ} (hαβ : α ≠ 0 ∨ β ≠ 0) :
    ∃ (M : Sum ι ι) (f g : PhaseSpace ι → ℝ) (X : PhaseSpace ι),
      ContDiff ℝ ⊤ f ∧ ContDiff ℝ ⊤ g ∧
      phaseGrad M (sdsPhaseBracket η α β f g) X ≠
        sdsPhaseBracket η α β (phaseGrad M f) g X +
          sdsPhaseBracket η α β f (phaseGrad M g) X := by
  let ι₀ : ι := Classical.arbitrary ι
  let f : PhaseSpace ι → ℝ := phaseCoord (Sum.inl ι₀)
  let g : PhaseSpace ι → ℝ := phaseCoord (Sum.inr ι₀)
  have hf : ContDiff ℝ ⊤ f := contDiff_phaseCoord (Sum.inl ι₀)
  have hg : ContDiff ℝ ⊤ g := contDiff_phaseCoord (Sum.inr ι₀)
  have hbr : sdsPhaseBracket η α β f g = fun X' ↦
      η ι₀ ι₀ + α ^ 2 * (f X' * f X') + β ^ 2 * (g X' * g X') +
        2 * α * β * (g X' * f X') := by
    funext X'; rw [sdsPhaseBracket_phaseCoord, sdsTheta_inl_inr]
    simp only [f, g, phaseCoord_inl, phaseCoord_inr]; ring
  have hrhs : ∀ M X', sdsPhaseBracket η α β (phaseGrad M f) g X' +
      sdsPhaseBracket η α β f (phaseGrad M g) X' = 0 := fun M X' ↦ by
    have hgf : (fun X'' ↦ phaseGrad M f X'') = fun _ ↦ if Sum.inl ι₀ = M then 1 else 0 :=
      funext fun X'' ↦ phaseGrad_phaseCoord M (Sum.inl ι₀) X''
    have hgg : (fun X'' ↦ phaseGrad M g X'') = fun _ ↦ if Sum.inr ι₀ = M then 1 else 0 :=
      funext fun X'' ↦ phaseGrad_phaseCoord M (Sum.inr ι₀) X''
    change sdsPhaseBracket η α β (fun X'' ↦ phaseGrad M f X'') g X' +
      sdsPhaseBracket η α β f (fun X'' ↦ phaseGrad M g X'') X' = 0
    rw [hgf, hgg, sdsPhaseBracket_const_left, sdsPhaseBracket_const_right, add_zero]
  have hgrad_br : ∀ M X', phaseGrad M (sdsPhaseBracket η α β f g) X' =
      2 * α ^ 2 * f X' * phaseGrad M f X' + 2 * β ^ 2 * g X' * phaseGrad M g X' +
        2 * α * β * (g X' * phaseGrad M f X' + f X' * phaseGrad M g X') := fun M X' ↦ by
    have hf_d : DifferentiableAt ℝ f X' := differentiableAt_phaseCoord _ X'
    have hg_d : DifferentiableAt ℝ g X' := differentiableAt_phaseCoord _ X'
    let t1 : PhaseSpace ι → ℝ := fun y ↦ α ^ 2 * (f y * f y)
    let t2 : PhaseSpace ι → ℝ := fun y ↦ β ^ 2 * (g y * g y)
    let t3 : PhaseSpace ι → ℝ := fun y ↦ 2 * α * β * (g y * f y)
    have d1 : DifferentiableAt ℝ t1 X' := (hf_d.fun_mul hf_d).const_mul (α ^ 2)
    have d2 : DifferentiableAt ℝ t2 X' := (hg_d.fun_mul hg_d).const_mul (β ^ 2)
    have d3 : DifferentiableAt ℝ t3 X' := (hg_d.fun_mul hf_d).const_mul (2 * α * β)
    rw [hbr]
    change phaseGrad M (fun y ↦ ((η ι₀ ι₀ + t1 y) + t2 y) + t3 y) X' = _
    rw [phaseGrad_add M (((differentiableAt_const (η ι₀ ι₀)).fun_add d1).fun_add d2) d3,
      phaseGrad_add M ((differentiableAt_const (η ι₀ ι₀)).fun_add d1) d2,
      phaseGrad_add M (differentiableAt_const (η ι₀ ι₀)) d1, phaseGrad_const, zero_add,
      phaseGrad_const_mul M (α ^ 2) (hf_d.fun_mul hf_d), phaseGrad_mul M hf_d hf_d,
      phaseGrad_const_mul M (β ^ 2) (hg_d.fun_mul hg_d), phaseGrad_mul M hg_d hg_d,
      phaseGrad_const_mul M (2 * α * β) (hg_d.fun_mul hf_d), phaseGrad_mul M hg_d hf_d]
    ring
  rcases hαβ with hα | hβ
  · refine ⟨Sum.inl ι₀, f, g, (EuclideanSpace.single ι₀ 1, 0), hf, hg, ?_⟩
    rw [hrhs, hgrad_br]
    simp only [f, g, phaseCoord_inl, phaseCoord_inr, PiLp.single_apply, ↓reduceIte,
      PiLp.zero_apply, phaseGrad_phaseCoord, Sum.inr_ne_inl, mul_one, mul_zero, add_zero]
    exact mul_ne_zero two_ne_zero (pow_ne_zero 2 hα)
  · refine ⟨Sum.inr ι₀, f, g, (0, EuclideanSpace.single ι₀ 1), hf, hg, ?_⟩
    rw [hrhs, hgrad_br]
    simp only [f, g, phaseCoord_inl, phaseCoord_inr, PiLp.zero_apply, PiLp.single_apply,
      ↓reduceIte, phaseGrad_phaseCoord, Sum.inl_ne_inr, mul_one, mul_zero, zero_add, add_zero]
    exact mul_ne_zero two_ne_zero (pow_ne_zero 2 hβ)

end IntrinsicSdSBracket

/-! ### 3. Deformed Partial Derivative and Deformed Leibniz Rule -/

section DeformedPartial

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Deformed ("twisted") partial derivative operator `\bar\partial_{\mathcal{N}} f(X) =
\sum_{\mathcal{M}} \Gamma^{\mathcal{M}}_{\mathcal{N}}(X)\, \partial_{\mathcal{M}} f(X)`. -/
noncomputable def deformedPartial (Γ : PhaseSpace ι → Matrix (Sum ι ι) (Sum ι ι) ℝ)
    (N : Sum ι ι) (f : PhaseSpace ι → ℝ) (X : PhaseSpace ι) : ℝ :=
  ∑ M : Sum ι ι, Γ X M N * phaseGrad M f X

theorem deformedPartial_def (Γ : PhaseSpace ι → Matrix (Sum ι ι) (Sum ι ι) ℝ)
    (N : Sum ι ι) (f : PhaseSpace ι → ℝ) (X : PhaseSpace ι) :
    deformedPartial Γ N f X = ∑ M : Sum ι ι, Γ X M N * phaseGrad M f X := by
  rw [deformedPartial]

/-- Local congruence of `deformedPartial` under eventual equality in `nhds X`. -/
theorem deformedPartial_congr_of_eventuallyEq
    (Γ : PhaseSpace ι → Matrix (Sum ι ι) (Sum ι ι) ℝ) (N : Sum ι ι)
    {f f' : PhaseSpace ι → ℝ} {X : PhaseSpace ι} (hf : f =ᶠ[𝓝 X] f') :
    deformedPartial Γ N f X = deformedPartial Γ N f' X := by
  rw [deformedPartial_def, deformedPartial_def]
  exact Finset.sum_congr rfl fun M _ ↦ by rw [phaseGrad_congr_of_eventuallyEq hf M]

/-- Vanishing of `deformedPartial` on constant functions. -/
@[simp] theorem deformedPartial_const (Γ : PhaseSpace ι → Matrix (Sum ι ι) (Sum ι ι) ℝ)
    (N : Sum ι ι) (c : ℝ) (X : PhaseSpace ι) :
    deformedPartial Γ N (fun _ ↦ c) X = 0 := by
  simp [deformedPartial_def, phaseGrad_const]

/-- Additivity of `deformedPartial` at a point of differentiability. -/
theorem deformedPartial_add (Γ : PhaseSpace ι → Matrix (Sum ι ι) (Sum ι ι) ℝ) (N : Sum ι ι)
    {f g : PhaseSpace ι → ℝ} {X : PhaseSpace ι}
    (hf : DifferentiableAt ℝ f X) (hg : DifferentiableAt ℝ g X) :
    deformedPartial Γ N (fun X' ↦ f X' + g X') X =
      deformedPartial Γ N f X + deformedPartial Γ N g X := by
  simp only [deformedPartial_def, phaseGrad_add _ hf hg, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun M _ ↦ by ring

/-- Subtraction linearity of `deformedPartial` at a point of differentiability. -/
theorem deformedPartial_sub (Γ : PhaseSpace ι → Matrix (Sum ι ι) (Sum ι ι) ℝ) (N : Sum ι ι)
    {f g : PhaseSpace ι → ℝ} {X : PhaseSpace ι}
    (hf : DifferentiableAt ℝ f X) (hg : DifferentiableAt ℝ g X) :
    deformedPartial Γ N (fun X' ↦ f X' - g X') X =
      deformedPartial Γ N f X - deformedPartial Γ N g X := by
  simp only [deformedPartial_def, phaseGrad_sub _ hf hg, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun M _ ↦ by ring

/-- Negation linearity of `deformedPartial`. -/
theorem deformedPartial_neg (Γ : PhaseSpace ι → Matrix (Sum ι ι) (Sum ι ι) ℝ) (N : Sum ι ι)
    (f : PhaseSpace ι → ℝ) (X : PhaseSpace ι) :
    deformedPartial Γ N (fun X' ↦ -f X') X = -deformedPartial Γ N f X := by
  simp only [deformedPartial_def, phaseGrad_neg, mul_neg, Finset.sum_neg_distrib]

/-- Scalar homogeneity of `deformedPartial`. -/
theorem deformedPartial_const_mul (Γ : PhaseSpace ι → Matrix (Sum ι ι) (Sum ι ι) ℝ)
    (N : Sum ι ι) (c : ℝ) (f : PhaseSpace ι → ℝ) (X : PhaseSpace ι) :
    deformedPartial Γ N (fun X' ↦ c * f X') X = c * deformedPartial Γ N f X := by
  simp only [deformedPartial_def, phaseGrad_const_mul_uncond, Finset.mul_sum]
  exact Finset.sum_congr rfl fun M _ ↦ by ring

/-- Finite-sum linearity of `deformedPartial`. -/
theorem deformedPartial_finset_sum {α : Type*}
    (Γ : PhaseSpace ι → Matrix (Sum ι ι) (Sum ι ι) ℝ) (N : Sum ι ι) (s : Finset α)
    {F : α → PhaseSpace ι → ℝ} {X : PhaseSpace ι}
    (hF : ∀ a ∈ s, DifferentiableAt ℝ (F a) X) :
    deformedPartial Γ N (fun X' ↦ ∑ a ∈ s, F a X') X =
      ∑ a ∈ s, deformedPartial Γ N (F a) X := by
  simp only [deformedPartial_def]
  have hpg : ∀ M : Sum ι ι, phaseGrad M (fun X' ↦ ∑ a ∈ s, F a X') X =
      ∑ a ∈ s, phaseGrad M (F a) X := fun M ↦ by
    rw [phaseGrad_def, fderiv_fun_sum hF, sum_apply]
    exact Finset.sum_congr rfl fun a _ ↦ (phaseGrad_def M (F a) X).symm
  simp_rw [hpg, Finset.mul_sum]
  exact Finset.sum_comm

/-- Product Leibniz rule for `deformedPartial`:
`\bar\partial_{\mathcal{N}}(f g) = f\, \bar\partial_{\mathcal{N}} g +
g\, \bar\partial_{\mathcal{N}} f`. -/
theorem deformedPartial_mul (Γ : PhaseSpace ι → Matrix (Sum ι ι) (Sum ι ι) ℝ) (N : Sum ι ι)
    {f g : PhaseSpace ι → ℝ} {X : PhaseSpace ι}
    (hf : DifferentiableAt ℝ f X) (hg : DifferentiableAt ℝ g X) :
    deformedPartial Γ N (fun X' ↦ f X' * g X') X =
      f X * deformedPartial Γ N g X + g X * deformedPartial Γ N f X := by
  simp only [deformedPartial_def, phaseGrad_mul _ hf hg, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun M _ ↦ by ring

/-- Action of `deformedPartial` on coordinate functions recovers the realization matrix:
`\bar\partial_{\mathcal{N}} X_{\mathcal{M}} = \Gamma^{\mathcal{M}}_{\mathcal{N}}(X)`. -/
@[simp] theorem deformedPartial_phaseCoord
    (Γ : PhaseSpace ι → Matrix (Sum ι ι) (Sum ι ι) ℝ) (M N : Sum ι ι) (X : PhaseSpace ι) :
    deformedPartial Γ N (phaseCoord M) X = Γ X M N := by
  simp [deformedPartial_def, phaseGrad_phaseCoord]

/-- `C^1` regularity of `deformedPartial (vDepGamma η α β) N f` at `X` when `f` is `C^2` at `X`
and `0 < 1 + (\beta p + \alpha x)^2`. -/
theorem contDiffAt_deformedPartial_vDepGamma (η : Matrix ι ι ℝ) (α β : ℝ) (N : Sum ι ι)
    {f : PhaseSpace ι → ℝ} {X : PhaseSpace ι}
    (hdom : 0 < 1 + minkowskiNormSq η (β • X.2 + α • X.1)) (hf : ContDiffAt ℝ 2 f X) :
    ContDiffAt ℝ 1 (deformedPartial (vDepGamma η α β) N f) X := by
  rw [show deformedPartial (vDepGamma η α β) N f = fun X' ↦
      ∑ M : Sum ι ι, vDepGamma η α β X' M N * phaseGrad M f X' from
    funext (deformedPartial_def (vDepGamma η α β) N f)]
  exact ContDiffAt.sum fun M _ ↦
    ((contDiffAt_vDepGamma η α β M N X hdom).of_le le_top).mul (contDiffAt_phaseGrad M hf)

/-- Differentiability of `deformedPartial (vDepGamma η α β) N f` at `X` when `f` is `C^2` at `X`
and `0 < 1 + (\beta p + \alpha x)^2`. -/
theorem differentiableAt_deformedPartial_vDepGamma (η : Matrix ι ι ℝ) (α β : ℝ) (N : Sum ι ι)
    {f : PhaseSpace ι → ℝ} {X : PhaseSpace ι}
    (hdom : 0 < 1 + minkowskiNormSq η (β • X.2 + α • X.1)) (hf : ContDiffAt ℝ 2 f X) :
    DifferentiableAt ℝ (deformedPartial (vDepGamma η α β) N f) X :=
  (contDiffAt_deformedPartial_vDepGamma η α β N hdom hf).differentiableAt one_ne_zero

/-- Extended bracket representation:
`{f ∘ extVDepMap, \xi_{\mathcal{N}}}_{ext}(z) = \bar\partial_{\mathcal{N}} f(extVDepMap z)`. -/
theorem deformedPartial_vDepGamma_eq_extBracket {η : Matrix ι ι ℝ} (hη : IsMinkowskiMetric η)
    {α β : ℝ} (hβ : β ≠ 0) {f : PhaseSpace ι → ℝ} (N : Sum ι ι) {z : ExtPhaseSpace ι}
    (hdom : 0 < 1 - β ^ 2 * minkowskiNormSq η (dc2nProj z).2)
    (hf : DifferentiableAt ℝ f (extVDepMap η α β z)) :
    extBracket (f ∘ extVDepMap η α β) (extCoordXiAll N) z =
      deformedPartial (vDepGamma η α β) N f (extVDepMap η α β z) := by
  have hcomp : f ∘ extVDepMap η α β = (f ∘ vDepMap η α β) ∘ dc2nProj := by
    funext z'; simp [extVDepMap_apply]
  rw [hcomp, extBracket_comp_dc2nProj_extCoordXiAll]
  set w := dc2nProj z
  have hX : vDepMap η α β w = extVDepMap η α β z := by simp [w, extVDepMap_apply]
  have hvdiff : DifferentiableAt ℝ (vDepMap η α β) w :=
    (contDiffAt_vDepMap η α β w hdom).differentiableAt (by simp)
  rw [phaseGrad_comp N (hX ▸ hf) hvdiff, deformedPartial_def]
  refine Finset.sum_congr rfl fun M _ ↦ ?_
  have hfn : (fun w' ↦ phaseCoord M (vDepMap η α β w')) = phaseCoord M ∘ vDepMap η α β := rfl
  rw [hfn, phaseGrad_phaseCoord_comp_vDepMap hη hβ M N w hdom, hX]

private theorem extBracket_comp_extVDepMap_extCoordXiAll_eventuallyEq
    {η : Matrix ι ι ℝ} (hη : IsMinkowskiMetric η) {α β : ℝ} (hβ : β ≠ 0)
    (N : Sum ι ι) {f : PhaseSpace ι → ℝ} {X : PhaseSpace ι}
    (hdom : 0 < 1 + minkowskiNormSq η (β • X.2 + α • X.1)) (hf : ContDiffAt ℝ 2 f X) :
    extBracket (f ∘ extVDepMap η α β) (extCoordXiAll N) =ᶠ[𝓝 (liftExtPt η α β X)]
      (deformedPartial (vDepGamma η α β) N f) ∘ extVDepMap η α β := by
  filter_upwards [eventually_dom_nhds_liftExtPt hη hβ X hdom,
    eventually_differentiableAt_comp_extVDepMap hη hβ hdom hf] with z hz hfz
  exact deformedPartial_vDepGamma_eq_extBracket hη hβ N hz hfz

omit [DecidableEq ι] in
private theorem extBracket_neg_left (F G : ExtPhaseSpace ι → ℝ) (z : ExtPhaseSpace ι) :
    extBracket (fun z' ↦ -F z') G z = -extBracket F G z := by
  rw [show (fun z' ↦ -F z') = fun z' ↦ (-1 : ℝ) * F z' from funext fun z' ↦ by ring,
    extBracket_def, canonicalBracket_const_mul_left, ← extBracket_def]; ring

/-- Commutativity of the deformed partial derivatives `[\bar\partial_{\mathcal{M}},
\bar\partial_{\mathcal{N}}] f(X) = 0` for `C^2` functions on `{X | 0 < 1 + (\beta p + \alpha x)^2}`
when `β ≠ 0` and `IsMinkowskiMetric η`, proved by lifting along `vDepInvMap` via
`extBracket_jacobiAt` and `{\xi_{\mathcal{M}}, \xi_{\mathcal{N}}}_{ext} = 0`. -/
theorem deformedPartial_vDepGamma_comm {η : Matrix ι ι ℝ} (hη : IsMinkowskiMetric η)
    {α β : ℝ} (hβ : β ≠ 0) (M N : Sum ι ι) {f : PhaseSpace ι → ℝ} {X : PhaseSpace ι}
    (hdom : 0 < 1 + minkowskiNormSq η (β • X.2 + α • X.1)) (hf : ContDiffAt ℝ 2 f X) :
    deformedPartial (vDepGamma η α β) M (deformedPartial (vDepGamma η α β) N f) X =
      deformedPartial (vDepGamma η α β) N (deformedPartial (vDepGamma η α β) M f) X := by
  set z₀ := liftExtPt η α β X
  have hp := liftExtPt_props hη hβ X hdom
  have hPhi : ContDiffAt ℝ 2 (extVDepMap η α β) z₀ :=
    (contDiffAt_extVDepMap η α β z₀ hp.1).of_le le_top
  have hjac := extBracket_jacobiAt ((hp.2 ▸ hf).comp z₀ hPhi)
    ((contDiff_extCoordXiAll M).contDiffAt.of_le le_top)
    ((contDiff_extCoordXiAll N).contDiffAt.of_le le_top)
  have hzero : extBracket (extCoordXiAll M) (extCoordXiAll N) = fun _ ↦ (0 : ℝ) :=
    funext (extBracket_extCoordXiAll_extCoordXiAll M N)
  have h1 : extBracket (f ∘ extVDepMap η α β)
      (extBracket (extCoordXiAll M) (extCoordXiAll N)) z₀ = 0 := by
    rw [hzero]
    simp [extBracket_def, canonicalBracket_def, TauCeti.SymplecticForm.poissonBracket_def]
  have hev_M := extBracket_comp_extVDepMap_extCoordXiAll_eventuallyEq hη hβ M hdom hf
  have hev_N := extBracket_comp_extVDepMap_extCoordXiAll_eventuallyEq hη hβ N hdom hf
  have hev_Nf : extBracket (extCoordXiAll N) (f ∘ extVDepMap η α β) =ᶠ[𝓝 z₀]
      (fun X' ↦ -deformedPartial (vDepGamma η α β) N f X') ∘ extVDepMap η α β := by
    filter_upwards [hev_N] with z hz; rw [extBracket_symm, hz]; rfl
  have hd_Nf : DifferentiableAt ℝ (deformedPartial (vDepGamma η α β) N f)
      (extVDepMap η α β z₀) := by
    rw [hp.2]; exact differentiableAt_deformedPartial_vDepGamma η α β N hdom hf
  have hd_Mf : DifferentiableAt ℝ (deformedPartial (vDepGamma η α β) M f)
      (extVDepMap η α β z₀) := by
    rw [hp.2]; exact differentiableAt_deformedPartial_vDepGamma η α β M hdom hf
  have h2 : extBracket (extCoordXiAll M)
      (extBracket (extCoordXiAll N) (f ∘ extVDepMap η α β)) z₀ =
      deformedPartial (vDepGamma η α β) M (deformedPartial (vDepGamma η α β) N f) X := by
    rw [extBracket_congr_of_eventuallyEq Filter.EventuallyEq.rfl hev_Nf, extBracket_symm]
    change -extBracket (fun z' ↦ -(deformedPartial (vDepGamma η α β) N f ∘
        extVDepMap η α β) z') (extCoordXiAll M) z₀ = _
    rw [extBracket_neg_left, neg_neg,
      deformedPartial_vDepGamma_eq_extBracket hη hβ M hp.1 hd_Nf, hp.2]
  have h3 : extBracket (extCoordXiAll N)
      (extBracket (f ∘ extVDepMap η α β) (extCoordXiAll M)) z₀ =
      -deformedPartial (vDepGamma η α β) N (deformedPartial (vDepGamma η α β) M f) X := by
    rw [extBracket_congr_of_eventuallyEq Filter.EventuallyEq.rfl hev_M, extBracket_symm,
      deformedPartial_vDepGamma_eq_extBracket hη hβ N hp.1 hd_Mf, hp.2]
  rw [h1, h2, h3] at hjac; linarith

/-- Deformed Leibniz rule: for `C^2` functions `f, g` on `{X | 0 < 1 +
(\beta p + \alpha x)^2}` with `β ≠ 0` and `IsMinkowskiMetric η`,
`\bar\partial_{\mathcal{N}} \{f, g\}_{SdS} = \{\bar\partial_{\mathcal{N}} f, g\}_{SdS} +
\{f, \bar\partial_{\mathcal{N}} g\}_{SdS}`. -/
theorem deformedPartial_vDepGamma_sdsPhaseBracket {η : Matrix ι ι ℝ} (hη : IsMinkowskiMetric η)
    {α β : ℝ} (hβ : β ≠ 0) (N : Sum ι ι) {f g : PhaseSpace ι → ℝ} {X : PhaseSpace ι}
    (hdom : 0 < 1 + minkowskiNormSq η (β • X.2 + α • X.1))
    (hf : ContDiffAt ℝ 2 f X) (hg : ContDiffAt ℝ 2 g X) :
    deformedPartial (vDepGamma η α β) N (sdsPhaseBracket η α β f g) X =
      sdsPhaseBracket η α β (deformedPartial (vDepGamma η α β) N f) g X +
        sdsPhaseBracket η α β f (deformedPartial (vDepGamma η α β) N g) X := by
  set z₀ := liftExtPt η α β X
  have hp := liftExtPt_props hη hβ X hdom
  have hPhi : ContDiffAt ℝ 2 (extVDepMap η α β) z₀ :=
    (contDiffAt_extVDepMap η α β z₀ hp.1).of_le le_top
  have hjac := extBracket_jacobiAt ((hp.2 ▸ hf).comp z₀ hPhi) ((hp.2 ▸ hg).comp z₀ hPhi)
    ((contDiff_extCoordXiAll N).contDiffAt.of_le le_top)
  have hev_gN := extBracket_comp_extVDepMap_extCoordXiAll_eventuallyEq hη hβ N hdom hg
  have hev_fN := extBracket_comp_extVDepMap_extCoordXiAll_eventuallyEq hη hβ N hdom hf
  have hev_fg := extBracket_comp_extVDepMap_eventuallyEq hη hβ hdom hf hg
  have hev_Nf : extBracket (extCoordXiAll N) (f ∘ extVDepMap η α β) =ᶠ[𝓝 z₀]
      (fun X' ↦ -deformedPartial (vDepGamma η α β) N f X') ∘ extVDepMap η α β := by
    filter_upwards [hev_fN] with z hz; rw [extBracket_symm, hz]; rfl
  have hf_d : DifferentiableAt ℝ f (extVDepMap η α β z₀) := by
    rw [hp.2]; exact hf.differentiableAt (by norm_num)
  have hg_d : DifferentiableAt ℝ g (extVDepMap η α β z₀) := by
    rw [hp.2]; exact hg.differentiableAt (by norm_num)
  have hd_Nf : DifferentiableAt ℝ (deformedPartial (vDepGamma η α β) N f)
      (extVDepMap η α β z₀) := by
    rw [hp.2]; exact differentiableAt_deformedPartial_vDepGamma η α β N hdom hf
  have hd_Ng : DifferentiableAt ℝ (deformedPartial (vDepGamma η α β) N g)
      (extVDepMap η α β z₀) := by
    rw [hp.2]; exact differentiableAt_deformedPartial_vDepGamma η α β N hdom hg
  have hfg_d : DifferentiableAt ℝ (sdsPhaseBracket η α β f g) (extVDepMap η α β z₀) := by
    rw [hp.2]; exact differentiableAt_sdsPhaseBracket η α β hf hg
  have h1 : extBracket (f ∘ extVDepMap η α β)
      (extBracket (g ∘ extVDepMap η α β) (extCoordXiAll N)) z₀ =
      sdsPhaseBracket η α β f (deformedPartial (vDepGamma η α β) N g) X := by
    rw [extBracket_congr_of_eventuallyEq Filter.EventuallyEq.rfl hev_gN,
      extBracket_comp_extVDepMap hη hβ hp.1 hf_d hd_Ng, hp.2]
  have h2 : extBracket (g ∘ extVDepMap η α β)
      (extBracket (extCoordXiAll N) (f ∘ extVDepMap η α β)) z₀ =
      sdsPhaseBracket η α β (deformedPartial (vDepGamma η α β) N f) g X := by
    rw [extBracket_congr_of_eventuallyEq Filter.EventuallyEq.rfl hev_Nf,
      extBracket_comp_extVDepMap hη hβ hp.1 hg_d hd_Nf.fun_neg,
      hp.2, sdsPhaseBracket_neg_right,
      sdsPhaseBracket_symm hη α β (deformedPartial (vDepGamma η α β) N f) g X]
  have h3 : extBracket (extCoordXiAll N)
      (extBracket (f ∘ extVDepMap η α β) (g ∘ extVDepMap η α β)) z₀ =
      -deformedPartial (vDepGamma η α β) N (sdsPhaseBracket η α β f g) X := by
    rw [extBracket_congr_of_eventuallyEq Filter.EventuallyEq.rfl hev_fg, extBracket_symm,
      deformedPartial_vDepGamma_eq_extBracket hη hβ N hp.1 hfg_d, hp.2]
  rw [h1, h2, h3] at hjac; linarith

omit [Fintype ι] [DecidableEq ι] in
private theorem tendsto_finset_sum_nhds {α : Type*} (s : Finset α) (F : α → ℝ → ℝ)
    (L : α → ℝ) (x₀ : ℝ) (h : ∀ a ∈ s, Filter.Tendsto (F a) (𝓝 x₀) (𝓝 (L a))) :
    Filter.Tendsto (fun x ↦ ∑ a ∈ s, F a x) (𝓝 x₀) (𝓝 (∑ a ∈ s, L a)) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add
      (ih fun b hb ↦ h b (Finset.mem_insert_of_mem hb))

/-- Iterated flat-then-commutative limit `\alpha = 0`, `\beta \to 0` of `deformedPartial`:
converges to the metric-lowered position partial `\sum_\mu \eta_{\mu\nu} \partial_{x_\mu} f` on
`Sum.inl ν` and the momentum partial `\partial_{p_\nu} f` on `Sum.inr ν`. -/
theorem tendsto_deformedPartial_vDepGamma_alpha_zero_beta_zero (η : Matrix ι ι ℝ) (N : Sum ι ι)
    (f : PhaseSpace ι → ℝ) (X : PhaseSpace ι) :
    Filter.Tendsto (fun β : ℝ ↦ deformedPartial (vDepGamma η 0 β) N f X) (𝓝 0)
      (𝓝 (match N with
        | Sum.inl ν => ∑ μ : ι, η μ ν * phaseGrad (Sum.inl μ) f X
        | Sum.inr ν => phaseGrad (Sum.inr ν) f X)) := by
  simp only [deformedPartial_def]
  cases N with
  | inl ν =>
    let L : Sum ι ι → ℝ :=
      Sum.elim (fun μ ↦ η μ ν * phaseGrad (Sum.inl μ) f X) (fun _ ↦ 0)
    have hlim := tendsto_finset_sum_nhds Finset.univ
      (fun M β ↦ vDepGamma η 0 β X M (Sum.inl ν) * phaseGrad M f X) L 0 fun M _ ↦ by
        have hM := (tendsto_vDepGamma_alpha_zero_beta_zero η X M (Sum.inl ν)).mul
          (tendsto_const_nhds (x := phaseGrad M f X))
        cases M with
        | inl μ => simpa [L] using hM
        | inr μ => simp [L, vDepGamma_inr_inl]
    have heq : (∑ M : Sum ι ι, L M) = ∑ μ : ι, η μ ν * phaseGrad (Sum.inl μ) f X := by
      rw [Fintype.sum_sum_type]; simp [L]
    rwa [heq] at hlim
  | inr ν =>
    let L : Sum ι ι → ℝ :=
      Sum.elim (fun _ ↦ 0) (fun μ ↦ (if μ = ν then 1 else 0) * phaseGrad (Sum.inr μ) f X)
    have hlim := tendsto_finset_sum_nhds Finset.univ
      (fun M β ↦ vDepGamma η 0 β X M (Sum.inr ν) * phaseGrad M f X) L 0 fun M _ ↦ by
        have hM := (tendsto_vDepGamma_alpha_zero_beta_zero η X M (Sum.inr ν)).mul
          (tendsto_const_nhds (x := phaseGrad M f X))
        cases M <;> simpa [L] using hM
    have heq : (∑ M : Sum ι ι, L M) = phaseGrad (Sum.inr ν) f X := by
      rw [Fintype.sum_sum_type]; simp [L]
    rwa [heq] at hlim

end DeformedPartial

/-! ### 4. Section 5: Poisson Gauge Theory -/

section PoissonGaugeTheory

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Infinitesimal Poisson gauge transformation of a gauge field `A` with parameter
`f` relative to a deformed partial derivative `Γ` and Poisson bracket `br`:
`\delta_f A_{\mathcal{N}} = \bar\partial_{\mathcal{N}} f + \{A_{\mathcal{N}}, f\}`. -/
noncomputable def poissonGaugeTransform (Γ : PhaseSpace ι → Matrix (Sum ι ι) (Sum ι ι) ℝ)
    (br : (PhaseSpace ι → ℝ) → (PhaseSpace ι → ℝ) → PhaseSpace ι → ℝ)
    (f : PhaseSpace ι → ℝ) (A : Sum ι ι → PhaseSpace ι → ℝ) (N : Sum ι ι)
    (X : PhaseSpace ι) : ℝ :=
  deformedPartial Γ N f X + br (A N) f X

theorem poissonGaugeTransform_def (Γ : PhaseSpace ι → Matrix (Sum ι ι) (Sum ι ι) ℝ)
    (br : (PhaseSpace ι → ℝ) → (PhaseSpace ι → ℝ) → PhaseSpace ι → ℝ)
    (f : PhaseSpace ι → ℝ) (A : Sum ι ι → PhaseSpace ι → ℝ) (N : Sum ι ι)
    (X : PhaseSpace ι) :
    poissonGaugeTransform Γ br f A N X = deformedPartial Γ N f X + br (A N) f X := by
  rw [poissonGaugeTransform]

/-- Snyder-de Sitter Poisson gauge transformation `\delta_f A_{\mathcal{N}}`. -/
noncomputable def sdsGaugeTransform (η : Matrix ι ι ℝ) (α β : ℝ)
    (f : PhaseSpace ι → ℝ) (A : Sum ι ι → PhaseSpace ι → ℝ) (N : Sum ι ι)
    (X : PhaseSpace ι) : ℝ :=
  poissonGaugeTransform (vDepGamma η α β) (sdsPhaseBracket η α β) f A N X

theorem sdsGaugeTransform_def (η : Matrix ι ι ℝ) (α β : ℝ)
    (f : PhaseSpace ι → ℝ) (A : Sum ι ι → PhaseSpace ι → ℝ) (N : Sum ι ι)
    (X : PhaseSpace ι) :
    sdsGaugeTransform η α β f A N X =
      poissonGaugeTransform (vDepGamma η α β) (sdsPhaseBracket η α β) f A N X := by
  rw [sdsGaugeTransform]

theorem sdsGaugeTransform_apply (η : Matrix ι ι ℝ) (α β : ℝ)
    (f : PhaseSpace ι → ℝ) (A : Sum ι ι → PhaseSpace ι → ℝ) (N : Sum ι ι)
    (X : PhaseSpace ι) :
    sdsGaugeTransform η α β f A N X =
      deformedPartial (vDepGamma η α β) N f X + sdsPhaseBracket η α β (A N) f X := by
  rw [sdsGaugeTransform_def, poissonGaugeTransform_def]

/-- Extended Darboux bracket representation of the Poisson gauge transformation:
`{f ∘ extVDepMap, \xi_{\mathcal{N}} - A_{\mathcal{N}} ∘ extVDepMap}_{ext} =
\delta_f A_{\mathcal{N}}(extVDepMap z)`. -/
theorem poissonGaugeTransform_eq_extBracket {η : Matrix ι ι ℝ} (hη : IsMinkowskiMetric η)
    {α β : ℝ} (hβ : β ≠ 0) (f : PhaseSpace ι → ℝ) (A : Sum ι ι → PhaseSpace ι → ℝ)
    (N : Sum ι ι) (z : ExtPhaseSpace ι)
    (hdom : 0 < 1 - β ^ 2 * minkowskiNormSq η (dc2nProj z).2)
    (hf : DifferentiableAt ℝ f (extVDepMap η α β z))
    (hA : DifferentiableAt ℝ (A N) (extVDepMap η α β z)) :
    extBracket (f ∘ extVDepMap η α β)
        (fun z' ↦ extCoordXiAll N z' - A N (extVDepMap η α β z')) z =
      sdsGaugeTransform η α β f A N (extVDepMap η α β z) := by
  have hPhi : DifferentiableAt ℝ (extVDepMap η α β) z :=
    (contDiffAt_extVDepMap η α β z hdom).differentiableAt (by simp)
  have hcompA : (fun z' ↦ A N (extVDepMap η α β z')) = A N ∘ extVDepMap η α β := rfl
  have hdA : DifferentiableAt ℝ (fun z' ↦ A N (extVDepMap η α β z')) z := hA.comp z hPhi
  rw [extBracket_sub_right _ (differentiableAt_extCoordXiAll N z) hdA,
    deformedPartial_vDepGamma_eq_extBracket hη hβ N hdom hf,
    hcompA, extBracket_comp_extVDepMap hη hβ hdom hf hA,
    sdsPhaseBracket_symm hη α β f (A N), sdsGaugeTransform_apply]; ring

/-- Closure of the Poisson gauge algebra (`[\delta_f, \delta_g] = \delta_{\{f,g\}}`):
`\{\delta_f A_{\mathcal{M}}, g\}_{SdS} - \{\delta_g A_{\mathcal{M}}, f\}_{SdS} =
\delta_{\{f,g\}_{SdS}} A_{\mathcal{M}}`. -/
theorem sdsGaugeTransform_comm {η : Matrix ι ι ℝ} (hη : IsMinkowskiMetric η)
    {α β : ℝ} (hβ : β ≠ 0) {f g : PhaseSpace ι → ℝ} (A : Sum ι ι → PhaseSpace ι → ℝ)
    (M : Sum ι ι) {X : PhaseSpace ι}
    (hdom : 0 < 1 + minkowskiNormSq η (β • X.2 + α • X.1))
    (hf : ContDiffAt ℝ 2 f X) (hg : ContDiffAt ℝ 2 g X) (hA : ContDiffAt ℝ 2 (A M) X) :
    sdsPhaseBracket η α β (sdsGaugeTransform η α β f A M) g X -
        sdsPhaseBracket η α β (sdsGaugeTransform η α β g A M) f X =
      sdsGaugeTransform η α β (sdsPhaseBracket η α β f g) A M X := by
  rw [funext (sdsGaugeTransform_apply η α β f A M),
    funext (sdsGaugeTransform_apply η α β g A M),
    sdsPhaseBracket_add_left η α β g
      (differentiableAt_deformedPartial_vDepGamma η α β M hdom hf)
      (differentiableAt_sdsPhaseBracket η α β hA hf),
    sdsPhaseBracket_add_left η α β f
      (differentiableAt_deformedPartial_vDepGamma η α β M hdom hg)
      (differentiableAt_sdsPhaseBracket η α β hA hg)]
  have hdlr := deformedPartial_vDepGamma_sdsPhaseBracket hη hβ M hdom hf hg
  have hjac := sdsPhaseBracket_jacobiAt hη hβ hdom hA hf hg
  have hs1 := sdsPhaseBracket_symm hη α β (deformedPartial (vDepGamma η α β) M g) f X
  have hs2 := sdsPhaseBracket_symm hη α β (sdsPhaseBracket η α β (A M) g) f X
  have hs3 := sdsPhaseBracket_symm hη α β (sdsPhaseBracket η α β (A M) f) g X
  have hs_fgA : sdsPhaseBracket η α β f (sdsPhaseBracket η α β g (A M)) X =
      -sdsPhaseBracket η α β f (sdsPhaseBracket η α β (A M) g) X := by
    have heq := sdsPhaseBracket_congr_of_eventuallyEq η α β (f := f) (f' := f)
      (g := sdsPhaseBracket η α β g (A M)) (g' := fun X' ↦ -sdsPhaseBracket η α β (A M) g X')
      (X := X) Filter.EventuallyEq.rfl (Filter.Eventually.of_forall fun X' ↦
        sdsPhaseBracket_symm hη α β g (A M) X')
    rw [heq, sdsPhaseBracket_neg_right]
  rw [sdsGaugeTransform_apply, hdlr]
  rw [hs_fgA] at hjac
  linarith

/-- Poisson field strength associated with a deformed partial derivative `Γ`
and bracket `br`:
`\mathcal{F}_{\mathcal{M}\mathcal{N}} = \bar\partial_{\mathcal{M}} A_{\mathcal{N}} -
\bar\partial_{\mathcal{N}} A_{\mathcal{M}} + \{A_{\mathcal{M}}, A_{\mathcal{N}}\}`. -/
noncomputable def poissonFieldStrength (Γ : PhaseSpace ι → Matrix (Sum ι ι) (Sum ι ι) ℝ)
    (br : (PhaseSpace ι → ℝ) → (PhaseSpace ι → ℝ) → PhaseSpace ι → ℝ)
    (A : Sum ι ι → PhaseSpace ι → ℝ) (M N : Sum ι ι) (X : PhaseSpace ι) : ℝ :=
  deformedPartial Γ M (A N) X - deformedPartial Γ N (A M) X + br (A M) (A N) X

theorem poissonFieldStrength_def (Γ : PhaseSpace ι → Matrix (Sum ι ι) (Sum ι ι) ℝ)
    (br : (PhaseSpace ι → ℝ) → (PhaseSpace ι → ℝ) → PhaseSpace ι → ℝ)
    (A : Sum ι ι → PhaseSpace ι → ℝ) (M N : Sum ι ι) (X : PhaseSpace ι) :
    poissonFieldStrength Γ br A M N X =
      deformedPartial Γ M (A N) X - deformedPartial Γ N (A M) X + br (A M) (A N) X := by
  rw [poissonFieldStrength]

/-- Snyder-de Sitter Poisson field strength `\mathcal{F}_{\mathcal{M}\mathcal{N}}`. -/
noncomputable def sdsFieldStrength (η : Matrix ι ι ℝ) (α β : ℝ)
    (A : Sum ι ι → PhaseSpace ι → ℝ) (M N : Sum ι ι) (X : PhaseSpace ι) : ℝ :=
  poissonFieldStrength (vDepGamma η α β) (sdsPhaseBracket η α β) A M N X

theorem sdsFieldStrength_def (η : Matrix ι ι ℝ) (α β : ℝ)
    (A : Sum ι ι → PhaseSpace ι → ℝ) (M N : Sum ι ι) (X : PhaseSpace ι) :
    sdsFieldStrength η α β A M N X =
      poissonFieldStrength (vDepGamma η α β) (sdsPhaseBracket η α β) A M N X := by
  rw [sdsFieldStrength]

theorem sdsFieldStrength_apply (η : Matrix ι ι ℝ) (α β : ℝ)
    (A : Sum ι ι → PhaseSpace ι → ℝ) (M N : Sum ι ι) (X : PhaseSpace ι) :
    sdsFieldStrength η α β A M N X =
      deformedPartial (vDepGamma η α β) M (A N) X -
        deformedPartial (vDepGamma η α β) N (A M) X +
        sdsPhaseBracket η α β (A M) (A N) X := by
  rw [sdsFieldStrength_def, poissonFieldStrength_def]

/-- Extended Darboux bracket representation of the Poisson field strength:
`{\xi_{\mathcal{M}} - A_{\mathcal{M}} ∘ extVDepMap, \xi_{\mathcal{N}} -
A_{\mathcal{N}} ∘ extVDepMap}_{ext} = \mathcal{F}_{\mathcal{M}\mathcal{N}}(extVDepMap z)`. -/
theorem sdsFieldStrength_eq_extBracket {η : Matrix ι ι ℝ} (hη : IsMinkowskiMetric η)
    {α β : ℝ} (hβ : β ≠ 0) (A : Sum ι ι → PhaseSpace ι → ℝ) (M N : Sum ι ι)
    (z : ExtPhaseSpace ι) (hdom : 0 < 1 - β ^ 2 * minkowskiNormSq η (dc2nProj z).2)
    (hAM : DifferentiableAt ℝ (A M) (extVDepMap η α β z))
    (hAN : DifferentiableAt ℝ (A N) (extVDepMap η α β z)) :
    extBracket (fun z' ↦ extCoordXiAll M z' - A M (extVDepMap η α β z'))
        (fun z' ↦ extCoordXiAll N z' - A N (extVDepMap η α β z')) z =
      sdsFieldStrength η α β A M N (extVDepMap η α β z) := by
  have hPhi : DifferentiableAt ℝ (extVDepMap η α β) z :=
    (contDiffAt_extVDepMap η α β z hdom).differentiableAt (by simp)
  have hdM : DifferentiableAt ℝ (fun z' ↦ A M (extVDepMap η α β z')) z := hAM.comp z hPhi
  have hdN : DifferentiableAt ℝ (fun z' ↦ A N (extVDepMap η α β z')) z := hAN.comp z hPhi
  rw [extBracket_sub_right _ (differentiableAt_extCoordXiAll N z) hdN,
    extBracket_symm _ (extCoordXiAll N), extBracket_symm _ (fun z' ↦ A N (extVDepMap η α β z')),
    extBracket_sub_right _ (differentiableAt_extCoordXiAll M z) hdM,
    extBracket_sub_right _ (differentiableAt_extCoordXiAll M z) hdM,
    extBracket_extCoordXiAll_extCoordXiAll,
    extBracket_symm (extCoordXiAll N) (fun z' ↦ A M (extVDepMap η α β z'))]
  rw [show (fun z' ↦ A M (extVDepMap η α β z')) = A M ∘ extVDepMap η α β from rfl,
    show (fun z' ↦ A N (extVDepMap η α β z')) = A N ∘ extVDepMap η α β from rfl,
    deformedPartial_vDepGamma_eq_extBracket hη hβ N hdom hAM,
    deformedPartial_vDepGamma_eq_extBracket hη hβ M hdom hAN,
    extBracket_comp_extVDepMap hη hβ hdom hAN hAM,
    sdsPhaseBracket_symm hη α β (A N) (A M), sdsFieldStrength_apply]
  ring

/-- Antisymmetry of the Snyder-de Sitter Poisson field strength
`\mathcal{F}_{\mathcal{M}\mathcal{N}} = -\mathcal{F}_{\mathcal{N}\mathcal{M}}`. -/
theorem sdsFieldStrength_skew {η : Matrix ι ι ℝ} (hη : IsMinkowskiMetric η)
    (α β : ℝ) (A : Sum ι ι → PhaseSpace ι → ℝ) (M N : Sum ι ι) (X : PhaseSpace ι) :
    sdsFieldStrength η α β A M N X = -sdsFieldStrength η α β A N M X := by
  rw [sdsFieldStrength_apply, sdsFieldStrength_apply, sdsPhaseBracket_symm hη α β (A N) (A M)]
  ring

/-- Gauge covariance of the Snyder-de Sitter Poisson field strength under
`\delta_f A_{\mathcal{K}} := sdsGaugeTransform η α β f A K`:
`\bar\partial_{\mathcal{M}}(\delta_f A_{\mathcal{N}}) -
\bar\partial_{\mathcal{N}}(\delta_f A_{\mathcal{M}}) + \{\delta_f A_{\mathcal{M}},
A_{\mathcal{N}}\}_{SdS} + \{A_{\mathcal{M}}, \delta_f A_{\mathcal{N}}\}_{SdS} =
\{\mathcal{F}_{\mathcal{M}\mathcal{N}}, f\}_{SdS}`. -/
theorem sdsFieldStrength_covariant {η : Matrix ι ι ℝ} (hη : IsMinkowskiMetric η)
    {α β : ℝ} (hβ : β ≠ 0) (f : PhaseSpace ι → ℝ) (A : Sum ι ι → PhaseSpace ι → ℝ)
    (M N : Sum ι ι) {X : PhaseSpace ι}
    (hdom : 0 < 1 + minkowskiNormSq η (β • X.2 + α • X.1))
    (hf : ContDiffAt ℝ 2 f X) (hAM : ContDiffAt ℝ 2 (A M) X)
    (hAN : ContDiffAt ℝ 2 (A N) X) :
    deformedPartial (vDepGamma η α β) M (sdsGaugeTransform η α β f A N) X -
        deformedPartial (vDepGamma η α β) N (sdsGaugeTransform η α β f A M) X +
        sdsPhaseBracket η α β (sdsGaugeTransform η α β f A M) (A N) X +
        sdsPhaseBracket η α β (A M) (sdsGaugeTransform η α β f A N) X =
      sdsPhaseBracket η α β (sdsFieldStrength η α β A M N) f X := by
  have hd_Mf := differentiableAt_deformedPartial_vDepGamma η α β M hdom hf
  have hd_Nf := differentiableAt_deformedPartial_vDepGamma η α β N hdom hf
  have hd_MAN := differentiableAt_deformedPartial_vDepGamma η α β M hdom hAN
  have hd_NAM := differentiableAt_deformedPartial_vDepGamma η α β N hdom hAM
  have hd_AMf := differentiableAt_sdsPhaseBracket η α β hAM hf
  have hd_ANf := differentiableAt_sdsPhaseBracket η α β hAN hf
  have hd_AMAN := differentiableAt_sdsPhaseBracket η α β hAM hAN
  rw [funext (sdsGaugeTransform_apply η α β f A M),
    funext (sdsGaugeTransform_apply η α β f A N),
    funext (sdsFieldStrength_apply η α β A M N),
    deformedPartial_add _ M hd_Nf hd_ANf, deformedPartial_add _ N hd_Mf hd_AMf,
    sdsPhaseBracket_add_left η α β (A N) hd_Mf hd_AMf,
    sdsPhaseBracket_add_right η α β (A M) hd_Nf hd_ANf,
    sdsPhaseBracket_add_left η α β f (hd_MAN.fun_sub hd_NAM) hd_AMAN,
    sdsPhaseBracket_sub_left η α β f hd_MAN hd_NAM,
    deformedPartial_vDepGamma_comm hη hβ M N hdom hf,
    deformedPartial_vDepGamma_sdsPhaseBracket hη hβ M hdom hAN hf,
    deformedPartial_vDepGamma_sdsPhaseBracket hη hβ N hdom hAM hf]
  have hjac := sdsPhaseBracket_jacobiAt hη hβ hdom hAM hAN hf
  have hsym_Nf := sdsPhaseBracket_symm hη α β (A N) (deformedPartial (vDepGamma η α β) M f) X
  have hsym_Mf := sdsPhaseBracket_symm hη α β (A M) (deformedPartial (vDepGamma η α β) N f) X
  have hsym_fAM : sdsPhaseBracket η α β (A N) (sdsPhaseBracket η α β f (A M)) X =
      sdsPhaseBracket η α β (sdsPhaseBracket η α β (A M) f) (A N) X := by
    have heq := sdsPhaseBracket_congr_of_eventuallyEq η α β (f := A N) (f' := A N)
      (g := sdsPhaseBracket η α β f (A M)) (g' := fun X' ↦ -sdsPhaseBracket η α β (A M) f X')
      (X := X) Filter.EventuallyEq.rfl
      (Filter.Eventually.of_forall fun X' ↦ sdsPhaseBracket_symm hη α β f (A M) X')
    rw [heq, sdsPhaseBracket_neg_right,
      sdsPhaseBracket_symm hη α β (A N) (sdsPhaseBracket η α β (A M) f) X]; ring
  have hsym_fAMAN := sdsPhaseBracket_symm hη α β f (sdsPhaseBracket η α β (A M) (A N)) X
  linarith

/-- Deformed divergence operator `\bar\partial_{\mathcal{M}} j^{\mathcal{M}}(X) =
\sum_{\mathcal{M}} \bar\partial_{\mathcal{M}} j^{\mathcal{M}}(X)` on `PhaseSpace ι`. -/
noncomputable def deformedDivergence (Γ : PhaseSpace ι → Matrix (Sum ι ι) (Sum ι ι) ℝ)
    (j : Sum ι ι → PhaseSpace ι → ℝ) (X : PhaseSpace ι) : ℝ :=
  ∑ M : Sum ι ι, deformedPartial Γ M (j M) X

theorem deformedDivergence_def (Γ : PhaseSpace ι → Matrix (Sum ι ι) (Sum ι ι) ℝ)
    (j : Sum ι ι → PhaseSpace ι → ℝ) (X : PhaseSpace ι) :
    deformedDivergence Γ j X = ∑ M : Sum ι ι, deformedPartial Γ M (j M) X := by
  rw [deformedDivergence]

/-- Identical conservation `\bar\partial_{\mathcal{M}} j^{\mathcal{M}}(X) = 0` for any current
`j^{\mathcal{M}} = \sum_{\mathcal{N}} \bar\partial_{\mathcal{N}} K^{\mathcal{M}\mathcal{N}}`
generated by an antisymmetric `C^2` potential `K^{\mathcal{M}\mathcal{N}} =
-K^{\mathcal{N}\mathcal{M}}` on `{X | 0 < 1 + (\beta p + \alpha x)^2}` when `β ≠ 0` and
`IsMinkowskiMetric η`. -/
theorem deformedDivergence_vDepGamma_skew_potentials {η : Matrix ι ι ℝ}
    (hη : IsMinkowskiMetric η) {α β : ℝ} (hβ : β ≠ 0)
    (K : Sum ι ι → Sum ι ι → PhaseSpace ι → ℝ) (j : Sum ι ι → PhaseSpace ι → ℝ)
    {X : PhaseSpace ι} (hdom : 0 < 1 + minkowskiNormSq η (β • X.2 + α • X.1))
    (hK_skew : ∀ M N X', K M N X' = -K N M X')
    (hK_diff : ∀ M N, ContDiffAt ℝ 2 (K M N) X)
    (hj : ∀ M X', j M X' = ∑ N : Sum ι ι, deformedPartial (vDepGamma η α β) N (K M N) X') :
    deformedDivergence (vDepGamma η α β) j X = 0 := by
  let T : Sum ι ι → Sum ι ι → ℝ := fun M N ↦
    deformedPartial (vDepGamma η α β) M (deformedPartial (vDepGamma η α β) N (K M N)) X
  have hexp : deformedDivergence (vDepGamma η α β) j X = ∑ M : Sum ι ι, ∑ N : Sum ι ι, T M N := by
    rw [deformedDivergence_def]
    refine Finset.sum_congr rfl fun M _ ↦ ?_
    rw [show j M = fun X' ↦ ∑ N, deformedPartial (vDepGamma η α β) N (K M N) X' from funext (hj M),
      deformedPartial_finset_sum]
    exact fun N _ ↦ differentiableAt_deformedPartial_vDepGamma η α β N hdom (hK_diff M N)
  have hT_skew : ∀ M N, T N M = -T M N := fun M N ↦ by
    have hd_neg : deformedPartial (vDepGamma η α β) M (K N M) =
        fun X' ↦ -deformedPartial (vDepGamma η α β) M (K M N) X' := by
      funext X'
      rw [show K N M = fun Y ↦ -K M N Y from funext (hK_skew N M), deformedPartial_neg]
    dsimp only [T]
    rw [hd_neg, deformedPartial_neg, deformedPartial_vDepGamma_comm hη hβ N M hdom (hK_diff M N)]
  have hdouble : 2 * (∑ M : Sum ι ι, ∑ N : Sum ι ι, T M N) = 0 := by
    calc 2 * (∑ M, ∑ N, T M N)
        = (∑ M, ∑ N, T M N) + (∑ M, ∑ N, T M N) := by ring
      _ = (∑ M, ∑ N, T M N) + (∑ M, ∑ N, T N M) := by congr 1; exact Finset.sum_comm
      _ = ∑ M, ∑ N, (T M N + T N M) := by simp only [← Finset.sum_add_distrib]
      _ = 0 := Finset.sum_eq_zero fun M _ ↦ Finset.sum_eq_zero fun N _ ↦ by
            rw [hT_skew M N, add_neg_cancel]
  rw [hexp]; linarith

end PoissonGaugeTheory

end Papers.arxiv_2509_09568
end

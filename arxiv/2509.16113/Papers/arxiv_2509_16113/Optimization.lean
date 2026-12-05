module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dinh Van Tiep, Duong Thi Viet An, Nguyen
   Thi Ngoc Oanh, Nguyen Thanh Son, "A generalized canonical metric for optimization on the
   indefinite Stiefel manifold", arXiv:2509.16113, https://arxiv.org/abs/2509.16113, DOI:
   https://doi.org/10.1007/s10957-026-02947-x. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Geometry.Riemannian.IndefiniteStiefel
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Geometry.Manifold.ContMDiff.Defs
public import Mathlib.Geometry.Manifold.MFDeriv.Defs
public import Mathlib.Geometry.Manifold.VectorBundle.Tangent
public import Papers.arxiv_2509_16113.GeneralizedCanonicalMetric
public import Papers.arxiv_2509_16113.Preliminaries
public import Papers.arxiv_2509_16113.Retraction
public import TauCeti.Geometry.Manifold.Riemannian.Gradient.Basic
public import TauCeti.Geometry.Manifold.Riemannian.WithMetric.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.Constructions
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.MFDeriv.Basic
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import TauCeti.Analysis.Matrix.Frobenius
import TauCeti.Geometry.Manifold.ContMDiff.Prod
import TauCeti.Geometry.Manifold.MFDeriv.ModelChart
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# Riemannian Gradient Optimization on $\mathrm{iSt}_{A, J}(k, n)$

Formalization of Algorithm 1 and the line-search /
stationarity foundations of Section 6 (`\label{sec:NumerExam}`, lines 1054–1109) of Dinh Van Tiep,
Duong Thi Viet An, Nguyen Thi Ngoc Oanh, and Nguyen Thanh Son, *A generalized canonical metric for
optimization on the indefinite Stiefel manifold* (`arXiv:2509.16113`), under standard Lean axioms.

We formalize Algorithm 1 on `IndefiniteStiefel.IndefiniteStiefelManifold A J` for any Riemannian
metric `g` and retraction `R` satisfying `IsManifoldRetraction R`, including the alternating
Barzilai–Borwein trial step size (`abbStepSize`), termination of the nonmonotone Zhang–Hager /
Armijo line search (`\eqref{eq:nonmonotone_cond}`), sequence invariants (`one_le_rgdQ`,
`apply_rgdIterate_le_rgdC`, `rgdC_succ_le`, `armijo_step_le_rgdC_sub`) for all $\alpha \in [0, 1]$,
continuity of the squared Riemannian gradient norm, and first-order stationarity at limits of
convergent subsequences whose backtracking step sizes vanish. Global accumulation-point
stationarity (`\cite[Thm. 5.7]{GSAS21}`) and the Section 6 model optimization problems are proved
in `Papers.arxiv_2509_16113.NumericalExamples`.

## Main declarations

* Intrinsic & ambient gradients: `manifoldGrad`, `manifoldGradOnBase`, `ambientGrad`,
  `mvfderiv_apply_neg_manifoldGradOnBase`, `inner_manifoldGrad_neg`,
  `manifoldGrad_eq_zero_iff_mvfderiv`, `manifoldGradOnBase_eq_zero_iff`, `ambientGrad_eq_zero_iff`.
* Alternating Barzilai–Borwein step size: `abbStepSize`, `abbStepSize_zero`, `abbStepSize_odd`,
  `abbStepSize_even`, `le_abbStepSize`, `abbStepSize_le`, `abbStepSize_pos`.
* Backtracking & Algorithm 1 state sequence: `exists_armijoStep`, `armijoStepIdx`,
  `armijoStepSize`, `armijoStepSize_spec`, `armijoStepIdx_lt_fail`, `RGDState`, `rgdInitState`,
  `rgdStep`, `rgdState`, `rgdIterate`, `rgdQ`, `rgdC`, `rgdTrialStep`, `rgdStepIdx`,
  `rgdStepSize`, `one_le_rgdQ`, `apply_rgdIterate_le_rgdC`, `apply_rgdIterate_succ_le_armijo`,
  `armijo_step_le_rgdC_sub`, `rgdC_succ_le`, `rgdC_antitone`.
* Continuity & step-vanishing stationarity: `continuous_norm_manifoldGrad_sq`,
  `manifoldGrad_eq_zero_of_subseq_step_tendsto_zero`.

## Source correspondence

* `JOTA_2026_iSt_Canon_Metric.tex`, Section 6
  (`\label{sec:NumerExam}`, lines 1054–1109).

## Formalization Notes

None.
-/

@[expose] public section

open Bundle Filter Function Manifold Set Topology
open scoped ContDiff InnerProductSpace Manifold Matrix Matrix.Norms.Frobenius

attribute [local instance] IndefiniteStiefel.frobeniusTopologicalSpace

noncomputable section

namespace Papers.arxiv_2509_16113

/-! ### 1. Algorithm 1: Gradients, ABB Step Size, Backtracking, and Invariants -/

section Algorithm1

section GradientDefinitions

variable {n k : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {J : Matrix (Fin k) (Fin k) ℝ}
  [Fact A.IsSymm] [Fact J.IsSymm] [Fact (J * J = 1)] {m : ℕ∞ω}

/-- Intrinsic Riemannian gradient of `f : IndefiniteStiefelManifold A J → ℝ` at `X`, lying in the
tangent space at `TauCeti.WithMetric.toWithMetric g X` equipped with the metric `g`. -/
def manifoldGrad
    (g : ContMDiffRiemannianMetric 𝓘(ℝ, Fin (n * k - k * (k + 1) / 2) → ℝ) m
      (Fin (n * k - k * (k + 1) / 2) → ℝ)
      (fun X : IndefiniteStiefel.IndefiniteStiefelManifold A J ↦
        TangentSpace 𝓘(ℝ, Fin (n * k - k * (k + 1) / 2) → ℝ) X))
    (f : IndefiniteStiefel.IndefiniteStiefelManifold A J → ℝ)
    (X : IndefiniteStiefel.IndefiniteStiefelManifold A J) :
    TangentSpace 𝓘(ℝ, Fin (n * k - k * (k + 1) / 2) → ℝ)
      (TauCeti.WithMetric.toWithMetric g X) :=
  TauCeti.Manifold.mgradient 𝓘(ℝ, Fin (n * k - k * (k + 1) / 2) → ℝ)
    (f ∘ TauCeti.WithMetric.ofWithMetric) (TauCeti.WithMetric.toWithMetric g X)

/-- Definitional expansion of `manifoldGrad`. -/
theorem manifoldGrad_def
    (g : ContMDiffRiemannianMetric 𝓘(ℝ, Fin (n * k - k * (k + 1) / 2) → ℝ) m
      (Fin (n * k - k * (k + 1) / 2) → ℝ)
      (fun X : IndefiniteStiefel.IndefiniteStiefelManifold A J ↦
        TangentSpace 𝓘(ℝ, Fin (n * k - k * (k + 1) / 2) → ℝ) X))
    (f : IndefiniteStiefel.IndefiniteStiefelManifold A J → ℝ)
    (X : IndefiniteStiefel.IndefiniteStiefelManifold A J) :
    manifoldGrad g f X =
      TauCeti.Manifold.mgradient 𝓘(ℝ, Fin (n * k - k * (k + 1) / 2) → ℝ)
        (f ∘ TauCeti.WithMetric.ofWithMetric) (TauCeti.WithMetric.toWithMetric g X) :=
  rfl

/-- Intrinsic Riemannian gradient transported to `TangentSpace I X` on the base manifold. -/
def manifoldGradOnBase
    (g : ContMDiffRiemannianMetric 𝓘(ℝ, Fin (n * k - k * (k + 1) / 2) → ℝ) m
      (Fin (n * k - k * (k + 1) / 2) → ℝ)
      (fun X : IndefiniteStiefel.IndefiniteStiefelManifold A J ↦
        TangentSpace 𝓘(ℝ, Fin (n * k - k * (k + 1) / 2) → ℝ) X))
    (f : IndefiniteStiefel.IndefiniteStiefelManifold A J → ℝ)
    (X : IndefiniteStiefel.IndefiniteStiefelManifold A J) :
    TangentSpace 𝓘(ℝ, Fin (n * k - k * (k + 1) / 2) → ℝ) X :=
  mfderiv 𝓘(ℝ, Fin (n * k - k * (k + 1) / 2) → ℝ)
    𝓘(ℝ, Fin (n * k - k * (k + 1) / 2) → ℝ) TauCeti.WithMetric.ofWithMetric
    (TauCeti.WithMetric.toWithMetric g X) (manifoldGrad g f X)

/-- Definitional expansion of `manifoldGradOnBase`. -/
theorem manifoldGradOnBase_def
    (g : ContMDiffRiemannianMetric 𝓘(ℝ, Fin (n * k - k * (k + 1) / 2) → ℝ) m
      (Fin (n * k - k * (k + 1) / 2) → ℝ)
      (fun X : IndefiniteStiefel.IndefiniteStiefelManifold A J ↦
        TangentSpace 𝓘(ℝ, Fin (n * k - k * (k + 1) / 2) → ℝ) X))
    (f : IndefiniteStiefel.IndefiniteStiefelManifold A J → ℝ)
    (X : IndefiniteStiefel.IndefiniteStiefelManifold A J) :
    manifoldGradOnBase g f X =
      mfderiv 𝓘(ℝ, Fin (n * k - k * (k + 1) / 2) → ℝ)
        𝓘(ℝ, Fin (n * k - k * (k + 1) / 2) → ℝ) TauCeti.WithMetric.ofWithMetric
        (TauCeti.WithMetric.toWithMetric g X) (manifoldGrad g f X) :=
  rfl

/-- Ambient matrix representation of the Riemannian gradient of `f` at `X`. -/
def ambientGrad
    (g : ContMDiffRiemannianMetric 𝓘(ℝ, Fin (n * k - k * (k + 1) / 2) → ℝ) m
      (Fin (n * k - k * (k + 1) / 2) → ℝ)
      (fun X : IndefiniteStiefel.IndefiniteStiefelManifold A J ↦
        TangentSpace 𝓘(ℝ, Fin (n * k - k * (k + 1) / 2) → ℝ) X))
    (f : IndefiniteStiefel.IndefiniteStiefelManifold A J → ℝ)
    (X : IndefiniteStiefel.IndefiniteStiefelManifold A J) :
    Matrix (Fin n) (Fin k) ℝ :=
  mvfderiv 𝓘(ℝ, Fin (n * k - k * (k + 1) / 2) → ℝ)
    (Subtype.val ∘ TauCeti.WithMetric.ofWithMetric)
    (TauCeti.WithMetric.toWithMetric g X) (manifoldGrad g f X)

/-- Definitional expansion of `ambientGrad`. -/
theorem ambientGrad_def
    (g : ContMDiffRiemannianMetric 𝓘(ℝ, Fin (n * k - k * (k + 1) / 2) → ℝ) m
      (Fin (n * k - k * (k + 1) / 2) → ℝ)
      (fun X : IndefiniteStiefel.IndefiniteStiefelManifold A J ↦
        TangentSpace 𝓘(ℝ, Fin (n * k - k * (k + 1) / 2) → ℝ) X))
    (f : IndefiniteStiefel.IndefiniteStiefelManifold A J → ℝ)
    (X : IndefiniteStiefel.IndefiniteStiefelManifold A J) :
    ambientGrad g f X =
      mvfderiv 𝓘(ℝ, Fin (n * k - k * (k + 1) / 2) → ℝ)
        (Subtype.val ∘ TauCeti.WithMetric.ofWithMetric)
        (TauCeti.WithMetric.toWithMetric g X) (manifoldGrad g f X) :=
  rfl

theorem ambientGrad_eq_mvfderiv_base
    (g : ContMDiffRiemannianMetric 𝓘(ℝ, Fin (n * k - k * (k + 1) / 2) → ℝ) m
      (Fin (n * k - k * (k + 1) / 2) → ℝ)
      (fun X : IndefiniteStiefel.IndefiniteStiefelManifold A J ↦
        TangentSpace 𝓘(ℝ, Fin (n * k - k * (k + 1) / 2) → ℝ) X))
    (f : IndefiniteStiefel.IndefiniteStiefelManifold A J → ℝ)
    (X : IndefiniteStiefel.IndefiniteStiefelManifold A J) :
    ambientGrad g f X =
      mvfderiv 𝓘(ℝ, Fin (n * k - k * (k + 1) / 2) → ℝ)
        (Subtype.val : IndefiniteStiefel.IndefiniteStiefelManifold A J → Matrix (Fin n) (Fin k) ℝ)
        X (manifoldGradOnBase g f X) :=
  TauCeti.WithMetric.mvfderiv_comp_ofWithMetric_apply Subtype.val
    (TauCeti.WithMetric.toWithMetric g X) (manifoldGrad g f X)

theorem mvfderiv_apply_neg_manifoldGradOnBase
    (g : ContMDiffRiemannianMetric 𝓘(ℝ, Fin (n * k - k * (k + 1) / 2) → ℝ) m
      (Fin (n * k - k * (k + 1) / 2) → ℝ)
      (fun X : IndefiniteStiefel.IndefiniteStiefelManifold A J ↦
        TangentSpace 𝓘(ℝ, Fin (n * k - k * (k + 1) / 2) → ℝ) X))
    (f : IndefiniteStiefel.IndefiniteStiefelManifold A J → ℝ)
    (X : IndefiniteStiefel.IndefiniteStiefelManifold A J) :
    mvfderiv 𝓘(ℝ, Fin (n * k - k * (k + 1) / 2) → ℝ) f X (-manifoldGradOnBase g f X) =
      -‖manifoldGrad g f X‖ ^ 2 := by
  let I := 𝓘(ℝ, Fin (n * k - k * (k + 1) / 2) → ℝ)
  have hneg : -manifoldGradOnBase g f X =
      mfderiv I I TauCeti.WithMetric.ofWithMetric (TauCeti.WithMetric.toWithMetric g X)
        (-manifoldGrad g f X) := by
    rw [manifoldGradOnBase_def, map_neg]
  rw [hneg, ← TauCeti.WithMetric.mvfderiv_comp_ofWithMetric_apply f
    (TauCeti.WithMetric.toWithMetric g X) (-manifoldGrad g f X), manifoldGrad_def,
    ← TauCeti.Manifold.inner_mgradient, inner_neg_right, real_inner_self_eq_norm_sq]

theorem inner_manifoldGrad_neg
    (g : ContMDiffRiemannianMetric 𝓘(ℝ, Fin (n * k - k * (k + 1) / 2) → ℝ) m
      (Fin (n * k - k * (k + 1) / 2) → ℝ)
      (fun X : IndefiniteStiefel.IndefiniteStiefelManifold A J ↦
        TangentSpace 𝓘(ℝ, Fin (n * k - k * (k + 1) / 2) → ℝ) X))
    (f : IndefiniteStiefel.IndefiniteStiefelManifold A J → ℝ)
    (X : IndefiniteStiefel.IndefiniteStiefelManifold A J) :
    g.inner X (manifoldGradOnBase g f X) (-manifoldGradOnBase g f X) =
      -‖manifoldGrad g f X‖ ^ 2 := by
  rw [manifoldGradOnBase_def, ← map_neg, ← TauCeti.WithMetric.inner_def,
    inner_neg_right, real_inner_self_eq_norm_sq]

theorem manifoldGrad_eq_zero_iff_mvfderiv
    (g : ContMDiffRiemannianMetric 𝓘(ℝ, Fin (n * k - k * (k + 1) / 2) → ℝ) m
      (Fin (n * k - k * (k + 1) / 2) → ℝ)
      (fun X : IndefiniteStiefel.IndefiniteStiefelManifold A J ↦
        TangentSpace 𝓘(ℝ, Fin (n * k - k * (k + 1) / 2) → ℝ) X))
    (f : IndefiniteStiefel.IndefiniteStiefelManifold A J → ℝ)
    (X : IndefiniteStiefel.IndefiniteStiefelManifold A J) :
    manifoldGrad g f X = 0 ↔
      mvfderiv 𝓘(ℝ, Fin (n * k - k * (k + 1) / 2) → ℝ) f X = 0 := by
  rw [manifoldGrad_def, TauCeti.Manifold.mgradient_eq_zero_iff]
  refine ⟨fun h ↦ ContinuousLinearMap.ext fun v ↦ ?_, fun h ↦ ContinuousLinearMap.ext fun v ↦ ?_⟩
  · have h1 := TauCeti.WithMetric.mvfderiv_comp_ofWithMetric_apply f
      (TauCeti.WithMetric.toWithMetric g X)
      (mfderiv 𝓘(ℝ, Fin (n * k - k * (k + 1) / 2) → ℝ)
        𝓘(ℝ, Fin (n * k - k * (k + 1) / 2) → ℝ) (TauCeti.WithMetric.toWithMetric g) X v)
    rw [TauCeti.WithMetric.mfderiv_ofWithMetric_mfderiv_toWithMetric] at h1
    simp [← h1, h]
  · simp [TauCeti.WithMetric.mvfderiv_comp_ofWithMetric_apply f
      (TauCeti.WithMetric.toWithMetric g X) v, h]

theorem manifoldGradOnBase_eq_zero_iff
    (g : ContMDiffRiemannianMetric 𝓘(ℝ, Fin (n * k - k * (k + 1) / 2) → ℝ) m
      (Fin (n * k - k * (k + 1) / 2) → ℝ)
      (fun X : IndefiniteStiefel.IndefiniteStiefelManifold A J ↦
        TangentSpace 𝓘(ℝ, Fin (n * k - k * (k + 1) / 2) → ℝ) X))
    (f : IndefiniteStiefel.IndefiniteStiefelManifold A J → ℝ)
    (X : IndefiniteStiefel.IndefiniteStiefelManifold A J) :
    manifoldGradOnBase g f X = 0 ↔ manifoldGrad g f X = 0 := by
  rw [manifoldGradOnBase_def, TauCeti.WithMetric.mfderiv_ofWithMetric_apply]
  exact Iff.rfl

theorem ambientGrad_eq_zero_iff
    (g : ContMDiffRiemannianMetric 𝓘(ℝ, Fin (n * k - k * (k + 1) / 2) → ℝ) m
      (Fin (n * k - k * (k + 1) / 2) → ℝ)
      (fun X : IndefiniteStiefel.IndefiniteStiefelManifold A J ↦
        TangentSpace 𝓘(ℝ, Fin (n * k - k * (k + 1) / 2) → ℝ) X))
    (f : IndefiniteStiefel.IndefiniteStiefelManifold A J → ℝ)
    (X : IndefiniteStiefel.IndefiniteStiefelManifold A J) :
    ambientGrad g f X = 0 ↔ manifoldGrad g f X = 0 := by
  rw [ambientGrad_eq_mvfderiv_base, ← manifoldGradOnBase_eq_zero_iff g f X]
  have hι := IndefiniteStiefel.isSmoothEmbedding_coe_indefiniteStiefelManifold
    (n := n) (k := k) (Fact.out : A.IsSymm) (Fact.out : J.IsSymm) (Fact.out : J * J = 1)
  constructor
  · intro h0
    refine hι.isImmersion.mfderiv_injective (by simp) X ?_
    rw [ContinuousLinearMap.map_zero, ← mvfderiv_apply_eq_mfderiv_apply]
    exact h0
  · intro h0
    rw [h0, ContinuousLinearMap.map_zero]

end GradientDefinitions

section ABBStep
/-- Alternating Barzilai–Borwein trial step size `\gamma_j`, clipped to `[\gamma_{\min},
\gamma_{\max}]`. Zero denominators in the raw odd/even ratios are guarded by `\gamma_{\max}`. -/
def abbStepSize {n k : ℕ} (j : ℕ) (γ₀ γ_min γ_max : ℝ)
    (X_prev X_curr Z_prev Z_curr : Matrix (Fin n) (Fin k) ℝ) : ℝ :=
  let raw :=
    if j = 0 then γ₀
    else
      let W := X_curr - X_prev
      let Y := Z_curr - Z_prev
      let trWY := |(Wᵀ * Y).trace|
      if j % 2 = 1 then
        if trWY = 0 then γ_max else ‖W‖ ^ 2 / trWY
      else
        let normY2 := ‖Y‖ ^ 2
        if normY2 = 0 then γ_max else trWY / normY2
  max γ_min (min raw γ_max)

/-- Definitional expansion of `abbStepSize`. -/
theorem abbStepSize_def {n k : ℕ} (j : ℕ) (γ₀ γ_min γ_max : ℝ)
    (X_prev X_curr Z_prev Z_curr : Matrix (Fin n) (Fin k) ℝ) :
    abbStepSize j γ₀ γ_min γ_max X_prev X_curr Z_prev Z_curr =
      max γ_min (min (if j = 0 then γ₀ else
        let W := X_curr - X_prev
        let Y := Z_curr - Z_prev
        let trWY := |(Wᵀ * Y).trace|
        if j % 2 = 1 then
          if trWY = 0 then γ_max else ‖W‖ ^ 2 / trWY
        else
          let normY2 := ‖Y‖ ^ 2
          if normY2 = 0 then γ_max else trWY / normY2) γ_max) := rfl

@[simp, grind =] theorem abbStepSize_zero {n k : ℕ} (γ₀ γ_min γ_max : ℝ)
    (X_prev X_curr Z_prev Z_curr : Matrix (Fin n) (Fin k) ℝ) :
    abbStepSize 0 γ₀ γ_min γ_max X_prev X_curr Z_prev Z_curr =
      max γ_min (min γ₀ γ_max) := by
  simp [abbStepSize_def]

theorem abbStepSize_odd {n k : ℕ} {j : ℕ} (hj : Odd j) (γ₀ γ_min γ_max : ℝ)
    (X_prev X_curr Z_prev Z_curr : Matrix (Fin n) (Fin k) ℝ) :
    let W := X_curr - X_prev
    let Y := Z_curr - Z_prev
    let trWY := |(Wᵀ * Y).trace|
    abbStepSize j γ₀ γ_min γ_max X_prev X_curr Z_prev Z_curr =
      max γ_min (min (if trWY = 0 then γ_max else ‖W‖ ^ 2 / trWY) γ_max) := by
  have hj0 : j ≠ 0 := by rintro rfl; exact (Nat.not_odd_zero hj)
  have hmod : j % 2 = 1 := Nat.odd_iff.mp hj
  simp [abbStepSize_def, hj0, hmod]

theorem abbStepSize_even {n k : ℕ} {j : ℕ} (hj_ne : j ≠ 0) (hj : Even j) (γ₀ γ_min γ_max : ℝ)
    (X_prev X_curr Z_prev Z_curr : Matrix (Fin n) (Fin k) ℝ) :
    let W := X_curr - X_prev
    let Y := Z_curr - Z_prev
    let trWY := |(Wᵀ * Y).trace|
    let normY2 := ‖Y‖ ^ 2
    abbStepSize j γ₀ γ_min γ_max X_prev X_curr Z_prev Z_curr =
      max γ_min (min (if normY2 = 0 then γ_max else trWY / normY2) γ_max) := by
  have hmod : j % 2 ≠ 1 := by rw [Nat.even_iff.mp hj]; decide
  simp [abbStepSize_def, hj_ne, hmod]

theorem le_abbStepSize {n k : ℕ} (j : ℕ) (γ₀ γ_min γ_max : ℝ)
    (X_prev X_curr Z_prev Z_curr : Matrix (Fin n) (Fin k) ℝ) :
    γ_min ≤ abbStepSize j γ₀ γ_min γ_max X_prev X_curr Z_prev Z_curr := le_max_left _ _

theorem abbStepSize_le {n k : ℕ} (j : ℕ) (γ₀ : ℝ) {γ_min γ_max : ℝ} (hγ : γ_min ≤ γ_max)
    (X_prev X_curr Z_prev Z_curr : Matrix (Fin n) (Fin k) ℝ) :
    abbStepSize j γ₀ γ_min γ_max X_prev X_curr Z_prev Z_curr ≤ γ_max :=
  max_le hγ (min_le_right _ _)

theorem abbStepSize_pos {n k : ℕ} (j : ℕ) (γ₀ : ℝ) {γ_min : ℝ} (hγ : 0 < γ_min) (γ_max : ℝ)
    (X_prev X_curr Z_prev Z_curr : Matrix (Fin n) (Fin k) ℝ) :
    0 < abbStepSize j γ₀ γ_min γ_max X_prev X_curr Z_prev Z_curr :=
  lt_of_lt_of_le hγ (le_abbStepSize j γ₀ γ_min γ_max X_prev X_curr Z_prev Z_curr)
end ABBStep

section BacktrackingAndSequence
variable {n k : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {J : Matrix (Fin k) (Fin k) ℝ}
  [Fact A.IsSymm] [Fact J.IsSymm] [Fact (J * J = 1)] {m : ℕ∞ω}

private lemma hasDerivAt_retraction_cost
    (g : ContMDiffRiemannianMetric 𝓘(ℝ, Fin (n * k - k * (k + 1) / 2) → ℝ) m
      (Fin (n * k - k * (k + 1) / 2) → ℝ)
      (fun X : IndefiniteStiefel.IndefiniteStiefelManifold A J ↦
        TangentSpace 𝓘(ℝ, Fin (n * k - k * (k + 1) / 2) → ℝ) X))
    {R : TangentBundle 𝓘(ℝ, Fin (n * k - k * (k + 1) / 2) → ℝ)
        (IndefiniteStiefel.IndefiniteStiefelManifold A J) →
      IndefiniteStiefel.IndefiniteStiefelManifold A J}
    (hR : IsManifoldRetraction R)
    {f : IndefiniteStiefel.IndefiniteStiefelManifold A J → ℝ}
    (hf : ContMDiff 𝓘(ℝ, Fin (n * k - k * (k + 1) / 2) → ℝ) 𝓘(ℝ) 1 f)
    (X : IndefiniteStiefel.IndefiniteStiefelManifold A J) :
    HasDerivAt (fun t : ℝ ↦ f (R ⟨X, t • (-manifoldGradOnBase g f X)⟩))
      (-‖manifoldGrad g f X‖ ^ 2) 0 := by
  let I := 𝓘(ℝ, Fin (n * k - k * (k + 1) / 2) → ℝ)
  have hR_mf := hR.hasMFDerivAt X (-manifoldGradOnBase g f X)
  have hRX0 : R ⟨X, (0 : ℝ) • (-manifoldGradOnBase g f X)⟩ = X := by
    rw [zero_smul, hR.zero X]
  have hf_md : MDifferentiableAt I 𝓘(ℝ) f (R ⟨X, (0 : ℝ) • (-manifoldGradOnBase g f X)⟩) :=
    (hf _).mdifferentiableAt (by simp)
  have hcomp := (hf_md.hasMFDerivAt).comp (0 : ℝ) hR_mf
  have hfderiv : HasFDerivAt (fun t : ℝ ↦ f (R ⟨X, t • (-manifoldGradOnBase g f X)⟩))
      ((mvfderiv I f X).comp
        ((ContinuousLinearMap.id ℝ ℝ).smulRight (-manifoldGradOnBase g f X))) 0 := by
    rw [hRX0] at hcomp
    exact hasMFDerivAt_iff_hasFDerivAt.mp hcomp
  rw [hasDerivAt_iff_hasFDerivAt]
  refine hfderiv.congr_fderiv (ContinuousLinearMap.ext_ring ?_)
  change (mvfderiv I f X) (((ContinuousLinearMap.id ℝ ℝ).smulRight
    (-manifoldGradOnBase g f X)) 1) = (1 : ℝ) • (-‖manifoldGrad g f X‖ ^ 2)
  rw [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply, one_smul, one_smul,
    mvfderiv_apply_neg_manifoldGradOnBase]

/-- Termination of the Zhang–Hager nonmonotone Armijo backtracking line search
(`\eqref{eq:nonmonotone_cond}`). -/
theorem exists_armijoStep
    (g : ContMDiffRiemannianMetric 𝓘(ℝ, Fin (n * k - k * (k + 1) / 2) → ℝ) m
      (Fin (n * k - k * (k + 1) / 2) → ℝ)
      (fun X : IndefiniteStiefel.IndefiniteStiefelManifold A J ↦
        TangentSpace 𝓘(ℝ, Fin (n * k - k * (k + 1) / 2) → ℝ) X))
    {R : TangentBundle 𝓘(ℝ, Fin (n * k - k * (k + 1) / 2) → ℝ)
        (IndefiniteStiefel.IndefiniteStiefelManifold A J) →
      IndefiniteStiefel.IndefiniteStiefelManifold A J}
    (hR : IsManifoldRetraction R)
    {f : IndefiniteStiefel.IndefiniteStiefelManifold A J → ℝ}
    (hf : ContMDiff 𝓘(ℝ, Fin (n * k - k * (k + 1) / 2) → ℝ) 𝓘(ℝ) 1 f)
    {X : IndefiniteStiefel.IndefiniteStiefelManifold A J} {c γ β δ : ℝ}
    (hγ : 0 < γ) (hβ : β < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hfc : f X ≤ c) :
    ∃ ℓ : ℕ,
      f (R ⟨X, (γ * δ ^ ℓ) • (-manifoldGradOnBase g f X)⟩) ≤
        c - β * (γ * δ ^ ℓ) * ‖manifoldGrad g f X‖ ^ 2 := by
  by_cases hv : manifoldGrad g f X = 0
  · refine ⟨0, ?_⟩
    have hv_base : manifoldGradOnBase g f X = 0 := (manifoldGradOnBase_eq_zero_iff g f X).mpr hv
    rw [hv, hv_base, neg_zero, smul_zero, hR.zero X, norm_zero, sq, mul_zero, mul_zero,
      sub_zero]
    exact hfc
  · have hnorm_pos : 0 < ‖manifoldGrad g f X‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv)
    let φ : ℝ → ℝ := fun t ↦ f (R ⟨X, t • (-manifoldGradOnBase g f X)⟩)
    have hφ0 : φ 0 = f X := by simp [φ, hR.zero X]
    have hderiv : HasDerivAt φ (-‖manifoldGrad g f X‖ ^ 2) 0 :=
      hasDerivAt_retraction_cost g hR hf X
    have htend_slope : Tendsto (fun t : ℝ ↦ t⁻¹ * (φ t - φ 0)) (𝓝[≠] 0)
        (𝓝 (-‖manifoldGrad g f X‖ ^ 2)) := by
      simpa [slope_def_field, div_eq_inv_mul] using hderiv.tendsto_slope_zero
    have htend_t : Tendsto (fun ℓ : ℕ ↦ γ * δ ^ ℓ) atTop (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
        (Eventually.of_forall fun ℓ ↦ (mul_pos hγ (pow_pos hδ0 ℓ)).ne')
      simpa using tendsto_const_nhds.mul
        (tendsto_pow_atTop_nhds_zero_of_lt_one hδ0.le hδ1)
    have hlt : -‖manifoldGrad g f X‖ ^ 2 < -β * ‖manifoldGrad g f X‖ ^ 2 := by nlinarith
    have hev : ∀ᶠ ℓ : ℕ in atTop,
        (γ * δ ^ ℓ)⁻¹ * (φ (γ * δ ^ ℓ) - φ 0) < -β * ‖manifoldGrad g f X‖ ^ 2 :=
      (htend_slope.comp htend_t).eventually (Iio_mem_nhds hlt)
    obtain ⟨ℓ, hℓ⟩ := hev.exists
    refine ⟨ℓ, ?_⟩
    have ht_pos : 0 < γ * δ ^ ℓ := mul_pos hγ (pow_pos hδ0 ℓ)
    have hdiff : φ (γ * δ ^ ℓ) - φ 0 < -β * (γ * δ ^ ℓ) * ‖manifoldGrad g f X‖ ^ 2 := by
      have hm := mul_lt_mul_of_pos_left hℓ ht_pos
      rw [← mul_assoc, mul_inv_cancel₀ ht_pos.ne', one_mul] at hm
      linarith
    linarith [hφ0, hfc]

/-- Smallest backtracking exponent `\ell \ge 0` satisfying `\eqref{eq:nonmonotone_cond}` (defaulting
to `0` when the search predicate is unsatisfied). -/
def armijoStepIdx
    (g : ContMDiffRiemannianMetric 𝓘(ℝ, Fin (n * k - k * (k + 1) / 2) → ℝ) m
      (Fin (n * k - k * (k + 1) / 2) → ℝ)
      (fun X : IndefiniteStiefel.IndefiniteStiefelManifold A J ↦
        TangentSpace 𝓘(ℝ, Fin (n * k - k * (k + 1) / 2) → ℝ) X))
    (R : TangentBundle 𝓘(ℝ, Fin (n * k - k * (k + 1) / 2) → ℝ)
        (IndefiniteStiefel.IndefiniteStiefelManifold A J) →
      IndefiniteStiefel.IndefiniteStiefelManifold A J)
    (f : IndefiniteStiefel.IndefiniteStiefelManifold A J → ℝ)
    (X : IndefiniteStiefel.IndefiniteStiefelManifold A J) (c γ β δ : ℝ) : ℕ := by
  classical
  exact if h : ∃ ℓ : ℕ,
      f (R ⟨X, (γ * δ ^ ℓ) • (-manifoldGradOnBase g f X)⟩) ≤
        c - β * (γ * δ ^ ℓ) * ‖manifoldGrad g f X‖ ^ 2 then
    Nat.find h
  else 0

theorem armijoStepIdx_def
    (g : ContMDiffRiemannianMetric 𝓘(ℝ, Fin (n * k - k * (k + 1) / 2) → ℝ) m
      (Fin (n * k - k * (k + 1) / 2) → ℝ)
      (fun X : IndefiniteStiefel.IndefiniteStiefelManifold A J ↦
        TangentSpace 𝓘(ℝ, Fin (n * k - k * (k + 1) / 2) → ℝ) X))
    (R : TangentBundle 𝓘(ℝ, Fin (n * k - k * (k + 1) / 2) → ℝ)
        (IndefiniteStiefel.IndefiniteStiefelManifold A J) →
      IndefiniteStiefel.IndefiniteStiefelManifold A J)
    (f : IndefiniteStiefel.IndefiniteStiefelManifold A J → ℝ)
    (X : IndefiniteStiefel.IndefiniteStiefelManifold A J) (c γ β δ : ℝ) :
    armijoStepIdx g R f X c γ β δ = by
      classical
      exact if h : ∃ ℓ : ℕ,
          f (R ⟨X, (γ * δ ^ ℓ) • (-manifoldGradOnBase g f X)⟩) ≤
            c - β * (γ * δ ^ ℓ) * ‖manifoldGrad g f X‖ ^ 2 then
        Nat.find h
      else 0 :=
  rfl

/-- Backtracking step size `\tau_j = \gamma_j \delta^{\ell_j}`. -/
def armijoStepSize
    (g : ContMDiffRiemannianMetric 𝓘(ℝ, Fin (n * k - k * (k + 1) / 2) → ℝ) m
      (Fin (n * k - k * (k + 1) / 2) → ℝ)
      (fun X : IndefiniteStiefel.IndefiniteStiefelManifold A J ↦
        TangentSpace 𝓘(ℝ, Fin (n * k - k * (k + 1) / 2) → ℝ) X))
    (R : TangentBundle 𝓘(ℝ, Fin (n * k - k * (k + 1) / 2) → ℝ)
        (IndefiniteStiefel.IndefiniteStiefelManifold A J) →
      IndefiniteStiefel.IndefiniteStiefelManifold A J)
    (f : IndefiniteStiefel.IndefiniteStiefelManifold A J → ℝ)
    (X : IndefiniteStiefel.IndefiniteStiefelManifold A J) (c γ β δ : ℝ) : ℝ :=
  γ * δ ^ (armijoStepIdx g R f X c γ β δ)

theorem armijoStepSize_def
    (g : ContMDiffRiemannianMetric 𝓘(ℝ, Fin (n * k - k * (k + 1) / 2) → ℝ) m
      (Fin (n * k - k * (k + 1) / 2) → ℝ)
      (fun X : IndefiniteStiefel.IndefiniteStiefelManifold A J ↦
        TangentSpace 𝓘(ℝ, Fin (n * k - k * (k + 1) / 2) → ℝ) X))
    (R : TangentBundle 𝓘(ℝ, Fin (n * k - k * (k + 1) / 2) → ℝ)
        (IndefiniteStiefel.IndefiniteStiefelManifold A J) →
      IndefiniteStiefel.IndefiniteStiefelManifold A J)
    (f : IndefiniteStiefel.IndefiniteStiefelManifold A J → ℝ)
    (X : IndefiniteStiefel.IndefiniteStiefelManifold A J) (c γ β δ : ℝ) :
    armijoStepSize g R f X c γ β δ = γ * δ ^ (armijoStepIdx g R f X c γ β δ) :=
  rfl

theorem armijoStepSize_pos
    (g : ContMDiffRiemannianMetric 𝓘(ℝ, Fin (n * k - k * (k + 1) / 2) → ℝ) m
      (Fin (n * k - k * (k + 1) / 2) → ℝ)
      (fun X : IndefiniteStiefel.IndefiniteStiefelManifold A J ↦
        TangentSpace 𝓘(ℝ, Fin (n * k - k * (k + 1) / 2) → ℝ) X))
    (R : TangentBundle 𝓘(ℝ, Fin (n * k - k * (k + 1) / 2) → ℝ)
        (IndefiniteStiefel.IndefiniteStiefelManifold A J) →
      IndefiniteStiefel.IndefiniteStiefelManifold A J)
    (f : IndefiniteStiefel.IndefiniteStiefelManifold A J → ℝ)
    (X : IndefiniteStiefel.IndefiniteStiefelManifold A J) (c : ℝ) {γ : ℝ} (hγ : 0 < γ)
    (β : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    0 < armijoStepSize g R f X c γ β δ :=
  mul_pos hγ (pow_pos hδ _)

theorem armijoStepSize_le
    (g : ContMDiffRiemannianMetric 𝓘(ℝ, Fin (n * k - k * (k + 1) / 2) → ℝ) m
      (Fin (n * k - k * (k + 1) / 2) → ℝ)
      (fun X : IndefiniteStiefel.IndefiniteStiefelManifold A J ↦
        TangentSpace 𝓘(ℝ, Fin (n * k - k * (k + 1) / 2) → ℝ) X))
    (R : TangentBundle 𝓘(ℝ, Fin (n * k - k * (k + 1) / 2) → ℝ)
        (IndefiniteStiefel.IndefiniteStiefelManifold A J) →
      IndefiniteStiefel.IndefiniteStiefelManifold A J)
    (f : IndefiniteStiefel.IndefiniteStiefelManifold A J → ℝ)
    (X : IndefiniteStiefel.IndefiniteStiefelManifold A J) (c : ℝ) {γ : ℝ} (hγ : 0 ≤ γ)
    (β : ℝ) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    armijoStepSize g R f X c γ β δ ≤ γ := by
  rw [armijoStepSize_def]
  exact mul_le_of_le_one_right hγ (pow_le_one₀ hδ0 hδ1)

theorem armijoStepSize_spec
    (g : ContMDiffRiemannianMetric 𝓘(ℝ, Fin (n * k - k * (k + 1) / 2) → ℝ) m
      (Fin (n * k - k * (k + 1) / 2) → ℝ)
      (fun X : IndefiniteStiefel.IndefiniteStiefelManifold A J ↦
        TangentSpace 𝓘(ℝ, Fin (n * k - k * (k + 1) / 2) → ℝ) X))
    {R : TangentBundle 𝓘(ℝ, Fin (n * k - k * (k + 1) / 2) → ℝ)
        (IndefiniteStiefel.IndefiniteStiefelManifold A J) →
      IndefiniteStiefel.IndefiniteStiefelManifold A J}
    (hR : IsManifoldRetraction R)
    {f : IndefiniteStiefel.IndefiniteStiefelManifold A J → ℝ}
    (hf : ContMDiff 𝓘(ℝ, Fin (n * k - k * (k + 1) / 2) → ℝ) 𝓘(ℝ) 1 f)
    {X : IndefiniteStiefel.IndefiniteStiefelManifold A J} {c γ β δ : ℝ}
    (hγ : 0 < γ) (hβ : β < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hfc : f X ≤ c) :
    let τ := armijoStepSize g R f X c γ β δ
    f (R ⟨X, τ • (-manifoldGradOnBase g f X)⟩) ≤ c - β * τ * ‖manifoldGrad g f X‖ ^ 2 := by
  have hex := exists_armijoStep g hR hf hγ hβ hδ0 hδ1 hfc
  have hidx : armijoStepIdx g R f X c γ β δ =
      @Nat.find _ (Classical.decPred _) hex := by
    rw [armijoStepIdx_def]
    exact dite_eq_left_of_eq_true (eq_true hex)
  dsimp only
  rw [armijoStepSize_def, hidx]
  exact @Nat.find_spec _ (Classical.decPred _) hex

theorem armijoStepIdx_lt_fail
    (g : ContMDiffRiemannianMetric 𝓘(ℝ, Fin (n * k - k * (k + 1) / 2) → ℝ) m
      (Fin (n * k - k * (k + 1) / 2) → ℝ)
      (fun X : IndefiniteStiefel.IndefiniteStiefelManifold A J ↦
        TangentSpace 𝓘(ℝ, Fin (n * k - k * (k + 1) / 2) → ℝ) X))
    {R : TangentBundle 𝓘(ℝ, Fin (n * k - k * (k + 1) / 2) → ℝ)
        (IndefiniteStiefel.IndefiniteStiefelManifold A J) →
      IndefiniteStiefel.IndefiniteStiefelManifold A J}
    (hR : IsManifoldRetraction R)
    {f : IndefiniteStiefel.IndefiniteStiefelManifold A J → ℝ}
    (hf : ContMDiff 𝓘(ℝ, Fin (n * k - k * (k + 1) / 2) → ℝ) 𝓘(ℝ) 1 f)
    {X : IndefiniteStiefel.IndefiniteStiefelManifold A J} {c γ β δ : ℝ}
    (hγ : 0 < γ) (hβ : β < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hfc : f X ≤ c)
    {k' : ℕ} (hk' : k' < armijoStepIdx g R f X c γ β δ) :
    c - β * (γ * δ ^ k') * ‖manifoldGrad g f X‖ ^ 2 <
      f (R ⟨X, (γ * δ ^ k') • (-manifoldGradOnBase g f X)⟩) := by
  have hex := exists_armijoStep g hR hf hγ hβ hδ0 hδ1 hfc
  have hidx : armijoStepIdx g R f X c γ β δ =
      @Nat.find _ (Classical.decPred _) hex := by
    rw [armijoStepIdx_def]
    exact dite_eq_left_of_eq_true (eq_true hex)
  rw [hidx] at hk'
  exact lt_of_not_ge (@Nat.find_min _ (Classical.decPred _) hex _ hk')

/-- State carried at step `j` of Algorithm 1: previous iterate `prevX`, current iterate `currX`,
weight `q`, and nonmonotone reference cost `c`. -/
@[ext]
structure RGDState {n k : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (J : Matrix (Fin k) (Fin k) ℝ) where
  /-- Previous iterate `X_{j-1}` (initialized to `X_0` at `j = 0`). -/
  prevX : IndefiniteStiefel.IndefiniteStiefelManifold A J
  /-- Current iterate `X_j`. -/
  currX : IndefiniteStiefel.IndefiniteStiefelManifold A J
  /-- Nonmonotone weight `q_j`. -/
  q : ℝ
  /-- Nonmonotone reference cost `c_j`. -/
  c : ℝ

/-- Initial state `(X_0, X_0, 1, f(X_0))` of Algorithm 1. -/
def rgdInitState {n k : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {J : Matrix (Fin k) (Fin k) ℝ}
    (f : IndefiniteStiefel.IndefiniteStiefelManifold A J → ℝ)
    (X₀ : IndefiniteStiefel.IndefiniteStiefelManifold A J) : RGDState A J where
  prevX := X₀
  currX := X₀
  q := 1
  c := f X₀

theorem rgdInitState_def {n k : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {J : Matrix (Fin k) (Fin k) ℝ}
    (f : IndefiniteStiefel.IndefiniteStiefelManifold A J → ℝ)
    (X₀ : IndefiniteStiefel.IndefiniteStiefelManifold A J) :
    rgdInitState f X₀ = ⟨X₀, X₀, 1, f X₀⟩ :=
  rfl

/-- Single transition step `j \mapsto j + 1` of Algorithm 1. -/
def rgdStep
    (g : ContMDiffRiemannianMetric 𝓘(ℝ, Fin (n * k - k * (k + 1) / 2) → ℝ) m
      (Fin (n * k - k * (k + 1) / 2) → ℝ)
      (fun X : IndefiniteStiefel.IndefiniteStiefelManifold A J ↦
        TangentSpace 𝓘(ℝ, Fin (n * k - k * (k + 1) / 2) → ℝ) X))
    (R : TangentBundle 𝓘(ℝ, Fin (n * k - k * (k + 1) / 2) → ℝ)
        (IndefiniteStiefel.IndefiniteStiefelManifold A J) →
      IndefiniteStiefel.IndefiniteStiefelManifold A J)
    (f : IndefiniteStiefel.IndefiniteStiefelManifold A J → ℝ)
    (γ₀ γ_min γ_max β δ α : ℝ) (j : ℕ) (st : RGDState A J) : RGDState A J :=
  let γ_j := abbStepSize j γ₀ γ_min γ_max st.prevX.1 st.currX.1
    (-ambientGrad g f st.prevX) (-ambientGrad g f st.currX)
  let τ_j := armijoStepSize g R f st.currX st.c γ_j β δ
  let nextX := R ⟨st.currX, τ_j • (-manifoldGradOnBase g f st.currX)⟩
  let nextQ := α * st.q + 1
  let nextC := (α * st.q * st.c + f nextX) / nextQ
  ⟨st.currX, nextX, nextQ, nextC⟩

theorem rgdStep_def
    (g : ContMDiffRiemannianMetric 𝓘(ℝ, Fin (n * k - k * (k + 1) / 2) → ℝ) m
      (Fin (n * k - k * (k + 1) / 2) → ℝ)
      (fun X : IndefiniteStiefel.IndefiniteStiefelManifold A J ↦
        TangentSpace 𝓘(ℝ, Fin (n * k - k * (k + 1) / 2) → ℝ) X))
    (R : TangentBundle 𝓘(ℝ, Fin (n * k - k * (k + 1) / 2) → ℝ)
        (IndefiniteStiefel.IndefiniteStiefelManifold A J) →
      IndefiniteStiefel.IndefiniteStiefelManifold A J)
    (f : IndefiniteStiefel.IndefiniteStiefelManifold A J → ℝ)
    (γ₀ γ_min γ_max β δ α : ℝ) (j : ℕ) (st : RGDState A J) :
    rgdStep g R f γ₀ γ_min γ_max β δ α j st =
      let γ_j := abbStepSize j γ₀ γ_min γ_max st.prevX.1 st.currX.1
        (-ambientGrad g f st.prevX) (-ambientGrad g f st.currX)
      let τ_j := armijoStepSize g R f st.currX st.c γ_j β δ
      let nextX := R ⟨st.currX, τ_j • (-manifoldGradOnBase g f st.currX)⟩
      let nextQ := α * st.q + 1
      let nextC := (α * st.q * st.c + f nextX) / nextQ
      ⟨st.currX, nextX, nextQ, nextC⟩ :=
  rfl

/-- State sequence `j \mapsto \mathrm{state}_j` generated by Algorithm 1. -/
def rgdState
    (g : ContMDiffRiemannianMetric 𝓘(ℝ, Fin (n * k - k * (k + 1) / 2) → ℝ) m
      (Fin (n * k - k * (k + 1) / 2) → ℝ)
      (fun X : IndefiniteStiefel.IndefiniteStiefelManifold A J ↦
        TangentSpace 𝓘(ℝ, Fin (n * k - k * (k + 1) / 2) → ℝ) X))
    (R : TangentBundle 𝓘(ℝ, Fin (n * k - k * (k + 1) / 2) → ℝ)
        (IndefiniteStiefel.IndefiniteStiefelManifold A J) →
      IndefiniteStiefel.IndefiniteStiefelManifold A J)
    (f : IndefiniteStiefel.IndefiniteStiefelManifold A J → ℝ)
    (X₀ : IndefiniteStiefel.IndefiniteStiefelManifold A J)
    (γ₀ γ_min γ_max β δ α : ℝ) : ℕ → RGDState A J
  | 0 => rgdInitState f X₀
  | j + 1 => rgdStep g R f γ₀ γ_min γ_max β δ α j
      (rgdState g R f X₀ γ₀ γ_min γ_max β δ α j)

@[simp] theorem rgdState_zero
    (g : ContMDiffRiemannianMetric 𝓘(ℝ, Fin (n * k - k * (k + 1) / 2) → ℝ) m
      (Fin (n * k - k * (k + 1) / 2) → ℝ)
      (fun X : IndefiniteStiefel.IndefiniteStiefelManifold A J ↦
        TangentSpace 𝓘(ℝ, Fin (n * k - k * (k + 1) / 2) → ℝ) X))
    (R : TangentBundle 𝓘(ℝ, Fin (n * k - k * (k + 1) / 2) → ℝ)
        (IndefiniteStiefel.IndefiniteStiefelManifold A J) →
      IndefiniteStiefel.IndefiniteStiefelManifold A J)
    (f : IndefiniteStiefel.IndefiniteStiefelManifold A J → ℝ)
    (X₀ : IndefiniteStiefel.IndefiniteStiefelManifold A J)
    (γ₀ γ_min γ_max β δ α : ℝ) :
    rgdState g R f X₀ γ₀ γ_min γ_max β δ α 0 = rgdInitState f X₀ :=
  rfl

@[simp] theorem rgdState_succ
    (g : ContMDiffRiemannianMetric 𝓘(ℝ, Fin (n * k - k * (k + 1) / 2) → ℝ) m
      (Fin (n * k - k * (k + 1) / 2) → ℝ)
      (fun X : IndefiniteStiefel.IndefiniteStiefelManifold A J ↦
        TangentSpace 𝓘(ℝ, Fin (n * k - k * (k + 1) / 2) → ℝ) X))
    (R : TangentBundle 𝓘(ℝ, Fin (n * k - k * (k + 1) / 2) → ℝ)
        (IndefiniteStiefel.IndefiniteStiefelManifold A J) →
      IndefiniteStiefel.IndefiniteStiefelManifold A J)
    (f : IndefiniteStiefel.IndefiniteStiefelManifold A J → ℝ)
    (X₀ : IndefiniteStiefel.IndefiniteStiefelManifold A J)
    (γ₀ γ_min γ_max β δ α : ℝ) (j : ℕ) :
    rgdState g R f X₀ γ₀ γ_min γ_max β δ α (j + 1) =
      rgdStep g R f γ₀ γ_min γ_max β δ α j
        (rgdState g R f X₀ γ₀ γ_min γ_max β δ α j) :=
  rfl

/-- Sequence of iterates `X_j` in `IndefiniteStiefelManifold A J` generated by Algorithm 1. -/
def rgdIterate
    (g : ContMDiffRiemannianMetric 𝓘(ℝ, Fin (n * k - k * (k + 1) / 2) → ℝ) m
      (Fin (n * k - k * (k + 1) / 2) → ℝ)
      (fun X : IndefiniteStiefel.IndefiniteStiefelManifold A J ↦
        TangentSpace 𝓘(ℝ, Fin (n * k - k * (k + 1) / 2) → ℝ) X))
    (R : TangentBundle 𝓘(ℝ, Fin (n * k - k * (k + 1) / 2) → ℝ)
        (IndefiniteStiefel.IndefiniteStiefelManifold A J) →
      IndefiniteStiefel.IndefiniteStiefelManifold A J)
    (f : IndefiniteStiefel.IndefiniteStiefelManifold A J → ℝ)
    (X₀ : IndefiniteStiefel.IndefiniteStiefelManifold A J)
    (γ₀ γ_min γ_max β δ α : ℝ) (j : ℕ) :
    IndefiniteStiefel.IndefiniteStiefelManifold A J :=
  (rgdState g R f X₀ γ₀ γ_min γ_max β δ α j).currX

/-- Weight sequence `q_j` of Algorithm 1. -/
def rgdQ
    (g : ContMDiffRiemannianMetric 𝓘(ℝ, Fin (n * k - k * (k + 1) / 2) → ℝ) m
      (Fin (n * k - k * (k + 1) / 2) → ℝ)
      (fun X : IndefiniteStiefel.IndefiniteStiefelManifold A J ↦
        TangentSpace 𝓘(ℝ, Fin (n * k - k * (k + 1) / 2) → ℝ) X))
    (R : TangentBundle 𝓘(ℝ, Fin (n * k - k * (k + 1) / 2) → ℝ)
        (IndefiniteStiefel.IndefiniteStiefelManifold A J) →
      IndefiniteStiefel.IndefiniteStiefelManifold A J)
    (f : IndefiniteStiefel.IndefiniteStiefelManifold A J → ℝ)
    (X₀ : IndefiniteStiefel.IndefiniteStiefelManifold A J)
    (γ₀ γ_min γ_max β δ α : ℝ) (j : ℕ) : ℝ :=
  (rgdState g R f X₀ γ₀ γ_min γ_max β δ α j).q

/-- Nonmonotone reference cost sequence `c_j` of Algorithm 1. -/
def rgdC
    (g : ContMDiffRiemannianMetric 𝓘(ℝ, Fin (n * k - k * (k + 1) / 2) → ℝ) m
      (Fin (n * k - k * (k + 1) / 2) → ℝ)
      (fun X : IndefiniteStiefel.IndefiniteStiefelManifold A J ↦
        TangentSpace 𝓘(ℝ, Fin (n * k - k * (k + 1) / 2) → ℝ) X))
    (R : TangentBundle 𝓘(ℝ, Fin (n * k - k * (k + 1) / 2) → ℝ)
        (IndefiniteStiefel.IndefiniteStiefelManifold A J) →
      IndefiniteStiefel.IndefiniteStiefelManifold A J)
    (f : IndefiniteStiefel.IndefiniteStiefelManifold A J → ℝ)
    (X₀ : IndefiniteStiefel.IndefiniteStiefelManifold A J)
    (γ₀ γ_min γ_max β δ α : ℝ) (j : ℕ) : ℝ :=
  (rgdState g R f X₀ γ₀ γ_min γ_max β δ α j).c

/-- Trial step size `\gamma_j` at iteration `j` of Algorithm 1. -/
def rgdTrialStep
    (g : ContMDiffRiemannianMetric 𝓘(ℝ, Fin (n * k - k * (k + 1) / 2) → ℝ) m
      (Fin (n * k - k * (k + 1) / 2) → ℝ)
      (fun X : IndefiniteStiefel.IndefiniteStiefelManifold A J ↦
        TangentSpace 𝓘(ℝ, Fin (n * k - k * (k + 1) / 2) → ℝ) X))
    (R : TangentBundle 𝓘(ℝ, Fin (n * k - k * (k + 1) / 2) → ℝ)
        (IndefiniteStiefel.IndefiniteStiefelManifold A J) →
      IndefiniteStiefel.IndefiniteStiefelManifold A J)
    (f : IndefiniteStiefel.IndefiniteStiefelManifold A J → ℝ)
    (X₀ : IndefiniteStiefel.IndefiniteStiefelManifold A J)
    (γ₀ γ_min γ_max β δ α : ℝ) (j : ℕ) : ℝ :=
  let st := rgdState g R f X₀ γ₀ γ_min γ_max β δ α j
  abbStepSize j γ₀ γ_min γ_max st.prevX.1 st.currX.1
    (-ambientGrad g f st.prevX) (-ambientGrad g f st.currX)

/-- Backtracking index `\ell_j` at iteration `j` of Algorithm 1. -/
def rgdStepIdx
    (g : ContMDiffRiemannianMetric 𝓘(ℝ, Fin (n * k - k * (k + 1) / 2) → ℝ) m
      (Fin (n * k - k * (k + 1) / 2) → ℝ)
      (fun X : IndefiniteStiefel.IndefiniteStiefelManifold A J ↦
        TangentSpace 𝓘(ℝ, Fin (n * k - k * (k + 1) / 2) → ℝ) X))
    (R : TangentBundle 𝓘(ℝ, Fin (n * k - k * (k + 1) / 2) → ℝ)
        (IndefiniteStiefel.IndefiniteStiefelManifold A J) →
      IndefiniteStiefel.IndefiniteStiefelManifold A J)
    (f : IndefiniteStiefel.IndefiniteStiefelManifold A J → ℝ)
    (X₀ : IndefiniteStiefel.IndefiniteStiefelManifold A J)
    (γ₀ γ_min γ_max β δ α : ℝ) (j : ℕ) : ℕ :=
  armijoStepIdx g R f (rgdIterate g R f X₀ γ₀ γ_min γ_max β δ α j)
    (rgdC g R f X₀ γ₀ γ_min γ_max β δ α j)
    (rgdTrialStep g R f X₀ γ₀ γ_min γ_max β δ α j) β δ

/-- Accepted step size `\tau_j = \gamma_j \delta^{\ell_j}` at iteration `j` of Algorithm 1. -/
def rgdStepSize
    (g : ContMDiffRiemannianMetric 𝓘(ℝ, Fin (n * k - k * (k + 1) / 2) → ℝ) m
      (Fin (n * k - k * (k + 1) / 2) → ℝ)
      (fun X : IndefiniteStiefel.IndefiniteStiefelManifold A J ↦
        TangentSpace 𝓘(ℝ, Fin (n * k - k * (k + 1) / 2) → ℝ) X))
    (R : TangentBundle 𝓘(ℝ, Fin (n * k - k * (k + 1) / 2) → ℝ)
        (IndefiniteStiefel.IndefiniteStiefelManifold A J) →
      IndefiniteStiefel.IndefiniteStiefelManifold A J)
    (f : IndefiniteStiefel.IndefiniteStiefelManifold A J → ℝ)
    (X₀ : IndefiniteStiefel.IndefiniteStiefelManifold A J)
    (γ₀ γ_min γ_max β δ α : ℝ) (j : ℕ) : ℝ :=
  armijoStepSize g R f (rgdIterate g R f X₀ γ₀ γ_min γ_max β δ α j)
    (rgdC g R f X₀ γ₀ γ_min γ_max β δ α j)
    (rgdTrialStep g R f X₀ γ₀ γ_min γ_max β δ α j) β δ

@[simp] theorem rgdIterate_zero
    (g : ContMDiffRiemannianMetric 𝓘(ℝ, Fin (n * k - k * (k + 1) / 2) → ℝ) m
      (Fin (n * k - k * (k + 1) / 2) → ℝ)
      (fun X : IndefiniteStiefel.IndefiniteStiefelManifold A J ↦
        TangentSpace 𝓘(ℝ, Fin (n * k - k * (k + 1) / 2) → ℝ) X))
    (R : TangentBundle 𝓘(ℝ, Fin (n * k - k * (k + 1) / 2) → ℝ)
        (IndefiniteStiefel.IndefiniteStiefelManifold A J) →
      IndefiniteStiefel.IndefiniteStiefelManifold A J)
    (f : IndefiniteStiefel.IndefiniteStiefelManifold A J → ℝ)
    (X₀ : IndefiniteStiefel.IndefiniteStiefelManifold A J)
    (γ₀ γ_min γ_max β δ α : ℝ) :
    rgdIterate g R f X₀ γ₀ γ_min γ_max β δ α 0 = X₀ :=
  rfl

@[simp] theorem rgdQ_zero
    (g : ContMDiffRiemannianMetric 𝓘(ℝ, Fin (n * k - k * (k + 1) / 2) → ℝ) m
      (Fin (n * k - k * (k + 1) / 2) → ℝ)
      (fun X : IndefiniteStiefel.IndefiniteStiefelManifold A J ↦
        TangentSpace 𝓘(ℝ, Fin (n * k - k * (k + 1) / 2) → ℝ) X))
    (R : TangentBundle 𝓘(ℝ, Fin (n * k - k * (k + 1) / 2) → ℝ)
        (IndefiniteStiefel.IndefiniteStiefelManifold A J) →
      IndefiniteStiefel.IndefiniteStiefelManifold A J)
    (f : IndefiniteStiefel.IndefiniteStiefelManifold A J → ℝ)
    (X₀ : IndefiniteStiefel.IndefiniteStiefelManifold A J)
    (γ₀ γ_min γ_max β δ α : ℝ) :
    rgdQ g R f X₀ γ₀ γ_min γ_max β δ α 0 = 1 :=
  rfl

@[simp] theorem rgdC_zero
    (g : ContMDiffRiemannianMetric 𝓘(ℝ, Fin (n * k - k * (k + 1) / 2) → ℝ) m
      (Fin (n * k - k * (k + 1) / 2) → ℝ)
      (fun X : IndefiniteStiefel.IndefiniteStiefelManifold A J ↦
        TangentSpace 𝓘(ℝ, Fin (n * k - k * (k + 1) / 2) → ℝ) X))
    (R : TangentBundle 𝓘(ℝ, Fin (n * k - k * (k + 1) / 2) → ℝ)
        (IndefiniteStiefel.IndefiniteStiefelManifold A J) →
      IndefiniteStiefel.IndefiniteStiefelManifold A J)
    (f : IndefiniteStiefel.IndefiniteStiefelManifold A J → ℝ)
    (X₀ : IndefiniteStiefel.IndefiniteStiefelManifold A J)
    (γ₀ γ_min γ_max β δ α : ℝ) :
    rgdC g R f X₀ γ₀ γ_min γ_max β δ α 0 = f X₀ :=
  rfl

theorem rgdIterate_succ
    (g : ContMDiffRiemannianMetric 𝓘(ℝ, Fin (n * k - k * (k + 1) / 2) → ℝ) m
      (Fin (n * k - k * (k + 1) / 2) → ℝ)
      (fun X : IndefiniteStiefel.IndefiniteStiefelManifold A J ↦
        TangentSpace 𝓘(ℝ, Fin (n * k - k * (k + 1) / 2) → ℝ) X))
    (R : TangentBundle 𝓘(ℝ, Fin (n * k - k * (k + 1) / 2) → ℝ)
        (IndefiniteStiefel.IndefiniteStiefelManifold A J) →
      IndefiniteStiefel.IndefiniteStiefelManifold A J)
    (f : IndefiniteStiefel.IndefiniteStiefelManifold A J → ℝ)
    (X₀ : IndefiniteStiefel.IndefiniteStiefelManifold A J)
    (γ₀ γ_min γ_max β δ α : ℝ) (j : ℕ) :
    let X_j := rgdIterate g R f X₀ γ₀ γ_min γ_max β δ α j
    let τ_j := rgdStepSize g R f X₀ γ₀ γ_min γ_max β δ α j
    rgdIterate g R f X₀ γ₀ γ_min γ_max β δ α (j + 1) =
      R ⟨X_j, τ_j • (-manifoldGradOnBase g f X_j)⟩ :=
  rfl

theorem rgdQ_succ
    (g : ContMDiffRiemannianMetric 𝓘(ℝ, Fin (n * k - k * (k + 1) / 2) → ℝ) m
      (Fin (n * k - k * (k + 1) / 2) → ℝ)
      (fun X : IndefiniteStiefel.IndefiniteStiefelManifold A J ↦
        TangentSpace 𝓘(ℝ, Fin (n * k - k * (k + 1) / 2) → ℝ) X))
    (R : TangentBundle 𝓘(ℝ, Fin (n * k - k * (k + 1) / 2) → ℝ)
        (IndefiniteStiefel.IndefiniteStiefelManifold A J) →
      IndefiniteStiefel.IndefiniteStiefelManifold A J)
    (f : IndefiniteStiefel.IndefiniteStiefelManifold A J → ℝ)
    (X₀ : IndefiniteStiefel.IndefiniteStiefelManifold A J)
    (γ₀ γ_min γ_max β δ α : ℝ) (j : ℕ) :
    rgdQ g R f X₀ γ₀ γ_min γ_max β δ α (j + 1) =
      α * rgdQ g R f X₀ γ₀ γ_min γ_max β δ α j + 1 :=
  rfl

theorem rgdC_succ
    (g : ContMDiffRiemannianMetric 𝓘(ℝ, Fin (n * k - k * (k + 1) / 2) → ℝ) m
      (Fin (n * k - k * (k + 1) / 2) → ℝ)
      (fun X : IndefiniteStiefel.IndefiniteStiefelManifold A J ↦
        TangentSpace 𝓘(ℝ, Fin (n * k - k * (k + 1) / 2) → ℝ) X))
    (R : TangentBundle 𝓘(ℝ, Fin (n * k - k * (k + 1) / 2) → ℝ)
        (IndefiniteStiefel.IndefiniteStiefelManifold A J) →
      IndefiniteStiefel.IndefiniteStiefelManifold A J)
    (f : IndefiniteStiefel.IndefiniteStiefelManifold A J → ℝ)
    (X₀ : IndefiniteStiefel.IndefiniteStiefelManifold A J)
    (γ₀ γ_min γ_max β δ α : ℝ) (j : ℕ) :
    rgdC g R f X₀ γ₀ γ_min γ_max β δ α (j + 1) =
      (α * rgdQ g R f X₀ γ₀ γ_min γ_max β δ α j *
          rgdC g R f X₀ γ₀ γ_min γ_max β δ α j +
        f (rgdIterate g R f X₀ γ₀ γ_min γ_max β δ α (j + 1))) /
        rgdQ g R f X₀ γ₀ γ_min γ_max β δ α (j + 1) :=
  rfl

theorem rgdStepSize_eq
    (g : ContMDiffRiemannianMetric 𝓘(ℝ, Fin (n * k - k * (k + 1) / 2) → ℝ) m
      (Fin (n * k - k * (k + 1) / 2) → ℝ)
      (fun X : IndefiniteStiefel.IndefiniteStiefelManifold A J ↦
        TangentSpace 𝓘(ℝ, Fin (n * k - k * (k + 1) / 2) → ℝ) X))
    (R : TangentBundle 𝓘(ℝ, Fin (n * k - k * (k + 1) / 2) → ℝ)
        (IndefiniteStiefel.IndefiniteStiefelManifold A J) →
      IndefiniteStiefel.IndefiniteStiefelManifold A J)
    (f : IndefiniteStiefel.IndefiniteStiefelManifold A J → ℝ)
    (X₀ : IndefiniteStiefel.IndefiniteStiefelManifold A J)
    (γ₀ γ_min γ_max β δ α : ℝ) (j : ℕ) :
    rgdStepSize g R f X₀ γ₀ γ_min γ_max β δ α j =
      rgdTrialStep g R f X₀ γ₀ γ_min γ_max β δ α j *
        δ ^ (rgdStepIdx g R f X₀ γ₀ γ_min γ_max β δ α j) :=
  rfl

theorem rgdState_prevX_succ
    (g : ContMDiffRiemannianMetric 𝓘(ℝ, Fin (n * k - k * (k + 1) / 2) → ℝ) m
      (Fin (n * k - k * (k + 1) / 2) → ℝ)
      (fun X : IndefiniteStiefel.IndefiniteStiefelManifold A J ↦
        TangentSpace 𝓘(ℝ, Fin (n * k - k * (k + 1) / 2) → ℝ) X))
    (R : TangentBundle 𝓘(ℝ, Fin (n * k - k * (k + 1) / 2) → ℝ)
        (IndefiniteStiefel.IndefiniteStiefelManifold A J) →
      IndefiniteStiefel.IndefiniteStiefelManifold A J)
    (f : IndefiniteStiefel.IndefiniteStiefelManifold A J → ℝ)
    (X₀ : IndefiniteStiefel.IndefiniteStiefelManifold A J)
    (γ₀ γ_min γ_max β δ α : ℝ) (j : ℕ) :
    (rgdState g R f X₀ γ₀ γ_min γ_max β δ α (j + 1)).prevX =
      rgdIterate g R f X₀ γ₀ γ_min γ_max β δ α j :=
  rfl

theorem rgdTrialStep_le
    (g : ContMDiffRiemannianMetric 𝓘(ℝ, Fin (n * k - k * (k + 1) / 2) → ℝ) m
      (Fin (n * k - k * (k + 1) / 2) → ℝ)
      (fun X : IndefiniteStiefel.IndefiniteStiefelManifold A J ↦
        TangentSpace 𝓘(ℝ, Fin (n * k - k * (k + 1) / 2) → ℝ) X))
    (R : TangentBundle 𝓘(ℝ, Fin (n * k - k * (k + 1) / 2) → ℝ)
        (IndefiniteStiefel.IndefiniteStiefelManifold A J) →
      IndefiniteStiefel.IndefiniteStiefelManifold A J)
    (f : IndefiniteStiefel.IndefiniteStiefelManifold A J → ℝ)
    (X₀ : IndefiniteStiefel.IndefiniteStiefelManifold A J)
    (γ₀ : ℝ) {γ_min γ_max : ℝ} (hγ : γ_min ≤ γ_max) (β δ α : ℝ) (j : ℕ) :
    rgdTrialStep g R f X₀ γ₀ γ_min γ_max β δ α j ≤ γ_max :=
  abbStepSize_le j γ₀ hγ _ _ _ _

theorem le_rgdTrialStep
    (g : ContMDiffRiemannianMetric 𝓘(ℝ, Fin (n * k - k * (k + 1) / 2) → ℝ) m
      (Fin (n * k - k * (k + 1) / 2) → ℝ)
      (fun X : IndefiniteStiefel.IndefiniteStiefelManifold A J ↦
        TangentSpace 𝓘(ℝ, Fin (n * k - k * (k + 1) / 2) → ℝ) X))
    (R : TangentBundle 𝓘(ℝ, Fin (n * k - k * (k + 1) / 2) → ℝ)
        (IndefiniteStiefel.IndefiniteStiefelManifold A J) →
      IndefiniteStiefel.IndefiniteStiefelManifold A J)
    (f : IndefiniteStiefel.IndefiniteStiefelManifold A J → ℝ)
    (X₀ : IndefiniteStiefel.IndefiniteStiefelManifold A J)
    (γ₀ γ_min γ_max β δ α : ℝ) (j : ℕ) :
    γ_min ≤ rgdTrialStep g R f X₀ γ₀ γ_min γ_max β δ α j :=
  le_abbStepSize j γ₀ γ_min γ_max _ _ _ _

theorem rgdTrialStep_pos
    (g : ContMDiffRiemannianMetric 𝓘(ℝ, Fin (n * k - k * (k + 1) / 2) → ℝ) m
      (Fin (n * k - k * (k + 1) / 2) → ℝ)
      (fun X : IndefiniteStiefel.IndefiniteStiefelManifold A J ↦
        TangentSpace 𝓘(ℝ, Fin (n * k - k * (k + 1) / 2) → ℝ) X))
    (R : TangentBundle 𝓘(ℝ, Fin (n * k - k * (k + 1) / 2) → ℝ)
        (IndefiniteStiefel.IndefiniteStiefelManifold A J) →
      IndefiniteStiefel.IndefiniteStiefelManifold A J)
    (f : IndefiniteStiefel.IndefiniteStiefelManifold A J → ℝ)
    (X₀ : IndefiniteStiefel.IndefiniteStiefelManifold A J)
    (γ₀ : ℝ) {γ_min : ℝ} (hγ : 0 < γ_min) (γ_max β δ α : ℝ) (j : ℕ) :
    0 < rgdTrialStep g R f X₀ γ₀ γ_min γ_max β δ α j :=
  abbStepSize_pos j γ₀ hγ γ_max _ _ _ _

theorem rgdStepSize_pos
    (g : ContMDiffRiemannianMetric 𝓘(ℝ, Fin (n * k - k * (k + 1) / 2) → ℝ) m
      (Fin (n * k - k * (k + 1) / 2) → ℝ)
      (fun X : IndefiniteStiefel.IndefiniteStiefelManifold A J ↦
        TangentSpace 𝓘(ℝ, Fin (n * k - k * (k + 1) / 2) → ℝ) X))
    (R : TangentBundle 𝓘(ℝ, Fin (n * k - k * (k + 1) / 2) → ℝ)
        (IndefiniteStiefel.IndefiniteStiefelManifold A J) →
      IndefiniteStiefel.IndefiniteStiefelManifold A J)
    (f : IndefiniteStiefel.IndefiniteStiefelManifold A J → ℝ)
    (X₀ : IndefiniteStiefel.IndefiniteStiefelManifold A J)
    (γ₀ : ℝ) {γ_min : ℝ} (hγ : 0 < γ_min) (γ_max β : ℝ) {δ : ℝ} (hδ : 0 < δ)
    (α : ℝ) (j : ℕ) :
    0 < rgdStepSize g R f X₀ γ₀ γ_min γ_max β δ α j :=
  armijoStepSize_pos g R f _ _ (rgdTrialStep_pos g R f X₀ γ₀ hγ γ_max β δ α j) β hδ

theorem one_le_rgdQ
    (g : ContMDiffRiemannianMetric 𝓘(ℝ, Fin (n * k - k * (k + 1) / 2) → ℝ) m
      (Fin (n * k - k * (k + 1) / 2) → ℝ)
      (fun X : IndefiniteStiefel.IndefiniteStiefelManifold A J ↦
        TangentSpace 𝓘(ℝ, Fin (n * k - k * (k + 1) / 2) → ℝ) X))
    (R : TangentBundle 𝓘(ℝ, Fin (n * k - k * (k + 1) / 2) → ℝ)
        (IndefiniteStiefel.IndefiniteStiefelManifold A J) →
      IndefiniteStiefel.IndefiniteStiefelManifold A J)
    (f : IndefiniteStiefel.IndefiniteStiefelManifold A J → ℝ)
    (X₀ : IndefiniteStiefel.IndefiniteStiefelManifold A J)
    (γ₀ γ_min γ_max β δ : ℝ) {α : ℝ} (hα : 0 ≤ α) (j : ℕ) :
    1 ≤ rgdQ g R f X₀ γ₀ γ_min γ_max β δ α j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [rgdQ_succ]
    have hmul : 0 ≤ α * rgdQ g R f X₀ γ₀ γ_min γ_max β δ α j :=
      mul_nonneg hα (by linarith)
    linarith

theorem apply_rgdIterate_le_rgdC
    (g : ContMDiffRiemannianMetric 𝓘(ℝ, Fin (n * k - k * (k + 1) / 2) → ℝ) m
      (Fin (n * k - k * (k + 1) / 2) → ℝ)
      (fun X : IndefiniteStiefel.IndefiniteStiefelManifold A J ↦
        TangentSpace 𝓘(ℝ, Fin (n * k - k * (k + 1) / 2) → ℝ) X))
    {R : TangentBundle 𝓘(ℝ, Fin (n * k - k * (k + 1) / 2) → ℝ)
        (IndefiniteStiefel.IndefiniteStiefelManifold A J) →
      IndefiniteStiefel.IndefiniteStiefelManifold A J}
    (hR : IsManifoldRetraction R)
    {f : IndefiniteStiefel.IndefiniteStiefelManifold A J → ℝ}
    (hf : ContMDiff 𝓘(ℝ, Fin (n * k - k * (k + 1) / 2) → ℝ) 𝓘(ℝ) 1 f)
    (X₀ : IndefiniteStiefel.IndefiniteStiefelManifold A J)
    (γ₀ : ℝ) {γ_min : ℝ} (hγmin : 0 < γ_min) (γ_max : ℝ)
    {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {α : ℝ} (hα0 : 0 ≤ α) (j : ℕ) :
    f (rgdIterate g R f X₀ γ₀ γ_min γ_max β δ α j) ≤
      rgdC g R f X₀ γ₀ γ_min γ_max β δ α j := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hspec := armijoStepSize_spec g hR hf
      (rgdTrialStep_pos g R f X₀ γ₀ hγmin γ_max β δ α j) hβ1 hδ0 hδ1 ih
    dsimp only at hspec
    have hτ : 0 ≤ rgdStepSize g R f X₀ γ₀ γ_min γ_max β δ α j :=
      (rgdStepSize_pos g R f X₀ γ₀ hγmin γ_max β hδ0 α j).le
    have hle_cj : f (rgdIterate g R f X₀ γ₀ γ_min γ_max β δ α (j + 1)) ≤
        rgdC g R f X₀ γ₀ γ_min γ_max β δ α j := by
      rw [rgdIterate_succ]
      refine hspec.trans ?_
      have hnonneg : 0 ≤ β * rgdStepSize g R f X₀ γ₀ γ_min γ_max β δ α j *
          ‖manifoldGrad g f (rgdIterate g R f X₀ γ₀ γ_min γ_max β δ α j)‖ ^ 2 := by
        positivity
      change _ - β * rgdStepSize g R f X₀ γ₀ γ_min γ_max β δ α j * _ ≤ _
      linarith
    have hq_pos : 0 < rgdQ g R f X₀ γ₀ γ_min γ_max β δ α (j + 1) :=
      lt_of_lt_of_le zero_lt_one (one_le_rgdQ g R f X₀ γ₀ γ_min γ_max β δ hα0 (j + 1))
    have hqj_pos : 0 ≤ rgdQ g R f X₀ γ₀ γ_min γ_max β δ α j :=
      le_trans zero_le_one (one_le_rgdQ g R f X₀ γ₀ γ_min γ_max β δ hα0 j)
    rw [rgdC_succ, le_div_iff₀ hq_pos, rgdQ_succ]
    have hprod : 0 ≤ α * rgdQ g R f X₀ γ₀ γ_min γ_max β δ α j *
        (rgdC g R f X₀ γ₀ γ_min γ_max β δ α j -
          f (rgdIterate g R f X₀ γ₀ γ_min γ_max β δ α (j + 1))) :=
      mul_nonneg (mul_nonneg hα0 hqj_pos) (sub_nonneg.mpr hle_cj)
    linarith

theorem apply_rgdIterate_succ_le_armijo
    (g : ContMDiffRiemannianMetric 𝓘(ℝ, Fin (n * k - k * (k + 1) / 2) → ℝ) m
      (Fin (n * k - k * (k + 1) / 2) → ℝ)
      (fun X : IndefiniteStiefel.IndefiniteStiefelManifold A J ↦
        TangentSpace 𝓘(ℝ, Fin (n * k - k * (k + 1) / 2) → ℝ) X))
    {R : TangentBundle 𝓘(ℝ, Fin (n * k - k * (k + 1) / 2) → ℝ)
        (IndefiniteStiefel.IndefiniteStiefelManifold A J) →
      IndefiniteStiefel.IndefiniteStiefelManifold A J}
    (hR : IsManifoldRetraction R)
    {f : IndefiniteStiefel.IndefiniteStiefelManifold A J → ℝ}
    (hf : ContMDiff 𝓘(ℝ, Fin (n * k - k * (k + 1) / 2) → ℝ) 𝓘(ℝ) 1 f)
    (X₀ : IndefiniteStiefel.IndefiniteStiefelManifold A J)
    (γ₀ : ℝ) {γ_min : ℝ} (hγmin : 0 < γ_min) (γ_max : ℝ)
    {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {α : ℝ} (hα0 : 0 ≤ α) (j : ℕ) :
    let X_j := rgdIterate g R f X₀ γ₀ γ_min γ_max β δ α j
    let τ_j := rgdStepSize g R f X₀ γ₀ γ_min γ_max β δ α j
    f (rgdIterate g R f X₀ γ₀ γ_min γ_max β δ α (j + 1)) ≤
      rgdC g R f X₀ γ₀ γ_min γ_max β δ α j - β * τ_j * ‖manifoldGrad g f X_j‖ ^ 2 :=
  armijoStepSize_spec g hR hf (rgdTrialStep_pos g R f X₀ γ₀ hγmin γ_max β δ α j)
    hβ1 hδ0 hδ1 (apply_rgdIterate_le_rgdC g hR hf X₀ γ₀ hγmin γ_max hβ0 hβ1 hδ0 hδ1 hα0 j)

theorem armijo_step_le_rgdC_sub
    (g : ContMDiffRiemannianMetric 𝓘(ℝ, Fin (n * k - k * (k + 1) / 2) → ℝ) m
      (Fin (n * k - k * (k + 1) / 2) → ℝ)
      (fun X : IndefiniteStiefel.IndefiniteStiefelManifold A J ↦
        TangentSpace 𝓘(ℝ, Fin (n * k - k * (k + 1) / 2) → ℝ) X))
    {R : TangentBundle 𝓘(ℝ, Fin (n * k - k * (k + 1) / 2) → ℝ)
        (IndefiniteStiefel.IndefiniteStiefelManifold A J) →
      IndefiniteStiefel.IndefiniteStiefelManifold A J}
    (hR : IsManifoldRetraction R)
    {f : IndefiniteStiefel.IndefiniteStiefelManifold A J → ℝ}
    (hf : ContMDiff 𝓘(ℝ, Fin (n * k - k * (k + 1) / 2) → ℝ) 𝓘(ℝ) 1 f)
    (X₀ : IndefiniteStiefel.IndefiniteStiefelManifold A J)
    (γ₀ : ℝ) {γ_min : ℝ} (hγmin : 0 < γ_min) (γ_max : ℝ)
    {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {α : ℝ} (hα0 : 0 ≤ α) (j : ℕ) :
    let X_j := rgdIterate g R f X₀ γ₀ γ_min γ_max β δ α j
    let τ_j := rgdStepSize g R f X₀ γ₀ γ_min γ_max β δ α j
    β * τ_j * ‖manifoldGrad g f X_j‖ ^ 2 / rgdQ g R f X₀ γ₀ γ_min γ_max β δ α (j + 1) ≤
      rgdC g R f X₀ γ₀ γ_min γ_max β δ α j -
        rgdC g R f X₀ γ₀ γ_min γ_max β δ α (j + 1) := by
  have harm := apply_rgdIterate_succ_le_armijo g hR hf X₀ γ₀ hγmin γ_max hβ0 hβ1 hδ0 hδ1 hα0 j
  dsimp only at harm ⊢
  have hq_pos : 0 < rgdQ g R f X₀ γ₀ γ_min γ_max β δ α (j + 1) :=
    lt_of_lt_of_le zero_lt_one (one_le_rgdQ g R f X₀ γ₀ γ_min γ_max β δ hα0 (j + 1))
  rw [rgdC_succ, div_le_iff₀ hq_pos, sub_mul, div_mul_cancel₀ _ hq_pos.ne', rgdQ_succ]
  nlinarith

theorem rgdC_succ_le
    (g : ContMDiffRiemannianMetric 𝓘(ℝ, Fin (n * k - k * (k + 1) / 2) → ℝ) m
      (Fin (n * k - k * (k + 1) / 2) → ℝ)
      (fun X : IndefiniteStiefel.IndefiniteStiefelManifold A J ↦
        TangentSpace 𝓘(ℝ, Fin (n * k - k * (k + 1) / 2) → ℝ) X))
    {R : TangentBundle 𝓘(ℝ, Fin (n * k - k * (k + 1) / 2) → ℝ)
        (IndefiniteStiefel.IndefiniteStiefelManifold A J) →
      IndefiniteStiefel.IndefiniteStiefelManifold A J}
    (hR : IsManifoldRetraction R)
    {f : IndefiniteStiefel.IndefiniteStiefelManifold A J → ℝ}
    (hf : ContMDiff 𝓘(ℝ, Fin (n * k - k * (k + 1) / 2) → ℝ) 𝓘(ℝ) 1 f)
    (X₀ : IndefiniteStiefel.IndefiniteStiefelManifold A J)
    (γ₀ : ℝ) {γ_min : ℝ} (hγmin : 0 < γ_min) (γ_max : ℝ)
    {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {α : ℝ} (hα0 : 0 ≤ α) (j : ℕ) :
    rgdC g R f X₀ γ₀ γ_min γ_max β δ α (j + 1) ≤
      rgdC g R f X₀ γ₀ γ_min γ_max β δ α j := by
  have hsub := armijo_step_le_rgdC_sub g hR hf X₀ γ₀ hγmin γ_max hβ0 hβ1 hδ0 hδ1 hα0 j
  have hτ : 0 ≤ rgdStepSize g R f X₀ γ₀ γ_min γ_max β δ α j :=
    (rgdStepSize_pos g R f X₀ γ₀ hγmin γ_max β hδ0 α j).le
  have hq : 0 ≤ rgdQ g R f X₀ γ₀ γ_min γ_max β δ α (j + 1) :=
    le_trans zero_le_one (one_le_rgdQ g R f X₀ γ₀ γ_min γ_max β δ hα0 (j + 1))
  have hnonneg : 0 ≤ β * rgdStepSize g R f X₀ γ₀ γ_min γ_max β δ α j *
      ‖manifoldGrad g f (rgdIterate g R f X₀ γ₀ γ_min γ_max β δ α j)‖ ^ 2 /
        rgdQ g R f X₀ γ₀ γ_min γ_max β δ α (j + 1) := by positivity
  linarith

theorem rgdC_antitone
    (g : ContMDiffRiemannianMetric 𝓘(ℝ, Fin (n * k - k * (k + 1) / 2) → ℝ) m
      (Fin (n * k - k * (k + 1) / 2) → ℝ)
      (fun X : IndefiniteStiefel.IndefiniteStiefelManifold A J ↦
        TangentSpace 𝓘(ℝ, Fin (n * k - k * (k + 1) / 2) → ℝ) X))
    {R : TangentBundle 𝓘(ℝ, Fin (n * k - k * (k + 1) / 2) → ℝ)
        (IndefiniteStiefel.IndefiniteStiefelManifold A J) →
      IndefiniteStiefel.IndefiniteStiefelManifold A J}
    (hR : IsManifoldRetraction R)
    {f : IndefiniteStiefel.IndefiniteStiefelManifold A J → ℝ}
    (hf : ContMDiff 𝓘(ℝ, Fin (n * k - k * (k + 1) / 2) → ℝ) 𝓘(ℝ) 1 f)
    (X₀ : IndefiniteStiefel.IndefiniteStiefelManifold A J)
    (γ₀ : ℝ) {γ_min : ℝ} (hγmin : 0 < γ_min) (γ_max : ℝ)
    {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {α : ℝ} (hα0 : 0 ≤ α) :
    Antitone (rgdC g R f X₀ γ₀ γ_min γ_max β δ α) :=
  antitone_nat_of_succ_le
    (rgdC_succ_le g hR hf X₀ γ₀ hγmin γ_max hβ0 hβ1 hδ0 hδ1 hα0)

end BacktrackingAndSequence
end Algorithm1

/-! ### 2. Accumulation-Point Stationarity (`\cite[Thm. 5.7]{GSAS21}`) -/
section Stationarity
variable {n k : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {J : Matrix (Fin k) (Fin k) ℝ}
  [Fact A.IsSymm] [Fact J.IsSymm] [Fact (J * J = 1)] {m : ℕ∞ω}

private lemma contMDiff_tangentBundle_smul :
    ContMDiff
      (𝓘(ℝ, Fin (n * k - k * (k + 1) / 2) → ℝ).tangent.prod 𝓘(ℝ, ℝ))
      𝓘(ℝ, Fin (n * k - k * (k + 1) / 2) → ℝ).tangent ∞
      (fun q : TangentBundle 𝓘(ℝ, Fin (n * k - k * (k + 1) / 2) → ℝ)
          (IndefiniteStiefel.IndefiniteStiefelManifold A J) × ℝ ↦
        (⟨q.1.proj, q.2 • q.1.2⟩ :
          TangentBundle 𝓘(ℝ, Fin (n * k - k * (k + 1) / 2) → ℝ)
            (IndefiniteStiefel.IndefiniteStiefelManifold A J))) := by
  let E := Fin (n * k - k * (k + 1) / 2) → ℝ
  let I := 𝓘(ℝ, E)
  let M := IndefiniteStiefel.IndefiniteStiefelManifold A J
  intro q₀
  rw [Bundle.contMDiffAt_totalSpace_iff]
  have hproj : ContMDiffAt (I.tangent.prod 𝓘(ℝ, ℝ)) I ∞
      (fun q : TangentBundle I M × ℝ ↦ q.1.proj) q₀ :=
    ((Bundle.contMDiff_proj (TangentSpace I)).contMDiffAt (x := q₀.1)).comp q₀ contMDiffAt_fst
  refine ⟨hproj, ?_⟩
  let e := trivializationAt E (TangentSpace I) q₀.1.proj
  have hbase : q₀.1.proj ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' q₀.1.proj
  have hev : (fun q : TangentBundle I M × ℝ ↦ (e ⟨q.1.proj, q.2 • q.1.2⟩).2) =ᶠ[𝓝 q₀]
      fun q : TangentBundle I M × ℝ ↦ q.2 • (e q.1).2 := by
    have hopen : IsOpen {q : TangentBundle I M × ℝ | q.1.proj ∈ e.baseSet} :=
      e.open_baseSet.preimage
        ((FiberBundle.continuous_proj E (TangentSpace I)).comp continuous_fst)
    filter_upwards [hopen.mem_nhds hbase] with q hq
    have hlin : (e ⟨q.1.proj, q.2 • q.1.2⟩).2 =
        (e.linearEquivAt ℝ q.1.proj hq) (q.2 • q.1.2) :=
      (Trivialization.linearEquivAt_apply e q.1.proj hq (q.2 • q.1.2)).symm
    have hlin2 : (e q.1).2 = (e.linearEquivAt ℝ q.1.proj hq) q.1.2 :=
      (Trivialization.linearEquivAt_apply e q.1.proj hq q.1.2).symm
    rw [hlin, map_smul, ← hlin2]
  have hf_id : ContMDiffAt (I.tangent.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, E) ∞
      (fun q : TangentBundle I M × ℝ ↦ (e q.1).2) q₀ :=
    ((Bundle.contMDiffAt_totalSpace_iff.mp (contMDiffAt_id (I := I.tangent) (x := q₀.1))).2).comp
      q₀ contMDiffAt_fst
  exact (contMDiffAt_snd.smul hf_id).congr_of_eventuallyEq hev

private lemma tendsto_tangentNegGrad
    (g : ContMDiffRiemannianMetric 𝓘(ℝ, Fin (n * k - k * (k + 1) / 2) → ℝ) m
      (Fin (n * k - k * (k + 1) / 2) → ℝ)
      (fun X : IndefiniteStiefel.IndefiniteStiefelManifold A J ↦
        TangentSpace 𝓘(ℝ, Fin (n * k - k * (k + 1) / 2) → ℝ) X))
    {f : IndefiniteStiefel.IndefiniteStiefelManifold A J → ℝ}
    (hf : ContMDiff 𝓘(ℝ, Fin (n * k - k * (k + 1) / 2) → ℝ) 𝓘(ℝ) 1 f) :
    Continuous (fun X : IndefiniteStiefel.IndefiniteStiefelManifold A J ↦
      (⟨X, -manifoldGradOnBase g f X⟩ :
        TangentBundle 𝓘(ℝ, Fin (n * k - k * (k + 1) / 2) → ℝ)
          (IndefiniteStiefel.IndefiniteStiefelManifold A J))) := by
  let E := Fin (n * k - k * (k + 1) / 2) → ℝ
  let I := 𝓘(ℝ, E)
  let _ : IsManifold I (0 + 1) (TauCeti.WithMetric g) := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsContMDiffRiemannianBundle I 0 E (fun x : TauCeti.WithMetric g ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := m) (by simp)
  let ofWM : TauCeti.WithMetric g → IndefiniteStiefel.IndefiniteStiefelManifold A J :=
    TauCeti.WithMetric.ofWithMetric
  have hof1 : ContMDiff I I 1 ofWM := TauCeti.WithMetric.contMDiff_ofWithMetric (g := g) (k := 1)
  have hto0 : ContMDiff I I 0 (TauCeti.WithMetric.toWithMetric g) :=
    TauCeti.WithMetric.contMDiff_toWithMetric (g := g) (k := 0)
  have hf_with : ContMDiff I 𝓘(ℝ) (0 + 1) (f ∘ ofWM) := by
    rw [zero_add]; exact hf.comp hof1
  have hneg_with : ContMDiff I I.tangent 0
      (fun x : TauCeti.WithMetric g ↦
        (⟨x, -TauCeti.Manifold.mgradient I (f ∘ ofWM) x⟩ :
          TangentBundle I (TauCeti.WithMetric g))) :=
    TauCeti.Manifold.contMDiff_neg_mgradient hf_with
  have hof01 : ContMDiff I I (0 + 1) ofWM := by simpa only [zero_add] using hof1
  have htan_of : ContMDiff I.tangent I.tangent 0 (tangentMap I I ofWM) :=
    hof01.contMDiff_tangentMap le_rfl
  have hcomp : ContMDiff I I.tangent 0
      (tangentMap I I ofWM ∘
        (fun x : TauCeti.WithMetric g ↦
          (⟨x, -TauCeti.Manifold.mgradient I (f ∘ ofWM) x⟩ :
            TangentBundle I (TauCeti.WithMetric g))) ∘
        TauCeti.WithMetric.toWithMetric g) :=
    htan_of.comp (hneg_with.comp hto0)
  refine hcomp.continuous.congr fun X ↦ ?_
  change (⟨(TauCeti.WithMetric.toWithMetric g X).ofWithMetric,
      mfderiv I I ofWM (TauCeti.WithMetric.toWithMetric g X)
        (-TauCeti.Manifold.mgradient I (f ∘ ofWM) (TauCeti.WithMetric.toWithMetric g X))⟩ :
      TangentBundle I (IndefiniteStiefel.IndefiniteStiefelManifold A J)) =
    ⟨X, -manifoldGradOnBase g f X⟩
  simp [I, E, ofWM, manifoldGradOnBase_def, manifoldGrad_def]

private lemma continuous_neg_norm_manifoldGrad_sq
    (g : ContMDiffRiemannianMetric 𝓘(ℝ, Fin (n * k - k * (k + 1) / 2) → ℝ) m
      (Fin (n * k - k * (k + 1) / 2) → ℝ)
      (fun X : IndefiniteStiefel.IndefiniteStiefelManifold A J ↦
        TangentSpace 𝓘(ℝ, Fin (n * k - k * (k + 1) / 2) → ℝ) X))
    {f : IndefiniteStiefel.IndefiniteStiefelManifold A J → ℝ}
    (hf : ContMDiff 𝓘(ℝ, Fin (n * k - k * (k + 1) / 2) → ℝ) 𝓘(ℝ) 1 f) :
    Continuous (fun X : IndefiniteStiefel.IndefiniteStiefelManifold A J ↦
      -‖manifoldGrad g f X‖ ^ 2) := by
  let E := Fin (n * k - k * (k + 1) / 2) → ℝ
  let I := 𝓘(ℝ, E)
  let _ : IsManifold I 1 (TauCeti.WithMetric g) := IsManifold.of_le (n := ∞) (by simp)
  let ofWM : TauCeti.WithMetric g → IndefiniteStiefel.IndefiniteStiefelManifold A J :=
    TauCeti.WithMetric.ofWithMetric
  have hof1 : ContMDiff I I 1 ofWM := TauCeti.WithMetric.contMDiff_ofWithMetric (g := g) (k := 1)
  have hsq : Continuous (fun X : IndefiniteStiefel.IndefiniteStiefelManifold A J ↦
      ‖manifoldGrad g f X‖ ^ 2) :=
    (TauCeti.Manifold.continuous_norm_sq_mgradient (I := I) (hf.comp hof1)).comp
      (TauCeti.WithMetric.continuous_toWithMetric (g := g))
  exact hsq.neg

private lemma manifoldGrad_eq_zero_of_tendsto_step_zero
    (g : ContMDiffRiemannianMetric 𝓘(ℝ, Fin (n * k - k * (k + 1) / 2) → ℝ) m
      (Fin (n * k - k * (k + 1) / 2) → ℝ)
      (fun X : IndefiniteStiefel.IndefiniteStiefelManifold A J ↦
        TangentSpace 𝓘(ℝ, Fin (n * k - k * (k + 1) / 2) → ℝ) X))
    {R : TangentBundle 𝓘(ℝ, Fin (n * k - k * (k + 1) / 2) → ℝ)
        (IndefiniteStiefel.IndefiniteStiefelManifold A J) →
      IndefiniteStiefel.IndefiniteStiefelManifold A J}
    (hR : IsManifoldRetraction R)
    {f : IndefiniteStiefel.IndefiniteStiefelManifold A J → ℝ}
    (hf : ContMDiff 𝓘(ℝ, Fin (n * k - k * (k + 1) / 2) → ℝ) 𝓘(ℝ) 1 f)
    {X_seq : ℕ → IndefiniteStiefel.IndefiniteStiefelManifold A J}
    {c_seq γ_seq : ℕ → ℝ} {γ_min β δ : ℝ}
    (hγmin : 0 < γ_min) (hγ_ge : ∀ j, γ_min ≤ γ_seq j)
    (hβ : β < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hfc : ∀ j, f (X_seq j) ≤ c_seq j)
    {φ : ℕ → ℕ} {X_star : IndefiniteStiefel.IndefiniteStiefelManifold A J}
    (hX_lim : Tendsto (fun r ↦ X_seq (φ r)) atTop (𝓝 X_star))
    (hτ_lim : Tendsto
      (fun r ↦ armijoStepSize g R f (X_seq (φ r)) (c_seq (φ r)) (γ_seq (φ r)) β δ)
      atTop (𝓝 0)) :
    manifoldGrad g f X_star = 0 := by
  by_contra hv_ne
  let E := Fin (n * k - k * (k + 1) / 2) → ℝ
  let I := 𝓘(ℝ, E)
  let M := IndefiniteStiefel.IndefiniteStiefelManifold A J
  have hnorm_pos : 0 < ‖manifoldGrad g f X_star‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv_ne)
  let τ : ℕ → ℝ := fun r ↦
    armijoStepSize g R f (X_seq (φ r)) (c_seq (φ r)) (γ_seq (φ r)) β δ
  let ℓ : ℕ → ℕ := fun r ↦
    armijoStepIdx g R f (X_seq (φ r)) (c_seq (φ r)) (γ_seq (φ r)) β δ
  have hℓ_pos : ∀ᶠ r in atTop, 1 ≤ ℓ r := by
    filter_upwards [hτ_lim.eventually (gt_mem_nhds hγmin)] with r hr
    by_contra hlt
    have h0 : ℓ r = 0 := by omega
    have hτ0 : τ r = γ_seq (φ r) := by simp [τ, armijoStepSize_def, ℓ, h0]
    linarith [hγ_ge (φ r)]
  let τ_tilde : ℕ → ℝ := fun r ↦ γ_seq (φ r) * δ ^ (ℓ r - 1)
  have hτ_tilde_pos : ∀ r, 0 < τ_tilde r := fun r ↦
    mul_pos (lt_of_lt_of_le hγmin (hγ_ge (φ r))) (pow_pos hδ0 _)
  have hτ_tilde_lim : Tendsto τ_tilde atTop (𝓝 0) := by
    have heq : ∀ᶠ r in atTop, τ_tilde r = τ r / δ := by
      filter_upwards [hℓ_pos] with r hr
      have hpow : δ ^ (ℓ r) = δ ^ (ℓ r - 1) * δ := by
        rw [← pow_succ, Nat.sub_add_cancel hr]
      dsimp only [τ_tilde, τ]
      rw [armijoStepSize_def]
      change γ_seq (φ r) * δ ^ (ℓ r - 1) = (γ_seq (φ r) * δ ^ (ℓ r)) / δ
      rw [hpow, ← mul_assoc, mul_div_cancel_right₀ _ hδ0.ne']
    exact (tendsto_congr' heq).mpr (by simpa using hτ_lim.div_const δ)
  have hfail : ∀ᶠ r in atTop,
      -β * ‖manifoldGrad g f (X_seq (φ r))‖ ^ 2 <
        (f (R ⟨X_seq (φ r), τ_tilde r • (-manifoldGradOnBase g f (X_seq (φ r)))⟩) -
          f (X_seq (φ r))) / τ_tilde r := by
    filter_upwards [hℓ_pos] with r hr
    have hlt_idx : ℓ r - 1 < ℓ r := Nat.sub_lt hr zero_lt_one
    have hf_fail := armijoStepIdx_lt_fail g hR hf
      (lt_of_lt_of_le hγmin (hγ_ge (φ r))) hβ hδ0 hδ1 (hfc (φ r)) hlt_idx
    have h1 : f (X_seq (φ r)) - β * τ_tilde r * ‖manifoldGrad g f (X_seq (φ r))‖ ^ 2 <
        f (R ⟨X_seq (φ r), τ_tilde r • (-manifoldGradOnBase g f (X_seq (φ r)))⟩) := by
      linarith [hfc (φ r)]
    rw [lt_div_iff₀ (hτ_tilde_pos r)]
    linarith
  let p_seq : ℕ → TangentBundle I M := fun r ↦ ⟨X_seq (φ r), -manifoldGradOnBase g f (X_seq (φ r))⟩
  let p_star : TangentBundle I M := ⟨X_star, -manifoldGradOnBase g f X_star⟩
  have hp_lim : Tendsto p_seq atTop (𝓝 p_star) :=
    (tendsto_tangentNegGrad g hf).continuousAt.tendsto.comp hX_lim
  let ψ : TangentBundle I M × ℝ → ℝ := fun q ↦ f (R ⟨q.1.proj, q.2 • q.1.2⟩)
  have hψ_cmd : ContMDiff (I.tangent.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ) 1 ψ :=
    hf.comp ((hR.contMDiff.of_le (by simp)).comp (contMDiff_tangentBundle_smul.of_le (by simp)))
  let eTB := chartAt (ModelProd E E) p_star
  let h : (E × E) × ℝ → ℝ := fun u ↦ ψ (eTB.symm u.1, u.2)
  have heTB_cmd : ContMDiffOn 𝓘(ℝ, E × E) I.tangent ∞
      (fun x : E × E ↦ eTB.symm x) eTB.target :=
    contMDiffOn_chart_symm (I := I.tangent) (x := p_star)
  have hh_cd : ContDiffOn ℝ 1 h
      ((eTB.target : Set (E × E)) ×ˢ (Set.univ : Set ℝ)) := by
    rw [← contMDiffOn_iff_contDiffOn]
    have he_prod : ContMDiffOn 𝓘(ℝ, (E × E) × ℝ)
        (I.tangent.prod 𝓘(ℝ, ℝ)) 1
        (fun u : (E × E) × ℝ ↦ (eTB.symm u.1, u.2))
        ((eTB.target : Set (E × E)) ×ˢ (Set.univ : Set ℝ)) := by
      rw [← contMDiffOn_prod_modelWithCornersSelf_iff]
      exact (heTB_cmd.of_le (by simp)).prodMap contMDiffOn_id
    exact hψ_cmd.comp_contMDiffOn he_prod
  have hopen : IsOpen ((eTB.target : Set (E × E)) ×ˢ (Set.univ : Set ℝ)) :=
    (eTB.open_target : IsOpen (eTB.target : Set (E × E))).prod isOpen_univ
  have hfderiv_cont : ContinuousOn (fderiv ℝ h)
      ((eTB.target : Set (E × E)) ×ˢ (Set.univ : Set ℝ)) :=
    hh_cd.continuousOn_fderiv_of_isOpen hopen le_rfl
  let pt : TangentBundle I M → E × E := fun p ↦ eTB p
  have hmvt : ∀ᶠ r in atTop, ∃ θ ∈ Set.Ioo 0 (τ_tilde r),
      fderiv ℝ h (pt (p_seq r), θ) (0, 1) =
        (ψ (p_seq r, τ_tilde r) - ψ (p_seq r, 0)) / τ_tilde r := by
    have hp_src : ∀ᶠ r in atTop, p_seq r ∈ eTB.source :=
      hp_lim (eTB.open_source.mem_nhds (mem_chart_source (ModelProd E E) p_star))
    filter_upwards [hp_src] with r hr
    have hdiff_s : ∀ s : ℝ, HasDerivAt (fun t ↦ ψ (p_seq r, t))
        (fderiv ℝ h (pt (p_seq r), s) (0, 1)) s := fun s ↦ by
      have hm_mem : (pt (p_seq r), s) ∈ (eTB.target : Set (E × E)) ×ˢ (Set.univ : Set ℝ) :=
        ⟨eTB.map_source hr, Set.mem_univ s⟩
      have hdiff_h : DifferentiableAt ℝ h (pt (p_seq r), s) :=
        ((hh_cd (pt (p_seq r), s) hm_mem).differentiableWithinAt (by simp)).differentiableAt
          (hopen.mem_nhds hm_mem)
      have hline : HasDerivAt (fun t : ℝ ↦ (pt (p_seq r), t)) ((0 : E × E), (1 : ℝ)) s :=
        (hasDerivAt_const s (pt (p_seq r))).prodMk (hasDerivAt_id s)
      have hcomp := hdiff_h.hasFDerivAt.comp_hasDerivAt s hline
      refine hcomp.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ ?_)
      simp [h, pt, eTB.left_inv hr]
    have hmvt0 := exists_hasDerivAt_eq_slope (fun t ↦ ψ (p_seq r, t))
      (fun t ↦ fderiv ℝ h (pt (p_seq r), t) (0, 1)) (hτ_tilde_pos r)
      ((continuous_iff_continuousAt.mpr fun t ↦ (hdiff_s t).continuousAt).continuousOn)
      (fun t _ ↦ hdiff_s t)
    simpa [sub_zero] using hmvt0
  have hmvt_lim : Tendsto (fun r ↦ (ψ (p_seq r, τ_tilde r) - ψ (p_seq r, 0)) / τ_tilde r)
      atTop (𝓝 (fderiv ℝ h (pt p_star, 0) (0, 1))) := by
    classical
    let P : ℕ → ℝ → Prop := fun r θ ↦
      θ ∈ Set.Ioo 0 (τ_tilde r) ∧
        fderiv ℝ h (pt (p_seq r), θ) (0, 1) =
          (ψ (p_seq r, τ_tilde r) - ψ (p_seq r, 0)) / τ_tilde r
    let θ : ℕ → ℝ := fun r ↦
      if hex : ∃ t, P r t then hex.choose else 0
    have hθ_spec : ∀ᶠ r in atTop, P r (θ r) := by
      filter_upwards [hmvt] with r hr
      dsimp only [θ]
      rw [dite_eq_left_of_eq_true (eq_true hr)]
      exact hr.choose_spec
    have hθ_lim : Tendsto θ atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hτ_tilde_lim
        (by filter_upwards [hθ_spec] with r hr; exact hr.1.1.le)
        (by filter_upwards [hθ_spec] with r hr; exact hr.1.2.le)
    have heTB_cont : ContinuousAt pt p_star :=
      eTB.continuousAt (mem_chart_source (ModelProd E E) p_star)
    have hpair_lim : Tendsto (fun r ↦ (pt (p_seq r), θ r)) atTop (𝓝 (pt p_star, (0 : ℝ))) :=
      (heTB_cont.tendsto.comp hp_lim).prodMk_nhds hθ_lim
    have hm_star : (pt p_star, (0 : ℝ)) ∈ (eTB.target : Set (E × E)) ×ˢ (Set.univ : Set ℝ) :=
      ⟨eTB.map_source (mem_chart_source (ModelProd E E) p_star), Set.mem_univ 0⟩
    have hcont_at : ContinuousAt (fderiv ℝ h) (pt p_star, (0 : ℝ)) :=
      hfderiv_cont.continuousAt (hopen.mem_nhds hm_star)
    have heval_lim : Tendsto (fun r ↦ fderiv ℝ h (pt (p_seq r), θ r) (0, 1))
        atTop (𝓝 (fderiv ℝ h (pt p_star, 0) (0, 1))) :=
      (hcont_at.clm_apply continuousAt_const).tendsto.comp hpair_lim
    refine (tendsto_congr' ?_).mp heval_lim
    filter_upwards [hθ_spec] with r hr
    exact hr.2
  have hstar_eq : fderiv ℝ h (pt p_star, 0) (0, 1) = -‖manifoldGrad g f X_star‖ ^ 2 := by
    have hdiff_star : HasDerivAt (fun t ↦ ψ (p_star, t))
        (fderiv ℝ h (pt p_star, 0) (0, 1)) 0 := by
      have hm_star : (pt p_star, (0 : ℝ)) ∈ (eTB.target : Set (E × E)) ×ˢ (Set.univ : Set ℝ) :=
        ⟨eTB.map_source (mem_chart_source (ModelProd E E) p_star), Set.mem_univ 0⟩
      have hdiff_h : DifferentiableAt ℝ h (pt p_star, (0 : ℝ)) :=
        ((hh_cd (pt p_star, (0 : ℝ)) hm_star).differentiableWithinAt (by simp)).differentiableAt
          (hopen.mem_nhds hm_star)
      have hline : HasDerivAt (fun t : ℝ ↦ (pt p_star, t)) ((0 : E × E), (1 : ℝ)) 0 :=
        (hasDerivAt_const (0 : ℝ) (pt p_star)).prodMk (hasDerivAt_id (0 : ℝ))
      have hcomp := hdiff_h.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hline
      refine hcomp.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ ?_)
      simp [h, pt, eTB.left_inv (mem_chart_source (ModelProd E E) p_star)]
    exact hdiff_star.unique (hasDerivAt_retraction_cost g hR hf X_star)
  have hrhs_lim : Tendsto
      (fun r ↦ (f (R ⟨X_seq (φ r), τ_tilde r • (-manifoldGradOnBase g f (X_seq (φ r)))⟩) -
        f (X_seq (φ r))) / τ_tilde r)
      atTop (𝓝 (-‖manifoldGrad g f X_star‖ ^ 2)) := by
    have hcongr : (fun r ↦ (ψ (p_seq r, τ_tilde r) - ψ (p_seq r, 0)) / τ_tilde r) =
        (fun r ↦ (f (R ⟨X_seq (φ r), τ_tilde r • (-manifoldGradOnBase g f (X_seq (φ r)))⟩) -
          f (X_seq (φ r))) / τ_tilde r) := by
      ext r
      simp [ψ, p_seq, hR.zero]
    rw [← hcongr, ← hstar_eq]
    exact hmvt_lim
  have hneg_sq_cont : Continuous (fun X : M ↦ -‖manifoldGrad g f X‖ ^ 2) :=
    continuous_neg_norm_manifoldGrad_sq g hf
  have hlhs_lim : Tendsto (fun r ↦ -β * ‖manifoldGrad g f (X_seq (φ r))‖ ^ 2)
      atTop (𝓝 (-β * ‖manifoldGrad g f X_star‖ ^ 2)) := by
    have h1 := (tendsto_const_nhds (x := β)).mul (hneg_sq_cont.continuousAt.tendsto.comp hX_lim)
    simpa [neg_mul] using h1
  have hle_lim : -β * ‖manifoldGrad g f X_star‖ ^ 2 ≤ -‖manifoldGrad g f X_star‖ ^ 2 :=
    le_of_tendsto_of_tendsto hlhs_lim hrhs_lim
      (by filter_upwards [hfail] with r hr; exact hr.le)
  nlinarith

/-- Continuity of the squared Riemannian gradient norm `X ↦ ‖manifoldGrad g f X‖ ^ 2`. -/
theorem continuous_norm_manifoldGrad_sq
    (g : ContMDiffRiemannianMetric 𝓘(ℝ, Fin (n * k - k * (k + 1) / 2) → ℝ) m
      (Fin (n * k - k * (k + 1) / 2) → ℝ)
      (fun X : IndefiniteStiefel.IndefiniteStiefelManifold A J ↦
        TangentSpace 𝓘(ℝ, Fin (n * k - k * (k + 1) / 2) → ℝ) X))
    {f : IndefiniteStiefel.IndefiniteStiefelManifold A J → ℝ}
    (hf : ContMDiff 𝓘(ℝ, Fin (n * k - k * (k + 1) / 2) → ℝ) 𝓘(ℝ) 1 f) :
    Continuous (fun X : IndefiniteStiefel.IndefiniteStiefelManifold A J ↦
      ‖manifoldGrad g f X‖ ^ 2) := by
  simpa using (continuous_neg_norm_manifoldGrad_sq g hf).neg

/-- Vanishing step size along a convergent subsequence implies Riemannian stationarity of the
limit (`\cite[Thm. 5.7]{GSAS21}`). -/
theorem manifoldGrad_eq_zero_of_subseq_step_tendsto_zero
    (g : ContMDiffRiemannianMetric 𝓘(ℝ, Fin (n * k - k * (k + 1) / 2) → ℝ) m
      (Fin (n * k - k * (k + 1) / 2) → ℝ)
      (fun X : IndefiniteStiefel.IndefiniteStiefelManifold A J ↦
        TangentSpace 𝓘(ℝ, Fin (n * k - k * (k + 1) / 2) → ℝ) X))
    {R : TangentBundle 𝓘(ℝ, Fin (n * k - k * (k + 1) / 2) → ℝ)
        (IndefiniteStiefel.IndefiniteStiefelManifold A J) →
      IndefiniteStiefel.IndefiniteStiefelManifold A J}
    (hR : IsManifoldRetraction R)
    {f : IndefiniteStiefel.IndefiniteStiefelManifold A J → ℝ}
    (hf : ContMDiff 𝓘(ℝ, Fin (n * k - k * (k + 1) / 2) → ℝ) 𝓘(ℝ) 1 f)
    {X_seq : ℕ → IndefiniteStiefel.IndefiniteStiefelManifold A J}
    {c_seq γ_seq : ℕ → ℝ} {γ_min β δ : ℝ}
    (hγmin : 0 < γ_min) (hγ_ge : ∀ j, γ_min ≤ γ_seq j)
    (hβ : β < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hfc : ∀ j, f (X_seq j) ≤ c_seq j)
    {φ : ℕ → ℕ} {X_star : IndefiniteStiefel.IndefiniteStiefelManifold A J}
    (hX_lim : Tendsto (fun r ↦ X_seq (φ r)) atTop (𝓝 X_star))
    (hτ_lim : Tendsto
      (fun r ↦ armijoStepSize g R f (X_seq (φ r)) (c_seq (φ r)) (γ_seq (φ r)) β δ)
      atTop (𝓝 0)) :
    manifoldGrad g f X_star = 0 :=
  manifoldGrad_eq_zero_of_tendsto_step_zero g hR hf hγmin hγ_ge hβ hδ0 hδ1 hfc hX_lim hτ_lim

end Stationarity

end Papers.arxiv_2509_16113

end

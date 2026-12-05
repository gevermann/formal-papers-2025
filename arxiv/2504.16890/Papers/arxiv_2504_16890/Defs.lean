module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lauren Conger, Franca Hoffmann, Ricardo
   Baptista, Eric Mazumdar, "Computing Optimal Transport Plans via Min-Max Gradient Flows",
   arXiv:2504.16890, https://arxiv.org/abs/2504.16890. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.InternalEnergy.Basic
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Space

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import TauCeti.Analysis.Calculus.FDeriv.Norm
import TauCeti.Analysis.Normed.Group.Basic
import TauCeti.MeasureTheory.OptimalTransport.Cost.Quadratic
import TauCeti.Probability.Distributions.Gaussian.Density

/-!
# Core Definitions for Min-Max Gradient Flows in Optimal Transport

This module defines the canonical Wasserstein-2 carriers, entropic energies, marginal entropies,
normalization constants, displacement-convexity predicates, and standing assumptions for the
formalization of *Computing Optimal Transport Plans via Min-Max Gradient Flows*
(`arXiv:2504.16890`).

## Main declarations

* `Papers.arxiv_2504_16890.marginalFst`, `Papers.arxiv_2504_16890.marginalSnd`: coordinate
  marginals of probability measures on `WithLp 2 (EuclideanSpace ℝ (Fin d_x) × ...)`
  (`\pi_{i\#}\rho`).
* `Papers.arxiv_2504_16890.otCostENN`, `Papers.arxiv_2504_16890.otCost`,
  `Papers.arxiv_2504_16890.IsOptimalOTPlan`: the Kantorovich optimal transport cost `c^*` and
  optimal plan predicate `\Gamma^*(\mu, \nu)`.
* `Papers.arxiv_2504_16890.IsDisplacementConvexPaper`,
  `Papers.arxiv_2504_16890.IsDisplacementConvex`: literal paper displacement-convexity
  predicate (`def:displacement_convexity`) and standard McCann displacement convexity.
* `Papers.arxiv_2504_16890.entropicEnergy`, `Papers.arxiv_2504_16890.reverseEntropicEnergy`,
  `Papers.arxiv_2504_16890.marginalEntropyFst`, `Papers.arxiv_2504_16890.marginalEntropySnd`,
  `Papers.arxiv_2504_16890.dualEnergy`, `Papers.arxiv_2504_16890.klResidual`: the entropic
  energies `E`, `\tilde E`, marginal entropies `\mathcal{H}_1, \mathcal{H}_2`, best-response
  value `E_d(\Lambda)`, and KL residual `V(\Lambda)`.
* `Papers.arxiv_2504_16890.normConstZ`, `Papers.arxiv_2504_16890.normConstZ₁`,
  `Papers.arxiv_2504_16890.normConstZ₂`, `Papers.arxiv_2504_16890.boltzmannProductMeasure`:
  partition functions `Z, Z_1, Z_2` and Gibbs product measure `\sigma[\Lambda]`.
* `Papers.arxiv_2504_16890.AssumpAdmissible`, `Papers.arxiv_2504_16890.AssumpConvex`,
  `Papers.arxiv_2504_16890.AssumpUniqueMinimizer`: standing Assumptions 3.1, 3.2, and 3.3.

## Source correspondence

* Section 2.1–2.3 (`arxiv.tex:82-170`): `otCost`, `IsOptimalOTPlan`, `IsDisplacementConvexPaper`,
  `entropicEnergy`, `reverseEntropicEnergy`, `bestResponse`.
* Section 3 (`arxiv.tex:173-187`): `AssumpAdmissible`, `AssumpConvex`, `AssumpUniqueMinimizer`.
* Section 3.1 (`arxiv.tex:199-202`): `marginalEntropyFst`, `marginalEntropySnd`.
* Section 3.2 (`arxiv.tex:250-266, 291-301, 391-393`): `dualEnergy`, `klResidual`, `normConstZ`,
  `normConstZ₁`, `normConstZ₂`, `boltzmannProductMeasure`.
* Section 3.3 (`arxiv.tex:468-470`): `IsBestResponseODECurve`.

## Formalization Notes

* `def:displacement_convexity` (`arxiv.tex:97-104`) writes `+ (λ/2) 𝒲₂(ρ₀, ρ₁)^2` without the
  `s(1-s)` factor and omits `s ∈ [0,1]`; both literal `IsDisplacementConvexPaper` and standard
  McCann `IsDisplacementConvex` are defined here so downstream refutations cover both versions.
-/

public section

noncomputable section

open Filter InformationTheory MeasureTheory Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2504_16890

/-! ### Ground spaces, projections, and joint/product bridges -/

/-- Canonical coordinate projection onto the first Euclidean factor of `WithLp 2 (E₁ × E₂)`. -/
def jointProjLeft (d_x d_y : ℕ) :
    WithLp 2 (EuclideanSpace ℝ (Fin d_x) × EuclideanSpace ℝ (Fin d_y)) →L[ℝ]
      EuclideanSpace ℝ (Fin d_x) :=
  (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin d_x)) (EuclideanSpace ℝ (Fin d_y))).comp
    (WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ (Fin d_x))
      (EuclideanSpace ℝ (Fin d_y))).toContinuousLinearMap

/-- Canonical coordinate projection onto the second Euclidean factor of `WithLp 2 (E₁ × E₂)`. -/
def jointProjRight (d_x d_y : ℕ) :
    WithLp 2 (EuclideanSpace ℝ (Fin d_x) × EuclideanSpace ℝ (Fin d_y)) →L[ℝ]
      EuclideanSpace ℝ (Fin d_y) :=
  (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin d_x)) (EuclideanSpace ℝ (Fin d_y))).comp
    (WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ (Fin d_x))
      (EuclideanSpace ℝ (Fin d_y))).toContinuousLinearMap

theorem jointProjLeft_def (d_x d_y : ℕ) :
    jointProjLeft d_x d_y =
      (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin d_x)) (EuclideanSpace ℝ (Fin d_y))).comp
        (WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ (Fin d_x))
          (EuclideanSpace ℝ (Fin d_y))).toContinuousLinearMap :=
  (rfl)

theorem jointProjRight_def (d_x d_y : ℕ) :
    jointProjRight d_x d_y =
      (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin d_x)) (EuclideanSpace ℝ (Fin d_y))).comp
        (WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ (Fin d_x))
          (EuclideanSpace ℝ (Fin d_y))).toContinuousLinearMap :=
  (rfl)

@[simp]
theorem jointProjLeft_apply {d_x d_y : ℕ}
    (z : WithLp 2 (EuclideanSpace ℝ (Fin d_x) × EuclideanSpace ℝ (Fin d_y))) :
    jointProjLeft d_x d_y z = (WithLp.ofLp z).1 :=
  (rfl)

@[simp]
theorem jointProjRight_apply {d_x d_y : ℕ}
    (z : WithLp 2 (EuclideanSpace ℝ (Fin d_x) × EuclideanSpace ℝ (Fin d_y))) :
    jointProjRight d_x d_y z = (WithLp.ofLp z).2 :=
  (rfl)

/-- Convert a measure on `WithLp 2 (E₁ × E₂)` to a measure on `E₁ × E₂`. -/
def couplingOfJoint {E₁ E₂ : Type*} [MeasurableSpace E₁] [MeasurableSpace E₂]
    (ρ : Measure (WithLp 2 (E₁ × E₂))) : Measure (E₁ × E₂) :=
  ρ.map (MeasurableEquiv.toLp 2 (E₁ × E₂)).symm

/-- Convert a coupling measure on `E₁ × E₂` to a measure on `WithLp 2 (E₁ × E₂)`. -/
def jointOfCoupling {E₁ E₂ : Type*} [MeasurableSpace E₁] [MeasurableSpace E₂]
    (γ : Measure (E₁ × E₂)) : Measure (WithLp 2 (E₁ × E₂)) :=
  γ.map (MeasurableEquiv.toLp 2 (E₁ × E₂))

theorem couplingOfJoint_def {E₁ E₂ : Type*} [MeasurableSpace E₁] [MeasurableSpace E₂]
    (ρ : Measure (WithLp 2 (E₁ × E₂))) :
    couplingOfJoint ρ = ρ.map (MeasurableEquiv.toLp 2 (E₁ × E₂)).symm :=
  (rfl)

theorem jointOfCoupling_def {E₁ E₂ : Type*} [MeasurableSpace E₁] [MeasurableSpace E₂]
    (γ : Measure (E₁ × E₂)) :
    jointOfCoupling γ = γ.map (MeasurableEquiv.toLp 2 (E₁ × E₂)) :=
  (rfl)

@[simp]
theorem couplingOfJoint_jointOfCoupling {E₁ E₂ : Type*} [MeasurableSpace E₁] [MeasurableSpace E₂]
    (γ : Measure (E₁ × E₂)) :
    couplingOfJoint (jointOfCoupling γ) = γ := by
  rw [couplingOfJoint_def, jointOfCoupling_def,
    Measure.map_map (MeasurableEquiv.measurable _) (MeasurableEquiv.measurable _)]
  simp

@[simp]
theorem jointOfCoupling_couplingOfJoint {E₁ E₂ : Type*} [MeasurableSpace E₁] [MeasurableSpace E₂]
    (ρ : Measure (WithLp 2 (E₁ × E₂))) :
    jointOfCoupling (couplingOfJoint ρ) = ρ := by
  rw [jointOfCoupling_def, couplingOfJoint_def,
    Measure.map_map (MeasurableEquiv.measurable _) (MeasurableEquiv.measurable _)]
  simp

@[simp]
theorem isProbabilityMeasure_jointOfCoupling {E₁ E₂ : Type*} [MeasurableSpace E₁]
    [MeasurableSpace E₂] (γ : Measure (E₁ × E₂)) [IsProbabilityMeasure γ] :
    IsProbabilityMeasure (jointOfCoupling γ) := by
  rw [jointOfCoupling_def]
  exact (Measure.isProbabilityMeasure_map_iff (MeasurableEquiv.measurable _).aemeasurable).2
    inferInstance

@[simp]
theorem isProbabilityMeasure_couplingOfJoint {E₁ E₂ : Type*} [MeasurableSpace E₁]
    [MeasurableSpace E₂] (ρ : Measure (WithLp 2 (E₁ × E₂))) [IsProbabilityMeasure ρ] :
    IsProbabilityMeasure (couplingOfJoint ρ) := by
  rw [couplingOfJoint_def]
  exact (Measure.isProbabilityMeasure_map_iff (MeasurableEquiv.measurable _).aemeasurable).2
    inferInstance

/-- First marginal of a probability measure on `WithLp 2 (ℝ^{d_x} × ℝ^{d_y})`. -/
def marginalFst {d_x d_y : ℕ}
    (ρ : ProbabilityMeasure (WithLp 2 (EuclideanSpace ℝ (Fin d_x) × EuclideanSpace ℝ (Fin d_y)))) :
    ProbabilityMeasure (EuclideanSpace ℝ (Fin d_x)) :=
  ρ.map (jointProjLeft d_x d_y)

/-- Second marginal of a probability measure on `WithLp 2 (ℝ^{d_x} × ℝ^{d_y})`. -/
def marginalSnd {d_x d_y : ℕ}
    (ρ : ProbabilityMeasure (WithLp 2 (EuclideanSpace ℝ (Fin d_x) × EuclideanSpace ℝ (Fin d_y)))) :
    ProbabilityMeasure (EuclideanSpace ℝ (Fin d_y)) :=
  ρ.map (jointProjRight d_x d_y)

theorem marginalFst_def {d_x d_y : ℕ}
    (ρ : ProbabilityMeasure (WithLp 2 (EuclideanSpace ℝ (Fin d_x) × EuclideanSpace ℝ (Fin d_y)))) :
    marginalFst ρ = ρ.map (jointProjLeft d_x d_y) :=
  (rfl)

theorem marginalSnd_def {d_x d_y : ℕ}
    (ρ : ProbabilityMeasure (WithLp 2 (EuclideanSpace ℝ (Fin d_x) × EuclideanSpace ℝ (Fin d_y)))) :
    marginalSnd ρ = ρ.map (jointProjRight d_x d_y) :=
  (rfl)

@[simp]
theorem coe_marginalFst {d_x d_y : ℕ}
    (ρ : ProbabilityMeasure (WithLp 2 (EuclideanSpace ℝ (Fin d_x) × EuclideanSpace ℝ (Fin d_y)))) :
    (marginalFst ρ).toMeasure = ρ.toMeasure.map (jointProjLeft d_x d_y) := by
  rw [marginalFst_def, ProbabilityMeasure.toMeasure_map]

@[simp]
theorem coe_marginalSnd {d_x d_y : ℕ}
    (ρ : ProbabilityMeasure (WithLp 2 (EuclideanSpace ℝ (Fin d_x) × EuclideanSpace ℝ (Fin d_y)))) :
    (marginalSnd ρ).toMeasure = ρ.toMeasure.map (jointProjRight d_x d_y) := by
  rw [marginalSnd_def, ProbabilityMeasure.toMeasure_map]

@[simp]
theorem continuous_marginalFst (d_x d_y : ℕ) :
    Continuous (marginalFst (d_x := d_x) (d_y := d_y)) := by
  rw [show (marginalFst (d_x := d_x) (d_y := d_y)) = fun ν ↦ ν.map (jointProjLeft d_x d_y) from
    funext marginalFst_def]
  exact ProbabilityMeasure.continuous_map (jointProjLeft d_x d_y).continuous

@[simp]
theorem continuous_marginalSnd (d_x d_y : ℕ) :
    Continuous (marginalSnd (d_x := d_x) (d_y := d_y)) := by
  rw [show (marginalSnd (d_x := d_x) (d_y := d_y)) = fun ν ↦ ν.map (jointProjRight d_x d_y) from
    funext marginalSnd_def]
  exact ProbabilityMeasure.continuous_map (jointProjRight d_x d_y).continuous

@[simp]
theorem couplingOfJoint_fst {d_x d_y : ℕ}
    (ρ : ProbabilityMeasure (WithLp 2 (EuclideanSpace ℝ (Fin d_x) × EuclideanSpace ℝ (Fin d_y)))) :
    (couplingOfJoint ρ.toMeasure).fst = (marginalFst ρ).toMeasure := by
  rw [Measure.fst, couplingOfJoint_def,
    Measure.map_map measurable_fst (MeasurableEquiv.measurable _), coe_marginalFst]
  rfl

@[simp]
theorem couplingOfJoint_snd {d_x d_y : ℕ}
    (ρ : ProbabilityMeasure (WithLp 2 (EuclideanSpace ℝ (Fin d_x) × EuclideanSpace ℝ (Fin d_y)))) :
    (couplingOfJoint ρ.toMeasure).snd = (marginalSnd ρ).toMeasure := by
  rw [Measure.snd, couplingOfJoint_def,
    Measure.map_map measurable_snd (MeasurableEquiv.measurable _), coe_marginalSnd]
  rfl

@[simp]
theorem marginalFst_jointOfCoupling {d_x d_y : ℕ}
    (γ : Measure (EuclideanSpace ℝ (Fin d_x) × EuclideanSpace ℝ (Fin d_y)))
    [IsProbabilityMeasure γ] :
    (marginalFst (⟨jointOfCoupling γ, isProbabilityMeasure_jointOfCoupling γ⟩ :
      ProbabilityMeasure
        (WithLp 2 (EuclideanSpace ℝ (Fin d_x) × EuclideanSpace ℝ (Fin d_y))))).toMeasure =
      γ.fst := by
  refine (coe_marginalFst _).trans ?_
  change (jointOfCoupling γ).map (jointProjLeft d_x d_y) = γ.fst
  rw [jointOfCoupling_def,
    Measure.map_map (jointProjLeft d_x d_y).continuous.measurable (MeasurableEquiv.measurable _)]
  rfl

@[simp]
theorem marginalSnd_jointOfCoupling {d_x d_y : ℕ}
    (γ : Measure (EuclideanSpace ℝ (Fin d_x) × EuclideanSpace ℝ (Fin d_y)))
    [IsProbabilityMeasure γ] :
    (marginalSnd (⟨jointOfCoupling γ, isProbabilityMeasure_jointOfCoupling γ⟩ :
      ProbabilityMeasure
        (WithLp 2 (EuclideanSpace ℝ (Fin d_x) × EuclideanSpace ℝ (Fin d_y))))).toMeasure =
      γ.snd := by
  refine (coe_marginalSnd _).trans ?_
  change (jointOfCoupling γ).map (jointProjRight d_x d_y) = γ.snd
  rw [jointOfCoupling_def,
    Measure.map_map (jointProjRight d_x d_y).continuous.measurable (MeasurableEquiv.measurable _)]
  rfl

/-- A probability measure on `WithLp 2 (E₁ × E₂)` has finite second moment iff both marginals do. -/
theorem hasFiniteMoment_two_iff_marginals {d_x d_y : ℕ}
    (ρ : ProbabilityMeasure (WithLp 2 (EuclideanSpace ℝ (Fin d_x) × EuclideanSpace ℝ (Fin d_y)))) :
    TauCeti.HasFiniteMoment 2 ρ.toMeasure ↔
      TauCeti.HasFiniteMoment 2 (marginalFst ρ).toMeasure ∧
        TauCeti.HasFiniteMoment 2 (marginalSnd ρ).toMeasure := by
  rw [TauCeti.hasFiniteMoment_iff_lintegral_edist_rpow_ne_top two_ne_zero ENNReal.ofNat_ne_top 0,
    TauCeti.hasFiniteMoment_iff_lintegral_edist_rpow_ne_top two_ne_zero ENNReal.ofNat_ne_top 0,
    TauCeti.hasFiniteMoment_iff_lintegral_edist_rpow_ne_top two_ne_zero ENNReal.ofNat_ne_top 0]
  simp only [ENNReal.toReal_ofNat, edist_zero_left, coe_marginalFst, coe_marginalSnd]
  rw [lintegral_map (by fun_prop) (jointProjLeft d_x d_y).continuous.measurable,
    lintegral_map (by fun_prop) (jointProjRight d_x d_y).continuous.measurable]
  have hsq : ∀ z : WithLp 2 (EuclideanSpace ℝ (Fin d_x) × EuclideanSpace ℝ (Fin d_y)),
      (‖z‖₊ : ℝ≥0∞) ^ (2 : ℝ) =
        (‖jointProjLeft d_x d_y z‖₊ : ℝ≥0∞) ^ (2 : ℝ) +
          (‖jointProjRight d_x d_y z‖₊ : ℝ≥0∞) ^ (2 : ℝ) := by
    intro z
    have hn : ‖z‖ ^ 2 = ‖jointProjLeft d_x d_y z‖ ^ 2 + ‖jointProjRight d_x d_y z‖ ^ 2 := by
      simpa [jointProjLeft_apply, jointProjRight_apply] using WithLp.prod_norm_sq_eq_of_L2 z
    have hpow : ∀ (a : ℝ), 0 ≤ a → ENNReal.ofReal a ^ (2 : ℝ) = ENNReal.ofReal (a ^ 2) := by
      intro a ha
      rw [ENNReal.rpow_two, ENNReal.ofReal_pow ha]
    have hz : (‖z‖₊ : ℝ≥0∞) = ENNReal.ofReal ‖z‖ := by
      rw [← ENNReal.ofReal_coe_nnreal, coe_nnNorm]
    have hx : (‖jointProjLeft d_x d_y z‖₊ : ℝ≥0∞) = ENNReal.ofReal ‖jointProjLeft d_x d_y z‖ := by
      rw [← ENNReal.ofReal_coe_nnreal, coe_nnNorm]
    have hy :
        (‖jointProjRight d_x d_y z‖₊ : ℝ≥0∞) = ENNReal.ofReal ‖jointProjRight d_x d_y z‖ := by
      rw [← ENNReal.ofReal_coe_nnreal, coe_nnNorm]
    rw [hz, hx, hy, hpow _ (norm_nonneg _), hpow _ (norm_nonneg _), hpow _ (norm_nonneg _), hn,
      ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)]
  rw [lintegral_congr hsq, lintegral_add_left (by fun_prop), ENNReal.add_ne_top]

/-- Package a coupling `γ` whose marginals lie in `P₂` as a point in `WassersteinSpace 2`. -/
def wassersteinOfCoupling {d_x d_y : ℕ}
    (γ : Measure (EuclideanSpace ℝ (Fin d_x) × EuclideanSpace ℝ (Fin d_y)))
    [IsProbabilityMeasure γ]
    (h1 : TauCeti.HasFiniteMoment 2 γ.fst) (h2 : TauCeti.HasFiniteMoment 2 γ.snd) :
    TauCeti.WassersteinSpace 2
      (WithLp 2 (EuclideanSpace ℝ (Fin d_x) × EuclideanSpace ℝ (Fin d_y))) :=
  TauCeti.WassersteinSpace.mk
    (⟨jointOfCoupling γ, isProbabilityMeasure_jointOfCoupling γ⟩ : ProbabilityMeasure _) <|
    (hasFiniteMoment_two_iff_marginals
      (⟨jointOfCoupling γ, isProbabilityMeasure_jointOfCoupling γ⟩ : ProbabilityMeasure _)).2
      ⟨by simpa only [marginalFst_jointOfCoupling] using h1,
       by simpa only [marginalSnd_jointOfCoupling] using h2⟩

@[simp]
theorem coe_wassersteinOfCoupling {d_x d_y : ℕ}
    (γ : Measure (EuclideanSpace ℝ (Fin d_x) × EuclideanSpace ℝ (Fin d_y)))
    [IsProbabilityMeasure γ]
    (h1 : TauCeti.HasFiniteMoment 2 γ.fst) (h2 : TauCeti.HasFiniteMoment 2 γ.snd) :
    (wassersteinOfCoupling γ h1 h2).toProbabilityMeasure.toMeasure = jointOfCoupling γ := by
  exact congrArg ProbabilityMeasure.toMeasure (TauCeti.WassersteinSpace.coe_mk _ _)

/-! ### Kantorovich OT cost and plans (Section 2.1, 2.3) -/

/-- Extended-real Kantorovich optimal transport cost
`\inf_{\rho \in \Gamma(\mu,\nu)} \int c\,d\rho`. -/
def otCostENN {E₁ E₂ : Type*} [MeasurableSpace E₁] [MeasurableSpace E₂]
    (c : E₁ × E₂ → ℝ) (μ : Measure E₁) (ν : Measure E₂) : ℝ≥0∞ :=
  TauCeti.transportCost (fun z ↦ ENNReal.ofReal (c z)) μ ν

/-- Real-valued optimal transport cost `c^*`. -/
def otCost {E₁ E₂ : Type*} [MeasurableSpace E₁] [MeasurableSpace E₂]
    (c : E₁ × E₂ → ℝ) (μ : Measure E₁) (ν : Measure E₂) : ℝ :=
  (otCostENN c μ ν).toReal

/-- Set membership in `\Gamma^*(\mu, \nu)` of optimal couplings for cost `c`. -/
def IsOptimalOTPlan {E₁ E₂ : Type*} [MeasurableSpace E₁] [MeasurableSpace E₂]
    (c : E₁ × E₂ → ℝ) (μ : Measure E₁) (ν : Measure E₂) (γ : Measure (E₁ × E₂)) : Prop :=
  TauCeti.IsOptimalCoupling (fun z ↦ ENNReal.ofReal (c z)) γ μ ν

theorem otCostENN_def {E₁ E₂ : Type*} [MeasurableSpace E₁] [MeasurableSpace E₂]
    (c : E₁ × E₂ → ℝ) (μ : Measure E₁) (ν : Measure E₂) :
    otCostENN c μ ν = TauCeti.transportCost (fun z ↦ ENNReal.ofReal (c z)) μ ν :=
  (rfl)

theorem otCost_def {E₁ E₂ : Type*} [MeasurableSpace E₁] [MeasurableSpace E₂]
    (c : E₁ × E₂ → ℝ) (μ : Measure E₁) (ν : Measure E₂) :
    otCost c μ ν = (otCostENN c μ ν).toReal :=
  (rfl)

@[simp]
theorem isOptimalOTPlan_iff {E₁ E₂ : Type*} [MeasurableSpace E₁] [MeasurableSpace E₂]
    (c : E₁ × E₂ → ℝ) (μ : Measure E₁) (ν : Measure E₂) (γ : Measure (E₁ × E₂)) :
    IsOptimalOTPlan c μ ν γ ↔
      TauCeti.IsOptimalCoupling (fun z ↦ ENNReal.ofReal (c z)) γ μ ν :=
  Iff.rfl

/-! ### Displacement convexity (Definition 2.1, `def:displacement_convexity`) -/

/-- Optimal quadratic couplings `\Gamma^*(\rho_0, \rho_1)` for Wasserstein-2. -/
def IsOptimalQuadraticCoupling {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    (γ : Measure (E × E)) (ρ₀ ρ₁ : TauCeti.WassersteinSpace 2 E) : Prop :=
  TauCeti.IsOptimalCoupling (fun z : E × E ↦ ENNReal.ofReal (dist z.1 z.2 ^ 2)) γ
    (ρ₀ : ProbabilityMeasure E).toMeasure (ρ₁ : ProbabilityMeasure E).toMeasure

theorem isOptimalQuadraticCoupling_def {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    (γ : Measure (E × E)) (ρ₀ ρ₁ : TauCeti.WassersteinSpace 2 E) :
    IsOptimalQuadraticCoupling γ ρ₀ ρ₁ ↔
      TauCeti.IsOptimalCoupling (fun z : E × E ↦ ENNReal.ofReal (dist z.1 z.2 ^ 2)) γ
        (ρ₀ : ProbabilityMeasure E).toMeasure (ρ₁ : ProbabilityMeasure E).toMeasure :=
  Iff.rfl

/-- Displacement interpolant measure `((1 - s) x + s y)_\# \gamma`. -/
def displacementInterpolant {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] (γ : Measure (E × E)) (s : ℝ) : Measure E :=
  γ.map (fun z : E × E ↦ (1 - s) • z.1 + s • z.2)

theorem displacementInterpolant_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] (γ : Measure (E × E)) (s : ℝ) :
    displacementInterpolant γ s = γ.map (fun z : E × E ↦ (1 - s) • z.1 + s • z.2) :=
  (rfl)

/-- The displacement interpolant of a coupling between `P_2` laws belongs to `P_2`. -/
theorem hasFiniteMoment_two_displacementInterpolant {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {γ : Measure (E × E)} {ρ₀ ρ₁ : TauCeti.WassersteinSpace 2 E}
    (hγ : TauCeti.IsCoupling γ (ρ₀ : ProbabilityMeasure E).toMeasure
      (ρ₁ : ProbabilityMeasure E).toMeasure) (s : ℝ) :
    TauCeti.HasFiniteMoment 2 (displacementInterpolant γ s) := by
  have : IsProbabilityMeasure γ := hγ.isProbabilityMeasure
  have : IsProbabilityMeasure (displacementInterpolant γ s) := by
    rw [displacementInterpolant_def]
    exact (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 inferInstance
  have hmem1 : MemLp (fun z : E × E ↦ z.1) 2 γ :=
    TauCeti.memLp_of_hasFiniteMoment_map (by fun_prop)
      (by change TauCeti.HasFiniteMoment 2 γ.fst; rw [hγ.fst_eq]
          exact TauCeti.WassersteinSpace.hasFiniteMoment ρ₀)
  have hmem2 : MemLp (fun z : E × E ↦ z.2) 2 γ :=
    TauCeti.memLp_of_hasFiniteMoment_map (by fun_prop)
      (by change TauCeti.HasFiniteMoment 2 γ.snd; rw [hγ.snd_eq]
          exact TauCeti.WassersteinSpace.hasFiniteMoment ρ₁)
  have hmem : MemLp (fun z : E × E ↦ (1 - s) • z.1 + s • z.2) 2 γ :=
    (hmem1.const_smul (1 - s)).add (hmem2.const_smul s)
  rw [TauCeti.hasFiniteMoment_def]
  refine ⟨0, ?_⟩
  rw [TauCeti.memLp_edist_iff_wassersteinEDist_dirac_ne_top measurable_edist]
  rw [TauCeti.wassersteinEDist_dirac_left measurable_edist, displacementInterpolant_def]
  have heq : (fun y : E ↦ edist (0 : E) y) ∘ (fun z : E × E ↦ (1 - s) • z.1 + s • z.2) =
      fun z ↦ ‖(1 - s) • z.1 + s • z.2‖ₑ := by
    ext z
    simp [eDist_eq_eNorm_sub]
  have hmp : MeasurePreserving (fun z : E × E ↦ (1 - s) • z.1 + s • z.2) γ
      (γ.map (fun z : E × E ↦ (1 - s) • z.1 + s • z.2)) :=
    ⟨by fun_prop, rfl⟩
  rw [← eLpNorm_comp_measurePreserving (by fun_prop) hmp, heq]
  exact hmem.eNorm.eLpNorm_lt_top.ne

/-- Displacement interpolant packaged as an element of `TauCeti.WassersteinSpace 2 E`. -/
def wassersteinInterpolant {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {γ : Measure (E × E)} {ρ₀ ρ₁ : TauCeti.WassersteinSpace 2 E}
    (hγ : IsOptimalQuadraticCoupling γ ρ₀ ρ₁) (s : ℝ) : TauCeti.WassersteinSpace 2 E :=
  have : IsProbabilityMeasure γ := hγ.toIsCoupling.isProbabilityMeasure
  TauCeti.WassersteinSpace.mk
    (⟨displacementInterpolant γ s, by
      rw [displacementInterpolant_def]
      exact (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 inferInstance⟩ :
      ProbabilityMeasure E)
    (hasFiniteMoment_two_displacementInterpolant hγ.toIsCoupling s)

@[simp]
theorem coe_wassersteinInterpolant {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {γ : Measure (E × E)} {ρ₀ ρ₁ : TauCeti.WassersteinSpace 2 E}
    (hγ : IsOptimalQuadraticCoupling γ ρ₀ ρ₁) (s : ℝ) :
    (wassersteinInterpolant hγ s).toProbabilityMeasure.toMeasure =
      displacementInterpolant γ s :=
  congrArg ProbabilityMeasure.toMeasure (TauCeti.WassersteinSpace.coe_mk _ _)

/-- Literal displacement-convexity inequality printed in `def:displacement_convexity`
(`arxiv.tex:97-104`): `G(ρ_s) ≤ (1-s)G(ρ₀) + s G(ρ₁) + (λ/2) W₂(ρ₀, ρ₁)^2` for all atomless
`ρ₀, ρ₁`, optimal couplings `γ ∈ Γ*(ρ₀, ρ₁)`, and `s ∈ [0, 1]`. -/
def IsDisplacementConvexPaper {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E]
    (lam : ℝ) (G : TauCeti.WassersteinSpace 2 E → EReal) : Prop :=
  ∀ (ρ₀ ρ₁ : TauCeti.WassersteinSpace 2 E),
    NullSingletonClass (ρ₀ : ProbabilityMeasure E).toMeasure →
    NullSingletonClass (ρ₁ : ProbabilityMeasure E).toMeasure →
    ∀ (γ : Measure (E × E)) (hγ : IsOptimalQuadraticCoupling γ ρ₀ ρ₁) (s : ℝ),
      s ∈ Set.Icc (0 : ℝ) 1 →
      G (wassersteinInterpolant hγ s) ≤
        ((1 - s : ℝ) : EReal) * G ρ₀ + (s : EReal) * G ρ₁ +
          ((lam / 2 * dist ρ₀ ρ₁ ^ 2 : ℝ) : EReal)

/-- Standard McCann `λ`-displacement convexity along optimal quadratic couplings:
`G(ρ_s) ≤ (1-s)G(ρ₀) + s G(ρ₁) - (λ/2) s (1-s) W₂(ρ₀, ρ₁)^2` for atomless `ρ₀, ρ₁` and
`s ∈ [0, 1]`. -/
def IsDisplacementConvex {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E]
    (lam : ℝ) (G : TauCeti.WassersteinSpace 2 E → EReal) : Prop :=
  ∀ (ρ₀ ρ₁ : TauCeti.WassersteinSpace 2 E),
    NullSingletonClass (ρ₀ : ProbabilityMeasure E).toMeasure →
    NullSingletonClass (ρ₁ : ProbabilityMeasure E).toMeasure →
    ∀ (γ : Measure (E × E)) (hγ : IsOptimalQuadraticCoupling γ ρ₀ ρ₁) (s : ℝ),
      s ∈ Set.Icc (0 : ℝ) 1 →
      G (wassersteinInterpolant hγ s) ≤
        ((1 - s : ℝ) : EReal) * G ρ₀ + (s : EReal) * G ρ₁ -
          ((lam / 2 * s * (1 - s) * dist ρ₀ ρ₁ ^ 2 : ℝ) : EReal)

theorem isDisplacementConvexPaper_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E]
    (lam : ℝ) (G : TauCeti.WassersteinSpace 2 E → EReal) :
    IsDisplacementConvexPaper lam G ↔
      ∀ (ρ₀ ρ₁ : TauCeti.WassersteinSpace 2 E),
        NullSingletonClass (ρ₀ : ProbabilityMeasure E).toMeasure →
        NullSingletonClass (ρ₁ : ProbabilityMeasure E).toMeasure →
        ∀ (γ : Measure (E × E)) (hγ : IsOptimalQuadraticCoupling γ ρ₀ ρ₁) (s : ℝ),
          s ∈ Set.Icc (0 : ℝ) 1 →
          G (wassersteinInterpolant hγ s) ≤
            ((1 - s : ℝ) : EReal) * G ρ₀ + (s : EReal) * G ρ₁ +
              ((lam / 2 * dist ρ₀ ρ₁ ^ 2 : ℝ) : EReal) :=
  Iff.rfl

theorem isDisplacementConvex_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E]
    (lam : ℝ) (G : TauCeti.WassersteinSpace 2 E → EReal) :
    IsDisplacementConvex lam G ↔
      ∀ (ρ₀ ρ₁ : TauCeti.WassersteinSpace 2 E),
        NullSingletonClass (ρ₀ : ProbabilityMeasure E).toMeasure →
        NullSingletonClass (ρ₁ : ProbabilityMeasure E).toMeasure →
        ∀ (γ : Measure (E × E)) (hγ : IsOptimalQuadraticCoupling γ ρ₀ ρ₁) (s : ℝ),
          s ∈ Set.Icc (0 : ℝ) 1 →
          G (wassersteinInterpolant hγ s) ≤
            ((1 - s : ℝ) : EReal) * G ρ₀ + (s : EReal) * G ρ₁ -
              ((lam / 2 * s * (1 - s) * dist ρ₀ ρ₁ ^ 2 : ℝ) : EReal) :=
  Iff.rfl

/-! ### Energies, marginal entropies, and partition functions -/

/-- First marginal Boltzmann entropy `\mathcal{H}_1(\rho) = \int \rho_1 \log \rho_1`. -/
def marginalEntropyFst {d_x d_y : ℕ}
    (ρ : TauCeti.WassersteinSpace 2
      (WithLp 2 (EuclideanSpace ℝ (Fin d_x) × EuclideanSpace ℝ (Fin d_y)))) : EReal :=
  TauCeti.boltzmannEntropy volume (marginalFst ρ.toProbabilityMeasure).toMeasure

/-- Second marginal Boltzmann entropy `\mathcal{H}_2(\rho) = \int \rho_2 \log \rho_2`. -/
def marginalEntropySnd {d_x d_y : ℕ}
    (ρ : TauCeti.WassersteinSpace 2
      (WithLp 2 (EuclideanSpace ℝ (Fin d_x) × EuclideanSpace ℝ (Fin d_y)))) : EReal :=
  TauCeti.boltzmannEntropy volume (marginalSnd ρ.toProbabilityMeasure).toMeasure

theorem marginalEntropyFst_def {d_x d_y : ℕ}
    (ρ : TauCeti.WassersteinSpace 2
      (WithLp 2 (EuclideanSpace ℝ (Fin d_x) × EuclideanSpace ℝ (Fin d_y)))) :
    marginalEntropyFst ρ =
      TauCeti.boltzmannEntropy volume (marginalFst ρ.toProbabilityMeasure).toMeasure :=
  (rfl)

theorem marginalEntropySnd_def {d_x d_y : ℕ}
    (ρ : TauCeti.WassersteinSpace 2
      (WithLp 2 (EuclideanSpace ℝ (Fin d_x) × EuclideanSpace ℝ (Fin d_y)))) :
    marginalEntropySnd ρ =
      TauCeti.boltzmannEntropy volume (marginalSnd ρ.toProbabilityMeasure).toMeasure :=
  (rfl)

/-- KL marginal penalty term `\mathrm{KL}(\rho_1 \mid \mu) + \mathrm{KL}(\rho_2 \mid \nu)`. -/
def klResidualOf {d_x d_y : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d_x))) (ν : Measure (EuclideanSpace ℝ (Fin d_y)))
    (ρ : ProbabilityMeasure (WithLp 2 (EuclideanSpace ℝ (Fin d_x) × EuclideanSpace ℝ (Fin d_y)))) :
    ℝ≥0∞ :=
  klDiv (marginalFst ρ).toMeasure μ + klDiv (marginalSnd ρ).toMeasure ν

theorem klResidualOf_def {d_x d_y : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d_x))) (ν : Measure (EuclideanSpace ℝ (Fin d_y)))
    (ρ : ProbabilityMeasure (WithLp 2 (EuclideanSpace ℝ (Fin d_x) × EuclideanSpace ℝ (Fin d_y)))) :
    klResidualOf μ ν ρ = klDiv (marginalFst ρ).toMeasure μ + klDiv (marginalSnd ρ).toMeasure ν :=
  (rfl)

/-- Entropic relaxed OT energy `E(\rho, \Lambda; \mu, \nu)` on probability measures `\mathcal{P}`.
-/
def entropicEnergyProb {d_x d_y : ℕ}
    (c : EuclideanSpace ℝ (Fin d_x) × EuclideanSpace ℝ (Fin d_y) → ℝ)
    (μ : Measure (EuclideanSpace ℝ (Fin d_x))) (ν : Measure (EuclideanSpace ℝ (Fin d_y)))
    (lam : ℝ)
    (ρ : ProbabilityMeasure (WithLp 2 (EuclideanSpace ℝ (Fin d_x) × EuclideanSpace ℝ (Fin d_y)))) :
    ℝ≥0∞ :=
  (∫⁻ z, ENNReal.ofReal (c (WithLp.ofLp z)) ∂ρ.toMeasure) +
    ENNReal.ofReal lam * klResidualOf μ ν ρ

/-- Entropic relaxed OT energy `E(\rho, \Lambda; \mu, \nu)` on `\mathcal{P}_2`. -/
def entropicEnergy {d_x d_y : ℕ}
    (c : EuclideanSpace ℝ (Fin d_x) × EuclideanSpace ℝ (Fin d_y) → ℝ)
    (μ : Measure (EuclideanSpace ℝ (Fin d_x))) (ν : Measure (EuclideanSpace ℝ (Fin d_y)))
    (lam : ℝ)
    (ρ : TauCeti.WassersteinSpace 2
      (WithLp 2 (EuclideanSpace ℝ (Fin d_x) × EuclideanSpace ℝ (Fin d_y)))) :
    ℝ≥0∞ :=
  entropicEnergyProb c μ ν lam ρ.toProbabilityMeasure

theorem entropicEnergyProb_def {d_x d_y : ℕ}
    (c : EuclideanSpace ℝ (Fin d_x) × EuclideanSpace ℝ (Fin d_y) → ℝ)
    (μ : Measure (EuclideanSpace ℝ (Fin d_x))) (ν : Measure (EuclideanSpace ℝ (Fin d_y)))
    (lam : ℝ)
    (ρ : ProbabilityMeasure (WithLp 2 (EuclideanSpace ℝ (Fin d_x) × EuclideanSpace ℝ (Fin d_y)))) :
    entropicEnergyProb c μ ν lam ρ =
      (∫⁻ z, ENNReal.ofReal (c (WithLp.ofLp z)) ∂ρ.toMeasure) +
        ENNReal.ofReal lam * klResidualOf μ ν ρ :=
  (rfl)

theorem entropicEnergy_def {d_x d_y : ℕ}
    (c : EuclideanSpace ℝ (Fin d_x) × EuclideanSpace ℝ (Fin d_y) → ℝ)
    (μ : Measure (EuclideanSpace ℝ (Fin d_x))) (ν : Measure (EuclideanSpace ℝ (Fin d_y)))
    (lam : ℝ)
    (ρ : TauCeti.WassersteinSpace 2
      (WithLp 2 (EuclideanSpace ℝ (Fin d_x) × EuclideanSpace ℝ (Fin d_y)))) :
    entropicEnergy c μ ν lam ρ = entropicEnergyProb c μ ν lam ρ.toProbabilityMeasure :=
  (rfl)

/-- Reverse-KL entropic energy `\tilde E(\rho, \Lambda; \mu, \nu)` (`arxiv.tex:139-142`). -/
def reverseEntropicEnergyProb {d_x d_y : ℕ}
    (c : EuclideanSpace ℝ (Fin d_x) × EuclideanSpace ℝ (Fin d_y) → ℝ)
    (μ : Measure (EuclideanSpace ℝ (Fin d_x))) (ν : Measure (EuclideanSpace ℝ (Fin d_y)))
    (lam : ℝ)
    (ρ : ProbabilityMeasure (WithLp 2 (EuclideanSpace ℝ (Fin d_x) × EuclideanSpace ℝ (Fin d_y)))) :
    ℝ≥0∞ :=
  (∫⁻ z, ENNReal.ofReal (c (WithLp.ofLp z)) ∂ρ.toMeasure) +
    ENNReal.ofReal lam * (klDiv μ (marginalFst ρ).toMeasure + klDiv ν (marginalSnd ρ).toMeasure)

/-- Reverse-KL entropic energy `\tilde E` restricted to `\mathcal{P}_2`. -/
def reverseEntropicEnergy {d_x d_y : ℕ}
    (c : EuclideanSpace ℝ (Fin d_x) × EuclideanSpace ℝ (Fin d_y) → ℝ)
    (μ : Measure (EuclideanSpace ℝ (Fin d_x))) (ν : Measure (EuclideanSpace ℝ (Fin d_y)))
    (lam : ℝ)
    (ρ : TauCeti.WassersteinSpace 2
      (WithLp 2 (EuclideanSpace ℝ (Fin d_x) × EuclideanSpace ℝ (Fin d_y)))) :
    ℝ≥0∞ :=
  reverseEntropicEnergyProb c μ ν lam ρ.toProbabilityMeasure

theorem reverseEntropicEnergyProb_def {d_x d_y : ℕ}
    (c : EuclideanSpace ℝ (Fin d_x) × EuclideanSpace ℝ (Fin d_y) → ℝ)
    (μ : Measure (EuclideanSpace ℝ (Fin d_x))) (ν : Measure (EuclideanSpace ℝ (Fin d_y)))
    (lam : ℝ)
    (ρ : ProbabilityMeasure (WithLp 2 (EuclideanSpace ℝ (Fin d_x) × EuclideanSpace ℝ (Fin d_y)))) :
    reverseEntropicEnergyProb c μ ν lam ρ =
      (∫⁻ z, ENNReal.ofReal (c (WithLp.ofLp z)) ∂ρ.toMeasure) +
        ENNReal.ofReal lam *
          (klDiv μ (marginalFst ρ).toMeasure + klDiv ν (marginalSnd ρ).toMeasure) :=
  (rfl)

theorem reverseEntropicEnergy_def {d_x d_y : ℕ}
    (c : EuclideanSpace ℝ (Fin d_x) × EuclideanSpace ℝ (Fin d_y) → ℝ)
    (μ : Measure (EuclideanSpace ℝ (Fin d_x))) (ν : Measure (EuclideanSpace ℝ (Fin d_y)))
    (lam : ℝ)
    (ρ : TauCeti.WassersteinSpace 2
      (WithLp 2 (EuclideanSpace ℝ (Fin d_x) × EuclideanSpace ℝ (Fin d_y)))) :
    reverseEntropicEnergy c μ ν lam ρ =
      reverseEntropicEnergyProb c μ ν lam ρ.toProbabilityMeasure :=
  (rfl)

/-! ### Standing assumptions (Assumptions 3.1, 3.2, 3.3) -/

/-- Assumption 3.1 (`assump:c_mu_nu_nice_enough`, `arxiv.tex:173-176`): `c \ge 0` is lower
semicontinuous, `\mu \in \mathcal{P}_2(\mathbb{R}^{d_x})`,
`\nu \in \mathcal{P}_2(\mathbb{R}^{d_y})`, and `\iint c(x,y)\,d\mu(x)\,d\nu(y) < \infty`. -/
structure AssumpAdmissible {d_x d_y : ℕ}
    (c : EuclideanSpace ℝ (Fin d_x) × EuclideanSpace ℝ (Fin d_y) → ℝ)
    (μ : Measure (EuclideanSpace ℝ (Fin d_x)))
    (ν : Measure (EuclideanSpace ℝ (Fin d_y))) : Prop where
  c_nonneg : ∀ z, 0 ≤ c z
  c_lsc : LowerSemicontinuous c
  mu_prob : IsProbabilityMeasure μ
  nu_prob : IsProbabilityMeasure ν
  mu_moment : TauCeti.HasFiniteMoment 2 μ
  nu_moment : TauCeti.HasFiniteMoment 2 ν
  c_integrable_prod : Integrable c (μ.prod ν)

/-- Assumption 3.2 (`assump:c_mu_nu_convex`, `arxiv.tex:177-184`): `c` has `C^2` Hessian bounded
below by `\tilde\lambda I`, and `\mu, \nu` admit positive `C^2` densities whose log-densities have
Hessians bounded above by `-\lambda I`. -/
structure AssumpConvex {d_x d_y : ℕ}
    (c : EuclideanSpace ℝ (Fin d_x) × EuclideanSpace ℝ (Fin d_y) → ℝ)
    (μ : Measure (EuclideanSpace ℝ (Fin d_x)))
    (ν : Measure (EuclideanSpace ℝ (Fin d_y)))
    (lamTilde lam : ℝ) : Prop where
  c_contDiff : ContDiff ℝ 2 (fun z : WithLp 2
    (EuclideanSpace ℝ (Fin d_x) × EuclideanSpace ℝ (Fin d_y)) ↦ c (WithLp.ofLp z))
  c_hess_ge : ∀ z v, lamTilde * ‖v‖ ^ 2 ≤
    fderiv ℝ (fun w ↦ fderiv ℝ (fun u : WithLp 2
      (EuclideanSpace ℝ (Fin d_x) × EuclideanSpace ℝ (Fin d_y)) ↦ c (WithLp.ofLp u)) w) z v v
  exists_logDensMu : ∃ logDensMu : EuclideanSpace ℝ (Fin d_x) → ℝ,
    ContDiff ℝ 2 logDensMu ∧
    μ = volume.withDensity (fun x ↦ ENNReal.ofReal (Real.exp (logDensMu x))) ∧
    ∀ x u, fderiv ℝ (fun w ↦ fderiv ℝ logDensMu w) x u u ≤ -lam * ‖u‖ ^ 2
  exists_logDensNu : ∃ logDensNu : EuclideanSpace ℝ (Fin d_y) → ℝ,
    ContDiff ℝ 2 logDensNu ∧
    ν = volume.withDensity (fun y ↦ ENNReal.ofReal (Real.exp (logDensNu y))) ∧
    ∀ y v, fderiv ℝ (fun w ↦ fderiv ℝ logDensNu w) y v v ≤ -lam * ‖v‖ ^ 2

/-- Assumption 3.3 (`assump:unique_minimizer`, `arxiv.tex:185-187`): for every `\Lambda > 0`,
`E(\cdot, \Lambda; \mu, \nu)` has a unique minimizer in `\mathcal{P}_2`. -/
def AssumpUniqueMinimizer {d_x d_y : ℕ}
    (c : EuclideanSpace ℝ (Fin d_x) × EuclideanSpace ℝ (Fin d_y) → ℝ)
    (μ : Measure (EuclideanSpace ℝ (Fin d_x)))
    (ν : Measure (EuclideanSpace ℝ (Fin d_y))) : Prop :=
  ∀ lam : ℝ, 0 < lam →
    ∃! ρ : TauCeti.WassersteinSpace 2
      (WithLp 2 (EuclideanSpace ℝ (Fin d_x) × EuclideanSpace ℝ (Fin d_y))),
      IsMinOn (entropicEnergy c μ ν lam) Set.univ ρ

theorem assumpUniqueMinimizer_def {d_x d_y : ℕ}
    (c : EuclideanSpace ℝ (Fin d_x) × EuclideanSpace ℝ (Fin d_y) → ℝ)
    (μ : Measure (EuclideanSpace ℝ (Fin d_x)))
    (ν : Measure (EuclideanSpace ℝ (Fin d_y))) :
    AssumpUniqueMinimizer c μ ν ↔
      ∀ lam : ℝ, 0 < lam →
        ∃! ρ : TauCeti.WassersteinSpace 2
          (WithLp 2 (EuclideanSpace ℝ (Fin d_x) × EuclideanSpace ℝ (Fin d_y))),
          IsMinOn (entropicEnergy c μ ν lam) Set.univ ρ :=
  Iff.rfl

/-! ### Best-response map `b[Λ]`, dual energy `E_d(Λ)`, and `V(Λ)` -/

/-- Best-response coupling `b[\Lambda]` minimizing `E(\cdot, \Lambda; \mu, \nu)` in `\mathcal{P}_2`.
For `\Lambda \le 0` returns a Dirac basepoint; only meaningful for `0 < \Lambda` under
`AssumpUniqueMinimizer`. -/
def bestResponse {d_x d_y : ℕ}
    (c : EuclideanSpace ℝ (Fin d_x) × EuclideanSpace ℝ (Fin d_y) → ℝ)
    (μ : Measure (EuclideanSpace ℝ (Fin d_x)))
    (ν : Measure (EuclideanSpace ℝ (Fin d_y)))
    (huniq : AssumpUniqueMinimizer c μ ν) (lam : ℝ) :
    TauCeti.WassersteinSpace 2
      (WithLp 2 (EuclideanSpace ℝ (Fin d_x) × EuclideanSpace ℝ (Fin d_y))) :=
  if h : 0 < lam then (huniq lam h).choose
  else TauCeti.WassersteinSpace.mk
    (diracProba (0 : WithLp 2 (EuclideanSpace ℝ (Fin d_x) × EuclideanSpace ℝ (Fin d_y))))
    (by
      change TauCeti.HasFiniteMoment 2 (Measure.dirac _)
      exact TauCeti.hasFiniteMoment_dirac 2 _)

theorem bestResponse_isMinOn {d_x d_y : ℕ}
    {c : EuclideanSpace ℝ (Fin d_x) × EuclideanSpace ℝ (Fin d_y) → ℝ}
    {μ : Measure (EuclideanSpace ℝ (Fin d_x))} {ν : Measure (EuclideanSpace ℝ (Fin d_y))}
    (huniq : AssumpUniqueMinimizer c μ ν) {lam : ℝ} (hlam : 0 < lam) :
    IsMinOn (entropicEnergy c μ ν lam) Set.univ (bestResponse c μ ν huniq lam) := by
  rw [bestResponse]
  split_ifs
  exact (huniq lam hlam).choose_spec.1

theorem eq_bestResponse_of_isMinOn {d_x d_y : ℕ}
    {c : EuclideanSpace ℝ (Fin d_x) × EuclideanSpace ℝ (Fin d_y) → ℝ}
    {μ : Measure (EuclideanSpace ℝ (Fin d_x))} {ν : Measure (EuclideanSpace ℝ (Fin d_y))}
    (huniq : AssumpUniqueMinimizer c μ ν) {lam : ℝ} (hlam : 0 < lam)
    {ρ : TauCeti.WassersteinSpace 2
      (WithLp 2 (EuclideanSpace ℝ (Fin d_x) × EuclideanSpace ℝ (Fin d_y)))}
    (hρ : IsMinOn (entropicEnergy c μ ν lam) Set.univ ρ) :
    ρ = bestResponse c μ ν huniq lam := by
  rw [bestResponse]
  split_ifs
  exact (huniq lam hlam).choose_spec.2 ρ hρ

/-- Best-response dual energy `E_d(\Lambda) = \inf_{\rho \in \mathcal{P}_2} E(\rho, \Lambda)`. -/
def dualEnergyENN {d_x d_y : ℕ}
    (c : EuclideanSpace ℝ (Fin d_x) × EuclideanSpace ℝ (Fin d_y) → ℝ)
    (μ : Measure (EuclideanSpace ℝ (Fin d_x))) (ν : Measure (EuclideanSpace ℝ (Fin d_y)))
    (lam : ℝ) : ℝ≥0∞ :=
  ⨅ ρ : TauCeti.WassersteinSpace 2
    (WithLp 2 (EuclideanSpace ℝ (Fin d_x) × EuclideanSpace ℝ (Fin d_y))),
    entropicEnergy c μ ν lam ρ

/-- Real-valued best-response dual energy `E_d(\Lambda)` (`arxiv.tex:250`). -/
def dualEnergy {d_x d_y : ℕ}
    (c : EuclideanSpace ℝ (Fin d_x) × EuclideanSpace ℝ (Fin d_y) → ℝ)
    (μ : Measure (EuclideanSpace ℝ (Fin d_x))) (ν : Measure (EuclideanSpace ℝ (Fin d_y)))
    (lam : ℝ) : ℝ :=
  (dualEnergyENN c μ ν lam).toReal

theorem dualEnergyENN_eq_bestResponse {d_x d_y : ℕ}
    {c : EuclideanSpace ℝ (Fin d_x) × EuclideanSpace ℝ (Fin d_y) → ℝ}
    {μ : Measure (EuclideanSpace ℝ (Fin d_x))} {ν : Measure (EuclideanSpace ℝ (Fin d_y))}
    (huniq : AssumpUniqueMinimizer c μ ν) {lam : ℝ} (hlam : 0 < lam) :
    dualEnergyENN c μ ν lam = entropicEnergy c μ ν lam (bestResponse c μ ν huniq lam) := by
  refine le_antisymm (iInf_le _ (bestResponse c μ ν huniq lam)) ?_
  exact le_iInf fun ρ ↦ bestResponse_isMinOn huniq hlam (mem_univ ρ)

/-- KL marginal penalty at the best response: `V(\Lambda) = \mathrm{KL}(b_1[\Lambda] \mid \mu) +
\mathrm{KL}(b_2[\Lambda] \mid \nu)` (`def:V`, `arxiv.tex:259-261`). -/
def klResidualENN {d_x d_y : ℕ}
    (c : EuclideanSpace ℝ (Fin d_x) × EuclideanSpace ℝ (Fin d_y) → ℝ)
    (μ : Measure (EuclideanSpace ℝ (Fin d_x))) (ν : Measure (EuclideanSpace ℝ (Fin d_y)))
    (huniq : AssumpUniqueMinimizer c μ ν) (lam : ℝ) : ℝ≥0∞ :=
  klResidualOf μ ν (bestResponse c μ ν huniq lam).toProbabilityMeasure

/-- Real-valued KL residual `V(\Lambda)` (`arxiv.tex:259-261`). -/
def klResidual {d_x d_y : ℕ}
    (c : EuclideanSpace ℝ (Fin d_x) × EuclideanSpace ℝ (Fin d_y) → ℝ)
    (μ : Measure (EuclideanSpace ℝ (Fin d_x))) (ν : Measure (EuclideanSpace ℝ (Fin d_y)))
    (huniq : AssumpUniqueMinimizer c μ ν) (lam : ℝ) : ℝ :=
  (klResidualENN c μ ν huniq lam).toReal

theorem klResidual_def {d_x d_y : ℕ}
    (c : EuclideanSpace ℝ (Fin d_x) × EuclideanSpace ℝ (Fin d_y) → ℝ)
    (μ : Measure (EuclideanSpace ℝ (Fin d_x))) (ν : Measure (EuclideanSpace ℝ (Fin d_y)))
    (huniq : AssumpUniqueMinimizer c μ ν) (lam : ℝ) :
    klResidual c μ ν huniq lam = (klResidualENN c μ ν huniq lam).toReal :=
  (rfl)

theorem klResidual_nonneg {d_x d_y : ℕ}
    (c : EuclideanSpace ℝ (Fin d_x) × EuclideanSpace ℝ (Fin d_y) → ℝ)
    (μ : Measure (EuclideanSpace ℝ (Fin d_x))) (ν : Measure (EuclideanSpace ℝ (Fin d_y)))
    (huniq : AssumpUniqueMinimizer c μ ν) (lam : ℝ) :
    0 ≤ klResidual c μ ν huniq lam :=
  ENNReal.toReal_nonneg

/-! ### Partition functions `Z`, `Z₁`, `Z₂` and Gibbs product `\sigma[\Lambda]` -/

/-- Conditional normalizer `Z_1[\Lambda](x) = \int e^{-c(x,y)/\Lambda}\,d\nu(y)`
(`arxiv.tex:392`). -/
def normConstZ₁ {d_x d_y : ℕ}
    (c : EuclideanSpace ℝ (Fin d_x) × EuclideanSpace ℝ (Fin d_y) → ℝ)
    (ν : Measure (EuclideanSpace ℝ (Fin d_y))) (lam : ℝ)
    (x : EuclideanSpace ℝ (Fin d_x)) : ℝ :=
  ∫ y, Real.exp (-c (x, y) / lam) ∂ν

/-- Conditional normalizer `Z_2[\Lambda](y) = \int e^{-c(x,y)/\Lambda}\,d\mu(x)`
(`arxiv.tex:392`). -/
def normConstZ₂ {d_x d_y : ℕ}
    (c : EuclideanSpace ℝ (Fin d_x) × EuclideanSpace ℝ (Fin d_y) → ℝ)
    (μ : Measure (EuclideanSpace ℝ (Fin d_x))) (lam : ℝ)
    (y : EuclideanSpace ℝ (Fin d_y)) : ℝ :=
  ∫ x, Real.exp (-c (x, y) / lam) ∂μ

/-- Partition function `Z[\Lambda] = \iint e^{-c(x,y)/\Lambda}\,d\mu(x)\,d\nu(y)`
(`lem:best-response-marginals`, `arxiv.tex:292`). -/
def normConstZ {d_x d_y : ℕ}
    (c : EuclideanSpace ℝ (Fin d_x) × EuclideanSpace ℝ (Fin d_y) → ℝ)
    (μ : Measure (EuclideanSpace ℝ (Fin d_x))) (ν : Measure (EuclideanSpace ℝ (Fin d_y)))
    (lam : ℝ) : ℝ :=
  ∫ z, Real.exp (-c z / lam) ∂(μ.prod ν)

/-- Gibbs product measure `\sigma[\Lambda](x, y) = \frac{1}{Z[\Lambda]} e^{-c(x,y)/\Lambda}
\mu \otimes \nu` (`eq:EL`, `arxiv.tex:295`). -/
def boltzmannProductMeasure {d_x d_y : ℕ}
    (c : EuclideanSpace ℝ (Fin d_x) × EuclideanSpace ℝ (Fin d_y) → ℝ)
    (μ : Measure (EuclideanSpace ℝ (Fin d_x))) (ν : Measure (EuclideanSpace ℝ (Fin d_y)))
    (lam : ℝ) : Measure (EuclideanSpace ℝ (Fin d_x) × EuclideanSpace ℝ (Fin d_y)) :=
  (μ.prod ν).withDensity fun z ↦ ENNReal.ofReal ((normConstZ c μ ν lam)⁻¹ * Real.exp (-c z / lam))

theorem normConstZ₁_def {d_x d_y : ℕ}
    (c : EuclideanSpace ℝ (Fin d_x) × EuclideanSpace ℝ (Fin d_y) → ℝ)
    (ν : Measure (EuclideanSpace ℝ (Fin d_y))) (lam : ℝ) (x : EuclideanSpace ℝ (Fin d_x)) :
    normConstZ₁ c ν lam x = ∫ y, Real.exp (-c (x, y) / lam) ∂ν :=
  (rfl)

theorem normConstZ₂_def {d_x d_y : ℕ}
    (c : EuclideanSpace ℝ (Fin d_x) × EuclideanSpace ℝ (Fin d_y) → ℝ)
    (μ : Measure (EuclideanSpace ℝ (Fin d_x))) (lam : ℝ) (y : EuclideanSpace ℝ (Fin d_y)) :
    normConstZ₂ c μ lam y = ∫ x, Real.exp (-c (x, y) / lam) ∂μ :=
  (rfl)

theorem normConstZ_def {d_x d_y : ℕ}
    (c : EuclideanSpace ℝ (Fin d_x) × EuclideanSpace ℝ (Fin d_y) → ℝ)
    (μ : Measure (EuclideanSpace ℝ (Fin d_x))) (ν : Measure (EuclideanSpace ℝ (Fin d_y)))
    (lam : ℝ) :
    normConstZ c μ ν lam = ∫ z, Real.exp (-c z / lam) ∂(μ.prod ν) :=
  (rfl)

theorem boltzmannProductMeasure_def {d_x d_y : ℕ}
    (c : EuclideanSpace ℝ (Fin d_x) × EuclideanSpace ℝ (Fin d_y) → ℝ)
    (μ : Measure (EuclideanSpace ℝ (Fin d_x))) (ν : Measure (EuclideanSpace ℝ (Fin d_y)))
    (lam : ℝ) :
    boltzmannProductMeasure c μ ν lam = (μ.prod ν).withDensity fun z ↦
      ENNReal.ofReal ((normConstZ c μ ν lam)⁻¹ * Real.exp (-c z / lam)) :=
  (rfl)

/-! ### Best-response ODE `\dot{\Lambda} = V(\Lambda)` (Section 3.3) -/

/-- Predicate for a solution `\Lambda \in C([0, \infty))` of `\dot{\Lambda} = V(\Lambda)` with
`\Lambda(t) > 0` for all `t \ge 0` (`prop:Lambda-properties`, `arxiv.tex:468-470`). -/
structure IsBestResponseODECurve {d_x d_y : ℕ}
    (c : EuclideanSpace ℝ (Fin d_x) × EuclideanSpace ℝ (Fin d_y) → ℝ)
    (μ : Measure (EuclideanSpace ℝ (Fin d_x))) (ν : Measure (EuclideanSpace ℝ (Fin d_y)))
    (huniq : AssumpUniqueMinimizer c μ ν) (Λ₀ : ℝ) (Λ : ℝ → ℝ) : Prop where
  continuousOn : ContinuousOn Λ (Ici 0)
  init_eq : Λ 0 = Λ₀
  pos_on : ∀ t ∈ Ici (0 : ℝ), 0 < Λ t
  hasDerivWithinAt : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt Λ (klResidual c μ ν huniq (Λ t)) (Ici 0) t

/-! ### Joint non-vacuity of Assumptions 3.1, 3.2, and 3.3 -/

/-- Helper: second derivative of `x ↦ ‖x‖^2` along `(u, u)` is `2 * ‖u‖^2`. -/
theorem fderiv_fderiv_norm_sq (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x u : E) :
    fderiv ℝ (fun w : E ↦ fderiv ℝ (fun y : E ↦ ‖y‖ ^ 2) w) x u u = 2 * ‖u‖ ^ 2 := by
  have h1 : ∀ w : E, fderiv ℝ (fun y : E ↦ ‖y‖ ^ 2) w = (2 : ℝ) • innerSL ℝ w := by
    intro w
    have hd : HasFDerivAt (fun y : E ↦ ‖y‖ ^ 2) ((2 : ℝ) • innerSL ℝ w) w := by
      simpa only [sub_zero, two_smul] using TauCeti.hasFDerivAt_norm_sq_sub (0 : E) w
    exact hd.fderiv
  simp_rw [h1]
  have hd2 : HasFDerivAt (fun w : E ↦ (2 : ℝ) • innerSL ℝ w)
      ((2 : ℝ) • (innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ)) x :=
    ((2 : ℝ) • (innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ)).hasFDerivAt
  rw [hd2.fderiv]
  change 2 * ⟪u, u⟫ = 2 * ‖u‖ ^ 2
  rw [real_inner_self_eq_norm_sq]

/-- Joint non-vacuity witness: `μ = ν = N(0, I_1)` with `c(x, y) = ‖x - y‖^2` satisfies
Assumptions 3.1, 3.2 (`\tilde\lambda = 0`, `\lambda = 1`), and 3.3 simultaneously. -/
theorem nonvacuity_standing_assumptions :
    ∃ (c : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) → ℝ)
      (μ ν : Measure (EuclideanSpace ℝ (Fin 1))),
      AssumpAdmissible c μ ν ∧ AssumpConvex c μ ν 0 1 ∧ AssumpUniqueMinimizer c μ ν := by
  let c : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) → ℝ := fun z ↦ ‖z.1 - z.2‖ ^ 2
  let μ : Measure (EuclideanSpace ℝ (Fin 1)) := ProbabilityTheory.multivariateGaussian 0 1
  refine ⟨c, μ, μ, ?_, ?_, ?_⟩
  · -- Assumption 3.1
    have hμ_mem : MemLp id 2 μ := ProbabilityTheory.IsGaussian.memLp_two_id
    have hμ_sq : Integrable (fun x : EuclideanSpace ℝ (Fin 1) ↦ ‖x‖ ^ 2) μ :=
      (memLp_two_iff_integrable_sq_norm hμ_mem.aestronglyMeasurable).mp hμ_mem
    have hμ_mom : TauCeti.HasFiniteMoment 2 μ := by
      rw [TauCeti.hasFiniteMoment_def]
      exact ⟨0, by simpa [eDist_eq_eNorm_sub] using hμ_mem.eNorm⟩
    refine ⟨fun _ ↦ sq_nonneg _, (by fun_prop : Continuous c).lowerSemicontinuous,
      inferInstance, inferInstance, hμ_mom, hμ_mom, ?_⟩
    have hint1 : Integrable (fun z : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦
        2 * ‖z.1‖ ^ 2 + 2 * ‖z.2‖ ^ 2) (μ.prod μ) :=
      ((hμ_sq.comp_fst μ).const_mul 2).add ((hμ_sq.comp_snd μ).const_mul 2)
    refine hint1.mono (by fun_prop) (.of_forall fun z ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg (by positivity)]
    have htr := TauCeti.norm_sub_sq_le_two_mul z.1 z.2 0
    simp only [sub_zero] at htr
    linarith
  · -- Assumption 3.2 with lamTilde = 0, lam = 1
    let W := WithLp 2 (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1))
    let diffL : W →L[ℝ] EuclideanSpace ℝ (Fin 1) := jointProjLeft 1 1 - jointProjRight 1 1
    have hc_eq : (fun z : W ↦ c (WithLp.ofLp z)) = fun z ↦ ‖diffL z‖ ^ 2 := by
      ext z
      rfl
    have hc_cd : ContDiff ℝ 2 (fun z : W ↦ c (WithLp.ofLp z)) := by
      rw [hc_eq]
      exact (diffL.contDiff.norm_sq ℝ)
    have hc_hess : ∀ z v, (0 : ℝ) * ‖v‖ ^ 2 ≤
        fderiv ℝ (fun w ↦ fderiv ℝ (fun u : W ↦ c (WithLp.ofLp u)) w) z v v := by
      intro z v
      rw [zero_mul, hc_eq]
      let hessL : W →L[ℝ] (W →L[ℝ] ℝ) :=
        (2 : ℝ) • (((ContinuousLinearMap.compL ℝ W (EuclideanSpace ℝ (Fin 1)) ℝ).flip diffL).comp
          ((innerSL ℝ : EuclideanSpace ℝ (Fin 1) →L[ℝ] _).comp diffL))
      have h1 : ∀ w, fderiv ℝ (fun u ↦ ‖diffL u‖ ^ 2) w = hessL w := by
        intro w
        have hfun : (fun y : EuclideanSpace ℝ (Fin 1) ↦ ‖y‖ ^ 2) = fun y ↦ ‖y - 0‖ ^ 2 := by
          ext y
          simp
        have hd0 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 1) ↦ ‖y‖ ^ 2)
            ((2 : ℕ) • innerSL ℝ (diffL w - 0)) (diffL w) := by
          rw [hfun]
          exact TauCeti.hasFDerivAt_norm_sq_sub (0 : EuclideanSpace ℝ (Fin 1)) (diffL w)
        have hd := hd0.comp w diffL.hasFDerivAt
        refine hd.fderiv.trans ?_
        ext u
        simp [hessL, two_smul]
      simp_rw [h1]
      rw [hessL.hasFDerivAt.fderiv]
      change 0 ≤ 2 * ⟪diffL v, diffL v⟫
      rw [real_inner_self_eq_norm_sq]
      positivity
    let logp : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦
      Real.log ((2 * Real.pi) ^ (-(1 : ℝ) / 2)) - ‖x‖ ^ 2 / 2
    have hlogp_cd : ContDiff ℝ 2 logp :=
      contDiff_const.sub ((contDiff_id.norm_sq ℝ).div_const 2)
    have hμ_dens : μ = volume.withDensity (fun x ↦ ENNReal.ofReal (Real.exp (logp x))) := by
      have h1pos : (1 : Matrix (Fin 1) (Fin 1) ℝ).PosDef := Matrix.PosDef.one
      rw [show μ = ProbabilityTheory.multivariateGaussian 0 1 from rfl,
        TauCeti.Probability.multivariateGaussian_eq_withDensity h1pos 0]
      congr 1
      ext x
      rw [TauCeti.Probability.multivariateGaussianPDF_def,
        TauCeti.Probability.multivariateGaussianPDFReal_def]
      simp only [Fintype.card_fin, Nat.cast_one, Matrix.det_one, Real.one_rpow, mul_one,
        sub_zero, inv_one, Matrix.toLpLin_one, LinearMap.id_apply, real_inner_self_eq_norm_sq]
      dsimp only [logp]
      rw [Real.exp_sub, Real.exp_log (by positivity),
        show -‖x‖ ^ 2 / 2 = -(‖x‖ ^ 2 / 2) by ring, Real.exp_neg, ← div_eq_mul_inv]
    have hlogp_hess : ∀ x u, fderiv ℝ (fun w ↦ fderiv ℝ logp w) x u u ≤ -(1 : ℝ) * ‖u‖ ^ 2 := by
      intro x u
      let negInner : EuclideanSpace ℝ (Fin 1) →L[ℝ] (EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ) :=
        -(innerSL ℝ : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ)
      have h1 : ∀ w, fderiv ℝ logp w = negInner w := by
        intro w
        have hsq : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 1) ↦ ‖y‖ ^ 2)
            ((2 : ℝ) • innerSL ℝ w) w := by
          simpa only [sub_zero, two_smul] using TauCeti.hasFDerivAt_norm_sq_sub (0 : _) w
        have hd0 : HasFDerivAt
            (fun y : EuclideanSpace ℝ (Fin 1) ↦
              Real.log ((2 * Real.pi) ^ (-(1 : ℝ) / 2)) - (2⁻¹ : ℝ) * ‖y‖ ^ 2)
            (0 - (2⁻¹ : ℝ) • ((2 : ℝ) • innerSL ℝ w)) w :=
          (hasFDerivAt_const _ w).sub (hsq.const_smul (2⁻¹ : ℝ))
        have hd : HasFDerivAt logp (negInner w) w :=
          (hd0.congr_of_eventuallyEq (.of_forall fun y ↦ by dsimp [logp]; ring)).congr_fderiv <|
            by ext v; simp [negInner]; rfl
        exact hd.fderiv
      simp_rw [h1]
      rw [negInner.hasFDerivAt.fderiv]
      change -(⟪u, u⟫) ≤ -(1 : ℝ) * ‖u‖ ^ 2
      rw [real_inner_self_eq_norm_sq]
      ring_nf
      rfl
    exact ⟨hc_cd, hc_hess, ⟨logp, hlogp_cd, hμ_dens, hlogp_hess⟩,
      ⟨logp, hlogp_cd, hμ_dens, hlogp_hess⟩⟩
  · -- Assumption 3.3: unique minimizer is diagonal coupling of μ
    intro lam hlam
    let diag : TauCeti.WassersteinSpace 2
        (WithLp 2 (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1))) :=
      wassersteinOfCoupling μ.diagonalCoupling
        (by simpa [μ.isCoupling_diagonalCoupling.fst_eq] using
          show TauCeti.HasFiniteMoment 2 μ from
            TauCeti.hasFiniteMoment_def.2 ⟨0, by simpa [eDist_eq_eNorm_sub] using
              (ProbabilityTheory.IsGaussian.memLp_two_id (μ := μ)).eNorm⟩)
        (by simpa [μ.isCoupling_diagonalCoupling.snd_eq] using
          show TauCeti.HasFiniteMoment 2 μ from
            TauCeti.hasFiniteMoment_def.2 ⟨0, by simpa [eDist_eq_eNorm_sub] using
              (ProbabilityTheory.IsGaussian.memLp_two_id (μ := μ)).eNorm⟩)
    have hdiag_zero : entropicEnergy c μ μ lam diag = 0 := by
      rw [entropicEnergy_def, entropicEnergyProb_def]
      have hc0 : ∫⁻ z, ENNReal.ofReal (c (WithLp.ofLp z)) ∂
          diag.toProbabilityMeasure.toMeasure = 0 := by
        rw [coe_wassersteinOfCoupling, jointOfCoupling_def,
          lintegral_map (by fun_prop) (MeasurableEquiv.measurable _)]
        rw [← μ.measurePreserving_diagonal.map_eq, lintegral_map (by fun_prop) (by fun_prop)]
        simp [c]
      have hk1 : (marginalFst diag.toProbabilityMeasure).toMeasure = μ := by
        rw [coe_marginalFst, coe_wassersteinOfCoupling, jointOfCoupling_def,
          Measure.map_map (jointProjLeft 1 1).continuous.measurable (MeasurableEquiv.measurable _)]
        change μ.diagonalCoupling.fst = μ
        exact μ.isCoupling_diagonalCoupling.fst_eq
      have hk2 : (marginalSnd diag.toProbabilityMeasure).toMeasure = μ := by
        rw [coe_marginalSnd, coe_wassersteinOfCoupling, jointOfCoupling_def,
          Measure.map_map (jointProjRight 1 1).continuous.measurable (MeasurableEquiv.measurable _)]
        change μ.diagonalCoupling.snd = μ
        exact μ.isCoupling_diagonalCoupling.snd_eq
      simp [hc0, klResidualOf_def, hk1, hk2, klDiv_self]
    refine ⟨diag, fun ρ _ ↦ show entropicEnergy c μ μ lam diag ≤ entropicEnergy c μ μ lam ρ by
        rw [hdiag_zero]; exact bot_le, fun ρ hρ ↦ ?_⟩
    have hle : entropicEnergy c μ μ lam ρ ≤ 0 := by
      rw [← hdiag_zero]
      exact hρ (mem_univ diag)
    have heq0 : entropicEnergy c μ μ lam ρ = 0 := le_antisymm hle bot_le
    rw [entropicEnergy_def, entropicEnergyProb_def, add_eq_zero] at heq0
    obtain ⟨hc_zero, hkl_zero⟩ := heq0
    have hlam0 : ENNReal.ofReal lam ≠ 0 := ENNReal.ofReal_pos.mpr hlam |>.ne'
    rw [mul_eq_zero, or_iff_right hlam0, klResidualOf_def, add_eq_zero,
      klDiv_eq_zero_iff, klDiv_eq_zero_iff] at hkl_zero
    obtain ⟨hfst_eq, hsnd_eq⟩ := hkl_zero
    have hae : ∀ᵐ z ∂ρ.toProbabilityMeasure.toMeasure,
        ENNReal.ofReal (c (WithLp.ofLp z)) = 0 :=
      (lintegral_eq_zero_iff (by fun_prop)).mp hc_zero
    have hae_eq : ∀ᵐ z ∂ρ.toProbabilityMeasure.toMeasure,
        (WithLp.ofLp z).1 = (WithLp.ofLp z).2 := by
      filter_upwards [hae] with z hz
      rw [ENNReal.ofReal_eq_zero] at hz
      exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hz (sq_nonneg _))))
    apply TauCeti.WassersteinSpace.ext
    apply ProbabilityMeasure.toMeasure_injective
    change ρ.toProbabilityMeasure.toMeasure = diag.toProbabilityMeasure.toMeasure
    rw [coe_wassersteinOfCoupling, jointOfCoupling_def, ← μ.measurePreserving_diagonal.map_eq,
      Measure.map_map (MeasurableEquiv.measurable _) (by fun_prop)]
    have hmap_eq : (fun x ↦ MeasurableEquiv.toLp 2 _ (x, x)) ∘ jointProjLeft 1 1 =ᶠ[
        ae ρ.toProbabilityMeasure.toMeasure] id := by
      filter_upwards [hae_eq] with z hz
      exact congrArg (WithLp.toLp 2) (Prod.ext rfl hz)
    calc ρ.toProbabilityMeasure.toMeasure
        = ρ.toProbabilityMeasure.toMeasure.map id := Measure.map_id.symm
      _ = ρ.toProbabilityMeasure.toMeasure.map
            ((fun x ↦ MeasurableEquiv.toLp 2 _ (x, x)) ∘ jointProjLeft 1 1) :=
          Measure.map_congr hmap_eq.symm
      _ = (ρ.toProbabilityMeasure.toMeasure.map (jointProjLeft 1 1)).map
            (fun x ↦ MeasurableEquiv.toLp 2 _ (x, x)) :=
          (Measure.map_map (MeasurableEquiv.measurable _ |>.comp (by fun_prop))
            (jointProjLeft 1 1).continuous.measurable).symm
      _ = μ.map (fun x ↦ MeasurableEquiv.toLp 2 _ (x, x)) := by rw [← coe_marginalFst, hfst_eq]

end Papers.arxiv_2504_16890

end

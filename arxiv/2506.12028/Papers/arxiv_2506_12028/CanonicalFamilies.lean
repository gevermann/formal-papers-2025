module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rebecca Maria Kuntz, Heinrich von Campe,
   Björn Malte Schäfer, "Rényi-Induced Information Geometry and Hartigan's Prior Family",
   arXiv:2506.12028v1, https://arxiv.org/abs/2506.12028v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2506_12028.StatisticalModels
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.MetricSpace.ProperSpace.Real
import Mathlib.Topology.MetricSpace.Pseudo.Constructions

/-!
# Exponential and Mixture Model Families and Intended-Domain Witnesses

This module formalizes canonical `n`-dimensional exponential families `\mathcal{P}_e` and mixture
families `\mathcal{P}_m` as `RegularStatisticalModel`s, establishes `e`-flatness of exponential
families in natural coordinates (`{}^{(e)}\Gamma_{ijk} = 0` and `{}^{(e)}\Gamma^k_{ij} = 0`),
`m`-flatness of mixture families in mixture coordinates (`{}^{(m)}\Gamma_{ijk} = 0` and
`{}^{(m)}\Gamma^k_{ij} = 0`), cumulant-derivative formulas for Fisher information and the
Amari–Chentsov skewness tensor (`g_{ij} = ∂_i ∂_j ψ`, `C_{ijk} = ∂_i ∂_j ∂_k ψ`), the closed-form
power integral identity on `\mathcal{P}_e`, and multi-dimensional (`n`-parameter and explicit
`n = 2`) Bernoulli exponential and categorical mixture model witnesses under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2506_12028.ExponentialFamilyData`,
  `Papers.arxiv_2506_12028.ExponentialFamilyData.toRegularStatisticalModel`: canonical
  exponential family `p_θ(y) = exp(⟨t(y), θ⟩ - ψ(θ) + k(y))` and its induced regular statistical
  model.
- `Papers.arxiv_2506_12028.ExponentialFamilyData.expChristoffel1_eq_zero`,
  `Papers.arxiv_2506_12028.ExponentialFamilyData.expChristoffel2_eq_zero`,
  `Papers.arxiv_2506_12028.ExponentialFamilyData.fisherMatrix_eq_hessian_cumulant`,
  `Papers.arxiv_2506_12028.ExponentialFamilyData.mixChristoffel1_eq_amariChentsov1`,
  `Papers.arxiv_2506_12028.ExponentialFamilyData.amariChentsov1_eq_third_cumulant`,
  `Papers.arxiv_2506_12028.ExponentialFamilyData.integral_density_rpow_mul_rpow`: `e`-flatness in
  natural coordinates, cumulant-Hessian Fisher metric, cumulant third-derivative skewness tensor,
  and closed-form Rényi power integral identity.
- `Papers.arxiv_2506_12028.MixtureFamilyData`,
  `Papers.arxiv_2506_12028.MixtureFamilyData.toRegularStatisticalModel`,
  `Papers.arxiv_2506_12028.MixtureFamilyData.mixChristoffel1_eq_zero`,
  `Papers.arxiv_2506_12028.MixtureFamilyData.mixChristoffel2_eq_zero`,
  `Papers.arxiv_2506_12028.MixtureFamilyData.expChristoffel1_eq_neg_amariChentsov1`: canonical
  mixture family `p_ξ(y) = C(y) + ∑ i, ξ^i F_i(y)` and `m`-flatness in mixture coordinates.
- `Papers.arxiv_2506_12028.bernoulliExpData`, `Papers.arxiv_2506_12028.bernoulliModel`,
  `Papers.arxiv_2506_12028.bernoulliModel_hasLocalPowerDominant`,
  `Papers.arxiv_2506_12028.bernoulli2_amariChentsov1_000_ne_zero`: `n`-dimensional independent
  Bernoulli exponential family on `Fin n → Bool` with `HasLocalPowerDominant` for all `a, b : ℝ`
  and explicit non-vanishing skewness at `n = 2`.
- `Papers.arxiv_2506_12028.categoricalDomain`, `Papers.arxiv_2506_12028.categoricalMixData`,
  `Papers.arxiv_2506_12028.categoricalModel`,
  `Papers.arxiv_2506_12028.categoricalModel_hasLocalPowerDominant`,
  `Papers.arxiv_2506_12028.categorical2_mem_domain`,
  `Papers.arxiv_2506_12028.categorical2_amariChentsov1_000_ne_zero`: `n`-dimensional categorical
  simplex mixture family on `Fin (n + 1)` with `HasLocalPowerDominant` for all `a, b : ℝ` and
  explicit non-vanishing skewness at `n = 2`.

## Source correspondence

- `renyi_volume_forms.tex`:
  - `\label{eq: exponential family}`,
    `\label{eq: Fisher definition}`: `ExponentialFamilyData`, `MixtureFamilyData`,
    `fisherMatrix_eq_hessian_cumulant`, `bernoulliModel`, `categoricalModel`.
  - `\label{sect: KL geometry}`,
    `\label{eq: mixture connection coefficient and Amari Chentsov defintion}`:
    `ExponentialFamilyData.expChristoffel1_eq_zero`,
    `ExponentialFamilyData.expChristoffel2_eq_zero`,
    `MixtureFamilyData.mixChristoffel1_eq_zero`, `MixtureFamilyData.mixChristoffel2_eq_zero`.
  - `\label{sect: the Results volume forms}`, `\label{eq: renyi divergence}`:
    `ExponentialFamilyData.integral_density_rpow_mul_rpow`,
    `bernoulliModel_hasLocalPowerDominant`, `categoricalModel_hasLocalPowerDominant`.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory Filter Set TopologicalSpace
open scoped ENNReal NNReal Topology ContDiff Matrix RealInnerProductSpace

namespace Papers.arxiv_2506_12028

/-! ### Private Helpers for Compactness Domination on Finite Sample Spaces -/

private lemma exists_local_dom_of_finite {H Y : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [FiniteDimensional ℝ H] [Finite Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    {U : Set H} (hU : IsOpen U) {F : H → Y → ℝ}
    (hsmooth : ∀ y, ContDiffOn ℝ ∞ (fun x ↦ F x y) U)
    {x₀ : H} (hx₀ : x₀ ∈ U) (m : ℕ) :
    ∃ ε > 0, Metric.ball x₀ ε ⊆ U ∧
      ∃ B : Y → ℝ, Integrable B Measure.count ∧ ∀ y, ∀ x ∈ Metric.ball x₀ ε,
        ‖iteratedFDeriv ℝ m (fun z ↦ F z y) x‖ ≤ B y := by
  let _ : Fintype Y := Fintype.ofFinite Y
  obtain ⟨ε, hε_pos, hcb_sub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hU.mem_nhds hx₀)
  have hball_sub : Metric.ball x₀ ε ⊆ U := Metric.ball_subset_closedBall.trans hcb_sub
  have hcomp : IsCompact (Metric.closedBall x₀ ε) := isCompact_closedBall x₀ ε
  have hne : (Metric.closedBall x₀ ε).Nonempty := Metric.nonempty_closedBall.mpr hε_pos.le
  have hex : ∀ y : Y, ∃ C : ℝ, ∀ x ∈ Metric.closedBall x₀ ε,
      ‖iteratedFDeriv ℝ m (fun z ↦ F z y) x‖ ≤ C := by
    intro y
    have hcont_on : ContinuousOn (fun x ↦ ‖iteratedFDerivWithin ℝ m (fun z ↦ F z y) U x‖) U :=
      ((hsmooth y).continuousOn_iteratedFDerivWithin (by exact_mod_cast le_top)
        hU.uniqueDiffOn).norm
    have hcont_cb : ContinuousOn (fun x ↦ ‖iteratedFDeriv ℝ m (fun z ↦ F z y) x‖)
        (Metric.closedBall x₀ ε) := by
      refine (hcont_on.mono hcb_sub).congr fun x hx ↦ ?_
      dsimp only
      rw [iteratedFDerivWithin_of_isOpen m hU (hcb_sub hx)]
    obtain ⟨xm, _, hmax⟩ := hcomp.exists_isMaxOn hne hcont_cb
    exact ⟨‖iteratedFDeriv ℝ m (fun z ↦ F z y) xm‖, fun x hx ↦ hmax hx⟩
  choose B hB using hex
  have hB_int : Integrable B Measure.count := by
    have : IsFiniteMeasure (Measure.count : Measure Y) := ⟨by simp⟩
    exact Integrable.of_finite
  exact ⟨ε, hε_pos, hball_sub, B, hB_int, fun y x hx ↦ hB y x (Metric.ball_subset_closedBall hx)⟩

private lemma exists_biv_local_dom_of_finite {n : ℕ} {Y : Type*}
    [Finite Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    {F : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → Y → ℝ}
    (hsmooth : ∀ y, ContDiffOn ℝ ∞ (fun q ↦ F q y) (U ×ˢ U))
    {θ₀ θ₀' : EuclideanSpace ℝ (Fin n)} (hθ₀ : θ₀ ∈ U) (hθ₀' : θ₀' ∈ U) (m : ℕ) :
    ∃ ε > 0, Metric.ball θ₀ ε ⊆ U ∧ Metric.ball θ₀' ε ⊆ U ∧
      ∃ B : Y → ℝ, Integrable B Measure.count ∧ ∀ y,
        ∀ θ ∈ Metric.ball θ₀ ε, ∀ θ' ∈ Metric.ball θ₀' ε,
          ‖iteratedFDeriv ℝ m (fun q ↦ F q y) (θ, θ')‖ ≤ B y := by
  obtain ⟨ε, hε_pos, hsub, B, hB_int, hB_le⟩ :=
    exists_local_dom_of_finite (U := U ×ˢ U) (x₀ := (θ₀, θ₀')) (hU.prod hU) hsmooth ⟨hθ₀, hθ₀'⟩ m
  refine ⟨ε, hε_pos, fun θ hθ ↦ ?_, fun θ' hθ' ↦ ?_, B, hB_int, fun y θ hθ θ' hθ' ↦ ?_⟩
  · have hq : (θ, θ₀') ∈ Metric.ball (θ₀, θ₀') ε := by
      rw [← ball_prod_same]; exact ⟨hθ, Metric.mem_ball_self hε_pos⟩
    exact (hsub hq).1
  · have hq : (θ₀, θ') ∈ Metric.ball (θ₀, θ₀') ε := by
      rw [← ball_prod_same]; exact ⟨Metric.mem_ball_self hε_pos, hθ'⟩
    exact (hsub hq).2
  · exact hB_le y (θ, θ') (by rw [← ball_prod_same]; exact ⟨hθ, hθ'⟩)

private lemma contDiffOn_fderiv_coord {n : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiffOn ℝ ∞ f U) (i : Fin n) :
    ContDiffOn ℝ ∞ (fun x ↦ fderiv ℝ f x (EuclideanSpace.single i 1)) U :=
  ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i (1 : ℝ))).contDiff.comp_contDiffOn
    (hf.fderivWithin hU.uniqueDiffOn (m := ∞) (by simp))).congr fun x hx ↦ by
    simp [fderivWithin_of_isOpen hU hx]

private lemma fderiv_coord_linear {n : ℕ} (c : Fin n → ℝ) (θ : EuclideanSpace ℝ (Fin n))
    (i : Fin n) :
    fderiv ℝ (fun x : EuclideanSpace ℝ (Fin n) ↦ ∑ l : Fin n, c l * x l) θ
      (EuclideanSpace.single i 1) = c i := by
  let L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
    ∑ l : Fin n, c l • EuclideanSpace.proj l
  have hL : (fun x : EuclideanSpace ℝ (Fin n) ↦ ∑ l : Fin n, c l * x l) = L := by
    ext x
    simp [L, sum_apply, smul_eq_mul]
  rw [hL, L.hasFDerivAt.fderiv]
  simp [L, sum_apply, PiLp.single_apply]

/-! ### Section 1: Canonical Exponential Families `\mathcal{P}_e` -/

/-- Canonical exponential family data `p_θ(y) = exp(⟨t(y), θ⟩ - ψ(θ) + k(y))` on `(Y, μ)` over an
open natural-parameter domain `domain : Opens (EuclideanSpace ℝ (Fin n))`. -/
structure ExponentialFamilyData (n : ℕ) (Y : Type*) [MeasurableSpace Y] (μ : Measure Y) where
  /-- Open natural parameter space `Θ ⊆ ℝ^n`. -/
  domain : Opens (EuclideanSpace ℝ (Fin n))
  /-- Sufficient statistic `t : Y → ℝ^n`. -/
  stat : Y → EuclideanSpace ℝ (Fin n)
  /-- Cumulant generating function (log-partition potential) `ψ : ℝ^n → ℝ`. -/
  cumulant : EuclideanSpace ℝ (Fin n) → ℝ
  /-- Base log-carrier `k : Y → ℝ`. -/
  carrierLog : Y → ℝ
  /-- `μ`-a.e. strong measurability of each coordinate `y ↦ stat y i`. -/
  aesm_stat : ∀ i : Fin n, AEStronglyMeasurable (fun y ↦ stat y i) μ
  /-- `μ`-a.e. strong measurability of `carrierLog`. -/
  aesm_carrierLog : AEStronglyMeasurable carrierLog μ
  /-- Smoothness (`C^∞`) of `cumulant` on `domain`. -/
  contDiffOn_cumulant : ContDiffOn ℝ ∞ cumulant (domain : Set _)
  /-- `μ`-integrability of the exponential family density on `domain`. -/
  integrable_expDensity : ∀ θ ∈ (domain : Set _),
    Integrable (fun y ↦ Real.exp (⟪stat y, θ⟫ - cumulant θ + carrierLog y)) μ
  /-- Unit normalization `∫ exp(⟨t(y), θ⟩ - ψ(θ) + k(y)) ∂μ = 1` on `domain`. -/
  integral_expDensity : ∀ θ ∈ (domain : Set _),
    ∫ y, Real.exp (⟪stat y, θ⟫ - cumulant θ + carrierLog y) ∂μ = 1
  /-- Local `μ`-integrable domination of iterated natural-parameter derivatives of the density. -/
  local_density_dom :
    ∀ θ₀ ∈ (domain : Set _), ∀ m : ℕ,
      ∃ ε > 0, Metric.ball θ₀ ε ⊆ (domain : Set _) ∧
        ∃ B : Y → ℝ, Integrable B μ ∧ ∀ y, ∀ θ ∈ Metric.ball θ₀ ε,
          ‖iteratedFDeriv ℝ m
            (fun x ↦ Real.exp (⟪stat y, x⟫ - cumulant x + carrierLog y)) θ‖ ≤ B y
  /-- Local `μ`-integrable domination of iterated bivariate derivatives of `p_θ * log p_{θ'}`. -/
  local_density_mul_log_dom :
    ∀ θ₀ ∈ (domain : Set _), ∀ θ₀' ∈ (domain : Set _), ∀ m : ℕ,
      ∃ ε > 0, Metric.ball θ₀ ε ⊆ (domain : Set _) ∧ Metric.ball θ₀' ε ⊆ (domain : Set _) ∧
        ∃ B : Y → ℝ, Integrable B μ ∧ ∀ y,
          ∀ θ ∈ Metric.ball θ₀ ε, ∀ θ' ∈ Metric.ball θ₀' ε,
            ‖iteratedFDeriv ℝ m
              (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
                Real.exp (⟪stat y, q.1⟫ - cumulant q.1 + carrierLog y) *
                  Real.log (Real.exp (⟪stat y, q.2⟫ - cumulant q.2 + carrierLog y)))
              (θ, θ')‖ ≤ B y
  /-- Positive definiteness of the Fisher information matrix on `domain`. -/
  fisher_posDef : ∀ θ ∈ (domain : Set _),
    (fisherMatrixAux
      (fun x y ↦ Real.exp (⟪stat y, x⟫ - cumulant x + carrierLog y)) μ θ).PosDef

namespace ExponentialFamilyData

variable {n : ℕ} {Y : Type*} [MeasurableSpace Y] {μ : Measure Y}
  (E : ExponentialFamilyData n Y μ)

/-- Exponential family density `p_θ(y) = exp(⟨t(y), θ⟩ - ψ(θ) + k(y))`. -/
@[expose] def density (θ : EuclideanSpace ℝ (Fin n)) (y : Y) : ℝ :=
  Real.exp (⟪E.stat y, θ⟫ - E.cumulant θ + E.carrierLog y)

@[simp, grind =]
theorem density_apply (θ : EuclideanSpace ℝ (Fin n)) (y : Y) :
    E.density θ y = Real.exp (⟪E.stat y, θ⟫ - E.cumulant θ + E.carrierLog y) :=
  rfl

private lemma inner_stat_eq_sum (θ : EuclideanSpace ℝ (Fin n)) (y : Y) :
    ⟪E.stat y, θ⟫ = ∑ i : Fin n, E.stat y i * θ i := by
  simp [PiLp.inner_apply, mul_comm]

/-- `μ`-a.e. strong measurability of `E.density θ`. -/
theorem aesm_density (θ : EuclideanSpace ℝ (Fin n)) :
    AEStronglyMeasurable (E.density θ) μ := by
  have hsum : AEStronglyMeasurable (fun y ↦ ∑ i : Fin n, E.stat y i * θ i) μ := by
    induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
    | empty =>
      simpa using (aestronglyMeasurable_const : AEStronglyMeasurable (fun _ : Y ↦ (0 : ℝ)) μ)
    | insert i s hi ih =>
      refine (((E.aesm_stat i).mul_const (θ i)).add ih).congr (ae_of_all _ fun y ↦ ?_)
      simp [Finset.sum_insert hi]
  have hexp : E.density θ =
      fun y ↦ Real.exp ((∑ i : Fin n, E.stat y i * θ i) - E.cumulant θ + E.carrierLog y) := by
    ext y
    simp [density, E.inner_stat_eq_sum]
  rw [hexp]
  exact (((hsum.sub aestronglyMeasurable_const).add
    E.aesm_carrierLog).aemeasurable.exp).aestronglyMeasurable

/-- Smoothness (`C^∞`) of `θ ↦ E.density θ y` on `E.domain`. -/
theorem contDiffOn_density (y : Y) :
    ContDiffOn ℝ ∞ (fun θ ↦ E.density θ y) (E.domain : Set _) := by
  have hlin : ContDiff ℝ ∞ (fun θ : EuclideanSpace ℝ (Fin n) ↦ ⟪E.stat y, θ⟫) :=
    (innerSL ℝ (E.stat y)).contDiff
  exact ((hlin.contDiffOn.sub E.contDiffOn_cumulant).add contDiffOn_const).exp

/-- Canonical `RegularStatisticalModel` induced by `ExponentialFamilyData`. -/
@[expose] def toRegularStatisticalModel : RegularStatisticalModel n Y μ where
  domain := E.domain
  density := E.density
  aesm_density := fun θ _ ↦ E.aesm_density θ
  density_pos := fun _ _ _ ↦ Real.exp_pos _
  integrable_density := E.integrable_expDensity
  integral_density := E.integral_expDensity
  contDiffOn_density := E.contDiffOn_density
  local_density_dom := E.local_density_dom
  local_density_mul_log_dom := E.local_density_mul_log_dom
  fisher_posDef := E.fisher_posDef

/-- Pointwise log-likelihood `log p_θ(y) = ⟨t(y), θ⟩ - ψ(θ) + k(y)` of the exponential family. -/
theorem logLik_eq (θ : EuclideanSpace ℝ (Fin n)) (y : Y) :
    E.toRegularStatisticalModel.logLik θ y = ⟪E.stat y, θ⟫ - E.cumulant θ + E.carrierLog y := by
  rw [RegularStatisticalModel.logLik_apply]
  simp [toRegularStatisticalModel, density, Real.log_exp]

/-- Score identity `∂_i log p_θ(y) = t_i(y) - ∂_i ψ(θ)` for `θ ∈ E.domain`. -/
theorem score_eq {θ : EuclideanSpace ℝ (Fin n)} (hθ : θ ∈ E.domain) (i : Fin n) (y : Y) :
    E.toRegularStatisticalModel.score i θ y =
      E.stat y i - fderiv ℝ E.cumulant θ (EuclideanSpace.single i 1) := by
  have hlin : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin n) ↦ ⟪E.stat y, x⟫)
      (innerSL ℝ (E.stat y)) θ := (innerSL ℝ (E.stat y)).hasFDerivAt
  have hcum : DifferentiableAt ℝ E.cumulant θ :=
    (E.contDiffOn_cumulant.differentiableOn (by simp) θ hθ).differentiableAt
      (E.domain.isOpen.mem_nhds hθ)
  have htot : HasFDerivAt (fun x ↦ ⟪E.stat y, x⟫ - E.cumulant x + E.carrierLog y)
      (innerSL ℝ (E.stat y) - fderiv ℝ E.cumulant θ) θ :=
    (hlin.sub hcum.hasFDerivAt).add_const (E.carrierLog y)
  simp only [RegularStatisticalModel.score_apply, E.logLik_eq, htot.fderiv]
  simp [sub_apply, innerSL_apply_apply, PiLp.inner_apply, PiLp.single_apply]

/-- Log-likelihood Hessian identity `∂_i ∂_j log p_θ(y) = -∂_i ∂_j ψ(θ)` (independent of `y`) on
`E.domain`. -/
theorem logLikHess_eq {θ : EuclideanSpace ℝ (Fin n)} (hθ : θ ∈ E.domain)
    (i j : Fin n) (y : Y) :
    E.toRegularStatisticalModel.logLikHess i j θ y =
      -fderiv ℝ (fun x ↦ fderiv ℝ E.cumulant x (EuclideanSpace.single j 1)) θ
        (EuclideanSpace.single i 1) := by
  have hev : (fun x ↦ E.toRegularStatisticalModel.score j x y) =ᶠ[𝓝 θ]
      (fun x ↦ E.stat y j - fderiv ℝ E.cumulant x (EuclideanSpace.single j 1)) := by
    filter_upwards [E.domain.isOpen.mem_nhds hθ] with x hx
    exact E.score_eq hx j y
  have hd : DifferentiableAt ℝ (fun x ↦ fderiv ℝ E.cumulant x (EuclideanSpace.single j 1)) θ :=
    ((contDiffOn_fderiv_coord E.domain.isOpen E.contDiffOn_cumulant j).differentiableOn
      (by simp) θ hθ).differentiableAt (E.domain.isOpen.mem_nhds hθ)
  simp only [RegularStatisticalModel.logLikHess_apply, hev.fderiv_eq,
    (hd.hasFDerivAt.const_sub (E.stat y j)).fderiv, neg_apply]

/-- First cumulant derivative equals expected sufficient statistic:
`\mathbb{P}_θ[t_i] = ∂_i ψ(θ)` for `θ ∈ E.domain`. -/
theorem expect_stat_eq_fderiv_cumulant {θ : EuclideanSpace ℝ (Fin n)} (hθ : θ ∈ E.domain)
    (i : Fin n) :
    E.toRegularStatisticalModel.expect θ (fun y ↦ E.stat y i) =
      fderiv ℝ E.cumulant θ (EuclideanSpace.single i 1) := by
  let M := E.toRegularStatisticalModel
  let c := fderiv ℝ E.cumulant θ (EuclideanSpace.single i 1)
  have hint_sc : Integrable (fun y ↦ M.density θ y * M.score i θ y) μ :=
    M.integrable_density_mul_score hθ i
  have hint_const : Integrable (fun y ↦ M.density θ y * c) μ :=
    (M.integrable_density θ hθ).mul_const c
  have hint_stat : Integrable (fun y ↦ M.density θ y * E.stat y i) μ := by
    refine (hint_sc.add hint_const).congr (ae_of_all _ fun y ↦ ?_)
    dsimp only [Pi.add_apply]
    rw [E.score_eq hθ i y]
    ring
  have h0 := M.expect_score_eq_zero hθ i
  have hsub : M.expect θ (M.score i θ) =
      M.expect θ (fun y ↦ E.stat y i) - c * ∫ y, M.density θ y ∂μ := by
    calc M.expect θ (M.score i θ)
      _ = ∫ y, M.density θ y * E.stat y i - M.density θ y * c ∂μ := by
        refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
        dsimp only
        rw [E.score_eq hθ i y, mul_sub]
      _ = M.expect θ (fun y ↦ E.stat y i) - ∫ y, c * M.density θ y ∂μ := by
        rw [integral_sub hint_stat hint_const, RegularStatisticalModel.expect_apply]
        congr 1
        refine integral_congr_ae (ae_of_all _ fun y ↦ mul_comm _ _)
      _ = M.expect θ (fun y ↦ E.stat y i) - c * ∫ y, M.density θ y ∂μ := by
        rw [integral_const_mul]
  rw [M.integral_density θ hθ, mul_one] at hsub
  linarith

/-- Fisher information matrix of an exponential family in natural coordinates equals the Hessian
of the cumulant generating function: `{}^{\mathrm{F}} g_{ij}(θ) = ∂_i ∂_j ψ(θ)`. -/
theorem fisherMatrix_eq_hessian_cumulant {θ : EuclideanSpace ℝ (Fin n)} (hθ : θ ∈ E.domain)
    (i j : Fin n) :
    E.toRegularStatisticalModel.fisherMatrix θ i j =
      fderiv ℝ (fun x ↦ fderiv ℝ E.cumulant x (EuclideanSpace.single j 1)) θ
        (EuclideanSpace.single i 1) := by
  let M := E.toRegularStatisticalModel
  let h := fderiv ℝ (fun x ↦ fderiv ℝ E.cumulant x (EuclideanSpace.single j 1)) θ
    (EuclideanSpace.single i 1)
  rw [M.fisherMatrix_eq_neg_expect_logLikHess hθ i j]
  have heq : M.expect θ (M.logLikHess i j θ) = -h * ∫ y, M.density θ y ∂μ := by
    calc M.expect θ (M.logLikHess i j θ)
      _ = ∫ y, (-h) * M.density θ y ∂μ := by
        refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
        dsimp only
        rw [E.logLikHess_eq hθ i j y]
        ring
      _ = -h * ∫ y, M.density θ y ∂μ := integral_const_mul (-h) _
  rw [heq, M.integral_density θ hθ]
  ring

/-- `e`-flatness of an exponential family in natural coordinates (first kind):
`{}^{(e)}\Gamma_{ijk}(θ) = 0` for all `θ ∈ E.domain`. -/
theorem expChristoffel1_eq_zero {θ : EuclideanSpace ℝ (Fin n)} (hθ : θ ∈ E.domain)
    (i j k : Fin n) :
    E.toRegularStatisticalModel.expChristoffel1 θ i j k = 0 := by
  let M := E.toRegularStatisticalModel
  let h := fderiv ℝ (fun x ↦ fderiv ℝ E.cumulant x (EuclideanSpace.single j 1)) θ
    (EuclideanSpace.single i 1)
  calc M.expChristoffel1 θ i j k
    _ = ∫ y, (-h) * (M.density θ y * M.score k θ y) ∂μ := by
      refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
      dsimp only
      rw [E.logLikHess_eq hθ i j y]
      ring
    _ = (-h) * M.expect θ (M.score k θ) := by
      rw [integral_const_mul, RegularStatisticalModel.expect_apply]
    _ = 0 := by rw [M.expect_score_eq_zero hθ k, mul_zero]

/-- `e`-flatness of an exponential family in natural coordinates (second kind):
`{}^{(e)}\Gamma^k_{ij}(θ) = 0` for all `θ ∈ E.domain`. -/
theorem expChristoffel2_eq_zero {θ : EuclideanSpace ℝ (Fin n)} (hθ : θ ∈ E.domain)
    (k i j : Fin n) :
    E.toRegularStatisticalModel.expChristoffel2 θ k i j = 0 := by
  simp only [RegularStatisticalModel.expChristoffel2_apply, E.expChristoffel1_eq_zero hθ,
    mul_zero, Finset.sum_const_zero]

/-- On an exponential family in natural coordinates, `{}^{(m)}\Gamma_{ijk}(θ) = C_{ijk}(θ)`. -/
theorem mixChristoffel1_eq_amariChentsov1 {θ : EuclideanSpace ℝ (Fin n)} (hθ : θ ∈ E.domain)
    (i j k : Fin n) :
    E.toRegularStatisticalModel.mixChristoffel1 θ i j k =
      E.toRegularStatisticalModel.amariChentsov1 θ i j k := by
  rw [RegularStatisticalModel.mixChristoffel1_apply, E.expChristoffel1_eq_zero hθ, zero_add]

/-- Third cumulant derivative identity for the Amari–Chentsov skewness tensor of an exponential
family in natural coordinates: `C_{ijk}(θ) = ∂_i ∂_j ∂_k ψ(θ)`. -/
theorem amariChentsov1_eq_third_cumulant {θ : EuclideanSpace ℝ (Fin n)} (hθ : θ ∈ E.domain)
    (i j k : Fin n) :
    E.toRegularStatisticalModel.amariChentsov1 θ i j k =
      fderiv ℝ (fun x ↦
        fderiv ℝ (fun z ↦ fderiv ℝ E.cumulant z (EuclideanSpace.single k 1))
          x (EuclideanSpace.single j 1)) θ (EuclideanSpace.single i 1) := by
  let M := E.toRegularStatisticalModel
  have hev : (fun x ↦ M.fisherMatrix x j k) =ᶠ[𝓝 θ]
      (fun x ↦ fderiv ℝ (fun z ↦ fderiv ℝ E.cumulant z (EuclideanSpace.single k 1))
        x (EuclideanSpace.single j 1)) := by
    filter_upwards [E.domain.isOpen.mem_nhds hθ] with x hx
    exact E.fisherMatrix_eq_hessian_cumulant hx j k
  rw [← hev.fderiv_eq, M.fderiv_fisherMatrix_eq_mixChristoffel1_add_expChristoffel1 hθ i j k,
    E.mixChristoffel1_eq_amariChentsov1 hθ i j k, E.expChristoffel1_eq_zero hθ i k j, add_zero]

/-- Closed-form Rényi power integral identity on an exponential family `\mathcal{P}_e`: whenever
`a • θ + b • θ' ∈ E.domain` and `a + b = 1`,
`∫ y, p_θ(y)^a * p_{θ'}(y)^b ∂μ = exp(ψ(a • θ + b • θ') - a * ψ(θ) - b * ψ(θ'))`. -/
theorem integral_density_rpow_mul_rpow {θ θ' : EuclideanSpace ℝ (Fin n)} {a b : ℝ}
    (hab : a + b = 1) (hmix : a • θ + b • θ' ∈ E.domain) :
    ∫ y, E.density θ y ^ a * E.density θ' y ^ b ∂μ =
      Real.exp (E.cumulant (a • θ + b • θ') - a * E.cumulant θ - b * E.cumulant θ') := by
  have hpt : ∀ y, E.density θ y ^ a * E.density θ' y ^ b =
      Real.exp (E.cumulant (a • θ + b • θ') - a * E.cumulant θ - b * E.cumulant θ') *
        E.density (a • θ + b • θ') y := by
    intro y
    simp only [density_apply, ← Real.exp_mul, ← Real.exp_add]
    congr 1
    have hinner : ⟪E.stat y, a • θ + b • θ'⟫ = a * ⟪E.stat y, θ⟫ + b * ⟪E.stat y, θ'⟫ := by
      rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
    rw [hinner]
    calc (⟪E.stat y, θ⟫ - E.cumulant θ + E.carrierLog y) * a +
          (⟪E.stat y, θ'⟫ - E.cumulant θ' + E.carrierLog y) * b
      _ = a * ⟪E.stat y, θ⟫ + b * ⟪E.stat y, θ'⟫ - a * E.cumulant θ - b * E.cumulant θ' +
            (a + b) * E.carrierLog y := by ring
      _ = (E.cumulant (a • θ + b • θ') - a * E.cumulant θ - b * E.cumulant θ') +
            (a * ⟪E.stat y, θ⟫ + b * ⟪E.stat y, θ'⟫ - E.cumulant (a • θ + b • θ') +
              E.carrierLog y) := by rw [hab]; ring
  calc ∫ y, E.density θ y ^ a * E.density θ' y ^ b ∂μ
    _ = ∫ y, Real.exp (E.cumulant (a • θ + b • θ') - a * E.cumulant θ - b * E.cumulant θ') *
          E.density (a • θ + b • θ') y ∂μ :=
      integral_congr_ae (ae_of_all _ hpt)
    _ = Real.exp (E.cumulant (a • θ + b • θ') - a * E.cumulant θ - b * E.cumulant θ') *
          ∫ y, E.density (a • θ + b • θ') y ∂μ := integral_const_mul _ _
    _ = Real.exp (E.cumulant (a • θ + b • θ') - a * E.cumulant θ - b * E.cumulant θ') := by
      simp only [density_apply]
      rw [E.integral_expDensity (a • θ + b • θ') hmix, mul_one]

end ExponentialFamilyData

/-! ### Section 2: Canonical Mixture Families `\mathcal{P}_m` -/

/-- Canonical mixture family data `p_ξ(y) = C(y) + ∑ i, ξ^i F_i(y)` on `(Y, μ)` over an open
mixture-parameter domain `domain : Opens (EuclideanSpace ℝ (Fin n))`. -/
structure MixtureFamilyData (n : ℕ) (Y : Type*) [MeasurableSpace Y] (μ : Measure Y) where
  /-- Open mixture parameter space `Ξ ⊆ ℝ^n`. -/
  domain : Opens (EuclideanSpace ℝ (Fin n))
  /-- Base component `C : Y → ℝ`. -/
  baseFun : Y → ℝ
  /-- Zero-integral direction functions `F : Fin n → Y → ℝ`. -/
  dirFun : Fin n → Y → ℝ
  /-- `μ`-integrability of `baseFun`. -/
  integrable_baseFun : Integrable baseFun μ
  /-- `μ`-integrability of each `dirFun i`. -/
  integrable_dirFun : ∀ i : Fin n, Integrable (dirFun i) μ
  /-- Unit integral `∫ C(y) ∂μ = 1` of the base component. -/
  integral_baseFun : ∫ y, baseFun y ∂μ = 1
  /-- Zero integral `∫ F_i(y) ∂μ = 0` of each direction component. -/
  integral_dirFun : ∀ i : Fin n, ∫ y, dirFun i y ∂μ = 0
  /-- Strict positivity `0 < C(y) + ∑ i, ξ^i F_i(y)` for every `ξ ∈ domain` and `y : Y`. -/
  mixDensity_pos : ∀ ξ : EuclideanSpace ℝ (Fin n), ξ ∈ (domain : Set _) →
    ∀ y, 0 < baseFun y + ∑ i : Fin n, ξ i * dirFun i y
  /-- Local `μ`-integrable domination of iterated bivariate derivatives of `p_ξ * log p_{ξ'}`. -/
  local_density_mul_log_dom :
    ∀ ξ₀ ∈ (domain : Set _), ∀ ξ₀' ∈ (domain : Set _), ∀ m : ℕ,
      ∃ ε > 0, Metric.ball ξ₀ ε ⊆ (domain : Set _) ∧ Metric.ball ξ₀' ε ⊆ (domain : Set _) ∧
        ∃ B : Y → ℝ, Integrable B μ ∧ ∀ y,
          ∀ ξ ∈ Metric.ball ξ₀ ε, ∀ ξ' ∈ Metric.ball ξ₀' ε,
            ‖iteratedFDeriv ℝ m
              (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
                (baseFun y + ∑ i : Fin n, q.1 i * dirFun i y) *
                  Real.log (baseFun y + ∑ i : Fin n, q.2 i * dirFun i y))
              (ξ, ξ')‖ ≤ B y
  /-- Positive definiteness of the Fisher information matrix on `domain`. -/
  fisher_posDef : ∀ ξ ∈ (domain : Set _),
    (fisherMatrixAux (fun x y ↦ baseFun y + ∑ i : Fin n, x i * dirFun i y) μ ξ).PosDef

namespace MixtureFamilyData

variable {n : ℕ} {Y : Type*} [MeasurableSpace Y] {μ : Measure Y}
  (P : MixtureFamilyData n Y μ)

/-- Mixture family density `p_ξ(y) = C(y) + ∑ i, ξ^i F_i(y)`. -/
@[expose] def density (ξ : EuclideanSpace ℝ (Fin n)) (y : Y) : ℝ :=
  P.baseFun y + ∑ i : Fin n, ξ i * P.dirFun i y

@[simp, grind =]
theorem density_apply (ξ : EuclideanSpace ℝ (Fin n)) (y : Y) :
    P.density ξ y = P.baseFun y + ∑ i : Fin n, ξ i * P.dirFun i y :=
  rfl

/-- `μ`-integrability of `P.density ξ`. -/
theorem integrable_density (ξ : EuclideanSpace ℝ (Fin n)) :
    Integrable (P.density ξ) μ :=
  P.integrable_baseFun.add
    (integrable_finsetSum _ fun i _ ↦ (P.integrable_dirFun i).const_mul (ξ i))

/-- Unit normalization `∫ y, P.density ξ y ∂μ = 1`. -/
theorem integral_density (ξ : EuclideanSpace ℝ (Fin n)) :
    ∫ y, P.density ξ y ∂μ = 1 := by
  have hsum : Integrable (fun y ↦ ∑ i : Fin n, ξ i * P.dirFun i y) μ :=
    integrable_finsetSum _ fun i _ ↦ (P.integrable_dirFun i).const_mul (ξ i)
  simp only [density_apply]
  rw [integral_add P.integrable_baseFun hsum, P.integral_baseFun,
    integral_finsetSum _ fun i _ ↦ (P.integrable_dirFun i).const_mul (ξ i)]
  have h0 : (∑ i : Fin n, ∫ y, ξ i * P.dirFun i y ∂μ) = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [integral_const_mul, P.integral_dirFun i, mul_zero]
  linarith

/-- Smoothness (`C^∞`) of `ξ ↦ P.density ξ y`. -/
theorem contDiff_density (y : Y) :
    ContDiff ℝ ∞ (fun ξ : EuclideanSpace ℝ (Fin n) ↦ P.density ξ y) := by
  let L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
    ∑ i : Fin n, P.dirFun i y • EuclideanSpace.proj i
  have heq : (fun ξ : EuclideanSpace ℝ (Fin n) ↦ P.density ξ y) = fun ξ ↦ P.baseFun y + L ξ := by
    ext ξ
    simp [density, L, sum_apply, smul_eq_mul, mul_comm]
  rw [heq]
  exact contDiff_const.add L.contDiff

/-- Local `μ`-integrable domination of iterated parameter derivatives of `P.density`. -/
theorem local_density_dom (ξ₀ : EuclideanSpace ℝ (Fin n)) (hξ₀ : ξ₀ ∈ P.domain)
    (m : ℕ) :
    ∃ ε > 0, Metric.ball ξ₀ ε ⊆ (P.domain : Set _) ∧
      ∃ B : Y → ℝ, Integrable B μ ∧ ∀ y, ∀ ξ ∈ Metric.ball ξ₀ ε,
        ‖iteratedFDeriv ℝ m (fun x ↦ P.density x y) ξ‖ ≤ B y := by
  obtain ⟨ε, hε_pos, hε_sub⟩ := Metric.isOpen_iff.mp P.domain.isOpen ξ₀ hξ₀
  cases m with
  | zero =>
    let B : Y → ℝ := fun y ↦ ‖P.baseFun y‖ + ∑ i : Fin n, (‖ξ₀ i‖ + ε) * ‖P.dirFun i y‖
    have hB_int : Integrable B μ :=
      P.integrable_baseFun.norm.add
        (integrable_finsetSum _ fun i _ ↦ (P.integrable_dirFun i).norm.const_mul (‖ξ₀ i‖ + ε))
    refine ⟨ε, hε_pos, hε_sub, B, hB_int, fun y ξ hξ ↦ ?_⟩
    rw [norm_iteratedFDeriv_zero]
    calc ‖P.baseFun y + ∑ i : Fin n, ξ i * P.dirFun i y‖
      _ ≤ ‖P.baseFun y‖ + ‖∑ i : Fin n, ξ i * P.dirFun i y‖ := norm_add_le _ _
      _ ≤ ‖P.baseFun y‖ + ∑ i : Fin n, ‖ξ i‖ * ‖P.dirFun i y‖ := by
        gcongr
        exact (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun i _ ↦ norm_mul _ _)
      _ ≤ ‖P.baseFun y‖ + ∑ i : Fin n, (‖ξ₀ i‖ + ε) * ‖P.dirFun i y‖ := by
        gcongr with i
        have hdist : ‖ξ i - ξ₀ i‖ ≤ ‖ξ - ξ₀‖ := PiLp.norm_apply_le (ξ - ξ₀) i
        have hlt : ‖ξ - ξ₀‖ < ε := by simpa [dist_eq_norm] using hξ
        have htri : ‖ξ i‖ ≤ ‖ξ₀ i‖ + ‖ξ i - ξ₀ i‖ := by
          simpa using norm_add_le (ξ₀ i) (ξ i - ξ₀ i)
        linarith
  | succ m =>
    cases m with
    | zero =>
      let B : Y → ℝ := fun y ↦
        ∑ i : Fin n, ‖P.dirFun i y‖ * ‖(EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)‖
      have hB_int : Integrable B μ :=
        integrable_finsetSum _ fun i _ ↦ (P.integrable_dirFun i).norm.mul_const
          ‖(EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)‖
      refine ⟨ε, hε_pos, hε_sub, B, hB_int, fun y ξ _ ↦ ?_⟩
      let L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
        ∑ i : Fin n, P.dirFun i y • EuclideanSpace.proj i
      have heq : (fun x : EuclideanSpace ℝ (Fin n) ↦ P.density x y) =
          fun x ↦ P.baseFun y + L x := by
        ext x; simp [density, L, sum_apply, smul_eq_mul, mul_comm]
      rw [norm_iteratedFDeriv_one, heq, (L.hasFDerivAt.const_add (P.baseFun y)).fderiv]
      exact (norm_sum_le _ _).trans
        (Finset.sum_le_sum fun i _ ↦ by simp [norm_smul])
    | succ m =>
      refine ⟨ε, hε_pos, hε_sub, fun _ ↦ 0, integrable_zero _ _ _, fun y ξ _ ↦ ?_⟩
      let L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
        ∑ i : Fin n, P.dirFun i y • EuclideanSpace.proj i
      have heq : (fun x : EuclideanSpace ℝ (Fin n) ↦ P.density x y) =
          fun x ↦ P.baseFun y + L x := by
        ext x; simp [density, L, sum_apply, smul_eq_mul, mul_comm]
      have hfderiv : fderiv ℝ (fun x ↦ P.density x y) = fun _ ↦ L := by
        ext x v; rw [heq, (L.hasFDerivAt.const_add (P.baseFun y)).fderiv]
      rw [← norm_iteratedFDeriv_fderiv, hfderiv, iteratedFDeriv_const_of_ne (Nat.succ_ne_zero m)]
      simp

/-- Canonical `RegularStatisticalModel` induced by `MixtureFamilyData`. -/
@[expose] def toRegularStatisticalModel : RegularStatisticalModel n Y μ where
  domain := P.domain
  density := P.density
  aesm_density := fun ξ _ ↦ (P.integrable_density ξ).aestronglyMeasurable
  density_pos := P.mixDensity_pos
  integrable_density := fun ξ _ ↦ P.integrable_density ξ
  integral_density := fun ξ _ ↦ P.integral_density ξ
  contDiffOn_density := fun y ↦ (P.contDiff_density y).contDiffOn
  local_density_dom := P.local_density_dom
  local_density_mul_log_dom := P.local_density_mul_log_dom
  fisher_posDef := P.fisher_posDef

/-- First coordinate derivative of a mixture family density: `∂_j p_ξ(y) = F_j(y)`. -/
theorem fderiv_density_eq_dirFun (ξ : EuclideanSpace ℝ (Fin n)) (j : Fin n) (y : Y) :
    fderiv ℝ (fun x ↦ P.density x y) ξ (EuclideanSpace.single j 1) = P.dirFun j y := by
  have heq : (fun x : EuclideanSpace ℝ (Fin n) ↦ P.density x y) =
      fun x ↦ P.baseFun y + ∑ l : Fin n, P.dirFun l y * x l := by
    ext x; simp [density, mul_comm]
  have hd : DifferentiableAt ℝ (fun x : EuclideanSpace ℝ (Fin n) ↦ ∑ l : Fin n, P.dirFun l y * x l)
      ξ := by
    let L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := ∑ l : Fin n, P.dirFun l y • EuclideanSpace.proj l
    have hL : (fun x : EuclideanSpace ℝ (Fin n) ↦ ∑ l : Fin n, P.dirFun l y * x l) = L := by
      ext x; simp [L, sum_apply, smul_eq_mul]
    rw [hL]; exact L.differentiableAt
  rw [heq, (hd.hasFDerivAt.const_add (P.baseFun y)).fderiv, fderiv_coord_linear]

/-- Second coordinate derivative of a mixture family density vanishes: `∂_i ∂_j p_ξ(y) = 0`. -/
theorem fderiv2_density_eq_zero (ξ : EuclideanSpace ℝ (Fin n)) (i j : Fin n) (y : Y) :
    fderiv ℝ (fun x ↦ fderiv ℝ (fun z ↦ P.density z y) x (EuclideanSpace.single j 1))
      ξ (EuclideanSpace.single i 1) = 0 := by
  simp_rw [P.fderiv_density_eq_dirFun]
  simp

/-- Score identity `∂_i log p_ξ(y) = F_i(y) / p_ξ(y)` for `ξ ∈ P.domain`. -/
theorem score_eq {ξ : EuclideanSpace ℝ (Fin n)} (hξ : ξ ∈ P.domain) (i : Fin n) (y : Y) :
    P.toRegularStatisticalModel.score i ξ y = P.dirFun i y / P.density ξ y := by
  rw [P.toRegularStatisticalModel.score_eq_fderiv_density_div hξ i y]
  change fderiv ℝ (fun x ↦ P.density x y) ξ (EuclideanSpace.single i 1) / P.density ξ y = _
  rw [P.fderiv_density_eq_dirFun ξ i y]

/-- `m`-flatness of a mixture family in mixture coordinates (first kind):
`{}^{(m)}\Gamma_{ijk}(ξ) = 0` for all `ξ ∈ P.domain`. -/
theorem mixChristoffel1_eq_zero {ξ : EuclideanSpace ℝ (Fin n)} (hξ : ξ ∈ P.domain)
    (i j k : Fin n) :
    P.toRegularStatisticalModel.mixChristoffel1 ξ i j k = 0 := by
  rw [P.toRegularStatisticalModel.mixChristoffel1_eq_integral_fderiv2_density hξ i j k]
  refine integral_eq_zero_of_ae (ae_of_all _ fun y ↦ ?_)
  dsimp only
  change fderiv ℝ (fun x ↦ fderiv ℝ (fun z ↦ P.density z y) x (EuclideanSpace.single j 1))
      ξ (EuclideanSpace.single i 1) * P.toRegularStatisticalModel.score k ξ y = 0
  rw [P.fderiv2_density_eq_zero ξ i j y, zero_mul]

/-- `m`-flatness of a mixture family in mixture coordinates (second kind):
`{}^{(m)}\Gamma^k_{ij}(ξ) = 0` for all `ξ ∈ P.domain`. -/
theorem mixChristoffel2_eq_zero {ξ : EuclideanSpace ℝ (Fin n)} (hξ : ξ ∈ P.domain)
    (k i j : Fin n) :
    P.toRegularStatisticalModel.mixChristoffel2 ξ k i j = 0 := by
  simp only [RegularStatisticalModel.mixChristoffel2_apply, P.mixChristoffel1_eq_zero hξ,
    mul_zero, Finset.sum_const_zero]

/-- On a mixture family in mixture coordinates, `{}^{(e)}\Gamma_{ijk}(ξ) = -C_{ijk}(ξ)`. -/
theorem expChristoffel1_eq_neg_amariChentsov1 {ξ : EuclideanSpace ℝ (Fin n)} (hξ : ξ ∈ P.domain)
    (i j k : Fin n) :
    P.toRegularStatisticalModel.expChristoffel1 ξ i j k =
      -P.toRegularStatisticalModel.amariChentsov1 ξ i j k := by
  have h := P.mixChristoffel1_eq_zero hξ i j k
  rw [RegularStatisticalModel.mixChristoffel1_apply] at h
  linarith

end MixtureFamilyData

/-! ### Section 3: Concrete Multi-Dimensional Intended-Domain Witnesses -/

/-! #### `n`-Dimensional Independent Bernoulli Exponential Family (`Fin n → Bool`) -/

/-- Sufficient statistic `t(y)_i = 1` if `y i = true`, else `0`, on `Fin n → Bool`. -/
@[expose] def bernoulliStat (n : ℕ) (y : Fin n → Bool) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i ↦ if y i then (1 : ℝ) else 0

/-- Cumulant generating function `ψ(θ) = ∑ i, log (1 + exp (θ i))` of the `n`-dimensional
independent Bernoulli exponential family. -/
@[expose] def bernoulliCumulant (n : ℕ) (θ : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ i : Fin n, Real.log (1 + Real.exp (θ i))

private lemma bernoulli_factor_eq (n : ℕ) (θ : EuclideanSpace ℝ (Fin n)) (y : Fin n → Bool) :
    Real.exp (⟪bernoulliStat n y, θ⟫ - bernoulliCumulant n θ + 0) =
      ∏ i : Fin n, ((if y i then Real.exp (θ i) else 1) / (1 + Real.exp (θ i))) := by
  have hpos : ∀ i : Fin n, 0 < 1 + Real.exp (θ i) := fun i ↦ by positivity
  simp only [add_zero, bernoulliStat, bernoulliCumulant, PiLp.inner_apply, RCLike.inner_apply,
    conj_trivial, ← Finset.sum_sub_distrib, Real.exp_sum]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [Real.exp_sub, Real.exp_log (hpos i)]
  cases y i <;> simp

/-- Normalization `∫ exp(⟨bernoulliStat n y, θ⟩ - bernoulliCumulant n θ + 0) ∂count = 1`. -/
theorem bernoulli_sum_eq_one (n : ℕ) (θ : EuclideanSpace ℝ (Fin n)) :
    ∫ y : Fin n → Bool,
      Real.exp (⟪bernoulliStat n y, θ⟫ - bernoulliCumulant n θ + 0) ∂Measure.count = 1 := by
  have : IsFiniteMeasure (Measure.count : Measure (Fin n → Bool)) := ⟨by simp⟩
  rw [integral_fintype Integrable.of_finite]
  simp only [Measure.real, Measure.count_singleton, ENNReal.toReal_one, one_smul,
    bernoulli_factor_eq]
  let f : Fin n → Bool → ℝ := fun i b ↦
    (if b then Real.exp (θ i) else 1) / (1 + Real.exp (θ i))
  change ∑ y : Fin n → Bool, ∏ i : Fin n, f i (y i) = 1
  rw [← Fintype.prod_sum f]
  refine Finset.prod_eq_one fun i _ ↦ ?_
  have hpos : (1 : ℝ) + Real.exp (θ i) ≠ 0 := by positivity
  rw [Fintype.sum_bool]
  simp only [f, ↓reduceIte, Bool.false_eq_true]
  field_simp [hpos]
  ring

private lemma bernoulli_score_coord (n : ℕ) (θ : EuclideanSpace ℝ (Fin n)) (i : Fin n)
    (y : Fin n → Bool) :
    fderiv ℝ (fun x : EuclideanSpace ℝ (Fin n) ↦
      Real.log (Real.exp (⟪bernoulliStat n y, x⟫ - bernoulliCumulant n x + 0))) θ
      (EuclideanSpace.single i 1) =
      (if y i then (1 : ℝ) else 0) - Real.exp (θ i) / (1 + Real.exp (θ i)) := by
  simp only [add_zero, Real.log_exp]
  have hlin : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin n) ↦ ⟪bernoulliStat n y, x⟫)
      (innerSL ℝ (bernoulliStat n y)) θ := (innerSL ℝ (bernoulliStat n y)).hasFDerivAt
  have hterm : ∀ j : Fin n, HasFDerivAt (fun x : EuclideanSpace ℝ (Fin n) ↦
      Real.log (1 + Real.exp (x j)))
      ((Real.exp (θ j) / (1 + Real.exp (θ j))) •
        (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)) θ := by
    intro j
    let pj : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := EuclideanSpace.proj j
    have hp : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin n) ↦ x j) pj θ := pj.hasFDerivAt
    have he : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin n) ↦ 1 + Real.exp (x j))
        (Real.exp (θ j) • pj) θ := by
      simpa using (hp.exp).const_add (1 : ℝ)
    have hpos : (1 : ℝ) + Real.exp (θ j) ≠ 0 := by positivity
    refine (he.log hpos).congr_fderiv ?_
    ext v
    change (1 + Real.exp (θ j))⁻¹ • (Real.exp (θ j) • v j) =
      (Real.exp (θ j) / (1 + Real.exp (θ j))) * v j
    simp only [smul_eq_mul]
    ring
  have hcum : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin n) ↦ bernoulliCumulant n x)
      (∑ j : Fin n, (Real.exp (θ j) / (1 + Real.exp (θ j))) •
        (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)) θ := by
    simpa [bernoulliCumulant] using (HasFDerivAt.fun_sum fun j _ ↦ hterm j)
  have hsub := hlin.fun_sub hcum
  rw [hsub.fderiv]
  simp only [sub_apply, sum_apply, smul_apply, smul_eq_mul, innerSL_apply_apply,
    EuclideanSpace.inner_single_right, RCLike.conj_to_real, one_mul, bernoulliStat]
  congr 1
  change ∑ j : Fin n, (Real.exp (θ j) / (1 + Real.exp (θ j))) *
      (EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin n)) j = _
  simp only [PiLp.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte]

private lemma bernoulli_fisher_eq_diagonal (n : ℕ) (θ : EuclideanSpace ℝ (Fin n)) :
    fisherMatrixAux
      (fun x y ↦ Real.exp (⟪bernoulliStat n y, x⟫ - bernoulliCumulant n x + 0))
      Measure.count θ =
      Matrix.diagonal (fun i : Fin n ↦ Real.exp (θ i) / (1 + Real.exp (θ i)) ^ 2) := by
  have : IsFiniteMeasure (Measure.count : Measure (Fin n → Bool)) := ⟨by simp⟩
  ext i j
  rw [fisherMatrixAux_apply, integral_fintype Integrable.of_finite]
  simp only [Measure.real, Measure.count_singleton, ENNReal.toReal_one, one_smul]
  have hcongr_sum : (∑ y : Fin n → Bool,
      Real.exp (⟪bernoulliStat n y, θ⟫ - bernoulliCumulant n θ + 0) *
        (fderiv ℝ (fun x ↦ Real.log (Real.exp (⟪bernoulliStat n y, x⟫ - bernoulliCumulant n x + 0)))
          θ (EuclideanSpace.single i 1) *
        fderiv ℝ (fun x ↦ Real.log (Real.exp (⟪bernoulliStat n y, x⟫ - bernoulliCumulant n x + 0)))
          θ (EuclideanSpace.single j 1))) =
      ∑ y : Fin n → Bool,
        (∏ l : Fin n, ((if y l then Real.exp (θ l) else 1) / (1 + Real.exp (θ l)))) *
          (((if y i then (1 : ℝ) else 0) - Real.exp (θ i) / (1 + Real.exp (θ i))) *
            ((if y j then (1 : ℝ) else 0) - Real.exp (θ j) / (1 + Real.exp (θ j)))) := by
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [bernoulli_factor_eq, bernoulli_score_coord, bernoulli_score_coord]
  rw [hcongr_sum]
  let w : Fin n → Bool → ℝ := fun l b ↦
    (if b then Real.exp (θ l) else 1) / (1 + Real.exp (θ l))
  let s : Fin n → Bool → ℝ := fun l b ↦
    (if b then (1 : ℝ) else 0) - Real.exp (θ l) / (1 + Real.exp (θ l))
  have hw_sum : ∀ l : Fin n, ∑ b : Bool, w l b = 1 := by
    intro l
    have hpos : (1 : ℝ) + Real.exp (θ l) ≠ 0 := by positivity
    rw [Fintype.sum_bool]
    simp only [w, ↓reduceIte, Bool.false_eq_true]
    field_simp [hpos]; ring
  have hws_sum : ∀ l : Fin n, ∑ b : Bool, w l b * s l b = 0 := by
    intro l
    have hpos : (1 : ℝ) + Real.exp (θ l) ≠ 0 := by positivity
    rw [Fintype.sum_bool]
    simp only [w, s, ↓reduceIte, Bool.false_eq_true]
    field_simp [hpos]; ring
  have hwss_sum : ∀ l : Fin n,
      ∑ b : Bool, w l b * (s l b * s l b) = Real.exp (θ l) / (1 + Real.exp (θ l)) ^ 2 := by
    intro l
    have hpos : (1 : ℝ) + Real.exp (θ l) ≠ 0 := by positivity
    rw [Fintype.sum_bool]
    simp only [w, s, ↓reduceIte, Bool.false_eq_true]
    field_simp [hpos]; ring
  by_cases hij : i = j
  · subst hij
    simp only [Matrix.diagonal_apply_eq]
    let g : Fin n → Bool → ℝ := fun l b ↦ if l = i then w l b * (s l b * s l b) else w l b
    have hprod : ∀ y : Fin n → Bool,
        (∏ l : Fin n, w l (y l)) * (s i (y i) * s i (y i)) = ∏ l : Fin n, g l (y l) := by
      intro y
      rw [← Finset.mul_prod_erase Finset.univ (fun l ↦ w l (y l)) (Finset.mem_univ i),
        ← Finset.mul_prod_erase Finset.univ (fun l ↦ g l (y l)) (Finset.mem_univ i)]
      have hrem : ∏ l ∈ Finset.univ.erase i, g l (y l) =
          ∏ l ∈ Finset.univ.erase i, w l (y l) := by
        refine Finset.prod_congr rfl fun l hl ↦ ?_
        simp [g, Finset.ne_of_mem_erase hl]
      rw [hrem]
      simp only [g, ↓reduceIte]
      ring
    change ∑ y : Fin n → Bool, (∏ l : Fin n, w l (y l)) * (s i (y i) * s i (y i)) = _
    simp_rw [hprod]
    rw [← Fintype.prod_sum g,
      ← Finset.mul_prod_erase Finset.univ (fun l ↦ ∑ b : Bool, g l b) (Finset.mem_univ i)]
    have herase : ∏ l ∈ Finset.univ.erase i, ∑ b : Bool, g l b = 1 := by
      refine Finset.prod_eq_one fun l hl ↦ ?_
      simp only [g, Finset.ne_of_mem_erase hl, ↓reduceIte]
      exact hw_sum l
    rw [herase, mul_one]
    simpa [g] using hwss_sum i
  · simp only [Matrix.diagonal_apply_ne _ hij]
    let g : Fin n → Bool → ℝ := fun l b ↦
      if l = i then w l b * s l b else if l = j then w l b * s l b else w l b
    have hprod : ∀ y : Fin n → Bool,
        (∏ l : Fin n, w l (y l)) * (s i (y i) * s j (y j)) = ∏ l : Fin n, g l (y l) := by
      intro y
      have hj_mem : j ∈ Finset.univ.erase i :=
        Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩
      rw [← Finset.mul_prod_erase Finset.univ (fun l ↦ w l (y l)) (Finset.mem_univ i),
        ← Finset.mul_prod_erase (Finset.univ.erase i) (fun l ↦ w l (y l)) hj_mem,
        ← Finset.mul_prod_erase Finset.univ (fun l ↦ g l (y l)) (Finset.mem_univ i),
        ← Finset.mul_prod_erase (Finset.univ.erase i) (fun l ↦ g l (y l)) hj_mem]
      have hrem : ∏ l ∈ (Finset.univ.erase i).erase j, g l (y l) =
          ∏ l ∈ (Finset.univ.erase i).erase j, w l (y l) := by
        refine Finset.prod_congr rfl fun l hl ↦ ?_
        have hlj : l ≠ j := (Finset.mem_erase.mp hl).1
        have hli : l ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hl).2).1
        simp [g, hli, hlj]
      rw [hrem]
      simp only [g, ↓reduceIte, Ne.symm hij]
      ring
    change ∑ y : Fin n → Bool, (∏ l : Fin n, w l (y l)) * (s i (y i) * s j (y j)) = 0
    simp_rw [hprod]
    rw [← Fintype.prod_sum g]
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    simpa [g] using hws_sum i

/-- Positive definiteness of the Fisher matrix of the `n`-dimensional Bernoulli family. -/
theorem bernoulli_fisher_posDef (n : ℕ) (θ : EuclideanSpace ℝ (Fin n)) :
    (fisherMatrixAux
      (fun x y ↦ Real.exp (⟪bernoulliStat n y, x⟫ - bernoulliCumulant n x + 0))
      Measure.count θ).PosDef := by
  rw [bernoulli_fisher_eq_diagonal]
  exact Matrix.PosDef.diagonal fun i ↦ by positivity

/-- `n`-dimensional independent Bernoulli canonical exponential family data on `Fin n → Bool`
with counting measure and natural parameter domain `⊤ : Opens (EuclideanSpace ℝ (Fin n))`. -/
@[expose] def bernoulliExpData (n : ℕ) :
    ExponentialFamilyData n (Fin n → Bool) Measure.count where
  domain := ⊤
  stat := bernoulliStat n
  cumulant := bernoulliCumulant n
  carrierLog := fun _ ↦ 0
  aesm_stat := fun _ ↦ (Measurable.of_discrete).aestronglyMeasurable
  aesm_carrierLog := aestronglyMeasurable_const
  contDiffOn_cumulant := by
    refine ContDiffOn.sum fun i _ ↦ ?_
    let pi : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := EuclideanSpace.proj i
    exact (contDiff_const.add pi.contDiff.exp).contDiffOn.log fun θ _ ↦ by positivity
  integrable_expDensity := fun _ _ ↦ by
    have : IsFiniteMeasure (Measure.count : Measure (Fin n → Bool)) := ⟨by simp⟩
    exact Integrable.of_finite
  integral_expDensity := fun θ _ ↦ bernoulli_sum_eq_one n θ
  local_density_dom := fun θ₀ hθ₀ m ↦ by
    refine exists_local_dom_of_finite (U := Set.univ) isOpen_univ (fun y ↦ ?_) hθ₀ m
    have hcum : ContDiff ℝ ∞ (bernoulliCumulant n) :=
      ContDiff.sum fun i _ ↦ (contDiff_const.add
        (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).contDiff.exp).log
        fun θ ↦ by positivity
    exact (((innerSL ℝ (bernoulliStat n y)).contDiff.sub hcum).add contDiff_const).exp.contDiffOn
  local_density_mul_log_dom := fun θ₀ hθ₀ θ₀' hθ₀' m ↦ by
    have hcum : ContDiff ℝ ∞ (bernoulliCumulant n) :=
      ContDiff.sum fun i _ ↦ (contDiff_const.add
        (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).contDiff.exp).log
        fun θ ↦ by positivity
    have hd : ∀ y, ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin n) ↦
        Real.exp (⟪bernoulliStat n y, x⟫ - bernoulliCumulant n x + 0)) :=
      fun y ↦ (((innerSL ℝ (bernoulliStat n y)).contDiff.sub hcum).add contDiff_const).exp
    refine exists_biv_local_dom_of_finite (U := Set.univ) isOpen_univ (fun y ↦ ?_) hθ₀ hθ₀' m
    exact ((hd y).comp contDiff_fst).mul
      (((hd y).comp contDiff_snd).log fun _ ↦ Real.exp_ne_zero _) |>.contDiffOn
  fisher_posDef := fun θ _ ↦ bernoulli_fisher_posDef n θ

/-- `n`-dimensional independent Bernoulli `RegularStatisticalModel` on `Fin n → Bool`. -/
@[expose] def bernoulliModel (n : ℕ) :
    RegularStatisticalModel n (Fin n → Bool) Measure.count :=
  (bernoulliExpData n).toRegularStatisticalModel

/-- The `n`-dimensional Bernoulli model satisfies `HasLocalPowerDominant` for all exponents
`a, b : ℝ`. -/
theorem bernoulliModel_hasLocalPowerDominant (n : ℕ) (a b : ℝ) :
    HasLocalPowerDominant (bernoulliModel n) a b := by
  intro θ₀ hθ₀ θ₀' hθ₀' m _
  have hcum : ContDiff ℝ ∞ (bernoulliCumulant n) :=
    ContDiff.sum fun i _ ↦ (contDiff_const.add
      (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).contDiff.exp).log
      fun θ ↦ by positivity
  have hd : ∀ y, ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin n) ↦
      (bernoulliModel n).density x y) :=
    fun y ↦ (((innerSL ℝ (bernoulliStat n y)).contDiff.sub hcum).add contDiff_const).exp
  refine exists_biv_local_dom_of_finite (U := Set.univ) isOpen_univ (fun y ↦ ?_) hθ₀ hθ₀' m
  have hp1 : ContDiff ℝ ∞
      (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        (bernoulliModel n).density q.1 y ^ a) :=
    ((hd y).comp contDiff_fst).rpow_const_of_ne fun _ ↦ Real.exp_ne_zero _
  have hp2 : ContDiff ℝ ∞
      (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        (bernoulliModel n).density q.2 y ^ b) :=
    ((hd y).comp contDiff_snd).rpow_const_of_ne fun _ ↦ Real.exp_ne_zero _
  exact (hp1.mul hp2).contDiffOn

/-- Explicit `n = 2` non-degeneracy witness: at `θ = (log 2, 0)` in `bernoulliModel 2`, the
Amari–Chentsov skewness component `C_{000}(θ)` is strictly non-zero (`-2 / 27`). -/
theorem bernoulli2_amariChentsov1_000_ne_zero :
    let θ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![Real.log 2, 0]
    (bernoulliModel 2).amariChentsov1 θ 0 0 0 ≠ 0 := by
  have : IsFiniteMeasure (Measure.count : Measure (Fin 2 → Bool)) := ⟨by simp⟩
  intro θ
  have hsc : ∀ y : Fin 2 → Bool,
      (bernoulliModel 2).score 0 θ y = (if y 0 then (1 : ℝ) else 0) - 2 / 3 := by
    intro y
    change fderiv ℝ (fun x ↦
        Real.log (Real.exp (⟪bernoulliStat 2 y, x⟫ - bernoulliCumulant 2 x + 0))) θ
        (EuclideanSpace.single 0 1) = _
    rw [bernoulli_score_coord 2 θ 0 y]
    have h0 : θ 0 = Real.log 2 := rfl
    rw [h0, Real.exp_log two_pos]
    ring
  have hd : ∀ y : Fin 2 → Bool,
      (bernoulliModel 2).density θ y =
        ((if y 0 then (2 : ℝ) else 1) / 3) * ((if y 1 then (1 : ℝ) else 1) / 2) := by
    intro y
    change Real.exp (⟪bernoulliStat 2 y, θ⟫ - bernoulliCumulant 2 θ + 0) = _
    rw [bernoulli_factor_eq 2 θ y, Fin.prod_univ_two]
    have h0 : θ 0 = Real.log 2 := rfl
    have h1 : θ 1 = 0 := rfl
    rw [h0, h1, Real.exp_log two_pos, Real.exp_zero]
    cases y 0 <;> cases y 1 <;> norm_num
  have hval : (bernoulliModel 2).amariChentsov1 θ 0 0 0 = -2 / 27 := by
    rw [RegularStatisticalModel.amariChentsov1_apply, RegularStatisticalModel.expect_apply,
      integral_fintype Integrable.of_finite]
    simp only [Measure.real, Measure.count_singleton, ENNReal.toReal_one, one_smul, hsc, hd]
    have huniv : (Finset.univ : Finset (Fin 2 → Bool)) =
        {![false, false], ![false, true], ![true, false], ![true, true]} := by decide
    rw [huniv]
    have hne1 : (![false, false] : Fin 2 → Bool) ∉
        ({![false, true], ![true, false], ![true, true]} : Finset (Fin 2 → Bool)) := by decide
    have hne2 : (![false, true] : Fin 2 → Bool) ∉
        ({![true, false], ![true, true]} : Finset (Fin 2 → Bool)) := by decide
    have hne3 : (![true, false] : Fin 2 → Bool) ≠ ![true, true] := by decide
    rw [Finset.sum_insert hne1, Finset.sum_insert hne2, Finset.sum_pair hne3]
    norm_num
  rw [hval]
  norm_num

/-! #### `n`-Dimensional Categorical Simplex Mixture Family (`Fin (n + 1)`) -/

/-- Open probability simplex domain `Ξ_n = { ξ ∈ ℝ^n | (∀ i, 0 < ξ i) ∧ ∑ i, ξ i < 1 }` for the
`n`-dimensional categorical mixture model on `Fin (n + 1)`. -/
@[expose] def categoricalDomain (n : ℕ) : Opens (EuclideanSpace ℝ (Fin n)) where
  carrier := { ξ | (∀ i : Fin n, 0 < ξ i) ∧ ∑ i : Fin n, ξ i < 1 }
  is_open' := by
    have h1 : IsOpen { ξ : EuclideanSpace ℝ (Fin n) | ∀ i : Fin n, 0 < ξ i } := by
      have heq : { ξ : EuclideanSpace ℝ (Fin n) | ∀ i : Fin n, 0 < ξ i } =
          ⋂ i : Fin n, { ξ | 0 < ξ i } := by ext ξ; simp
      rw [heq]
      exact isOpen_iInter_of_finite fun i ↦
        isOpen_lt continuous_const
          (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).continuous
    let S : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := ∑ i : Fin n, EuclideanSpace.proj i
    have h2 : IsOpen { ξ : EuclideanSpace ℝ (Fin n) | ∑ i : Fin n, ξ i < 1 } := by
      have hS : (fun ξ : EuclideanSpace ℝ (Fin n) ↦ ∑ i : Fin n, ξ i) = S := by
        ext ξ; simp [S, sum_apply]
      exact isOpen_lt (hS ▸ S.continuous) continuous_const
    exact h1.inter h2

/-- Base component `C(y) = 1` on the last category `Fin.last n` and `0` elsewhere. -/
@[expose] def categoricalBase (n : ℕ) (y : Fin (n + 1)) : ℝ :=
  if y = Fin.last n then 1 else 0

/-- Mixture direction `F_i(y) = δ_{y, castSucc i} - δ_{y, last n}` on `Fin (n + 1)`. -/
@[expose] def categoricalDir (n : ℕ) (i : Fin n) (y : Fin (n + 1)) : ℝ :=
  (if y = i.castSucc then 1 else 0) - (if y = Fin.last n then 1 else 0)

/-- Closed-form categorical mixture density evaluation on `Fin (n + 1)`. -/
theorem categorical_density_eq (n : ℕ) (ξ : EuclideanSpace ℝ (Fin n)) (y : Fin (n + 1)) :
    categoricalBase n y + ∑ i : Fin n, ξ i * categoricalDir n i y =
      Fin.lastCases (1 - ∑ i : Fin n, ξ i) (fun i ↦ ξ i) y := by
  refine Fin.lastCases ?_ (fun j ↦ ?_) y
  · have hne : ∀ i : Fin n, Fin.last n ≠ i.castSucc := fun i ↦ (Fin.castSucc_ne_last i).symm
    simp only [categoricalBase, categoricalDir, hne, ↓reduceIte, Fin.lastCases_last]
    have hsum : (∑ i : Fin n, ξ i * ((0 : ℝ) - 1)) = -∑ i : Fin n, ξ i := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hsum]
    ring
  · simp only [categoricalBase, categoricalDir, Fin.castSucc_ne_last, ↓reduceIte, sub_zero,
      zero_add, Fin.castSucc_inj, Fin.lastCases_castSucc]
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hij; simp [hij.symm]
    · intro hj; exact False.elim (hj (Finset.mem_univ j))

/-- Positive definiteness of the Fisher information matrix of the `n`-dimensional categorical
mixture family on `categoricalDomain n`. -/
theorem categorical_fisher_posDef (n : ℕ) {ξ : EuclideanSpace ℝ (Fin n)}
    (hξ : ξ ∈ categoricalDomain n) :
    (fisherMatrixAux
      (fun x y ↦ categoricalBase n y + ∑ i : Fin n, x i * categoricalDir n i y)
      Measure.count ξ).PosDef := by
  have : IsFiniteMeasure (Measure.count : Measure (Fin (n + 1))) := ⟨by simp⟩
  let p_last : ℝ := 1 - ∑ i : Fin n, ξ i
  have hp_last_pos : 0 < p_last := sub_pos.mpr hξ.2
  have hξ_pos : ∀ i : Fin n, 0 < ξ i := hξ.1
  have hscore : ∀ (i : Fin n) (y : Fin (n + 1)),
      fderiv ℝ (fun x ↦ Real.log (categoricalBase n y + ∑ l : Fin n, x l * categoricalDir n l y))
        ξ (EuclideanSpace.single i 1) =
        categoricalDir n i y / (categoricalBase n y + ∑ l : Fin n, ξ l * categoricalDir n l y) := by
    intro i y
    have hpos : categoricalBase n y + ∑ l : Fin n, ξ l * categoricalDir n l y ≠ 0 := by
      rw [categorical_density_eq]
      refine Fin.lastCases ?_ (fun j ↦ ?_) y
      · simpa [p_last] using hp_last_pos.ne'
      · simpa using (hξ_pos j).ne'
    let L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
      ∑ l : Fin n, categoricalDir n l y • EuclideanSpace.proj l
    have hd : HasFDerivAt
        (fun x : EuclideanSpace ℝ (Fin n) ↦
          categoricalBase n y + ∑ l : Fin n, x l * categoricalDir n l y)
        L ξ := by
      have heq : (fun x : EuclideanSpace ℝ (Fin n) ↦
          categoricalBase n y + ∑ l : Fin n, x l * categoricalDir n l y) =
          fun x ↦ categoricalBase n y + L x := by
        ext x; simp [L, sum_apply, smul_eq_mul, mul_comm]
      rw [heq]
      exact L.hasFDerivAt.const_add (categoricalBase n y)
    rw [(hd.log hpos).fderiv]
    simp [L, sum_apply, PiLp.single_apply, div_eq_inv_mul, mul_comm]
  have hmat : fisherMatrixAux
      (fun x y ↦ categoricalBase n y + ∑ i : Fin n, x i * categoricalDir n i y)
      Measure.count ξ =
      Matrix.diagonal (fun i : Fin n ↦ (ξ i)⁻¹) + Matrix.of (fun _ _ : Fin n ↦ p_last⁻¹) := by
    ext i j
    rw [fisherMatrixAux_apply, integral_fintype Integrable.of_finite]
    simp only [Measure.real, Measure.count_singleton, ENNReal.toReal_one, one_smul]
    simp_rw [hscore, categorical_density_eq]
    rw [Fin.sum_univ_castSucc]
    have hne : ∀ l : Fin n, Fin.last n ≠ l.castSucc := fun l ↦ (Fin.castSucc_ne_last l).symm
    have hlast : Fin.lastCases (1 - ∑ l : Fin n, ξ l) (fun l ↦ ξ l) (Fin.last n) *
        (categoricalDir n i (Fin.last n) /
          Fin.lastCases (1 - ∑ l : Fin n, ξ l) (fun l ↦ ξ l) (Fin.last n) *
          (categoricalDir n j (Fin.last n) /
            Fin.lastCases (1 - ∑ l : Fin n, ξ l) (fun l ↦ ξ l) (Fin.last n))) =
        p_last⁻¹ := by
      simp only [Fin.lastCases_last, categoricalDir, hne, ↓reduceIte, zero_sub]
      change p_last * ((-1 / p_last) * (-1 / p_last)) = p_last⁻¹
      field_simp [hp_last_pos.ne']
    rw [hlast]
    simp only [Matrix.add_apply, Matrix.of_apply]
    congr 1
    simp only [Fin.lastCases_castSucc, categoricalDir, Fin.castSucc_ne_last, ↓reduceIte, sub_zero,
      Fin.castSucc_inj]
    by_cases hij : i = j
    · subst hij
      rw [Matrix.diagonal_apply_eq, Finset.sum_eq_single i]
      · have hne_i : ξ i ≠ 0 := (hξ_pos i).ne'
        simp only [↓reduceIte]; field_simp [hne_i]
      · intro l _ hli; simp [hli]
      · intro hi; exact False.elim (hi (Finset.mem_univ i))
    · rw [Matrix.diagonal_apply_ne _ hij]
      refine Finset.sum_eq_zero fun l _ ↦ ?_
      by_cases hli : l = i
      · subst hli; simp [hij]
      · simp [hli]
  rw [hmat]
  have hdiag : (Matrix.diagonal (fun i : Fin n ↦ (ξ i)⁻¹)).PosDef :=
    Matrix.PosDef.diagonal fun i ↦ inv_pos.mpr (hξ_pos i)
  have hrank1 : (Matrix.of (fun _ _ : Fin n ↦ p_last⁻¹)).PosSemidef := by
    refine ⟨?_, fun x ↦ ?_⟩
    · ext i j; simp
    · have hsum_eq : (x.sum fun i xi ↦ x.sum fun j xj ↦ star xi * p_last⁻¹ * xj) =
          p_last⁻¹ * (x.sum fun i xi ↦ xi) ^ 2 := by
        simp only [Finsupp.sum, star_trivial]
        calc ∑ i ∈ x.support, ∑ j ∈ x.support, x i * p_last⁻¹ * x j
          _ = p_last⁻¹ * ∑ i ∈ x.support, ∑ j ∈ x.support, x i * x j := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ by ring
          _ = p_last⁻¹ * (∑ i ∈ x.support, x i) ^ 2 := by
            rw [sq, Finset.sum_mul_sum]
      simpa [Matrix.of_apply] using
        hsum_eq.symm ▸ mul_nonneg (inv_nonneg.mpr hp_last_pos.le) (sq_nonneg _)
  exact hdiag.add_posSemidef hrank1

/-- `n`-dimensional categorical simplex `MixtureFamilyData` on `Fin (n + 1)` with counting
measure. -/
@[expose] def categoricalMixData (n : ℕ) :
    MixtureFamilyData n (Fin (n + 1)) Measure.count where
  domain := categoricalDomain n
  baseFun := categoricalBase n
  dirFun := categoricalDir n
  integrable_baseFun := by
    have : IsFiniteMeasure (Measure.count : Measure (Fin (n + 1))) := ⟨by simp⟩
    exact Integrable.of_finite
  integrable_dirFun := fun _ ↦ by
    have : IsFiniteMeasure (Measure.count : Measure (Fin (n + 1))) := ⟨by simp⟩
    exact Integrable.of_finite
  integral_baseFun := by
    have : IsFiniteMeasure (Measure.count : Measure (Fin (n + 1))) := ⟨by simp⟩
    rw [integral_fintype Integrable.of_finite]
    simp [Measure.real, categoricalBase]
  integral_dirFun := fun i ↦ by
    have : IsFiniteMeasure (Measure.count : Measure (Fin (n + 1))) := ⟨by simp⟩
    rw [integral_fintype Integrable.of_finite]
    simp [Measure.real, categoricalDir, Finset.sum_sub_distrib]
  mixDensity_pos := fun ξ hξ y ↦ by
    rw [categorical_density_eq]
    refine Fin.lastCases ?_ (fun i ↦ ?_) y
    · simpa using sub_pos.mpr hξ.2
    · simpa using hξ.1 i
  local_density_mul_log_dom := fun ξ₀ hξ₀ ξ₀' hξ₀' m ↦ by
    let U : Set (EuclideanSpace ℝ (Fin n)) := (categoricalDomain n : Set _)
    have hd : ∀ y, ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin n) ↦
        categoricalBase n y + ∑ i : Fin n, x i * categoricalDir n i y) :=
      fun y ↦ contDiff_const.add
        (ContDiff.sum fun i _ ↦
          (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).contDiff.mul contDiff_const)
    refine exists_biv_local_dom_of_finite (U := U)
      (categoricalDomain n).isOpen (fun y ↦ ?_) hξ₀ hξ₀' m
    have hc1 : ContDiffOn ℝ ∞
        (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
          categoricalBase n y + ∑ i : Fin n, q.1 i * categoricalDir n i y) (U ×ˢ U) :=
      ((hd y).comp contDiff_fst).contDiffOn
    have hc2 : ContDiffOn ℝ ∞
        (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
          categoricalBase n y + ∑ i : Fin n, q.2 i * categoricalDir n i y) (U ×ˢ U) :=
      ((hd y).comp contDiff_snd).contDiffOn
    exact hc1.mul (hc2.log fun q hq ↦ by
      rw [categorical_density_eq]
      refine Fin.lastCases ?_ (fun i ↦ ?_) y
      · simpa using (sub_pos.mpr hq.2.2).ne'
      · simpa using (hq.2.1 i).ne')
  fisher_posDef := fun _ hξ ↦ categorical_fisher_posDef n hξ

/-- `n`-dimensional categorical `RegularStatisticalModel` on `Fin (n + 1)`. -/
@[expose] def categoricalModel (n : ℕ) :
    RegularStatisticalModel n (Fin (n + 1)) Measure.count :=
  (categoricalMixData n).toRegularStatisticalModel

/-- The `n`-dimensional categorical model satisfies `HasLocalPowerDominant` for all exponents
`a, b : ℝ`. -/
theorem categoricalModel_hasLocalPowerDominant (n : ℕ) (a b : ℝ) :
    HasLocalPowerDominant (categoricalModel n) a b := by
  intro ξ₀ hξ₀ ξ₀' hξ₀' m _
  let U : Set (EuclideanSpace ℝ (Fin n)) := (categoricalDomain n : Set _)
  have hd : ∀ y, ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin n) ↦
      (categoricalModel n).density x y) :=
    fun y ↦ (categoricalMixData n).contDiff_density y
  refine exists_biv_local_dom_of_finite (U := U)
    (categoricalDomain n).isOpen (fun y ↦ ?_) hξ₀ hξ₀' m
  have hc1 : ContDiffOn ℝ ∞ (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      (categoricalModel n).density q.1 y) (U ×ˢ U) := ((hd y).comp contDiff_fst).contDiffOn
  have hc2 : ContDiffOn ℝ ∞ (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      (categoricalModel n).density q.2 y) (U ×ˢ U) := ((hd y).comp contDiff_snd).contDiffOn
  exact (hc1.rpow_const_of_ne fun q hq ↦ ((categoricalModel n).density_pos q.1 hq.1 y).ne').mul
    (hc2.rpow_const_of_ne fun q hq ↦ ((categoricalModel n).density_pos q.2 hq.2 y).ne')

/-- Explicit interior point `ξ = (1/4, 1/4) ∈ categoricalDomain 2` for the 2-dimensional categorical
simplex model on `Fin 3`. -/
theorem categorical2_mem_domain :
    WithLp.toLp 2 ![(1 / 4 : ℝ), 1 / 4] ∈ categoricalDomain 2 := by
  refine ⟨fun i ↦ ?_, ?_⟩
  · fin_cases i <;> norm_num
  · rw [Fin.sum_univ_two]; norm_num

/-- Explicit `n = 2` non-degeneracy witness: at `ξ = (1/4, 1/4)` in `categoricalModel 2`, the
Amari–Chentsov skewness component `C_{000}(ξ)` is strictly non-zero (`12 ≠ 0`). -/
theorem categorical2_amariChentsov1_000_ne_zero :
    let ξ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(1 / 4 : ℝ), 1 / 4]
    (categoricalModel 2).amariChentsov1 ξ 0 0 0 ≠ 0 := by
  have : IsFiniteMeasure (Measure.count : Measure (Fin 3)) := ⟨by simp⟩
  intro ξ
  have hξ : ξ ∈ categoricalDomain 2 := categorical2_mem_domain
  have hsc : ∀ y : Fin 3, (categoricalModel 2).score 0 ξ y =
      categoricalDir 2 0 y / (categoricalMixData 2).density ξ y :=
    (categoricalMixData 2).score_eq hξ 0
  have hd0 : (categoricalMixData 2).density ξ 0 = 1 / 4 := by
    change categoricalBase 2 0 + ∑ i : Fin 2, ξ i * categoricalDir 2 i 0 = 1 / 4
    rw [Fin.sum_univ_two]
    simp [categoricalBase, categoricalDir, ξ]
  have hd1 : (categoricalMixData 2).density ξ 1 = 1 / 4 := by
    change categoricalBase 2 1 + ∑ i : Fin 2, ξ i * categoricalDir 2 i 1 = 1 / 4
    rw [Fin.sum_univ_two]
    simp [categoricalBase, categoricalDir, ξ]
  have hd2 : (categoricalMixData 2).density ξ 2 = 1 / 2 := by
    change categoricalBase 2 2 + ∑ i : Fin 2, ξ i * categoricalDir 2 i 2 = 1 / 2
    rw [Fin.sum_univ_two]
    have h0 : ξ 0 = 1 / 4 := rfl
    have h1 : ξ 1 = 1 / 4 := rfl
    simp [categoricalBase, categoricalDir, Fin.last, h0, h1]
    norm_num
  have hval : (categoricalModel 2).amariChentsov1 ξ 0 0 0 = 12 := by
    rw [RegularStatisticalModel.amariChentsov1_apply, RegularStatisticalModel.expect_apply,
      integral_fintype Integrable.of_finite]
    simp only [Measure.real, Measure.count_singleton, ENNReal.toReal_one, one_smul, hsc]
    change ∑ y : Fin 3, (categoricalMixData 2).density ξ y *
        (categoricalDir 2 0 y / (categoricalMixData 2).density ξ y *
          (categoricalDir 2 0 y / (categoricalMixData 2).density ξ y) *
          (categoricalDir 2 0 y / (categoricalMixData 2).density ξ y)) = 12
    rw [Fin.sum_univ_three, hd0, hd1, hd2]
    simp [categoricalDir, Fin.last]
    norm_num
  rw [hval]
  norm_num

end Papers.arxiv_2506_12028

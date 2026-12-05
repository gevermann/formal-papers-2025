module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhiliang Deng, Haiyang Liu, Xiaofei Guan,
   Zhiyuan Wang, Xiaomei Yang, "A persistent-homology-based Bayesian prior for potential
   coefficient reconstruction in an elliptic PDE", arXiv:2504.01360,
   https://arxiv.org/abs/2504.01360, DOI: https://doi.org/10.1007/s11222-026-10890-0. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.Bayesian.HilbertInverse
public import PaperLib.Statistics.Bayesian.StuartWellPosedness
public import Papers.arxiv_2504_01360.MahalanobisMisfit
public import TauCeti.Analysis.BoundedVariation.TotalVariation
public import TauCeti.Analysis.Sobolev.W1p.Basic

import Mathlib.MeasureTheory.Measure.SeparableMeasure
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Hybrid Gibbs Chaining and Total-Variation Prior on $H^1(\Omega)$ (`arXiv:2504.01360`, Section 4)

Formalization of the first half of Section 4 (*The PH-Gaussian prior*,
`sn-article.tex`, lines 1124–1158):
(1) Sequential / hybrid Gibbs prior chaining (`\label{eqn18}`, `\label{eqntv_c}`, `\label{eqnph}`,
`\label{eqn24}`);
(2) Sobolev $H^1(\Omega)$ multi-index sum norm equivalence and TV prior $R_{\mathrm{TV}}$
(`\label{eqntv}`), exact gradient-norm integral formula, global Lipschitz bound, and Stuart
well-posedness.

## Main declarations

* `Papers.«arxiv-2504.01360».hybridPriorMeasure`,
  `Papers.«arxiv-2504.01360».gibbsPartition_hybridPriorMeasure`,
  `Papers.«arxiv-2504.01360».gibbsPosterior_hybridPriorMeasure`,
  `Papers.«arxiv-2504.01360».gibbsPosterior_hybridPriorMeasure_of_integrable`,
  `Papers.«arxiv-2504.01360».rnDeriv_gibbsPosterior_hybrid`,
  `Papers.«arxiv-2504.01360».isProbabilityMeasure_gibbsPosterior_hybrid`.
* `Papers.«arxiv-2504.01360».sobolevH1SumNorm`,
  `Papers.«arxiv-2504.01360».norm_le_sobolevH1SumNorm`,
  `Papers.«arxiv-2504.01360».sobolevH1SumNorm_le_sqrt_mul_norm`,
  `Papers.«arxiv-2504.01360».norm_sq_eq_norm_value_sq_add_sum_proj_sq`,
  `Papers.«arxiv-2504.01360».tvPriorPotential`,
  `Papers.«arxiv-2504.01360».totalVariationOn_value_eq_setLIntegral_enorm_gradient`,
  `Papers.«arxiv-2504.01360».totalVariationOn_value_lt_top`,
  `Papers.«arxiv-2504.01360».tvPriorPotential_eq_setIntegral`,
  `Papers.«arxiv-2504.01360».abs_tvPriorPotential_sub_le`,
  `Papers.«arxiv-2504.01360».lipschitzWith_tvPriorPotential`.
* `Papers.«arxiv-2504.01360».isStuartPotential_mahalanobisMisfit_add_tvPriorPotential`,
  `Papers.«arxiv-2504.01360».tvPrior_wellPosed_of_isGaussian`.

## Source correspondence

* `sn-article.tex`, Section 4 (lines 1124–1158):
  * `\label{eqn18}`: `hybridPriorMeasure`, `gibbsPosterior_hybridPriorMeasure`,
    `rnDeriv_gibbsPosterior_hybrid`.
  * `\label{eqntv}`, `\label{eqntv_c}`: `sobolevH1SumNorm`, `tvPriorPotential`,
    `tvPriorPotential_eq_setIntegral`, `tvPrior_wellPosed_of_isGaussian`.

## Source notes

* `sn-article.tex` lines 1154–1156 (`\label{eqntv_c}`), lines 1222–1224 (`\label{eqnph}`), and
  lines 1226–1228 (`\label{eqn24}`) write $\mathrm{d}\mu_{\mathrm{post}} / \mathrm{d}\mu_0 =
  \exp(-\Phi - R)$ omitting the normalizing factor $1/Z$ from `\label{eqn18}` (`\propto`);
  `rnDeriv_gibbsPosterior_hybrid` supplies `(gibbsPartition μ₀ (fun q ↦ Φ q + R q))⁻¹`.
-/

public section

noncomputable section

namespace Papers.arxiv_2504_01360

open Bornology Filter InformationTheory MeasureTheory ProbabilityTheory Set TauCeti TopologicalSpace
open scoped ENNReal Matrix MatrixOrder NNReal Topology

/-! ### Section 1: Sequential / Hybrid Gibbs Prior Chaining -/

section HybridChaining
variable {Θ : Type*} [MeasurableSpace Θ]

/-- Hybrid prior measure $\mathrm{d}\mu_{\mathrm{pr}}/\mathrm{d}\mu_0 \propto \exp(-R)$. -/
def hybridPriorMeasure (μ₀ : Measure Θ) (R : Θ → ℝ) : Measure Θ := gibbsPosterior μ₀ R

theorem hybridPriorMeasure_def (μ₀ : Measure Θ) (R : Θ → ℝ) :
    hybridPriorMeasure μ₀ R = gibbsPosterior μ₀ R := by rfl

theorem hybridPriorMeasure_apply (μ₀ : Measure Θ) (R : Θ → ℝ) {s : Set Θ} (hs : MeasurableSet s) :
    hybridPriorMeasure μ₀ R s = ∫⁻ θ in s, ENNReal.ofReal (gibbsDensity μ₀ R θ) ∂μ₀ :=
  gibbsPosterior_apply μ₀ R hs

/-- Probability normalization of `Papers.«arxiv-2504.01360».hybridPriorMeasure`. -/
theorem isProbabilityMeasure_hybridPriorMeasure {μ₀ : Measure Θ} [NeZero μ₀] {R : Θ → ℝ}
    (hR_int : Integrable (fun q ↦ Real.exp (-R q)) μ₀) :
    IsProbabilityMeasure (hybridPriorMeasure μ₀ R) := isProbabilityMeasure_gibbsPosterior hR_int

private lemma gibbsPosterior_eq_withDensity_gibbsDensity (ν : Measure Θ) (Ψ : Θ → ℝ) :
    gibbsPosterior ν Ψ = ν.withDensity (fun q ↦ ENNReal.ofReal (gibbsDensity ν Ψ q)) := by
  rw [gibbsPosterior_def, weightedGibbsPosterior_def]
  simp_rw [show ∀ q, weightedGibbsDensity ν (fun _ ↦ 1) Ψ q = gibbsDensity ν Ψ q from
    fun _ ↦ (gibbsDensity_def ν Ψ ▸ rfl)]

/-- Partition chaining identity for `Papers.«arxiv-2504.01360».hybridPriorMeasure`. -/
theorem gibbsPartition_hybridPriorMeasure (μ₀ : Measure Θ) {R : Θ → ℝ} (hR : Measurable R)
    (hZ : 0 < gibbsPartition μ₀ R) (Φ : Θ → ℝ) :
    gibbsPartition (hybridPriorMeasure μ₀ R) Φ =
      (gibbsPartition μ₀ R)⁻¹ * gibbsPartition μ₀ (fun q ↦ Φ q + R q) := by
  have hmeas : Measurable (fun q ↦ ENNReal.ofReal (gibbsDensity μ₀ R q)) :=
    (measurable_gibbsDensity μ₀ hR).ennreal_ofReal
  rw [gibbsPartition_eq_integral, hybridPriorMeasure_def,
    gibbsPosterior_eq_withDensity_gibbsDensity,
    integral_withDensity_eq_integral_toReal_smul hmeas (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  have hcongr : (fun q ↦ (ENNReal.ofReal (gibbsDensity μ₀ R q)).toReal • Real.exp (-Φ q)) =
      fun q ↦ (gibbsPartition μ₀ R)⁻¹ * Real.exp (-(Φ q + R q)) := by
    ext q
    have hnn : 0 ≤ gibbsDensity μ₀ R q := by
      rw [gibbsDensity_apply]; exact mul_nonneg (inv_nonneg.mpr hZ.le) (Real.exp_nonneg _)
    rw [ENNReal.toReal_ofReal hnn, smul_eq_mul, gibbsDensity_apply, mul_assoc, ← Real.exp_add]
    congr 2; ring
  rw [hcongr, integral_const_mul, ← gibbsPartition_eq_integral]

/-- **Sequential / hybrid Gibbs posterior chaining (`\label{eqn18}`)**: updating
`hybridPriorMeasure μ₀ R` by `Φ` equals updating `μ₀` directly by `Φ + R`. -/
theorem gibbsPosterior_hybridPriorMeasure (μ₀ : Measure Θ) {Φ R : Θ → ℝ} (hΦ : Measurable Φ)
    (hR : Measurable R) (hZ : 0 < gibbsPartition μ₀ R) :
    gibbsPosterior (hybridPriorMeasure μ₀ R) Φ = gibbsPosterior μ₀ (fun q ↦ Φ q + R q) := by
  have hgR : Measurable (fun q ↦ ENNReal.ofReal (gibbsDensity μ₀ R q)) :=
    (measurable_gibbsDensity μ₀ hR).ennreal_ofReal
  have hgΦ : Measurable (fun q ↦ ENNReal.ofReal (gibbsDensity (hybridPriorMeasure μ₀ R) Φ q)) :=
    (measurable_gibbsDensity (hybridPriorMeasure μ₀ R) hΦ).ennreal_ofReal
  have hpart := gibbsPartition_hybridPriorMeasure μ₀ hR hZ Φ
  rw [gibbsPosterior_eq_withDensity_gibbsDensity (hybridPriorMeasure μ₀ R) Φ,
    gibbsPosterior_eq_withDensity_gibbsDensity μ₀ (fun q ↦ Φ q + R q)]
  have hstep : (hybridPriorMeasure μ₀ R).withDensity
      (fun q ↦ ENNReal.ofReal (gibbsDensity (hybridPriorMeasure μ₀ R) Φ q)) =
      (μ₀.withDensity (fun q ↦ ENNReal.ofReal (gibbsDensity μ₀ R q))).withDensity
        (fun q ↦ ENNReal.ofReal (gibbsDensity (hybridPriorMeasure μ₀ R) Φ q)) := by
    rw [hybridPriorMeasure_def, gibbsPosterior_eq_withDensity_gibbsDensity]
  rw [hstep, ← withDensity_mul μ₀ hgR hgΦ]; congr 1; ext q
  have hnn1 : 0 ≤ gibbsDensity μ₀ R q := by
    rw [gibbsDensity_apply]; exact mul_nonneg (inv_nonneg.mpr hZ.le) (Real.exp_nonneg _)
  rw [Pi.mul_apply, ← ENNReal.ofReal_mul hnn1]; congr 1
  rw [gibbsDensity_apply, gibbsDensity_apply, gibbsDensity_apply, hpart, mul_inv, inv_inv]
  have hmul : (gibbsPartition μ₀ R)⁻¹ * Real.exp (-R q) *
        (gibbsPartition μ₀ R * (gibbsPartition μ₀ (fun q ↦ Φ q + R q))⁻¹ * Real.exp (-Φ q)) =
      ((gibbsPartition μ₀ R)⁻¹ * gibbsPartition μ₀ R) *
        (gibbsPartition μ₀ (fun q ↦ Φ q + R q))⁻¹ * (Real.exp (-R q) * Real.exp (-Φ q)) := by ring
  rw [hmul, inv_mul_cancel₀ hZ.ne', one_mul, ← Real.exp_add]; congr 2; ring

/-- Integrability form of `Papers.«arxiv-2504.01360».gibbsPosterior_hybridPriorMeasure`. -/
theorem gibbsPosterior_hybridPriorMeasure_of_integrable {μ₀ : Measure Θ} [NeZero μ₀]
    {Φ R : Θ → ℝ} (hΦ : Measurable Φ) (hR : Measurable R)
    (hR_int : Integrable (fun q ↦ Real.exp (-R q)) μ₀) :
    gibbsPosterior (hybridPriorMeasure μ₀ R) Φ = gibbsPosterior μ₀ (fun q ↦ Φ q + R q) :=
  gibbsPosterior_hybridPriorMeasure μ₀ hΦ hR (gibbsPartition_pos hR_int)

/-- **Exact normalized Radon–Nikodym derivative for hybrid Gibbs posteriors (`\label{eqn18}`,
`\label{eqntv_c}`, `\label{eqnph}`, `\label{eqn24}`)**. -/
theorem rnDeriv_gibbsPosterior_hybrid (μ₀ : Measure Θ) [SigmaFinite μ₀] {Φ R : Θ → ℝ}
    (hΦ : Measurable Φ) (hR : Measurable R) (hZ : 0 < gibbsPartition μ₀ R) :
    (gibbsPosterior (hybridPriorMeasure μ₀ R) Φ).rnDeriv μ₀ =ᵐ[μ₀]
      fun q ↦ ENNReal.ofReal (gibbsDensity μ₀ (fun q ↦ Φ q + R q) q) := by
  rw [gibbsPosterior_hybridPriorMeasure μ₀ hΦ hR hZ, gibbsPosterior_eq_withDensity_gibbsDensity]
  exact Measure.rnDeriv_withDensity μ₀ ((measurable_gibbsDensity μ₀ (hΦ.add hR)).ennreal_ofReal)

/-- Probability-measure normalization of the hybrid posterior under integrability. -/
theorem isProbabilityMeasure_gibbsPosterior_hybrid {μ₀ : Measure Θ} [NeZero μ₀] {Φ R : Θ → ℝ}
    (hΦ : Measurable Φ) (hR : Measurable R) (hR_int : Integrable (fun q ↦ Real.exp (-R q)) μ₀)
    (hΦR_int : Integrable (fun q ↦ Real.exp (-(Φ q + R q))) μ₀) :
    IsProbabilityMeasure (gibbsPosterior (hybridPriorMeasure μ₀ R) Φ) := by
  rw [gibbsPosterior_hybridPriorMeasure_of_integrable hΦ hR hR_int]
  exact isProbabilityMeasure_gibbsPosterior hΦR_int

end HybridChaining

/-! ### Section 2: `H¹(Ω)` Sample Space and TV Prior `R_TV` (`\label{eqntv}`, `\label{eqntv_c}`) -/

section SobolevH1AndTV
local instance instFactTwoNeTopTV : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩

private lemma isFiniteMeasure_restrict_of_isBounded {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
  isFiniteMeasure_restrict.mpr ((measure_mono subset_closure).trans_lt
    hΩ.isCompact_closure.measure_lt_top).ne

/-- Multi-index sum $H^1(\Omega)$ norm
$\|u\|_{H^1} = \|u\|_{L^2(\Omega)} + \sum_{i=1}^d \|\partial_{x_i} u\|_{L^2(\Omega)}$. -/
def sobolevH1SumNorm {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))} (u : W1p volume Ω 2) : ℝ :=
  ‖W1p.value u‖ +
    ∑ i : Fin d, ‖(EuclideanSpace.proj i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).compLpL 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) (W1p.gradient u)‖

theorem sobolevH1SumNorm_def {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))} (u : W1p volume Ω 2) :
    sobolevH1SumNorm u = ‖W1p.value u‖ +
      ∑ i : Fin d, ‖(EuclideanSpace.proj i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).compLpL 2
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) (W1p.gradient u)‖ := by rfl

/-- Nonnegativity of `Papers.«arxiv-2504.01360».sobolevH1SumNorm`. -/
theorem sobolevH1SumNorm_nonneg {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (u : W1p volume Ω 2) : 0 ≤ sobolevH1SumNorm u :=
  add_nonneg (norm_nonneg _) (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)

/-- Identification of `Papers.«arxiv-2504.01360».sobolevH1SumNorm` with coordinate `lpNorm`s. -/
theorem sobolevH1SumNorm_eq_norm_value_add_sum_lpNorm {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} (u : W1p volume Ω 2) :
    sobolevH1SumNorm u = ‖W1p.value u‖ + ∑ i : Fin d, lpNorm (fun x ↦ W1p.gradient u x i) 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) := by
  rw [sobolevH1SumNorm_def]; congr 1
  exact Finset.sum_congr rfl fun i _ ↦ Lp.norm_eq_lpNorm_of_ae_eq
    ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).coeFn_compLpL (W1p.gradient u))

/-- Exact Euclidean decomposition of `‖u‖ ^ 2` into value and coordinate weak derivatives. -/
theorem norm_sq_eq_norm_value_sq_add_sum_proj_sq {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} (u : W1p volume Ω 2) :
    ‖u‖ ^ 2 = ‖W1p.value u‖ ^ 2 +
      ∑ i : Fin d, ‖(EuclideanSpace.proj i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).compLpL 2
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) (W1p.gradient u)‖ ^ 2 := by
  let μ := volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))
  have hcomp : ∀ i : Fin d,
      ‖(EuclideanSpace.proj i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).compLpL 2 μ
          (W1p.gradient u)‖ ^ 2 =
        ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), ‖W1p.gradient u x i‖ ^ 2 := fun i ↦ by
    rw [← Lp.integral_norm_sq_eq_norm_sq]
    refine integral_congr_ae ?_
    filter_upwards [(EuclideanSpace.proj i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).coeFn_compLpL
      (W1p.gradient u)] with x hx; rw [hx, EuclideanSpace.coe_proj]
  have hint : ∀ i : Fin d, Integrable (fun x ↦ ‖W1p.gradient u x i‖ ^ 2) μ := fun i ↦ by
    have hnorm := (Lp.memLp ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).compLpL 2 μ
      (W1p.gradient u))).integrable_norm_pow two_ne_zero
    refine hnorm.congr ?_
    filter_upwards [(EuclideanSpace.proj i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).coeFn_compLpL
      (W1p.gradient u)] with x hx; rw [hx, EuclideanSpace.coe_proj]
  rw [W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq]; congr 1
  calc ‖W1p.gradient u‖ ^ 2
      = ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), ‖W1p.gradient u x‖ ^ 2 :=
        (Lp.integral_norm_sq_eq_norm_sq _).symm
    _ = ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), ∑ i : Fin d, ‖W1p.gradient u x i‖ ^ 2 :=
        integral_congr_ae (ae_of_all _ fun x ↦ PiLp.norm_sq_eq_of_L2 _ (W1p.gradient u x))
    _ = ∑ i : Fin d, ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), ‖W1p.gradient u x i‖ ^ 2 :=
        integral_finsetSum Finset.univ fun i _ ↦ hint i
    _ = ∑ i : Fin d, ‖(EuclideanSpace.proj i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).compLpL 2 μ
          (W1p.gradient u)‖ ^ 2 := Finset.sum_congr rfl fun i _ ↦ (hcomp i).symm

/-- Lower norm-equivalence bound `‖u‖ ≤ sobolevH1SumNorm u` on `W1p volume Ω 2`. -/
theorem norm_le_sobolevH1SumNorm {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (u : W1p volume Ω 2) : ‖u‖ ≤ sobolevH1SumNorm u := by
  let μ := volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))
  let g : Fin d → ℝ := fun i ↦
    ‖(EuclideanSpace.proj i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).compLpL 2 μ (W1p.gradient u)‖
  have hsum_sq : ∀ s : Finset (Fin d), ∑ i ∈ s, g i ^ 2 ≤ (∑ i ∈ s, g i) ^ 2 := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, add_sq]
      have hcross : 0 ≤ 2 * g a * ∑ x ∈ s, g x :=
        mul_nonneg (mul_nonneg zero_le_two (norm_nonneg _))
          (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
      linarith
  have hsq : ‖u‖ ^ 2 ≤ sobolevH1SumNorm u ^ 2 := by
    rw [norm_sq_eq_norm_value_sq_add_sum_proj_sq, sobolevH1SumNorm_def, add_sq]
    have hcross : 0 ≤ 2 * ‖W1p.value u‖ * ∑ i : Fin d, g i :=
      mul_nonneg (mul_nonneg zero_le_two (norm_nonneg _))
        (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
    have hfin := hsum_sq Finset.univ
    change ‖W1p.value u‖ ^ 2 + ∑ i : Fin d, g i ^ 2 ≤
      ‖W1p.value u‖ ^ 2 + 2 * ‖W1p.value u‖ * ∑ i : Fin d, g i + (∑ i : Fin d, g i) ^ 2
    linarith
  nlinarith [norm_nonneg u, sobolevH1SumNorm_nonneg u]

/-- Upper norm-equivalence bound `sobolevH1SumNorm u ≤ √(d + 1) * ‖u‖` on `W1p volume Ω 2`. -/
theorem sobolevH1SumNorm_le_sqrt_mul_norm {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (u : W1p volume Ω 2) : sobolevH1SumNorm u ≤ Real.sqrt ((d : ℝ) + 1) * ‖u‖ := by
  let μ := volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))
  let c : Option (Fin d) → ℝ := fun
    | none => ‖W1p.value u‖
    | some i =>
        ‖(EuclideanSpace.proj i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).compLpL 2 μ (W1p.gradient u)‖
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Option (Fin d)))
    (fun _ ↦ (1 : ℝ)) c
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_option,
    Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_add, Nat.cast_one] at hcs
  rw [Fintype.sum_option, Fintype.sum_option, ← sobolevH1SumNorm_def,
    ← norm_sq_eq_norm_value_sq_add_sum_proj_sq] at hcs
  have hsq : sobolevH1SumNorm u ^ 2 ≤ (Real.sqrt ((d : ℝ) + 1) * ‖u‖) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]; linarith
  have hprod_nn : 0 ≤ Real.sqrt ((d : ℝ) + 1) * ‖u‖ :=
    mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg u)
  nlinarith [sobolevH1SumNorm_nonneg u, hprod_nn]

/-- Total variation regularization potential
$R_{\mathrm{TV}}(q) = \lambda |D q|(\Omega)$ (`\label{eqntv}`) on $H^1(\Omega)$. -/
def tvPriorPotential {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d))) (lam : ℝ)
    (q : W1p volume Ω 2) : ℝ :=
  lam * (totalVariationOn volume Ω (W1p.value q)).toReal

theorem tvPriorPotential_def {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d))) (lam : ℝ) :
    tvPriorPotential Ω lam = fun q ↦ lam * (totalVariationOn volume Ω (W1p.value q)).toReal := by
  rfl

@[simp, grind =]
theorem tvPriorPotential_apply {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d))) (lam : ℝ)
    (q : W1p volume Ω 2) :
    tvPriorPotential Ω lam q = lam * (totalVariationOn volume Ω (W1p.value q)).toReal := by rfl

/-- Distributional total variation of `W1p.value q` equals `∫⁻ x in Ω, ‖W1p.gradient q x‖ₑ`. -/
theorem totalVariationOn_value_eq_setLIntegral_enorm_gradient {d : ℕ}
    (Ω : Opens (EuclideanSpace ℝ (Fin d))) (q : W1p volume Ω 2) :
    totalVariationOn volume Ω (W1p.value q) =
      ∫⁻ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), ‖W1p.gradient q x‖ₑ := by
  rw [(W1p.hasWeakFDerivOn q).totalVariationOn_eq_setLIntegral_enorm]
  exact setLIntegral_congr_fun Ω.isOpen.measurableSet fun x _ ↦ by
    rw [← ofReal_norm, ← ofReal_norm, innerSL_apply_norm]

/-- On bounded open `Ω`, every `q ∈ H¹(Ω)` has finite distributional total variation. -/
theorem totalVariationOn_value_lt_top {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) (q : W1p volume Ω 2) :
    totalVariationOn volume Ω (W1p.value q) < ⊤ := by
  have := isFiniteMeasure_restrict_of_isBounded hΩ
  rw [totalVariationOn_value_eq_setLIntegral_enorm_gradient]
  exact ((Lp.memLp (W1p.gradient q)).integrable one_le_two).2

/-- **Exact TV integral identity (`\label{eqntv}`)**:
`tvPriorPotential Ω lam q = lam * ∫ x in Ω, ‖W1p.gradient q x‖`. -/
theorem tvPriorPotential_eq_setIntegral {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d))) (lam : ℝ)
    (q : W1p volume Ω 2) :
    tvPriorPotential Ω lam q =
      lam * ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), ‖W1p.gradient q x‖ := by
  rw [tvPriorPotential_apply, totalVariationOn_value_eq_setLIntegral_enorm_gradient,
    integral_norm_eq_lintegral_eNorm (Lp.aestronglyMeasurable (W1p.gradient q))]

/-- Nonnegativity of `Papers.«arxiv-2504.01360».tvPriorPotential` for `0 ≤ lam`. -/
theorem tvPriorPotential_nonneg {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d))) {lam : ℝ}
    (hlam : 0 ≤ lam) (q : W1p volume Ω 2) : 0 ≤ tvPriorPotential Ω lam q :=
  mul_nonneg hlam ENNReal.toReal_nonneg

private lemma setIntegral_norm_gradient_le {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) (u : W1p volume Ω 2) :
    ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), ‖W1p.gradient u x‖ ≤
      Real.sqrt (volume.real (Ω : Set (EuclideanSpace ℝ (Fin d)))) * ‖u‖ := by
  have := isFiniteMeasure_restrict_of_isBounded hΩ
  have h1 := Lp.integral_norm_le_mul_norm (W1p.gradient u)
  rw [Measure.restrict_apply_univ, ENNReal.toReal_ofNat,
    show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, ← ENNReal.toReal_rpow, ← Real.sqrt_eq_rpow,
    ← measureReal_def] at h1
  exact h1.trans (mul_le_mul_of_nonneg_left (W1p.norm_gradient_le u) (Real.sqrt_nonneg _))

/-- **Global Lipschitz bound for `Papers.«arxiv-2504.01360».tvPriorPotential`** on bounded `Ω`. -/
theorem abs_tvPriorPotential_sub_le {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) (lam : ℝ) (q₁ q₂ : W1p volume Ω 2) :
    |tvPriorPotential Ω lam q₁ - tvPriorPotential Ω lam q₂| ≤
      |lam| * Real.sqrt (volume.real (Ω : Set (EuclideanSpace ℝ (Fin d)))) * ‖q₁ - q₂‖ := by
  have := isFiniteMeasure_restrict_of_isBounded hΩ
  have hi₁ := ((Lp.memLp (W1p.gradient q₁)).integrable one_le_two).norm
  have hi₂ := ((Lp.memLp (W1p.gradient q₂)).integrable one_le_two).norm
  have hid := ((Lp.memLp (W1p.gradient (q₁ - q₂))).integrable one_le_two).norm
  have hpt : (fun x ↦ |‖W1p.gradient q₁ x‖ - ‖W1p.gradient q₂ x‖|) ≤ᵐ[
      volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))]
      fun x ↦ ‖W1p.gradient (q₁ - q₂) x‖ := by
    have hsub := Lp.coeFn_sub (W1p.gradient q₁) (W1p.gradient q₂)
    rw [← W1p.gradient_sub] at hsub
    filter_upwards [hsub] with x hx; rw [hx, Pi.sub_apply]; exact abs_norm_sub_norm_le _ _
  rw [tvPriorPotential_eq_setIntegral Ω lam q₁, tvPriorPotential_eq_setIntegral Ω lam q₂,
    ← mul_sub, abs_mul, ← integral_sub hi₁ hi₂]
  calc |lam| * |∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
          (‖W1p.gradient q₁ x‖ - ‖W1p.gradient q₂ x‖)|
      ≤ |lam| * ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
          |‖W1p.gradient q₁ x‖ - ‖W1p.gradient q₂ x‖| :=
        mul_le_mul_of_nonneg_left abs_integral_le_integral_abs (abs_nonneg _)
    _ ≤ |lam| * ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), ‖W1p.gradient (q₁ - q₂) x‖ :=
        mul_le_mul_of_nonneg_left (integral_mono_ae (hi₁.sub hi₂).abs hid hpt) (abs_nonneg _)
    _ ≤ |lam| * (Real.sqrt (volume.real (Ω : Set (EuclideanSpace ℝ (Fin d)))) * ‖q₁ - q₂‖) :=
        mul_le_mul_of_nonneg_left (setIntegral_norm_gradient_le hΩ (q₁ - q₂)) (abs_nonneg _)
    _ = |lam| * Real.sqrt (volume.real (Ω : Set (EuclideanSpace ℝ (Fin d)))) * ‖q₁ - q₂‖ := by ring

/-- Global Lipschitz continuity of `Papers.«arxiv-2504.01360».tvPriorPotential` on bounded `Ω`. -/
theorem lipschitzWith_tvPriorPotential {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) (lam : ℝ) :
    LipschitzWith ‖|lam| * Real.sqrt (volume.real (Ω : Set (EuclideanSpace ℝ (Fin d))))‖₊
      (tvPriorPotential Ω lam) :=
  LipschitzWith.of_dist_le_mul fun q₁ q₂ ↦ by
    rw [Real.dist_eq, dist_eq_norm, coe_nnNorm, Real.norm_of_nonneg (by positivity)]
    exact abs_tvPriorPotential_sub_le hΩ lam q₁ q₂

/-- Continuity of `Papers.«arxiv-2504.01360».tvPriorPotential` on bounded open `Ω`. -/
@[fun_prop]
theorem continuous_tvPriorPotential {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) (lam : ℝ) :
    Continuous (tvPriorPotential Ω lam) := (lipschitzWith_tvPriorPotential hΩ lam).continuous

/-- Borel measurability of `Papers.«arxiv-2504.01360».tvPriorPotential` on bounded open `Ω`. -/
theorem measurable_tvPriorPotential {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {instM : MeasurableSpace (W1p volume Ω 2)} {hB : BorelSpace (W1p volume Ω 2)}
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) (lam : ℝ) :
    Measurable (tvPriorPotential Ω lam) := by
  let _ := instM; have := hB; exact (continuous_tvPriorPotential hΩ lam).measurable

end SobolevH1AndTV

/-! ### Section 3: Stuart Well-Posedness of the TV-Gaussian Hybrid Posterior -/

section TVWellPosedness
local instance instFactTwoNeTopTVWellPosed : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩

private lemma continuous_of_local_lipschitz {Z Y : Type*} [NormedAddCommGroup Z]
    [NormedAddCommGroup Y] {G : Z → Y}
    (hG_lip : ∀ R > 0, ∃ L : ℝ, ∀ q₁ q₂, ‖q₁‖ < R → ‖q₂‖ < R →
      ‖G q₁ - G q₂‖ ≤ L * ‖q₁ - q₂‖) : Continuous G := by
  rw [Metric.continuous_iff]; intro q₀ ε hε
  obtain ⟨L, hL⟩ := hG_lip (‖q₀‖ + 1) (by positivity)
  have hL_pos : 0 < max L 1 := lt_of_lt_of_le zero_lt_one (le_max_right L 1)
  refine ⟨min 1 (ε / (2 * max L 1)), lt_min zero_lt_one (by positivity), fun q hq ↦ ?_⟩
  rw [dist_eq_norm] at hq ⊢
  have hq1 : ‖q‖ < ‖q₀‖ + 1 := by
    have htri : ‖q‖ ≤ ‖q - q₀‖ + ‖q₀‖ := by simpa [sub_add_cancel] using norm_add_le (q - q₀) q₀
    linarith [hq.trans_le (min_le_left _ _)]
  calc ‖G q - G q₀‖ ≤ max L 1 * ‖q - q₀‖ :=
        (hL q q₀ hq1 (lt_add_one ‖q₀‖)).trans
          (mul_le_mul_of_nonneg_right (le_max_left L 1) (norm_nonneg _))
    _ < max L 1 * (ε / (2 * max L 1)) :=
        mul_lt_mul_of_pos_left (hq.trans_le (min_le_right _ _)) hL_pos
    _ = ε / 2 := by field_simp [hL_pos.ne']
    _ < ε := half_lt_self hε

/-- **Stuart potential regularity for TV-regularized Mahalanobis misfit** on `H¹(Ω)`. -/
theorem isStuartPotential_mahalanobisMisfit_add_tvPriorPotential {d m : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) {lam : ℝ} (hlam : 0 ≤ lam)
    {S : Matrix (Fin m) (Fin m) ℝ} (hS : S.PosDef)
    {G : W1p volume Ω 2 → EuclideanSpace ℝ (Fin m)}
    (hG_bdd : ∃ M : ℝ, ∀ q, ‖G q‖ ≤ M)
    (hG_lip : ∀ R > 0, ∃ L : ℝ, ∀ q₁ q₂, ‖q₁‖ < R → ‖q₂‖ < R →
      ‖G q₁ - G q₂‖ ≤ L * ‖q₁ - q₂‖) :
    IsStuartPotential (fun q y ↦ mahalanobisMisfit S G y q + tvPriorPotential Ω lam q) := by
  have hΦ := isStuartPotential_mahalanobisMisfit hS hG_bdd hG_lip
  let C_tv : ℝ := |lam| * Real.sqrt (volume.real (Ω : Set (EuclideanSpace ℝ (Fin d))))
  have hC_nn : 0 ≤ C_tv := by positivity
  refine isStuartPotential_of_nonneg (fun q y ↦ add_nonneg
      (mahalanobisMisfit_nonneg hS G y q) (tvPriorPotential_nonneg Ω hlam q)) ?_ ?_ ?_
  · intro R hR; obtain ⟨K, _, hK⟩ := hΦ.upper_bound hR
    have h0 : tvPriorPotential Ω lam 0 = 0 := by
      rw [tvPriorPotential_eq_setIntegral Ω lam 0]
      have hg0 : W1p.gradient (0 : W1p volume Ω 2) = 0 := by
        rw [← W1p.gradientL_apply, map_zero]
      have hz : ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
          ‖W1p.gradient (0 : W1p volume Ω 2) x‖ = 0 := by
        rw [hg0]; refine integral_eq_zero_of_ae ?_
        filter_upwards [Lp.coeFn_zero (EuclideanSpace ℝ (Fin d)) 2
          (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))] with x hx
        rw [hx, Pi.zero_apply, norm_zero]; rfl
      rw [hz, mul_zero]
    refine ⟨K + C_tv * R + 1, by linarith [mul_nonneg hC_nn hR.le], fun q y hq hy ↦ ?_⟩
    have hsub := abs_tvPriorPotential_sub_le hΩ lam q 0
    rw [h0, sub_zero, sub_zero, abs_of_nonneg (tvPriorPotential_nonneg Ω hlam q)] at hsub
    linarith [hK q y hq hy, hsub.trans (mul_le_mul_of_nonneg_left hq.le hC_nn)]
  · intro R hR; obtain ⟨L, _, hL⟩ := hΦ.lipschitz_state hR
    refine ⟨L + C_tv + 1, by linarith, fun q₁ q₂ y hq₁ hq₂ hy ↦ ?_⟩
    rw [show (mahalanobisMisfit S G y q₁ + tvPriorPotential Ω lam q₁) -
        (mahalanobisMisfit S G y q₂ + tvPriorPotential Ω lam q₂) =
        (mahalanobisMisfit S G y q₁ - mahalanobisMisfit S G y q₂) +
          (tvPriorPotential Ω lam q₁ - tvPriorPotential Ω lam q₂) by ring]
    calc |(mahalanobisMisfit S G y q₁ - mahalanobisMisfit S G y q₂) +
            (tvPriorPotential Ω lam q₁ - tvPriorPotential Ω lam q₂)|
        ≤ L * ‖q₁ - q₂‖ + C_tv * ‖q₁ - q₂‖ := (abs_add_le _ _).trans
          (add_le_add (hL q₁ q₂ y hq₁ hq₂ hy) (abs_tvPriorPotential_sub_le hΩ lam q₁ q₂))
      _ ≤ (L + C_tv + 1) * ‖q₁ - q₂‖ := by nlinarith [norm_nonneg (q₁ - q₂)]
  · intro β hβ R hR; obtain ⟨C, hC, hC_lip⟩ := hΦ.lipschitz_data hβ hR
    exact ⟨C, hC, fun q y₁ y₂ hy₁ hy₂ ↦ by simpa using hC_lip q y₁ y₂ hy₁ hy₂⟩

/-- **Full Bayesian well-posedness for the TV-Gaussian hybrid prior** (`\label{eqntv}`,
`\label{eqntv_c}`) on $H^1(\Omega)$. -/
theorem tvPrior_wellPosed_of_isGaussian {d m : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {instM : MeasurableSpace (W1p volume Ω 2)} {hB : BorelSpace (W1p volume Ω 2)}
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) {lam : ℝ} (hlam : 0 ≤ lam)
    {S : Matrix (Fin m) (Fin m) ℝ} (hS : S.PosDef)
    {G : W1p volume Ω 2 → EuclideanSpace ℝ (Fin m)}
    (hG_bdd : ∃ M : ℝ, ∀ q, ‖G q‖ ≤ M)
    (hG_lip : ∀ R > 0, ∃ L : ℝ, ∀ q₁ q₂, ‖q₁‖ < R → ‖q₂‖ < R →
      ‖G q₁ - G q₂‖ ≤ L * ‖q₁ - q₂‖)
    (μ₀ : Measure (W1p volume Ω 2)) [IsGaussian μ₀] :
    (∀ u_obs, gibbsPosterior (hybridPriorMeasure μ₀ (tvPriorPotential Ω lam))
        (mahalanobisMisfit S G u_obs) =
      gibbsPosterior μ₀ (fun q ↦ mahalanobisMisfit S G u_obs q +
        tvPriorPotential Ω lam q)) ∧
    (∀ u_obs, IsProbabilityMeasure (gibbsPosterior μ₀
        (fun q ↦ mahalanobisMisfit S G u_obs q + tvPriorPotential Ω lam q))) ∧
    (∀ u_obs, (gibbsPosterior μ₀
        (fun q ↦ mahalanobisMisfit S G u_obs q + tvPriorPotential Ω lam q)).rnDeriv μ₀
      =ᵐ[μ₀] fun q ↦ ENNReal.ofReal (gibbsDensity μ₀
        (fun q ↦ mahalanobisMisfit S G u_obs q + tvPriorPotential Ω lam q) q)) ∧
    (∀ r > 0, ∃ C > 0, ∀ y₁ y₂, ‖y₁‖ < r → ‖y₂‖ < r →
      hellingerDist (gibbsPosterior μ₀
          (fun q ↦ mahalanobisMisfit S G y₁ q + tvPriorPotential Ω lam q))
        (gibbsPosterior μ₀
          (fun q ↦ mahalanobisMisfit S G y₂ q + tvPriorPotential Ω lam q)) ≤
        C * ‖y₁ - y₂‖) := by
  let _ := instM; have := hB
  have hwp := (isStuartPotential_mahalanobisMisfit_add_tvPriorPotential
    hΩ hlam hS hG_bdd hG_lip).wellPosed_of_isGaussian μ₀
  have htv_m := measurable_tvPriorPotential (instM := instM) (hB := hB) hΩ lam
  have htv_int : Integrable (fun q ↦ Real.exp (-tvPriorPotential Ω lam q)) μ₀ :=
    Integrable.mono' (integrable_const (1 : ℝ)) htv_m.neg.exp.aestronglyMeasurable
      (ae_of_all _ fun q ↦ by
        rw [Real.norm_of_nonneg (Real.exp_nonneg _), Real.exp_le_one_iff, neg_nonpos]
        exact tvPriorPotential_nonneg Ω hlam q)
  refine ⟨fun u_obs ↦ gibbsPosterior_hybridPriorMeasure_of_integrable
      (measurable_mahalanobisMisfit S (continuous_of_local_lipschitz hG_lip).measurable u_obs)
      htv_m htv_int,
    hwp.1, fun u_obs ↦ (hwp.2.2.1 u_obs).mono fun q hq ↦ by
      simpa only [gibbsDensity_apply] using hq,
    hwp.2.2.2⟩

end TVWellPosedness

end Papers.arxiv_2504_01360

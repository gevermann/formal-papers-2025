module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Markus Kuba,
   "A note on mixed Poisson distributions", arXiv:2502.08274 (v1),
   https://arxiv.org/abs/2502.08274v1. Original paper copyright (c) 2025 Markus Kuba, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md.
-/

public import Papers.arxiv_2502_08274.MixedPoissonDefs
public import Papers.arxiv_2502_08274.MixedPoissonCoupling
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

import PaperLib.Probability.Renewal.FiniteTimeZeroReserveRuin.MixedPoisson
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Distributions.Poisson.Basic

/-!
# Multivariate Mixed Poisson Distributions, Cox Couplings, and Diagonal Normal Mixtures

This module formalizes Definition 2, the simultaneous multivariate
Cox-process coupling, the diagonal normal variance mixture $\mathcal{N}(0, \mathrm{diag}(X))$,
and the pairwise conditional covariance structure of multivariate mixed Poisson vectors
$\mathbf{Y} \mid \mathbf{X} \sim \bigotimes_{j=1}^m \mathrm{Po}(\rho_j X_j)$.

## Main declarations

- Definition 2 (`Papers.arxiv_2502_08274.multivariatePoissonRateKernel`,
  `Papers.arxiv_2502_08274.multivariateMixedPoissonLaw`,
  `Papers.arxiv_2502_08274.multivariateMixedPoissonLaw_real_singleton`,
  `Papers.arxiv_2502_08274.hasLaw_multivariateMixedPoissonLaw_iff_probReal_eq`,
  `Papers.arxiv_2502_08274.hasLaw_multivariateMixedPoissonLaw_iff_probReal_eq_setIntegral`).
- Coupling, coordinate marginals, and Cox process:
  `Papers.arxiv_2502_08274.hasLaw_multivariateMixedPoissonLaw_of_hasCondDistrib`,
  `Papers.arxiv_2502_08274.integrable_multivariatePoissonRateKernel_iff`,
  `Papers.arxiv_2502_08274.integral_multivariatePoissonRateKernel`,
  `Papers.arxiv_2502_08274.hasCondDistrib_eval_of_hasCondDistrib_mv`,
  `Papers.arxiv_2502_08274.exists_mv_cox_hasCondDistrib_family`.
- Diagonal normal mixture (`Papers.arxiv_2502_08274.multivariateNormalDiagMixture`,
  `Papers.arxiv_2502_08274.charFun_multivariateNormalDiagMixture`,
  `Papers.arxiv_2502_08274.charFun_multivariateNormalDiagMixture_map`).
- Pairwise covariance & errata (`Papers.arxiv_2502_08274.condExp_mul_sub_eq_zero_of_ne`,
  `Papers.arxiv_2502_08274.integral_mul_sub_eq_zero_of_ne`,
  `Papers.arxiv_2502_08274.condExp_sq_sub_eq`, `Papers.arxiv_2502_08274.integral_sq_sub_eq`,
  `Papers.arxiv_2502_08274.errata_mv_cov_diagonal_counterexample`,
  `Papers.arxiv_2502_08274.errata_mv_cov_cross_term_counterexample`).

## Source correspondence

Source: `MomSeqLimit.tex` (`arXiv:2502.08274v1`).
Definition 2 (`\label{MOMSEQdef2}`, lines 374–383), pairwise covariance (lines 386–392), and
diagonal normal variance mixture $\mathcal{N}(0, \mathrm{diag}(X))$ (lines 413–414).

## Formalization Notes

In `MomSeqLimit.tex` (`arXiv:2502.08274v1`, lines 389–391):
1. $\mathbb{E}(W_j W_k \mid \mathbf{X}) = 0$ and $\mathbb{E}(W_j W_k) = 0$ omit $j \neq k$; at
   $j = k$ the variance is $\rho_j X_j$ and $\rho_j \mathbb{E}(X_j)$ (`condExp_sq_sub_eq`,
   `integral_sq_sub_eq`, `errata_mv_cov_diagonal_counterexample`).
2. The displayed expansion prints $\rho_j \rho_k X_j X_j$ instead of $\rho_j \rho_k X_j X_k$
   (`errata_mv_cov_cross_term_counterexample`).
-/

public section

noncomputable section

open Complex Filter Finset Function Matrix MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal MeasureTheory NNReal Nat ProbabilityTheory RealInnerProductSpace

namespace Papers.arxiv_2502_08274

/-! ### Multivariate Poisson rate Markov kernel and Definition 2 -/

/-- Measurability of the product Poisson kernel `x ↦ Measure.pi (fun j ↦ Po(ρ j * (x j)_+))`. -/
theorem measurable_multivariatePoissonRateKernel {m : ℕ} (ρ : Fin m → ℝ≥0) :
    Measurable fun x : Fin m → ℝ ↦
      Measure.pi fun j : Fin m ↦ poissonMeasure (ρ j * Real.toNNReal (x j)) := by
  rw [Measure.measurable_measure]
  intro s _
  have hdisj : Pairwise (Disjoint on fun ℓ : s ↦ ({ℓ.1} : Set (Fin m → ℕ))) :=
    fun a b hab ↦ Set.disjoint_singleton.mpr (Subtype.coe_injective.ne hab)
  have hmeas_fun : (fun x : Fin m → ℝ ↦
      (Measure.pi fun j : Fin m ↦ poissonMeasure (ρ j * Real.toNNReal (x j))) s) =
      fun x ↦ ∑' ℓ : s, ∏ j : Fin m, poissonMeasure (ρ j * Real.toNNReal (x j)) {ℓ.1 j} := by
    ext x
    conv_lhs => rw [show s = ⋃ ℓ : s, ({ℓ.1} : Set (Fin m → ℕ)) by ext ℓ; simp]
    rw [measure_iUnion hdisj fun ℓ ↦ measurableSet_singleton ℓ.1]
    exact tsum_congr fun ℓ ↦ Measure.pi_singleton _ ℓ.1
  rw [hmeas_fun]
  refine Measurable.tsum fun ℓ ↦ Finset.measurable_prod Finset.univ fun j _ ↦ ?_
  exact (Measure.measurable_coe (measurableSet_singleton (ℓ.1 j))).comp
    (TauCeti.Probability.measurable_poissonMeasure.comp
      ((measurable_const.mul measurable_real_toNNReal).comp (measurable_pi_apply j)))

/-- Multivariate Poisson rate Markov kernel mapping `x : Fin m → ℝ` to the product of independent
Poisson measures `Measure.pi fun j ↦ poissonMeasure (ρ j * Real.toNNReal (x j))`. -/
def multivariatePoissonRateKernel {m : ℕ} (ρ : Fin m → ℝ≥0) :
    Kernel (Fin m → ℝ) (Fin m → ℕ) where
  toFun x := Measure.pi fun j : Fin m ↦ poissonMeasure (ρ j * Real.toNNReal (x j))
  measurable' := measurable_multivariatePoissonRateKernel ρ

/-- Unfolding identity for `Papers.arxiv_2502_08274.multivariatePoissonRateKernel`. -/
theorem multivariatePoissonRateKernel_def {m : ℕ} (ρ : Fin m → ℝ≥0) :
    multivariatePoissonRateKernel ρ =
      ⟨fun x ↦ Measure.pi fun j : Fin m ↦ poissonMeasure (ρ j * Real.toNNReal (x j)),
        measurable_multivariatePoissonRateKernel ρ⟩ := by rfl

/-- Pointwise evaluation of `Papers.arxiv_2502_08274.multivariatePoissonRateKernel`. -/
@[simp, grind =]
theorem multivariatePoissonRateKernel_apply {m : ℕ} (ρ : Fin m → ℝ≥0) (x : Fin m → ℝ) :
    multivariatePoissonRateKernel ρ x =
      Measure.pi fun j : Fin m ↦ poissonMeasure (ρ j * Real.toNNReal (x j)) := by rfl

/-- `multivariatePoissonRateKernel ρ` is a Markov kernel. -/
instance instIsMarkovKernelMultivariatePoissonRateKernel {m : ℕ} (ρ : Fin m → ℝ≥0) :
    IsMarkovKernel (multivariatePoissonRateKernel ρ) where
  isProbabilityMeasure x := by rw [multivariatePoissonRateKernel_apply]; infer_instance

/-- At scale `0`, `multivariatePoissonRateKernel 0` is `Kernel.const _ (Measure.dirac 0)`. -/
@[simp]
theorem multivariatePoissonRateKernel_zero {m : ℕ} :
    multivariatePoissonRateKernel (0 : Fin m → ℝ≥0) =
      Kernel.const (Fin m → ℝ) (Measure.dirac 0) := by
  ext x s _
  rw [Kernel.const_apply, multivariatePoissonRateKernel_apply]
  suffices h : (Measure.pi fun j : Fin m ↦ poissonMeasure ((0 : Fin m → ℝ≥0) j *
      Real.toNNReal (x j))) = Measure.dirac (0 : Fin m → ℕ) by rw [h]
  refine Measure.ext_of_singleton fun ℓ ↦ ?_
  rw [Measure.pi_singleton, Measure.dirac_apply' _ (measurableSet_singleton _)]
  simp only [Pi.zero_apply, zero_mul, TauCeti.Probability.poissonMeasure_zero]
  by_cases h0 : ℓ = 0
  · subst h0; simp
  · obtain ⟨j, hj⟩ := Function.ne_iff.mp h0
    have hj' : ℓ j ≠ 0 := by simpa using hj
    have hj0 : Measure.dirac (0 : ℕ) {ℓ j} = 0 := by
      rw [Measure.dirac_apply' _ (measurableSet_singleton _),
        Set.indicator_of_notMem (by simp [Ne.symm hj'])]
    rw [Finset.prod_eq_zero (Finset.mem_univ j) hj0,
      Set.indicator_of_notMem (by simp [Ne.symm h0])]

/-- Marginal multivariate mixed Poisson law `μX.bind (multivariatePoissonRateKernel ρ)`. -/
def multivariateMixedPoissonLaw {m : ℕ} (ρ : Fin m → ℝ≥0) (μX : Measure (Fin m → ℝ)) :
    Measure (Fin m → ℕ) :=
  μX.bind (multivariatePoissonRateKernel ρ)

/-- Unfolding identity for `Papers.arxiv_2502_08274.multivariateMixedPoissonLaw`. -/
theorem multivariateMixedPoissonLaw_def {m : ℕ} (ρ : Fin m → ℝ≥0) (μX : Measure (Fin m → ℝ)) :
    multivariateMixedPoissonLaw ρ μX = μX.bind (multivariatePoissonRateKernel ρ) := by rfl

/-- `multivariateMixedPoissonLaw ρ μX` is finite whenever `μX` is finite. -/
instance instIsFiniteMeasureMultivariateMixedPoissonLaw {m : ℕ} (ρ : Fin m → ℝ≥0)
    (μX : Measure (Fin m → ℝ)) [IsFiniteMeasure μX] :
    IsFiniteMeasure (multivariateMixedPoissonLaw ρ μX) := by
  rw [multivariateMixedPoissonLaw_def]; infer_instance

/-- `multivariateMixedPoissonLaw ρ μX` is a probability measure when `μX` is one. -/
instance instIsProbabilityMeasureMultivariateMixedPoissonLaw {m : ℕ} (ρ : Fin m → ℝ≥0)
    (μX : Measure (Fin m → ℝ)) [IsProbabilityMeasure μX] :
    IsProbabilityMeasure (multivariateMixedPoissonLaw ρ μX) := by
  rw [multivariateMixedPoissonLaw_def]; infer_instance

/-- At zero scale vector `0`, `multivariateMixedPoissonLaw 0 μX` is `Measure.dirac 0`. -/
@[simp]
theorem multivariateMixedPoissonLaw_zero_left {m : ℕ} (μX : Measure (Fin m → ℝ))
    [IsProbabilityMeasure μX] :
    multivariateMixedPoissonLaw (0 : Fin m → ℝ≥0) μX = Measure.dirac 0 := by
  rw [multivariateMixedPoissonLaw_def, multivariatePoissonRateKernel_zero]; simp

/-- Mixing against `Measure.dirac x` yields the product Poisson law at `ρ * Real.toNNReal x`. -/
theorem multivariateMixedPoissonLaw_dirac {m : ℕ} (ρ : Fin m → ℝ≥0) (x : Fin m → ℝ) :
    multivariateMixedPoissonLaw ρ (Measure.dirac x) =
      Measure.pi fun j : Fin m ↦ poissonMeasure (ρ j * Real.toNNReal (x j)) := by
  rw [multivariateMixedPoissonLaw_def,
    Measure.dirac_bind (multivariatePoissonRateKernel ρ).measurable,
    multivariatePoissonRateKernel_apply]

/-! ### Joint probability mass function characterization (Definition 2) -/

/-- Joint singleton probability mass of `multivariateMixedPoissonLaw ρ μX` at `ℓ : Fin m → ℕ`. -/
theorem multivariateMixedPoissonLaw_real_singleton {m : ℕ} (ρ : Fin m → ℝ≥0)
    (μX : Measure (Fin m → ℝ)) (ℓ : Fin m → ℕ) :
    (multivariateMixedPoissonLaw ρ μX).real {ℓ} =
      (∏ j : Fin m, (ρ j : ℝ) ^ ℓ j / ((ℓ j)! : ℝ)) *
        ∫ x : Fin m → ℝ, (∏ j : Fin m, (Real.toNNReal (x j) : ℝ) ^ ℓ j) *
          Real.exp (-∑ j : Fin m, (ρ j : ℝ) * (Real.toNNReal (x j) : ℝ)) ∂μX := by
  let C : ℝ := ∏ j : Fin m, (ρ j : ℝ) ^ ℓ j / ((ℓ j)! : ℝ)
  have h_integrand : ∀ x : Fin m → ℝ, (multivariatePoissonRateKernel ρ x) {ℓ} =
      ENNReal.ofReal (C * ((∏ j : Fin m, (Real.toNNReal (x j) : ℝ) ^ ℓ j) *
        Real.exp (-∑ j : Fin m, (ρ j : ℝ) * (Real.toNNReal (x j) : ℝ)))) := fun x ↦ by
    rw [multivariatePoissonRateKernel_apply, Measure.pi_singleton]
    have hprod : (∏ j : Fin m, poissonMeasure (ρ j * Real.toNNReal (x j)) {ℓ j}) =
        ∏ j : Fin m, ENNReal.ofReal (Real.exp (-((ρ j * Real.toNNReal (x j) : ℝ≥0) : ℝ)) *
          ((ρ j * Real.toNNReal (x j) : ℝ≥0) : ℝ) ^ ℓ j / ((ℓ j)! : ℝ)) :=
      Finset.prod_congr rfl fun j _ ↦ poissonMeasure_singleton _ _
    rw [hprod, ← ENNReal.ofReal_prod_of_nonneg (fun j _ ↦ by positivity)]
    congr 1
    have h1 : (∏ j : Fin m, Real.exp (-((ρ j * Real.toNNReal (x j) : ℝ≥0) : ℝ)) *
        ((ρ j * Real.toNNReal (x j) : ℝ≥0) : ℝ) ^ ℓ j / ((ℓ j)! : ℝ)) =
        (∏ j : Fin m, Real.exp (-((ρ j : ℝ) * (Real.toNNReal (x j) : ℝ)))) *
          (∏ j : Fin m, ((ρ j : ℝ) ^ ℓ j / ((ℓ j)! : ℝ)) * (Real.toNNReal (x j) : ℝ) ^ ℓ j) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      simp only [NNReal.coe_mul, mul_pow]; ring
    rw [h1, ← Real.exp_sum, ← Finset.sum_neg_distrib, Finset.prod_mul_distrib]
    dsimp only [C]; ring
  rw [measureReal_def, multivariateMixedPoissonLaw_def, Measure.bind_apply
    (measurableSet_singleton ℓ) (multivariatePoissonRateKernel ρ).measurable.aemeasurable]
  simp_rw [h_integrand]
  have hsm : AEStronglyMeasurable
      (fun x : Fin m → ℝ ↦ C * ((∏ j, (Real.toNNReal (x j) : ℝ) ^ ℓ j) *
        Real.exp (-∑ j, (ρ j : ℝ) * (Real.toNNReal (x j) : ℝ)))) μX :=
    Measurable.stronglyMeasurable (by fun_prop) |>.aestronglyMeasurable
  have hnn : 0 ≤ᵐ[μX] fun x : Fin m → ℝ ↦ C * ((∏ j, (Real.toNNReal (x j) : ℝ) ^ ℓ j) *
      Real.exp (-∑ j, (ρ j : ℝ) * (Real.toNNReal (x j) : ℝ))) := ae_of_all _ fun x ↦
    mul_nonneg (Finset.prod_nonneg fun _ _ ↦ by positivity)
      (mul_nonneg (Finset.prod_nonneg fun _ _ ↦ pow_nonneg (NNReal.coe_nonneg _) _)
        (exp_nonneg _))
  rw [← integral_eq_lintegral_of_nonneg_ae hnn hsm, integral_const_mul]

/-- Joint singleton probability mass when `∀ j, 0 ≤ ρ j` and `μX` is supported on `[0, ∞)^m`. -/
theorem multivariateMixedPoissonLaw_real_singleton_of_ae_nonneg {m : ℕ} {ρ : Fin m → ℝ}
    (hρ : ∀ j, 0 ≤ ρ j) {μX : Measure (Fin m → ℝ)}
    (hμX : ∀ j, 0 ≤ᵐ[μX] fun x : Fin m → ℝ ↦ x j) (ℓ : Fin m → ℕ) :
    (multivariateMixedPoissonLaw (fun j ↦ (ρ j).toNNReal) μX).real {ℓ} =
      (∏ j : Fin m, ρ j ^ ℓ j / ((ℓ j)! : ℝ)) *
        ∫ x : Fin m → ℝ, (∏ j : Fin m, x j ^ ℓ j) * Real.exp (-∑ j : Fin m, ρ j * x j) ∂μX := by
  rw [multivariateMixedPoissonLaw_real_singleton,
    Finset.prod_congr rfl fun j _ ↦ by rw [Real.coe_toNNReal (ρ j) (hρ j)]]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [ae_all_iff.mpr hμX] with x hx
  rw [Finset.prod_congr rfl fun j _ ↦ congrArg (· ^ ℓ j) (Real.coe_toNNReal (x j) (hx j)),
    Finset.sum_congr rfl fun j _ ↦
      congrArg₂ (· * ·) (Real.coe_toNNReal (ρ j) (hρ j)) (Real.coe_toNNReal (x j) (hx j))]

/-- Representation of the multivariate mixed Poisson probability mass at `ℓ` both as a set
integral over `[0, ∞)^m` against `P.map X` and as an expectation on `Ω`. -/
theorem multivariateMixedPoissonLaw_real_singleton_eq_setIntegral {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {m : ℕ} {X : Ω → Fin m → ℝ}
    (hX : AEMeasurable X P) (hX_nn : ∀ j, 0 ≤ᵐ[P] fun ω ↦ X ω j) {ρ : Fin m → ℝ}
    (hρ : ∀ j, 0 ≤ ρ j) (ℓ : Fin m → ℕ) :
    (multivariateMixedPoissonLaw (fun j ↦ (ρ j).toNNReal) (P.map X)).real {ℓ} =
      (∏ j : Fin m, ρ j ^ ℓ j / ((ℓ j)! : ℝ)) *
        ∫ x in Set.pi Set.univ fun _ : Fin m ↦ Set.Ici (0 : ℝ),
          (∏ j : Fin m, x j ^ ℓ j) * Real.exp (-∑ j : Fin m, ρ j * x j) ∂(P.map X) ∧
      (∏ j : Fin m, ρ j ^ ℓ j / ((ℓ j)! : ℝ)) *
        ∫ x in Set.pi Set.univ fun _ : Fin m ↦ Set.Ici (0 : ℝ),
          (∏ j : Fin m, x j ^ ℓ j) * Real.exp (-∑ j : Fin m, ρ j * x j) ∂(P.map X) =
      (∏ j : Fin m, ρ j ^ ℓ j / ((ℓ j)! : ℝ)) *
        ∫ ω, (∏ j : Fin m, X ω j ^ ℓ j) * Real.exp (-∑ j : Fin m, ρ j * X ω j) ∂P := by
  let S_nn : Set (Fin m → ℝ) := Set.pi Set.univ fun _ ↦ Set.Ici (0 : ℝ)
  have hmap_mem : ∀ᵐ x ∂(P.map X), x ∈ S_nn :=
    (ae_map_iff hX (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ici)).mpr
      ((ae_all_iff.mpr hX_nn).mono fun _ hω j _ ↦ hω j)
  have hrestrict : (P.map X).restrict S_nn = P.map X :=
    Measure.restrict_eq_self_of_ae_mem hmap_mem
  refine ⟨?_, ?_⟩
  · rw [hrestrict]
    exact multivariateMixedPoissonLaw_real_singleton_of_ae_nonneg hρ
      (fun j ↦ hmap_mem.mono fun _ hx ↦ hx j trivial) ℓ
  · rw [hrestrict, integral_map hX (by fun_prop)]

/-- Joint PMF characterization of the multivariate mixed Poisson distribution. -/
theorem hasLaw_multivariateMixedPoissonLaw_iff_probReal_eq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {m : ℕ} {X : Ω → Fin m → ℝ}
    (hX : AEMeasurable X P) (hX_nn : ∀ j, 0 ≤ᵐ[P] fun ω ↦ X ω j) {Y : Ω → Fin m → ℕ}
    (hY : AEMeasurable Y P) {ρ : Fin m → ℝ} (hρ : ∀ j, 0 ≤ ρ j) :
    HasLaw Y (multivariateMixedPoissonLaw (fun j ↦ (ρ j).toNNReal) (P.map X)) P ↔
      ∀ ℓ : Fin m → ℕ, P.real {ω | Y ω = ℓ} =
        (∏ j : Fin m, ρ j ^ ℓ j / ((ℓ j)! : ℝ)) *
          ∫ ω, (∏ j : Fin m, X ω j ^ ℓ j) * Real.exp (-∑ j : Fin m, ρ j * X ω j) ∂P := by
  let _ : IsFiniteMeasure (P.map X) := Measure.isFiniteMeasure_map P X
  let _ : IsFiniteMeasure (P.map Y) := Measure.isFiniteMeasure_map P Y
  have hrhs (ℓ : Fin m → ℕ) :=
    (multivariateMixedPoissonLaw_real_singleton_eq_setIntegral hX hX_nn hρ ℓ).1.trans
      (multivariateMixedPoissonLaw_real_singleton_eq_setIntegral hX hX_nn hρ ℓ).2
  have hlhs (ℓ : Fin m → ℕ) : (P.map Y).real {ℓ} = P.real {ω | Y ω = ℓ} := by
    rw [measureReal_def, Measure.map_apply_of_aemeasurable hY (measurableSet_singleton ℓ),
      ← measureReal_def]; rfl
  refine ⟨fun hLaw ℓ ↦ ?_, fun hpmf ↦ ⟨hY, Measure.ext_of_singleton fun ℓ ↦ ?_⟩⟩
  · rw [← hlhs ℓ, hLaw.map_eq, hrhs ℓ]
  · rw [← ENNReal.ofReal_toReal (measure_ne_top (P.map Y) {ℓ}), ← ENNReal.ofReal_toReal
      (measure_ne_top (multivariateMixedPoissonLaw (fun j ↦ (ρ j).toNNReal) (P.map X)) {ℓ})]
    exact congrArg ENNReal.ofReal ((hlhs ℓ).trans ((hpmf ℓ).trans (hrhs ℓ).symm))

/-- Set-integral form of `hasLaw_multivariateMixedPoissonLaw_iff_probReal_eq` over `[0, ∞)^m`. -/
theorem hasLaw_multivariateMixedPoissonLaw_iff_probReal_eq_setIntegral {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P] {m : ℕ} {X : Ω → Fin m → ℝ}
    (hX : AEMeasurable X P) (hX_nn : ∀ j, 0 ≤ᵐ[P] fun ω ↦ X ω j) {Y : Ω → Fin m → ℕ}
    (hY : AEMeasurable Y P) {ρ : Fin m → ℝ} (hρ : ∀ j, 0 ≤ ρ j) :
    HasLaw Y (multivariateMixedPoissonLaw (fun j ↦ (ρ j).toNNReal) (P.map X)) P ↔
      ∀ ℓ : Fin m → ℕ, P.real {ω | Y ω = ℓ} =
        (∏ j : Fin m, ρ j ^ ℓ j / ((ℓ j)! : ℝ)) *
          ∫ x in Set.pi Set.univ fun _ : Fin m ↦ Set.Ici (0 : ℝ),
            (∏ j : Fin m, x j ^ ℓ j) * Real.exp (-∑ j : Fin m, ρ j * x j) ∂(P.map X) := by
  rw [hasLaw_multivariateMixedPoissonLaw_iff_probReal_eq hX hX_nn hY hρ]
  exact forall_congr' fun ℓ ↦ by
    rw [← (multivariateMixedPoissonLaw_real_singleton_eq_setIntegral hX hX_nn hρ ℓ).2]

/-! ### Conditional coupling, coordinate marginals, and multivariate Cox process -/

/-- Under `HasCondDistrib Y X (multivariatePoissonRateKernel ρ) P`, the marginal law of `Y`
is `multivariateMixedPoissonLaw ρ (P.map X)`. -/
theorem hasLaw_multivariateMixedPoissonLaw_of_hasCondDistrib {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {m : ℕ} {X : Ω → Fin m → ℝ} {Y : Ω → Fin m → ℕ}
    {ρ : Fin m → ℝ≥0} (h : HasCondDistrib Y X (multivariatePoissonRateKernel ρ) P) :
    HasLaw Y (multivariateMixedPoissonLaw ρ (P.map X)) P := by
  let _ : IsFiniteMeasure (P.map X) := Measure.isFiniteMeasure_map P X
  refine ⟨h.aemeasurable_snd, ?_⟩
  rw [← Measure.snd_map_prodMk₀ h.aemeasurable_fst h.aemeasurable_snd, h.map_eq,
    Measure.snd_compProd, multivariateMixedPoissonLaw_def]

/-- Integrability criterion for measurable observables `f (X ω, Y ω)` under
`HasCondDistrib Y X (multivariatePoissonRateKernel ρ) P`. -/
theorem integrable_multivariatePoissonRateKernel_iff {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {m : ℕ} {X : Ω → Fin m → ℝ} {Y : Ω → Fin m → ℕ}
    {ρ : Fin m → ℝ≥0} (h : HasCondDistrib Y X (multivariatePoissonRateKernel ρ) P)
    {f : (Fin m → ℝ) × (Fin m → ℕ) → ℝ} (hf_meas : Measurable f) :
    Integrable (fun ω ↦ f (X ω, Y ω)) P ↔
      (∀ᵐ x ∂P.map X, Integrable (fun ℓ ↦ f (x, ℓ))
        (multivariatePoissonRateKernel ρ x)) ∧
        Integrable (fun ω ↦
          ∫ ℓ, ‖f (X ω, ℓ)‖ ∂multivariatePoissonRateKernel ρ (X ω)) P := by
  let _ : IsFiniteMeasure (P.map X) := Measure.isFiniteMeasure_map P X
  have hsm_norm : StronglyMeasurable
      (fun x : Fin m → ℝ ↦
        ∫ ℓ : Fin m → ℕ, ‖f (x, ℓ)‖ ∂(multivariatePoissonRateKernel ρ x)) :=
    hf_meas.stronglyMeasurable.norm.integral_kernel_prod_right'
  change Integrable (f ∘ fun ω ↦ (X ω, Y ω)) P ↔ _
  rw [← integrable_map_measure hf_meas.aestronglyMeasurable h.aemeasurable, h.map_eq,
    Measure.integrable_compProd_iff hf_meas.aestronglyMeasurable]
  exact and_congr Iff.rfl
    (integrable_map_measure hsm_norm.aestronglyMeasurable h.aemeasurable_fst)

/-- Iterated integral over `P.map X` under
`HasCondDistrib Y X (multivariatePoissonRateKernel ρ) P`. -/
theorem integral_multivariatePoissonRateKernel_map {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {m : ℕ} {X : Ω → Fin m → ℝ} {Y : Ω → Fin m → ℕ}
    {ρ : Fin m → ℝ≥0} (h : HasCondDistrib Y X (multivariatePoissonRateKernel ρ) P)
    {f : (Fin m → ℝ) × (Fin m → ℕ) → ℝ} (hf_meas : Measurable f)
    (hf : Integrable (fun ω ↦ f (X ω, Y ω)) P) :
    ∫ ω, f (X ω, Y ω) ∂P =
      ∫ x, (∫ ℓ, f (x, ℓ) ∂multivariatePoissonRateKernel ρ x) ∂(P.map X) := by
  let _ : IsFiniteMeasure (P.map X) := Measure.isFiniteMeasure_map P X
  have hf_comp : Integrable f ((P.map X) ⊗ₘ multivariatePoissonRateKernel ρ) :=
    h.map_eq ▸ (integrable_map_measure hf_meas.aestronglyMeasurable h.aemeasurable).mpr hf
  rw [← integral_map h.aemeasurable hf_meas.aestronglyMeasurable]
  change ∫ z, f z ∂(P.map fun ω ↦ (X ω, Y ω)) = _
  rw [h.map_eq, Measure.integral_compProd hf_comp]

/-- Sample-space iterated integral under
`HasCondDistrib Y X (multivariatePoissonRateKernel ρ) P`. -/
theorem integral_multivariatePoissonRateKernel {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {m : ℕ} {X : Ω → Fin m → ℝ} {Y : Ω → Fin m → ℕ}
    {ρ : Fin m → ℝ≥0} (h : HasCondDistrib Y X (multivariatePoissonRateKernel ρ) P)
    {f : (Fin m → ℝ) × (Fin m → ℕ) → ℝ} (hf_meas : Measurable f)
    (hf : Integrable (fun ω ↦ f (X ω, Y ω)) P) :
    ∫ ω, f (X ω, Y ω) ∂P =
      ∫ ω, (∫ ℓ, f (X ω, ℓ) ∂multivariatePoissonRateKernel ρ (X ω)) ∂P := by
  rw [integral_multivariatePoissonRateKernel_map h hf_meas hf]
  exact integral_map h.aemeasurable_fst
    hf_meas.stronglyMeasurable.integral_kernel_prod_right'.aestronglyMeasurable

/-- Coordinate projection: for every `j : Fin m`, `Y · j` given `X · j` has conditional
distribution `poissonRateKernel (ρ j)` under `P`. -/
theorem hasCondDistrib_eval_of_hasCondDistrib_mv {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {m : ℕ} {X : Ω → Fin m → ℝ} {Y : Ω → Fin m → ℕ}
    {ρ : Fin m → ℝ≥0} (h : HasCondDistrib Y X (multivariatePoissonRateKernel ρ) P)
    (j : Fin m) :
    HasCondDistrib (fun ω ↦ Y ω j) (fun ω ↦ X ω j) (poissonRateKernel (ρ j)) P := by
  refine ⟨((measurable_pi_apply j).comp_aemeasurable h.aemeasurable_fst).prodMk
    ((measurable_pi_apply j).comp_aemeasurable h.aemeasurable_snd), ?_⟩
  let πj : (Fin m → ℝ) × (Fin m → ℕ) → ℝ × ℕ := fun p ↦ (p.1 j, p.2 j)
  have hπj : Measurable πj :=
    ((measurable_pi_apply j).comp measurable_fst).prodMk
      ((measurable_pi_apply j).comp measurable_snd)
  have hmap_pair : P.map (fun ω ↦ (X ω j, Y ω j)) = (P.map fun ω ↦ (X ω, Y ω)).map πj := by
    simpa only [Function.comp_def, πj] using
      (AEMeasurable.map_map_of_aemeasurable hπj.aemeasurable h.aemeasurable).symm
  have hmap_X : P.map (fun ω ↦ X ω j) = (P.map X).map (Function.eval j) := by
    simpa only [Function.comp_def, Function.eval] using
      (AEMeasurable.map_map_of_aemeasurable (measurable_pi_apply j).aemeasurable
        h.aemeasurable_fst).symm
  rw [hmap_pair, h.map_eq, hmap_X]
  let _ : IsFiniteMeasure (P.map X) := Measure.isFiniteMeasure_map P X
  let _ : IsFiniteMeasure ((P.map X).map (Function.eval j)) :=
    Measure.isFiniteMeasure_map (P.map X) (Function.eval j)
  ext s hs
  rw [Measure.map_apply hπj hs, Measure.compProd_apply (hπj hs), Measure.compProd_apply hs,
    lintegral_map (Kernel.measurable_kernel_prodMk_left hs) (measurable_pi_apply j)]
  refine lintegral_congr fun x ↦ ?_
  have hpre : Prod.mk x ⁻¹' (πj ⁻¹' s) = Function.eval j ⁻¹' (Prod.mk (x j) ⁻¹' s) := rfl
  rw [hpre, multivariatePoissonRateKernel_apply, poissonRateKernel_apply,
    ← Measure.map_apply (measurable_pi_apply j) (hs.preimage measurable_prodMk_left),
    (measurePreserving_eval (fun i ↦ poissonMeasure (ρ i * Real.toNNReal (x i))) j).map_eq]

private lemma canonical_exp1_ae_pos_and_tendsto' :
    let P_E := Measure.infinitePi fun _ : ℕ ↦ expMeasure (1 : ℝ)
    ∀ᵐ w ∂P_E, (∀ k, 0 < w k) ∧ Tendsto (fun k ↦ ∑ i ∈ Finset.range k, w i) atTop atTop := by
  intro P_E
  let _ : IsProbabilityMeasure (expMeasure (1 : ℝ)) := isProbabilityMeasure_expMeasure one_pos
  let S_arr : ℕ → (ℕ → ℝ) → ℝ := fun k w ↦ ∑ i ∈ Finset.range k, w i
  have hind_E : iIndepFun (fun k (w : ℕ → ℝ) ↦ S_arr (k + 1) w - S_arr k w) P_E := by
    simpa [S_arr, Finset.sum_range_succ] using
      iIndepFun_infinitePi (P := fun _ : ℕ ↦ expMeasure (1 : ℝ)) (X := fun _ x ↦ x)
        fun _ ↦ measurable_id
  have hstep := ae_tendsto_arrival_atTop_of_exp (P := P_E) (T_arr := S_arr) one_pos
    (fun _ ↦ Finset.sum_range_zero _) hind_E fun k ↦ by
      simpa [S_arr, Finset.sum_range_succ] using
        (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ expMeasure (1 : ℝ)) k).hasLaw
  exact hstep.mono fun w ⟨hpos, htop⟩ ↦
    ⟨fun k ↦ by simpa [S_arr, Finset.sum_range_succ] using hpos k, htop⟩

private lemma exp1_count_cell_eq_poissonMeasure' {r : ℝ≥0} (n : ℕ) :
    (Measure.infinitePi fun _ : ℕ ↦ expMeasure (1 : ℝ))
        {w : ℕ → ℝ | (∀ k, 0 < w k) ∧ (∑ i ∈ Finset.range n, w i) ≤ (r : ℝ) ∧
          (r : ℝ) < ∑ i ∈ Finset.range (n + 1), w i} =
      poissonMeasure r {n} := by
  let _ : IsProbabilityMeasure (expMeasure (1 : ℝ)) := isProbabilityMeasure_expMeasure one_pos
  let P_E := Measure.infinitePi fun _ : ℕ ↦ expMeasure (1 : ℝ)
  by_cases hr : r = 0
  · subst hr
    have hae_pos : ∀ᵐ w ∂P_E, ∀ k, 0 < w k := ae_all_iff.mpr fun k ↦
      TauCeti.Probability.ae_pos_of_hasLaw_expMeasure
        (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ expMeasure (1 : ℝ)) k).hasLaw
    cases n with
    | zero =>
        have h_ae : {w : ℕ → ℝ | (∀ k, 0 < w k) ∧ (∑ i ∈ Finset.range 0, w i) ≤ (0 : ℝ) ∧
            (0 : ℝ) < ∑ i ∈ Finset.range 1, w i} =ᵐ[P_E] Set.univ :=
          hae_pos.mono fun w hpos ↦ by simp [hpos]
        rw [NNReal.coe_zero, measure_congr h_ae, measure_univ,
          TauCeti.Probability.poissonMeasure_zero,
          Measure.dirac_apply' _ (measurableSet_singleton 0)]
        simp
    | succ k =>
        have h_empty : {w : ℕ → ℝ | (∀ i, 0 < w i) ∧
            (∑ i ∈ Finset.range (k + 1), w i) ≤ (0 : ℝ) ∧
            (0 : ℝ) < ∑ i ∈ Finset.range (k + 2), w i} = ∅ := by
          ext w
          simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
          intro hpos hle _
          have hpos_sum : 0 < ∑ i ∈ Finset.range (k + 1), w i := by
            rw [Finset.sum_range_succ']
            linarith [hpos 0, Finset.sum_nonneg (s := Finset.range k) fun i _ ↦ (hpos (i + 1)).le]
          linarith
        rw [NNReal.coe_zero, h_empty, measure_empty, TauCeti.Probability.poissonMeasure_zero,
          Measure.dirac_apply' _ (measurableSet_singleton (k + 1))]; simp
  · simpa only [one_mul, poissonMeasure_singleton] using
      canonical_poisson_count_prob one_pos (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hr)) n

/-- **Universal simultaneous multivariate Cox-process coupling**: for any `m : ℕ` and probability
measure `μX` on `Fin m → ℝ` supported on `[0, ∞)^m`, there exists a probability space `(Ω, P)`
carrying `X` of law `μX` and a family `Y : (Fin m → ℝ) → Ω → Fin m → ℕ` such that
`HasCondDistrib (Y ρ) X (multivariatePoissonRateKernel fun j ↦ (ρ j).toNNReal) P` holds
simultaneously for all `ρ` with `∀ j, 0 ≤ ρ j`. -/
theorem exists_mv_cox_hasCondDistrib_family {m : ℕ} (μX : Measure (Fin m → ℝ))
    [IsProbabilityMeasure μX] (hμX : ∀ j, 0 ≤ᵐ[μX] fun x : Fin m → ℝ ↦ x j) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (X : Ω → Fin m → ℝ) (Y : (Fin m → ℝ) → Ω → Fin m → ℕ),
      Measurable X ∧ HasLaw X μX P ∧ (∀ j, 0 ≤ᵐ[P] fun ω ↦ X ω j) ∧
        ∀ ρ : Fin m → ℝ, (∀ j, 0 ≤ ρ j) →
          HasCondDistrib (Y ρ) X (multivariatePoissonRateKernel fun j ↦ (ρ j).toNNReal) P := by
  let _ : IsProbabilityMeasure (expMeasure (1 : ℝ)) := isProbabilityMeasure_expMeasure one_pos
  let P_E : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦ expMeasure (1 : ℝ)
  let P_E_mv : Measure (Fin m → ℕ → ℝ) := Measure.pi fun _ : Fin m ↦ P_E
  let Ω_mv := (Fin m → ℝ) × (Fin m → ℕ → ℝ)
  let P : Measure Ω_mv := μX.prod P_E_mv
  let X : Ω_mv → Fin m → ℝ := Prod.fst
  let Y : (Fin m → ℝ) → Ω_mv → Fin m → ℕ := fun ρ q j ↦
    mixedPoissonCount (fun r : Ω_mv ↦ Real.toNNReal (r.1 j)) (fun k r ↦ r.2 j k) (ρ j) q
  have hX_law : HasLaw X μX P := (measurePreserving_fst (μ := μX) (ν := P_E_mv)).hasLaw
  refine ⟨Ω_mv, inferInstance, P, inferInstance, X, Y, measurable_fst, hX_law,
    fun j ↦ Measure.quasiMeasurePreserving_fst.ae (hμX j), fun ρ hρ ↦ ?_⟩
  let S_arr : ℕ → (ℕ → ℝ) → ℝ := fun k w ↦ ∑ i ∈ Finset.range k, w i
  let C_cell : Fin m → ℕ → Set Ω_mv := fun j n ↦
    {q | (∀ k, 0 < q.2 j k) ∧ S_arr n (q.2 j) ≤ (Real.toNNReal (q.1 j) : ℝ) * ρ j ∧
      (Real.toNNReal (q.1 j) : ℝ) * ρ j < S_arr (n + 1) (q.2 j)}
  let A_cell : (Fin m → ℕ) → Set Ω_mv := fun ℓ ↦ ⋂ j : Fin m, C_cell j (ℓ j)
  have hS_m : ∀ j n, Measurable fun q : Ω_mv ↦ S_arr n (q.2 j) := fun j n ↦
    Finset.measurable_sum _ fun i _ ↦
      (measurable_pi_apply i).comp ((measurable_pi_apply j).comp measurable_snd)
  have hC_meas : ∀ j n, MeasurableSet (C_cell j n) := fun j n ↦ by
    have hpos_j : MeasurableSet {q : Ω_mv | ∀ k, 0 < q.2 j k} := by
      rw [show {q : Ω_mv | ∀ k, 0 < q.2 j k} = ⋂ k, {q : Ω_mv | 0 < q.2 j k} by ext; simp]
      exact MeasurableSet.iInter fun k ↦ measurableSet_lt measurable_const
        ((measurable_pi_apply k).comp ((measurable_pi_apply j).comp measurable_snd))
    have hrate_j : Measurable fun q : Ω_mv ↦ (Real.toNNReal (q.1 j) : ℝ) * ρ j :=
      (NNReal.continuous_coe.measurable.comp
        (measurable_real_toNNReal.comp ((measurable_pi_apply j).comp measurable_fst))).mul
        measurable_const
    exact hpos_j.inter ((measurableSet_le (hS_m j n) hrate_j).inter
      (measurableSet_lt hrate_j (hS_m j (n + 1))))
  have hA_meas : ∀ ℓ, MeasurableSet (A_cell ℓ) :=
    fun ℓ ↦ MeasurableSet.iInter fun j ↦ hC_meas j (ℓ j)
  have hC_disj : ∀ j, Pairwise (Disjoint on C_cell j) := fun j a b hab ↦
    Set.disjoint_left.mpr fun q ha hb ↦ by
      have hsm : StrictMono (fun k ↦ S_arr k (q.2 j)) := strictMono_nat_of_lt_succ fun k ↦ by
        simp only [S_arr, Finset.sum_range_succ]; linarith [ha.1 k]
      rcases lt_or_gt_of_ne hab with hlt | hlt
      · linarith [ha.2.2, hb.2.1, hsm.monotone (show a + 1 ≤ b by omega)]
      · linarith [hb.2.2, ha.2.1, hsm.monotone (show b + 1 ≤ a by omega)]
  let N_coord : Fin m → Ω_mv → ℕ := fun j q ↦ ⨆ n : ℕ, (C_cell j n).indicator (fun _ ↦ n) q
  let N_m : Ω_mv → Fin m → ℕ := fun q j ↦ N_coord j q
  have hNm_meas : Measurable N_m := measurable_pi_iff.mpr fun j ↦
    Measurable.iSup fun n ↦ measurable_const.indicator (hC_meas j n)
  have hNc_on_C : ∀ j n q, q ∈ C_cell j n → N_coord j q = n := fun j n q hq ↦ by
    have hu : ∀ k, q ∈ C_cell j k → k = n := fun k hk ↦ by
      by_contra hne; exact Set.disjoint_left.mp (hC_disj j hne) hk hq
    refine le_antisymm (ciSup_le fun k ↦ ?_) ?_
    · by_cases hk : q ∈ C_cell j k
      · rw [Set.indicator_of_mem hk, hu k hk]
      · rw [Set.indicator_of_notMem hk]; exact Nat.zero_le n
    · refine le_trans (by rw [Set.indicator_of_mem hq]) (le_ciSup ⟨n, ?_⟩ n)
      rintro _ ⟨k, rfl⟩
      by_cases hk : q ∈ C_cell j k
      · dsimp only; rw [Set.indicator_of_mem hk, hu k hk]
      · dsimp only; rw [Set.indicator_of_notMem hk]; exact Nat.zero_le n
  have hae_P : ∀ᵐ q ∂P, ∀ j : Fin m,
      (∀ k, 0 < q.2 j k) ∧ Tendsto (fun k ↦ S_arr k (q.2 j)) atTop atTop :=
    Measure.quasiMeasurePreserving_snd.ae (ae_all_iff.mpr fun j ↦
      (Measure.quasiMeasurePreserving_eval (fun _ : Fin m ↦ P_E) j).ae
        canonical_exp1_ae_pos_and_tendsto')
  have hY_in_A : ∀ᵐ q ∂P, Y ρ q = N_m q ∧ ∀ ℓ : Fin m → ℕ, (N_m q = ℓ ↔ q ∈ A_cell ℓ) := by
    filter_upwards [hae_P] with q hq
    have hcoord : ∀ j : Fin m, Y ρ q j = N_coord j q ∧ ∀ n, (N_coord j q = n ↔ q ∈ C_cell j n) :=
      fun j ↦ by
      obtain ⟨K, hK⟩ := (tendsto_atTop.mp (hq j).2 ((Real.toNNReal (q.1 j) : ℝ) * ρ j + 1))
        |>.exists_forall_of_atTop
      have hbdd : BddAbove {k : ℕ | S_arr k (q.2 j) ≤ (Real.toNNReal (q.1 j) : ℝ) * ρ j} :=
        ⟨K, fun k (hk : S_arr k (q.2 j) ≤ (Real.toNNReal (q.1 j) : ℝ) * ρ j) ↦ by
          by_contra! hgt; linarith [hK k hgt.le]⟩
      have h0_mem : 0 ∈ {k : ℕ | S_arr k (q.2 j) ≤ (Real.toNNReal (q.1 j) : ℝ) * ρ j} := by
        simp only [Set.mem_ofPred_eq, S_arr, Finset.sum_range_zero]
        exact mul_nonneg (NNReal.coe_nonneg _) (hρ j)
      set n0 := Y ρ q j
      have hn0 : n0 = sSup {k : ℕ | S_arr k (q.2 j) ≤ (Real.toNNReal (q.1 j) : ℝ) * ρ j} := by
        change mixedPoissonCount (fun r : Ω_mv ↦ Real.toNNReal (r.1 j))
          (fun k r ↦ r.2 j k) (ρ j) q = _; rw [mixedPoissonCount_apply, arrivalEpochCount_apply]
      have hq_n0 : q ∈ C_cell j n0 := ⟨(hq j).1, hn0 ▸ Nat.sSup_mem ⟨0, h0_mem⟩ hbdd, by
        by_contra! hle; rw [hn0] at hle; exact Nat.not_succ_le_self _ (le_csSup hbdd hle)⟩
      refine ⟨(hNc_on_C j n0 q hq_n0).symm, fun n ↦ ⟨fun hEq ↦ ?_, hNc_on_C j n q⟩⟩
      obtain rfl : n = n0 := (hNc_on_C j n0 q hq_n0).symm.trans hEq |>.symm; exact hq_n0
    refine ⟨funext fun j ↦ (hcoord j).1, fun ℓ ↦ ?_⟩
    simp only [funext_iff, N_m, A_cell, Set.mem_iInter]
    exact forall_congr' fun j ↦ (hcoord j).2 (ℓ j)
  have hpair_ae : (fun q : Ω_mv ↦ (X q, Y ρ q)) =ᵐ[P] fun q ↦ (q.1, N_m q) :=
    hY_in_A.mono fun q hq ↦ Prod.ext rfl hq.1
  have hpair_meas : Measurable (fun q : Ω_mv ↦ (q.1, N_m q)) := measurable_fst.prodMk hNm_meas
  refine ⟨hpair_meas.aemeasurable.congr hpair_ae.symm, ?_⟩
  rw [Measure.map_congr hpair_ae, hX_law.map_eq]
  ext B hB
  let B_slice : (Fin m → ℕ) → Set (Fin m → ℝ) := fun ℓ ↦ (fun x ↦ (x, ℓ)) ⁻¹' B
  have hB_slice_m : ∀ ℓ, MeasurableSet (B_slice ℓ) :=
    fun ℓ ↦ hB.preimage (measurable_id.prodMk measurable_const)
  have hB_disj : Pairwise
      (Disjoint on fun ℓ : Fin m → ℕ ↦ B_slice ℓ ×ˢ ({ℓ} : Set (Fin m → ℕ))) :=
    fun _ _ hne ↦ Set.disjoint_left.mpr fun ⟨_, _⟩ h1 h2 ↦
      hne ((Set.mem_singleton_iff.mp h1.2).symm.trans (Set.mem_singleton_iff.mp h2.2))
  have hrect_m : ∀ ℓ, MeasurableSet (B_slice ℓ ×ˢ ({ℓ} : Set (Fin m → ℕ))) :=
    fun ℓ ↦ (hB_slice_m ℓ).prod (measurableSet_singleton ℓ)
  conv_lhs => rw [show B = ⋃ ℓ : Fin m → ℕ, B_slice ℓ ×ˢ ({ℓ} : Set (Fin m → ℕ)) by
    ext ⟨x, ℓ⟩; simp [B_slice]]
  conv_rhs => rw [show B = ⋃ ℓ : Fin m → ℕ, B_slice ℓ ×ˢ ({ℓ} : Set (Fin m → ℕ)) by
    ext ⟨x, ℓ⟩; simp [B_slice]]
  rw [measure_iUnion hB_disj hrect_m, measure_iUnion hB_disj hrect_m]
  refine tsum_congr fun ℓ ↦ ?_
  rw [Measure.map_apply hpair_meas (hrect_m ℓ),
    Measure.compProd_apply_prod (hB_slice_m ℓ) (measurableSet_singleton ℓ)]
  have hpre_ae : (fun q : Ω_mv ↦ (q.1, N_m q)) ⁻¹' (B_slice ℓ ×ˢ ({ℓ} : Set (Fin m → ℕ))) =ᵐ[P]
      {q | q.1 ∈ B_slice ℓ ∧ q ∈ A_cell ℓ} := hY_in_A.mono fun q hq ↦ by
    simp only [Set.mem_preimage, Set.mem_prod, Set.mem_singleton_iff, hq.2 ℓ, Set.mem_ofPred_eq]
  have hset_m : MeasurableSet {q : Ω_mv | q.1 ∈ B_slice ℓ ∧ q ∈ A_cell ℓ} :=
    ((hB_slice_m ℓ).preimage measurable_fst).inter (hA_meas ℓ)
  rw [measure_congr hpre_ae]
  dsimp only [P]
  rw [Measure.prod_apply hset_m, ← lintegral_indicator (hB_slice_m ℓ)]
  refine lintegral_congr fun x ↦ ?_
  by_cases hx : x ∈ B_slice ℓ
  · rw [Set.indicator_of_mem hx, multivariatePoissonRateKernel_apply, Measure.pi_singleton]
    let D : Fin m → Set (ℕ → ℝ) := fun j ↦
      {w : ℕ → ℝ | (∀ k, 0 < w k) ∧ S_arr (ℓ j) w ≤ ((ρ j).toNNReal * Real.toNNReal (x j) : ℝ≥0) ∧
        ((ρ j).toNNReal * Real.toNNReal (x j) : ℝ≥0) < S_arr (ℓ j + 1) w}
    have hpre_x : Prod.mk x ⁻¹' {q : Ω_mv | q.1 ∈ B_slice ℓ ∧ q ∈ A_cell ℓ} = Set.univ.pi D := by
      ext w
      have hmem : ((x, w) ∈ {q : Ω_mv | q.1 ∈ B_slice ℓ ∧ q ∈ A_cell ℓ}) ↔
          x ∈ B_slice ℓ ∧ ∀ j : Fin m, (∀ k, 0 < w j k) ∧
            S_arr (ℓ j) (w j) ≤ (Real.toNNReal (x j) : ℝ) * ρ j ∧
            (Real.toNNReal (x j) : ℝ) * ρ j < S_arr (ℓ j + 1) (w j) := by
        simp only [A_cell, Set.mem_iInter]; rfl
      rw [Set.mem_preimage, hmem, Set.mem_pi]
      refine ⟨fun ⟨_, hw⟩ j _ ↦ ?_, fun hw ↦ ⟨hx, fun j ↦ ?_⟩⟩ <;>
        have hmul : (Real.toNNReal (x j) : ℝ) * ρ j =
            (((ρ j).toNNReal * Real.toNNReal (x j) : ℝ≥0) : ℝ) := by
          rw [NNReal.coe_mul, Real.coe_toNNReal (ρ j) (hρ j), mul_comm]
      · simpa only [D, hmul, Set.mem_ofPred_eq] using hw j
      · simpa only [D, hmul, Set.mem_ofPred_eq] using hw j (Set.mem_univ j)
    rw [hpre_x, Measure.pi_pi]
    exact Finset.prod_congr rfl fun j _ ↦ exp1_count_cell_eq_poissonMeasure' (ℓ j)
  · rw [Set.indicator_of_notMem hx, show Prod.mk x ⁻¹' {q : Ω_mv | q.1 ∈ B_slice ℓ ∧
        q ∈ A_cell ℓ} = ∅ from Set.ext fun _ ↦ ⟨fun hw ↦ hx hw.1, False.elim⟩, measure_empty]

/-! ### Multivariate normal diagonal variance mixture -/

private lemma measurable_diagonal_toNNReal {m : ℕ} :
    Measurable fun x : Fin m → ℝ ↦
      Matrix.diagonal (fun j : Fin m ↦ (Real.toNNReal (x j) : ℝ)) := by
  rw [Matrix.measurable_iff]; intro i j
  by_cases hij : i = j
  · subst hij
    rw [show (fun x : Fin m → ℝ ↦ Matrix.diagonal (fun k ↦ (Real.toNNReal (x k) : ℝ)) i i) =
        NNReal.toReal ∘ Real.toNNReal ∘ (fun x : Fin m → ℝ ↦ x i) by ext x; simp]
    exact NNReal.continuous_coe.measurable.comp
      (measurable_real_toNNReal.comp (measurable_pi_apply i))
  · simpa only [Matrix.diagonal_apply_ne _ hij] using measurable_const

private lemma measurable_multivariateGaussian_zero_diag {m : ℕ} :
    Measurable fun x : Fin m → ℝ ↦ multivariateGaussian (0 : EuclideanSpace ℝ (Fin m))
        (Matrix.diagonal fun j : Fin m ↦ (Real.toNNReal (x j) : ℝ)) :=
  measurable_multivariateGaussian.comp (measurable_const.prodMk measurable_diagonal_toNNReal)

private def multivariateNormalDiagKernel {m : ℕ} :
    Kernel (Fin m → ℝ) (EuclideanSpace ℝ (Fin m)) where
  toFun x := multivariateGaussian 0 (Matrix.diagonal fun j : Fin m ↦ (Real.toNNReal (x j) : ℝ))
  measurable' := measurable_multivariateGaussian_zero_diag

private instance instIsMarkovKernelMultivariateNormalDiagKernel {m : ℕ} :
    IsMarkovKernel (multivariateNormalDiagKernel (m := m)) where
  isProbabilityMeasure _ := by
    change IsProbabilityMeasure (multivariateGaussian _ _); infer_instance

/-- Multivariate normal variance mixture on `EuclideanSpace ℝ (Fin m)` with mean `0` and diagonal
covariance matrix `Matrix.diagonal fun j ↦ Real.toNNReal (x j)` mixed over `μX`. -/
def multivariateNormalDiagMixture {m : ℕ} (μX : Measure (Fin m → ℝ)) :
    Measure (EuclideanSpace ℝ (Fin m)) :=
  μX.bind fun x : Fin m → ℝ ↦
    multivariateGaussian 0 (Matrix.diagonal fun j : Fin m ↦ (Real.toNNReal (x j) : ℝ))

/-- Unfolding identity for `Papers.arxiv_2502_08274.multivariateNormalDiagMixture`. -/
theorem multivariateNormalDiagMixture_def {m : ℕ} (μX : Measure (Fin m → ℝ)) :
    multivariateNormalDiagMixture μX = μX.bind fun x : Fin m → ℝ ↦
      multivariateGaussian 0 (Matrix.diagonal fun j : Fin m ↦ (Real.toNNReal (x j) : ℝ)) := by rfl

private lemma multivariateNormalDiagMixture_eq_comp {m : ℕ} (μX : Measure (Fin m → ℝ)) :
    multivariateNormalDiagMixture μX = multivariateNormalDiagKernel ∘ₘ μX := by rfl

/-- `multivariateNormalDiagMixture μX` is finite whenever `μX` is finite. -/
instance instIsFiniteMeasureMultivariateNormalDiagMixture {m : ℕ} (μX : Measure (Fin m → ℝ))
    [IsFiniteMeasure μX] : IsFiniteMeasure (multivariateNormalDiagMixture μX) := by
  rw [multivariateNormalDiagMixture_eq_comp]; infer_instance

/-- `multivariateNormalDiagMixture μX` is a probability measure whenever `μX` is one. -/
instance instIsProbabilityMeasureMultivariateNormalDiagMixture {m : ℕ} (μX : Measure (Fin m → ℝ))
    [IsProbabilityMeasure μX] : IsProbabilityMeasure (multivariateNormalDiagMixture μX) := by
  rw [multivariateNormalDiagMixture_eq_comp]; infer_instance

/-- Degenerate zero mixing `Measure.dirac 0` yields `Measure.dirac 0`. -/
@[simp]
theorem multivariateNormalDiagMixture_dirac_zero {m : ℕ} :
    multivariateNormalDiagMixture (Measure.dirac (0 : Fin m → ℝ)) =
      Measure.dirac (0 : EuclideanSpace ℝ (Fin m)) := by
  rw [multivariateNormalDiagMixture_def,
    Measure.dirac_bind measurable_multivariateGaussian_zero_diag]
  have hdiag : (Matrix.diagonal fun j : Fin m ↦ (Real.toNNReal ((0 : Fin m → ℝ) j) : ℝ)) = 0 := by
    ext i j; by_cases hij : i = j <;> simp [hij]
  rw [hdiag, multivariateGaussian]
  simp only [CFC.sqrt_zero, map_zero, zero_apply, add_zero]
  rw [Measure.map_const, measure_univ, one_smul]

/-- Characteristic function of `multivariateNormalDiagMixture μX` for a probability measure
`μX`. -/
theorem charFun_multivariateNormalDiagMixture {m : ℕ} (μX : Measure (Fin m → ℝ))
    [IsProbabilityMeasure μX] (t : EuclideanSpace ℝ (Fin m)) :
    charFun (multivariateNormalDiagMixture μX) t =
      ∫ x : Fin m → ℝ,
        Complex.exp (-∑ j : Fin m, (t j : ℂ) ^ 2 * (Real.toNNReal (x j) : ℂ) / 2) ∂μX := by
  let f : EuclideanSpace ℝ (Fin m) → ℂ := fun z ↦ Complex.exp (⟪z, t⟫ * Complex.I)
  have hf_int : Integrable f (multivariateNormalDiagKernel ∘ₘ μX) :=
    (integrable_const (1 : ℝ)).mono' (by fun_prop)
      (ae_of_all _ fun z ↦ (Complex.norm_exp_ofReal_mul_I ⟪z, t⟫).le)
  rw [charFun_apply, multivariateNormalDiagMixture_eq_comp]
  change ∫ z : EuclideanSpace ℝ (Fin m), f z ∂(multivariateNormalDiagKernel ∘ₘ μX) = _
  rw [Measure.comp_eq_comp_const_apply] at hf_int ⊢
  rw [Kernel.integral_comp hf_int]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  let S : Matrix (Fin m) (Fin m) ℝ := Matrix.diagonal fun j ↦ (Real.toNNReal (x j) : ℝ)
  change charFun (multivariateGaussian 0 S) t = _
  rw [charFun_multivariateGaussian (Matrix.PosSemidef.diagonal fun j ↦ NNReal.coe_nonneg _)]
  have hdot : t ⬝ᵥ S *ᵥ t = ∑ j : Fin m, (t j) ^ 2 * (Real.toNNReal (x j) : ℝ) := by
    simp only [S, dotProduct, mulVec_diagonal]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [inner_zero_right, Complex.ofReal_zero, zero_mul, zero_sub, hdot]
  congr 1; push_cast; rw [Finset.sum_div]

/-- Characteristic function of `multivariateNormalDiagMixture (P.map X)` when `X` has
`P`-a.e. nonnegative components. -/
theorem charFun_multivariateNormalDiagMixture_map {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {m : ℕ} {X : Ω → Fin m → ℝ}
    (hX : AEMeasurable X P) (hX_nn : ∀ j, 0 ≤ᵐ[P] fun ω ↦ X ω j)
    (t : EuclideanSpace ℝ (Fin m)) :
    charFun (multivariateNormalDiagMixture (P.map X)) t =
      ∫ ω, Complex.exp (-∑ j : Fin m, (t j : ℂ) ^ 2 * (X ω j : ℂ) / 2) ∂P := by
  let _ : IsProbabilityMeasure (P.map X) :=
    ⟨by rw [Measure.map_apply_of_aemeasurable hX .univ, Set.preimage_univ, measure_univ]⟩
  have hmeas : Measurable fun x : Fin m → ℝ ↦
      Complex.exp (-∑ j : Fin m, (t j : ℂ) ^ 2 * (Real.toNNReal (x j) : ℂ) / 2) :=
    (Finset.measurable_sum Finset.univ fun j _ ↦
      ((Complex.continuous_ofReal.measurable.comp (NNReal.continuous_coe.measurable.comp
        (measurable_real_toNNReal.comp (measurable_pi_apply j)))).const_mul
          _).div_const 2).neg.cexp
  rw [charFun_multivariateNormalDiagMixture (P.map X) t,
    integral_map hX hmeas.aestronglyMeasurable]
  refine integral_congr_ae ?_
  filter_upwards [ae_all_iff.mpr hX_nn] with ω hω
  congr 1; rw [neg_inj]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [Real.coe_toNNReal (X ω j) (hω j)]

/-! ### Pairwise centered covariance and erratum counterexamples (`lines 386–392`) -/

/-- Under `HasCondDistrib Y X (multivariatePoissonRateKernel fun i ↦ (ρ i).toNNReal) P` and
`X · j ^ 2 ∈ L¹(P)`, the squared residual `ω ↦ ((Y ω j : ℝ) - ρ j * X ω j) ^ 2` is integrable. -/
theorem integrable_mv_sub_sq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {m : ℕ} {X : Ω → Fin m → ℝ} {Y : Ω → Fin m → ℕ} {ρ : Fin m → ℝ}
    (h : HasCondDistrib Y X (multivariatePoissonRateKernel fun i ↦ (ρ i).toNNReal) P)
    (j : Fin m) (hXj2 : Integrable (fun ω ↦ X ω j ^ 2) P) :
    Integrable (fun ω ↦ ((Y ω j : ℝ) - ρ j * X ω j) ^ 2) P := by
  have hj := hasCondDistrib_eval_of_hasCondDistrib_mv h j
  have hYj2 : Integrable (fun ω ↦ (Y ω j : ℝ) ^ 2) P :=
    (integrable_pow_natCast_of_hasLaw_mixedPoissonRealLaw
      (hasLaw_mixedPoissonRealLaw_of_hasCondDistrib hj) hj.aemeasurable_fst hXj2).1
  have hsm : AEStronglyMeasurable (fun ω ↦ ((Y ω j : ℝ) - ρ j * X ω j) ^ 2) P :=
    ((Measurable.of_discrete.comp_aemeasurable hj.aemeasurable_snd).sub
      (hj.aemeasurable_fst.const_mul (ρ j))).pow_const 2 |>.aestronglyMeasurable
  refine ((hYj2.const_mul 2).add (hXj2.const_mul (2 * ρ j ^ 2))).mono'
    hsm (ae_of_all _ fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]; simp only [Pi.add_apply]
  nlinarith [sq_nonneg ((Y ω j : ℝ) + ρ j * X ω j)]

/-- When `X · j ^ 2 ∈ L¹(P)` and `X · k ^ 2 ∈ L¹(P)`, the product of centered residuals
`ω ↦ ((Y ω j : ℝ) - ρ j * X ω j) * ((Y ω k : ℝ) - ρ k * X ω k)` is `P`-integrable. -/
theorem integrable_mv_sub_mul_sub {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {m : ℕ} {X : Ω → Fin m → ℝ} {Y : Ω → Fin m → ℕ} {ρ : Fin m → ℝ}
    (h : HasCondDistrib Y X (multivariatePoissonRateKernel fun i ↦ (ρ i).toNNReal) P)
    {j k : Fin m} (hXj2 : Integrable (fun ω ↦ X ω j ^ 2) P)
    (hXk2 : Integrable (fun ω ↦ X ω k ^ 2) P) :
    Integrable (fun ω ↦ ((Y ω j : ℝ) - ρ j * X ω j) * ((Y ω k : ℝ) - ρ k * X ω k)) P := by
  have hsm : AEStronglyMeasurable
      (fun ω ↦ ((Y ω j : ℝ) - ρ j * X ω j) * ((Y ω k : ℝ) - ρ k * X ω k)) P :=
    (((Measurable.of_discrete.comp_aemeasurable
        ((measurable_pi_apply j).comp_aemeasurable h.aemeasurable_snd)).sub
      (((measurable_pi_apply j).comp_aemeasurable h.aemeasurable_fst).const_mul (ρ j))).mul
      ((Measurable.of_discrete.comp_aemeasurable
        ((measurable_pi_apply k).comp_aemeasurable h.aemeasurable_snd)).sub
      (((measurable_pi_apply k).comp_aemeasurable h.aemeasurable_fst).const_mul
        (ρ k)))).aestronglyMeasurable
  refine ((integrable_mv_sub_sq h j hXj2).add (integrable_mv_sub_sq h k hXk2)).mono' hsm
    (ae_of_all _ fun ω ↦ ?_)
  simp only [Pi.add_apply, Real.norm_eq_abs, abs_mul]
  nlinarith [sq_nonneg (|(Y ω j : ℝ) - ρ j * X ω j| - |(Y ω k : ℝ) - ρ k * X ω k|),
    sq_abs ((Y ω j : ℝ) - ρ j * X ω j), sq_abs ((Y ω k : ℝ) - ρ k * X ω k)]

private lemma integral_mv_poissonRateKernel_sub_mul_sub_of_ne {m : ℕ} {ρ x : Fin m → ℝ}
    (hρ : ∀ i, 0 ≤ ρ i) (hx : ∀ i, 0 ≤ x i) {j k : Fin m} (hjk : j ≠ k) :
    ∫ ℓ : Fin m → ℕ, ((ℓ j : ℝ) - ρ j * x j) * ((ℓ k : ℝ) - ρ k * x k)
        ∂multivariatePoissonRateKernel (fun i ↦ (ρ i).toNNReal) x = 0 := by
  rw [multivariatePoissonRateKernel_apply]
  let hfun : Fin m → ℕ → ℝ := fun i n ↦
    if i = j then (n : ℝ) - ρ j * x j else if i = k then (n : ℝ) - ρ k * x k else 1
  have hprod : (fun ℓ : Fin m → ℕ ↦ ((ℓ j : ℝ) - ρ j * x j) * ((ℓ k : ℝ) - ρ k * x k)) =
      fun ℓ ↦ ∏ i : Fin m, hfun i (ℓ i) := by
    ext ℓ
    rw [← Finset.mul_prod_erase Finset.univ (fun i ↦ hfun i (ℓ i)) (Finset.mem_univ j),
      ← Finset.mul_prod_erase (Finset.univ.erase j) (fun i ↦ hfun i (ℓ i))
        (Finset.mem_erase.mpr ⟨hjk.symm, Finset.mem_univ k⟩),
      Finset.prod_eq_one fun i hi ↦ by
        simp [hfun, (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1,
          (Finset.mem_erase.mp hi).1],
      mul_one]
    simp [hfun, hjk.symm]
  rw [hprod, integral_fin_nat_prod_eq_prod]
  refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
  have hint1 : Integrable (fun n : ℕ ↦ (n : ℝ))
      (poissonMeasure ((ρ j).toNNReal * Real.toNNReal (x j))) := by
    simpa only [Real.rpow_one] using TauCeti.Probability.integrable_natCast_rpow_poissonMeasure
      ((ρ j).toNNReal * Real.toNNReal (x j)) zero_le_one
  rw [show (fun n : ℕ ↦ hfun j n) = fun n : ℕ ↦ (n : ℝ) - ρ j * x j from
      funext fun _ ↦ by simp [hfun],
    integral_sub hint1 (integrable_const _), TauCeti.Probability.integral_natCast_poissonMeasure,
    integral_const, smul_eq_mul, probReal_univ, one_mul, NNReal.coe_mul,
    Real.coe_toNNReal (ρ j) (hρ j), Real.coe_toNNReal (x j) (hx j), sub_self]

/-- Off-diagonal conditional covariance vanishes: for `j ≠ k`,
`P[((Y_j - ρ_j X_j) * (Y_k - ρ_k X_k)) | σ(X)] =ᵐ[P] 0`. -/
theorem condExp_mul_sub_eq_zero_of_ne {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {m : ℕ} {X : Ω → Fin m → ℝ} {Y : Ω → Fin m → ℕ} {ρ : Fin m → ℝ}
    (hX : Measurable X) (hρ : ∀ i, 0 ≤ ρ i) (hX_nn : ∀ i, 0 ≤ᵐ[P] fun ω ↦ X ω i)
    (h : HasCondDistrib Y X (multivariatePoissonRateKernel fun i ↦ (ρ i).toNNReal) P)
    {j k : Fin m} (hjk : j ≠ k) (hXj2 : Integrable (fun ω ↦ X ω j ^ 2) P)
    (hXk2 : Integrable (fun ω ↦ X ω k ^ 2) P) :
    P[fun ω ↦ ((Y ω j : ℝ) - ρ j * X ω j) * ((Y ω k : ℝ) - ρ k * X ω k) |
      MeasurableSpace.comap X inferInstance] =ᵐ[P] 0 := by
  let f : (Fin m → ℝ) × (Fin m → ℕ) → ℝ :=
    fun p ↦ ((p.2 j : ℝ) - ρ j * p.1 j) * ((p.2 k : ℝ) - ρ k * p.1 k)
  have hf_meas : StronglyMeasurable f := Measurable.stronglyMeasurable (by fun_prop)
  refine (condExp_ae_eq_integral_of_hasCondDistrib hX h hf_meas
    (integrable_mv_sub_mul_sub h hXj2 hXk2)).trans ?_
  exact (ae_all_iff.mpr hX_nn).mono fun _ hω ↦
    integral_mv_poissonRateKernel_sub_mul_sub_of_ne hρ hω hjk

/-- Off-diagonal centered covariance vanishes: for `j ≠ k`,
`∫ ω, ((Y ω j : ℝ) - ρ j * X ω j) * ((Y ω k : ℝ) - ρ k * X ω k) ∂P = 0`. -/
theorem integral_mul_sub_eq_zero_of_ne {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {m : ℕ} {X : Ω → Fin m → ℝ} {Y : Ω → Fin m → ℕ} {ρ : Fin m → ℝ}
    (hρ : ∀ i, 0 ≤ ρ i) (hX_nn : ∀ i, 0 ≤ᵐ[P] fun ω ↦ X ω i)
    (h : HasCondDistrib Y X (multivariatePoissonRateKernel fun i ↦ (ρ i).toNNReal) P)
    {j k : Fin m} (hjk : j ≠ k) (hXj2 : Integrable (fun ω ↦ X ω j ^ 2) P)
    (hXk2 : Integrable (fun ω ↦ X ω k ^ 2) P) :
    ∫ ω, ((Y ω j : ℝ) - ρ j * X ω j) * ((Y ω k : ℝ) - ρ k * X ω k) ∂P = 0 := by
  let f : (Fin m → ℝ) × (Fin m → ℕ) → ℝ :=
    fun p ↦ ((p.2 j : ℝ) - ρ j * p.1 j) * ((p.2 k : ℝ) - ρ k * p.1 k)
  rw [integral_multivariatePoissonRateKernel h (f := f) (by fun_prop)
    (integrable_mv_sub_mul_sub h hXj2 hXk2)]
  have hzero : (fun ω ↦ ∫ ℓ, f (X ω, ℓ) ∂multivariatePoissonRateKernel
      (fun i ↦ (ρ i).toNNReal) (X ω)) =ᵐ[P] fun _ ↦ (0 : ℝ) :=
    (ae_all_iff.mpr hX_nn).mono fun _ hω ↦
      integral_mv_poissonRateKernel_sub_mul_sub_of_ne hρ hω hjk
  rw [integral_congr_ae hzero, integral_zero]

private lemma integral_mv_poissonRateKernel_sq_sub {m : ℕ} {ρ x : Fin m → ℝ} {j : Fin m}
    (hρ : 0 ≤ ρ j) (hx : 0 ≤ x j) :
    ∫ ℓ : Fin m → ℕ, ((ℓ j : ℝ) - ρ j * x j) ^ 2
        ∂multivariatePoissonRateKernel (fun i ↦ (ρ i).toNNReal) x = ρ j * x j := by
  rw [multivariatePoissonRateKernel_apply,
    integral_comp_eval (μ := fun i ↦ poissonMeasure ((ρ i).toNNReal * Real.toNNReal (x i)))
      (f := fun n : ℕ ↦ ((n : ℝ) - ρ j * x j) ^ 2) AEStronglyMeasurable.of_discrete]
  have hr : (((ρ j).toNNReal * Real.toNNReal (x j) : ℝ≥0) : ℝ) = ρ j * x j := by
    simp only [NNReal.coe_mul, Real.coe_toNNReal (ρ j) hρ, Real.coe_toNNReal (x j) hx]
  have hv :=
    TauCeti.Probability.variance_natCast_poissonMeasure ((ρ j).toNNReal * Real.toNNReal (x j))
  rw [variance_eq_integral Measurable.of_discrete.aemeasurable,
    TauCeti.Probability.integral_natCast_poissonMeasure] at hv
  simpa only [hr] using hv

/-- **Diagonal conditional variance**: `P[(Y_j - ρ_j X_j)^2 | σ(X)] =ᵐ[P] ρ_j X_j`. -/
theorem condExp_sq_sub_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {m : ℕ} {X : Ω → Fin m → ℝ} {Y : Ω → Fin m → ℕ} {ρ : Fin m → ℝ}
    (hX : Measurable X) {j : Fin m} (hρj : 0 ≤ ρ j) (hXj_nn : 0 ≤ᵐ[P] fun ω ↦ X ω j)
    (h : HasCondDistrib Y X (multivariatePoissonRateKernel fun i ↦ (ρ i).toNNReal) P)
    (hXj2 : Integrable (fun ω ↦ X ω j ^ 2) P) :
    P[fun ω ↦ ((Y ω j : ℝ) - ρ j * X ω j) ^ 2 | MeasurableSpace.comap X inferInstance] =ᵐ[P]
      fun ω ↦ ρ j * X ω j := by
  let f : (Fin m → ℝ) × (Fin m → ℕ) → ℝ := fun p ↦ ((p.2 j : ℝ) - ρ j * p.1 j) ^ 2
  have hf_meas : StronglyMeasurable f := Measurable.stronglyMeasurable (by fun_prop)
  refine (condExp_ae_eq_integral_of_hasCondDistrib hX h hf_meas
    (integrable_mv_sub_sq h j hXj2)).trans ?_
  exact hXj_nn.mono fun _ hω ↦ integral_mv_poissonRateKernel_sq_sub hρj hω

/-- **Diagonal centered second moment**: `∫ ω, (Y_j - ρ_j X_j)^2 ∂P = ρ_j * ∫ ω, X_j ∂P`. -/
theorem integral_sq_sub_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {m : ℕ} {X : Ω → Fin m → ℝ} {Y : Ω → Fin m → ℕ} {ρ : Fin m → ℝ}
    {j : Fin m} (hρj : 0 ≤ ρ j) (hXj_nn : 0 ≤ᵐ[P] fun ω ↦ X ω j)
    (h : HasCondDistrib Y X (multivariatePoissonRateKernel fun i ↦ (ρ i).toNNReal) P)
    (hXj2 : Integrable (fun ω ↦ X ω j ^ 2) P) :
    ∫ ω, ((Y ω j : ℝ) - ρ j * X ω j) ^ 2 ∂P = ρ j * ∫ ω, X ω j ∂P := by
  let f : (Fin m → ℝ) × (Fin m → ℕ) → ℝ := fun p ↦ ((p.2 j : ℝ) - ρ j * p.1 j) ^ 2
  rw [integral_multivariatePoissonRateKernel h (f := f) (by fun_prop)
    (integrable_mv_sub_sq h j hXj2), ← integral_const_mul]
  exact integral_congr_ae (hXj_nn.mono fun _ hω ↦ integral_mv_poissonRateKernel_sq_sub hρj hω)

private lemma hasCondDistrib_pi_poissonMeasure_const {m : ℕ} (x : Fin m → ℝ) (ρ : Fin m → ℝ≥0) :
    HasCondDistrib (id : (Fin m → ℕ) → Fin m → ℕ) (fun _ : Fin m → ℕ ↦ x)
      (multivariatePoissonRateKernel ρ)
      (Measure.pi fun j : Fin m ↦ poissonMeasure (ρ j * Real.toNNReal (x j))) := by
  refine ⟨(measurable_const.prodMk measurable_id).aemeasurable, ?_⟩
  rw [Measure.map_const, measure_univ, one_smul]
  ext B hB
  rw [Measure.map_apply (measurable_const.prodMk measurable_id) hB, Measure.compProd_apply hB,
    lintegral_dirac' _ (Kernel.measurable_kernel_prodMk_left hB),
    multivariatePoissonRateKernel_apply]
  rfl

/-- Counterexample at diagonal index `j = k`: for `m = 1`, `ρ = ![1]`, `X ≡ ![1]`,
`∫ (Y_0 - ρ_0 X_0)^2 = 1 ≠ 0` and `P[(Y_0 - ρ_0 X_0)^2 | σ(X)]` is not `=ᵐ 0`. -/
theorem errata_mv_cov_diagonal_counterexample :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (X : Ω → Fin 1 → ℝ) (Y : Ω → Fin 1 → ℕ) (ρ : Fin 1 → ℝ),
      Measurable X ∧ (∀ i, ρ i = 1) ∧ (∀ ω i, X ω i = 1) ∧
      (∀ i, Integrable (fun ω ↦ X ω i ^ 2) P) ∧
      HasCondDistrib Y X (multivariatePoissonRateKernel fun i ↦ (ρ i).toNNReal) P ∧
      ∫ ω, ((Y ω 0 : ℝ) - ρ 0 * X ω 0) * ((Y ω 0 : ℝ) - ρ 0 * X ω 0) ∂P = 1 ∧
      ∫ ω, ((Y ω 0 : ℝ) - ρ 0 * X ω 0) * ((Y ω 0 : ℝ) - ρ 0 * X ω 0) ∂P ≠ 0 ∧
      ¬ (P[fun ω ↦ ((Y ω 0 : ℝ) - ρ 0 * X ω 0) * ((Y ω 0 : ℝ) - ρ 0 * X ω 0) |
          MeasurableSpace.comap X inferInstance] =ᵐ[P] 0) := by
  let x₀ : Fin 1 → ℝ := fun _ ↦ 1
  let ρ : Fin 1 → ℝ := fun _ ↦ 1
  let ρnn : Fin 1 → ℝ≥0 := fun i ↦ (ρ i).toNNReal
  let P : Measure (Fin 1 → ℕ) :=
    Measure.pi fun i : Fin 1 ↦ poissonMeasure (ρnn i * Real.toNNReal (x₀ i))
  let X : (Fin 1 → ℕ) → Fin 1 → ℝ := fun _ ↦ x₀
  have hX_meas : Measurable X := measurable_const
  have hcond := hasCondDistrib_pi_poissonMeasure_const x₀ ρnn
  have hX2 : ∀ i, Integrable (fun ω ↦ X ω i ^ 2) P :=
    fun i ↦ by simpa only [X] using integrable_const (x₀ i ^ 2)
  have hint1 : ∫ ω, ((id ω 0 : ℝ) - ρ 0 * X ω 0) * ((id ω 0 : ℝ) - ρ 0 * X ω 0) ∂P = 1 := by
    have hsq := integral_sq_sub_eq (j := (0 : Fin 1)) (by norm_num)
      (ae_of_all _ fun _ ↦ by norm_num [X, x₀]) hcond (hX2 0)
    simpa only [sq, ρ, X, x₀, integral_const, smul_eq_mul, probReal_univ, one_mul] using hsq
  refine ⟨Fin 1 → ℕ, inferInstance, P, inferInstance, X, id, ρ, hX_meas,
    fun _ ↦ rfl, fun _ _ ↦ rfl, hX2, hcond, hint1, by linarith, fun hce0 ↦ ?_⟩
  have h0 : ∫ ω, ((id ω 0 : ℝ) - ρ 0 * X ω 0) * ((id ω 0 : ℝ) - ρ 0 * X ω 0) ∂P = 0 := by
    rw [← integral_condExp hX_meas.comap_le, integral_congr_ae hce0]; simp
  linarith

/-- Counterexample showing the cross-term misprint `X_j X_j` vs `X_j X_k` fails at `m = 2`,
`j = 0`, `k = 1`, `X ≡ ![1, 2]`, `ρ = ![1, 1]`: `ρ_0 ρ_1 X_0 X_0 = 1 ≠ 2 = ρ_0 ρ_1 X_0 X_1`. -/
theorem errata_mv_cov_cross_term_counterexample :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (X : Ω → Fin 2 → ℝ) (Y : Ω → Fin 2 → ℕ) (ρ : Fin 2 → ℝ),
      Measurable X ∧ (∀ i, 0 < ρ i) ∧ (∀ i, 0 ≤ᵐ[P] fun ω ↦ X ω i) ∧
      (∀ i, Integrable (fun ω ↦ X ω i ^ 2) P) ∧
      HasCondDistrib Y X (multivariatePoissonRateKernel fun i ↦ (ρ i).toNNReal) P ∧
      ∀ ω, ρ 0 * ρ 1 * (X ω 0 * X ω 0) = 1 ∧ ρ 0 * ρ 1 * (X ω 0 * X ω 1) = 2 ∧
        ρ 0 * ρ 1 * (X ω 0 * X ω 0) ≠ ρ 0 * ρ 1 * (X ω 0 * X ω 1) := by
  let x₀ : Fin 2 → ℝ := ![1, 2]
  let ρ : Fin 2 → ℝ := ![1, 1]
  let ρnn : Fin 2 → ℝ≥0 := fun i ↦ (ρ i).toNNReal
  let P : Measure (Fin 2 → ℕ) :=
    Measure.pi fun i : Fin 2 ↦ poissonMeasure (ρnn i * Real.toNNReal (x₀ i))
  let X : (Fin 2 → ℕ) → Fin 2 → ℝ := fun _ ↦ x₀
  refine ⟨Fin 2 → ℕ, inferInstance, P, inferInstance, X, id, ρ, measurable_const,
    fun i ↦ by fin_cases i <;> norm_num [ρ],
    fun i ↦ ae_of_all _ fun _ ↦ by fin_cases i <;> norm_num [X, x₀],
    fun i ↦ by simpa only [X] using integrable_const (x₀ i ^ 2),
    hasCondDistrib_pi_poissonMeasure_const x₀ ρnn, fun _ ↦ by norm_num [X, x₀, ρ]⟩

end Papers.arxiv_2502_08274

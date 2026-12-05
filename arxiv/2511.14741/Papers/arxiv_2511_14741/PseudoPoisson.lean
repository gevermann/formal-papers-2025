module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jared N. Lakhani, "Pseudo-Poisson
   Distributions with Nonlinear Conditional Rates", arXiv:2511.14741,
   https://arxiv.org/abs/2511.14741. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.Probability.Kernel.Basic
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd
public import PaperLib.Statistics.Dependence.Correlation

import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import TauCeti.Probability.Distributions.Poisson.Basic
import TauCeti.Probability.Distributions.Poisson.Measurability

/-!
# Bivariate Pseudo-Poisson Distributions

This module formalizes the general bivariate pseudo-Poisson distribution (Section 1 of
`arXiv:2511.14741`), its probability mass functions, conditional moments, law of total variance,
overdispersion of the second marginal, and monotonicity-based correlation sign theorems.

## Main declarations

* `Papers.arxiv_2511_14741.pseudoPoissonKernel`: Markov kernel sending `x₁ : ℕ` to
  `ProbabilityTheory.poissonMeasure (lam2 x₁)`.
* `Papers.arxiv_2511_14741.pseudoPoissonMeasure`: joint distribution on `ℕ × ℕ` defined by
  composition-product `poissonMeasure lam1 ⊗ₘ pseudoPoissonKernel lam2`.
* `Papers.arxiv_2511_14741.IsBivariatePseudoPoisson`: law predicate for random variables
  `(X₁, X₂)` distributed as `pseudoPoissonMeasure lam1 lam2`.
* `Papers.arxiv_2511_14741.pseudoPoissonMeasure_real_singleton`: joint PMF formula.
* `Papers.arxiv_2511_14741.variance_snd_pseudoPoissonMeasure`,
  `Papers.arxiv_2511_14741.IsBivariatePseudoPoisson.var_fst_eq_mean`,
  `Papers.arxiv_2511_14741.IsBivariatePseudoPoisson.mean_le_var_snd`: equidispersion of `X₁`
  and overdispersion of `X₂`.
* `Papers.arxiv_2511_14741.covariance_pseudoPoissonMeasure_eq_tsum`,
  `Papers.arxiv_2511_14741.IsBivariatePseudoPoisson.pearsonCorr_pos_of_strictMono`,
  `Papers.arxiv_2511_14741.IsBivariatePseudoPoisson.pearsonCorr_neg_of_strictAnti`,
  `Papers.arxiv_2511_14741.IsBivariatePseudoPoisson.pearsonCorr_eq_zero_of_const`:
  covariance identity and correlation sign theorems.

## Source correspondence

* Section 1 Definition (`main.tex:130-139`): `pseudoPoissonMeasure`, `IsBivariatePseudoPoisson`.
* Section 1 Theorem 1 (`\label{thm:rho_postive}`, `main.tex:142-160`):
  `IsBivariatePseudoPoisson.pearsonCorr_pos_of_strictMono`,
  `IsBivariatePseudoPoisson.pearsonCorr_neg_of_strictAnti`,
  `IsBivariatePseudoPoisson.pearsonCorr_eq_zero_of_const`.
* Section 1 Theorem 2 (`\label{thm:poisson_var}`, `main.tex:163-176`):
  `IsBivariatePseudoPoisson.var_fst_eq_mean`,
  `IsBivariatePseudoPoisson.mean_le_var_snd`.

## Formalization Notes

* Display proof line `main.tex:154` omits the factor `\lambda_1` inside the summand when rewriting
  `main.tex:153`; `covariance_pseudoPoissonMeasure_eq_tsum` proves the exact identity with
  `\lambda_1` included.
* `thm:rho_postive` and `thm:poisson_var` implicitly require finite second moments for `X₂`
  (equivalently `MemLp (fun x₁ ↦ (lam2 x₁ : ℝ)) 2 (poissonMeasure lam1)`), which holds
  automatically for all bounded conditional rates studied in the paper.
-/

public section

namespace Papers.arxiv_2511_14741

open MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal Nat

/-! ### Conditional kernel and joint pseudo-Poisson measure -/

/-- The conditional Poisson Markov kernel assigning `poissonMeasure (lam2 x₁)` to `x₁ : ℕ`. -/
noncomputable def pseudoPoissonKernel (lam2 : ℕ → ℝ≥0) : Kernel ℕ ℕ :=
  Kernel.ofFunOfCountable (fun x₁ ↦ poissonMeasure (lam2 x₁))

/-- Definitional unfolding of `pseudoPoissonKernel`. -/
theorem pseudoPoissonKernel_def (lam2 : ℕ → ℝ≥0) :
    pseudoPoissonKernel lam2 = Kernel.ofFunOfCountable (fun x₁ ↦ poissonMeasure (lam2 x₁)) := by
  rfl

/-- Evaluating `pseudoPoissonKernel lam2` at `x₁` yields `poissonMeasure (lam2 x₁)`. -/
@[simp, grind =]
theorem pseudoPoissonKernel_apply (lam2 : ℕ → ℝ≥0) (x₁ : ℕ) :
    pseudoPoissonKernel lam2 x₁ = poissonMeasure (lam2 x₁) := by
  rfl

instance instIsMarkovKernelPseudoPoissonKernel (lam2 : ℕ → ℝ≥0) :
    IsMarkovKernel (pseudoPoissonKernel lam2) :=
  ⟨fun x₁ ↦ by rw [pseudoPoissonKernel_apply]; infer_instance⟩

/-- The canonical joint bivariate pseudo-Poisson distribution on `ℕ × ℕ` with marginal rate
`lam1` and conditional rate function `lam2`. -/
noncomputable def pseudoPoissonMeasure (lam1 : ℝ≥0) (lam2 : ℕ → ℝ≥0) : Measure (ℕ × ℕ) :=
  poissonMeasure lam1 ⊗ₘ pseudoPoissonKernel lam2

/-- Definitional unfolding of `pseudoPoissonMeasure`. -/
theorem pseudoPoissonMeasure_def (lam1 : ℝ≥0) (lam2 : ℕ → ℝ≥0) :
    pseudoPoissonMeasure lam1 lam2 = poissonMeasure lam1 ⊗ₘ pseudoPoissonKernel lam2 := by
  rfl

instance instIsProbabilityMeasurePseudoPoissonMeasure (lam1 : ℝ≥0) (lam2 : ℕ → ℝ≥0) :
    IsProbabilityMeasure (pseudoPoissonMeasure lam1 lam2) := by
  rw [pseudoPoissonMeasure_def]
  infer_instance

/-- Random variables `(X₁, X₂)` on `(Ω, P)` have a bivariate pseudo-Poisson distribution with
parameters `(lam1, lam2)` if `(X₁, X₂)` has law `pseudoPoissonMeasure lam1 lam2`. -/
def IsBivariatePseudoPoisson {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X₁ X₂ : Ω → ℕ) (lam1 : ℝ≥0) (lam2 : ℕ → ℝ≥0) : Prop :=
  HasLaw (fun ω ↦ (X₁ ω, X₂ ω)) (pseudoPoissonMeasure lam1 lam2) P

/-- Characterization of `IsBivariatePseudoPoisson`. -/
theorem isBivariatePseudoPoisson_iff {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X₁ X₂ : Ω → ℕ) (lam1 : ℝ≥0) (lam2 : ℕ → ℝ≥0) :
    IsBivariatePseudoPoisson P X₁ X₂ lam1 lam2 ↔
      HasLaw (fun ω ↦ (X₁ ω, X₂ ω)) (pseudoPoissonMeasure lam1 lam2) P := by
  rfl

/-- The coordinate projections on `ℕ × ℕ` have the canonical bivariate pseudo-Poisson law under
`pseudoPoissonMeasure lam1 lam2`. -/
@[simp]
theorem isBivariatePseudoPoisson_prod (lam1 : ℝ≥0) (lam2 : ℕ → ℝ≥0) :
    IsBivariatePseudoPoisson (pseudoPoissonMeasure lam1 lam2) Prod.fst Prod.snd lam1 lam2 := by
  rw [isBivariatePseudoPoisson_iff]
  exact ⟨measurable_id.aemeasurable, Measure.map_id⟩

/-- The first marginal of `pseudoPoissonMeasure lam1 lam2` is `poissonMeasure lam1`. -/
@[simp]
theorem fst_pseudoPoissonMeasure (lam1 : ℝ≥0) (lam2 : ℕ → ℝ≥0) :
    (pseudoPoissonMeasure lam1 lam2).fst = poissonMeasure lam1 := by
  rw [pseudoPoissonMeasure_def, Measure.fst_compProd]

/-- If `(X₁, X₂)` is bivariate pseudo-Poisson, then `X₁` has marginal law `poissonMeasure lam1`. -/
theorem IsBivariatePseudoPoisson.hasLaw_fst {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X₁ X₂ : Ω → ℕ} {lam1 : ℝ≥0} {lam2 : ℕ → ℝ≥0}
    (h : IsBivariatePseudoPoisson P X₁ X₂ lam1 lam2) :
    HasLaw X₁ (poissonMeasure lam1) P := by
  have hfst : HasLaw (Prod.fst : ℕ × ℕ → ℕ) (poissonMeasure lam1)
      (pseudoPoissonMeasure lam1 lam2) :=
    ⟨measurable_fst.aemeasurable, fst_pseudoPoissonMeasure lam1 lam2⟩
  exact hfst.fun_comp h

/-! ### Probability mass functions -/

/-- Exact `ℝ≥0∞`-valued probability mass of `pseudoPoissonMeasure lam1 lam2` at `(x₁, x₂)`. -/
theorem pseudoPoissonMeasure_singleton (lam1 : ℝ≥0) (lam2 : ℕ → ℝ≥0) (x₁ x₂ : ℕ) :
    pseudoPoissonMeasure lam1 lam2 {(x₁, x₂)} =
      ENNReal.ofReal (exp (-(lam1 : ℝ)) * (lam1 : ℝ) ^ x₁ / (x₁ ! : ℝ)) *
        ENNReal.ofReal (exp (-(lam2 x₁ : ℝ)) * (lam2 x₁ : ℝ) ^ x₂ / (x₂ ! : ℝ)) := by
  rw [pseudoPoissonMeasure_def, ← Set.singleton_prod_singleton,
    Measure.compProd_apply_prod (measurableSet_singleton x₁) (measurableSet_singleton x₂),
    Measure.restrict_singleton, lintegral_smul_measure, lintegral_dirac,
    pseudoPoissonKernel_apply, poissonMeasure_singleton, poissonMeasure_singleton, smul_eq_mul,
    mul_comm (ENNReal.ofReal _)]

/-- Joint probability mass function `P(X₁ = x₁, X₂ = x₂)` of `pseudoPoissonMeasure lam1 lam2`. -/
theorem pseudoPoissonMeasure_real_singleton (lam1 : ℝ≥0) (lam2 : ℕ → ℝ≥0) (x₁ x₂ : ℕ) :
    (pseudoPoissonMeasure lam1 lam2).real {(x₁, x₂)} =
      (exp (-(lam1 : ℝ)) * (lam1 : ℝ) ^ x₁ / (x₁ ! : ℝ)) *
        (exp (-(lam2 x₁ : ℝ)) * (lam2 x₁ : ℝ) ^ x₂ / (x₂ ! : ℝ)) := by
  rw [measureReal_def, pseudoPoissonMeasure_singleton, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity)]

/-- When `lam2 x₁ = 0`, any outcome `(x₁, x₂)` with `0 < x₂` has zero probability mass. -/
theorem pseudoPoissonMeasure_real_singleton_eq_zero_of_rate_zero (lam1 : ℝ≥0) (lam2 : ℕ → ℝ≥0)
    {x₁ x₂ : ℕ} (h0 : lam2 x₁ = 0) (hx₂ : 0 < x₂) :
    (pseudoPoissonMeasure lam1 lam2).real {(x₁, x₂)} = 0 := by
  rw [pseudoPoissonMeasure_real_singleton, h0]
  simp [hx₂.ne']

/-! ### Moment and integrability infrastructure -/

private lemma measurable_natCast_fst : Measurable (fun p : ℕ × ℕ ↦ (p.1 : ℝ)) :=
  measurable_from_nat.comp measurable_fst

private lemma measurable_natCast_snd : Measurable (fun p : ℕ × ℕ ↦ (p.2 : ℝ)) :=
  measurable_from_nat.comp measurable_snd

private lemma memLp_natCast_poissonMeasure (lam1 : ℝ≥0) :
    MemLp (fun x₁ : ℕ ↦ (x₁ : ℝ)) 2 (poissonMeasure lam1) := by
  have hmap := TauCeti.Probability.memLp_id_map_cast_poissonMeasure lam1 2
  exact (memLp_map_measure_iff hmap.aestronglyMeasurable measurable_from_nat.aemeasurable).mp hmap

/-- The first coordinate `p ↦ (p.1 : ℝ)` belongs to `L²(pseudoPoissonMeasure lam1 lam2)`. -/
theorem memLp_fst_pseudoPoissonMeasure (lam1 : ℝ≥0) (lam2 : ℕ → ℝ≥0) :
    MemLp (fun p : ℕ × ℕ ↦ (p.1 : ℝ)) 2 (pseudoPoissonMeasure lam1 lam2) := by
  have h1 : MemLp (fun n : ℕ ↦ (n : ℝ)) 2 (poissonMeasure lam1) :=
    memLp_natCast_poissonMeasure lam1
  rw [← fst_pseudoPoissonMeasure lam1 lam2, Measure.fst] at h1
  exact (memLp_map_measure_iff h1.aestronglyMeasurable measurable_fst.aemeasurable).mp h1

/-- Integrability of `p ↦ (p.2 : ℝ)` under `pseudoPoissonMeasure lam1 lam2` is equivalent to
integrability of `x₁ ↦ (lam2 x₁ : ℝ)` under `poissonMeasure lam1`. -/
theorem integrable_snd_pseudoPoissonMeasure_iff (lam1 : ℝ≥0) (lam2 : ℕ → ℝ≥0) :
    Integrable (fun p : ℕ × ℕ ↦ (p.2 : ℝ)) (pseudoPoissonMeasure lam1 lam2) ↔
      Integrable (fun x₁ : ℕ ↦ (lam2 x₁ : ℝ)) (poissonMeasure lam1) := by
  rw [pseudoPoissonMeasure_def,
    Measure.integrable_compProd_iff measurable_natCast_snd.aestronglyMeasurable]
  have hinner : ∀ x₁ : ℕ,
      Integrable (fun y : ℕ ↦ (y : ℝ)) (pseudoPoissonKernel lam2 x₁) := by
    intro x₁
    rw [pseudoPoissonKernel_apply]
    simpa only [Real.rpow_one] using
      TauCeti.Probability.integrable_natCast_rpow_poissonMeasure (lam2 x₁) zero_le_one
  have hint : ∀ x₁ : ℕ,
      ∫ y : ℕ, ‖(y : ℝ)‖ ∂pseudoPoissonKernel lam2 x₁ = (lam2 x₁ : ℝ) := by
    intro x₁
    simp_rw [Real.norm_natCast, pseudoPoissonKernel_apply]
    exact TauCeti.Probability.integral_natCast_poissonMeasure (lam2 x₁)
  simp_rw [hint]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨Filter.Eventually.of_forall hinner, h⟩⟩

private lemma integral_sq_poissonMeasure (r : ℝ≥0) :
    ∫ y : ℕ, (y : ℝ) ^ 2 ∂poissonMeasure r = (r : ℝ) ^ 2 + (r : ℝ) := by
  have hm := TauCeti.Probability.integral_sq_map_cast_poissonMeasure r
  rwa [integral_map measurable_from_nat.aemeasurable
    (by fun_prop : AEStronglyMeasurable (fun x : ℝ ↦ x ^ 2) _)] at hm

/-- Square-integrability of `p ↦ (p.2 : ℝ)` under `pseudoPoissonMeasure lam1 lam2` is equivalent
to square-integrability of the conditional rate `x₁ ↦ (lam2 x₁ : ℝ)` under `poissonMeasure lam1`. -/
theorem memLp_snd_pseudoPoissonMeasure_iff (lam1 : ℝ≥0) (lam2 : ℕ → ℝ≥0) :
    MemLp (fun p : ℕ × ℕ ↦ (p.2 : ℝ)) 2 (pseudoPoissonMeasure lam1 lam2) ↔
      MemLp (fun x₁ : ℕ ↦ (lam2 x₁ : ℝ)) 2 (poissonMeasure lam1) := by
  rw [memLp_two_iff_integrable_sq measurable_natCast_snd.aestronglyMeasurable,
    memLp_two_iff_integrable_sq measurable_from_nat.aestronglyMeasurable,
    pseudoPoissonMeasure_def,
    Measure.integrable_compProd_iff (measurable_natCast_snd.pow_const 2).aestronglyMeasurable]
  have hinner : ∀ x₁ : ℕ,
      Integrable (fun y : ℕ ↦ (y : ℝ) ^ 2) (pseudoPoissonKernel lam2 x₁) := by
    intro x₁
    rw [pseudoPoissonKernel_apply]
    have hr := TauCeti.Probability.integrable_natCast_rpow_poissonMeasure
      (lam2 x₁) (by norm_num : (0 : ℝ) ≤ 2)
    simpa only [Real.rpow_two] using hr
  have hint : ∀ x₁ : ℕ,
      ∫ y : ℕ, ‖(y : ℝ) ^ 2‖ ∂pseudoPoissonKernel lam2 x₁ =
        (lam2 x₁ : ℝ) ^ 2 + (lam2 x₁ : ℝ) := by
    intro x₁
    simp_rw [Real.norm_of_nonneg (sq_nonneg _), pseudoPoissonKernel_apply]
    exact integral_sq_poissonMeasure (lam2 x₁)
  simp_rw [hint]
  refine ⟨fun hsum ↦ ?_, fun hsq_int ↦ ?_⟩
  · have hle : ∀ x₁ : ℕ, ‖(lam2 x₁ : ℝ) ^ 2‖ ≤ (lam2 x₁ : ℝ) ^ 2 + (lam2 x₁ : ℝ) := by
      intro x₁
      have hr : (0 : ℝ) ≤ lam2 x₁ := NNReal.coe_nonneg _
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      linarith
    exact hsum.2.mono' (measurable_from_nat.pow_const 2).aestronglyMeasurable
      (Filter.Eventually.of_forall hle)
  · have hlin : Integrable (fun x₁ : ℕ ↦ (lam2 x₁ : ℝ)) (poissonMeasure lam1) := by
      have hmem : MemLp (fun x₁ : ℕ ↦ (lam2 x₁ : ℝ)) 2 (poissonMeasure lam1) :=
        (memLp_two_iff_integrable_sq measurable_from_nat.aestronglyMeasurable).mpr hsq_int
      exact hmem.integrable one_le_two
    exact ⟨Filter.Eventually.of_forall hinner, hsq_int.add hlin⟩

/-- Any bounded conditional rate function yields a square-integrable second coordinate under
`pseudoPoissonMeasure lam1 lam2`. -/
theorem memLp_snd_pseudoPoissonMeasure_of_bdd (lam1 : ℝ≥0) (lam2 : ℕ → ℝ≥0)
    (C : ℝ) (hC : ∀ x₁ : ℕ, (lam2 x₁ : ℝ) ≤ C) :
    MemLp (fun p : ℕ × ℕ ↦ (p.2 : ℝ)) 2 (pseudoPoissonMeasure lam1 lam2) := by
  rw [memLp_snd_pseudoPoissonMeasure_iff]
  refine MemLp.of_bound measurable_from_nat.aestronglyMeasurable (max C 0) ?_
  filter_upwards with x₁
  rw [Real.norm_of_nonneg (NNReal.coe_nonneg _)]
  exact (hC x₁).trans (le_max_left _ _)

/-- Mean of the first coordinate: `E[X₁] = lam1`. -/
@[simp]
theorem integral_fst_pseudoPoissonMeasure (lam1 : ℝ≥0) (lam2 : ℕ → ℝ≥0) :
    ∫ p : ℕ × ℕ, (p.1 : ℝ) ∂pseudoPoissonMeasure lam1 lam2 = (lam1 : ℝ) := by
  have hmap : ∫ p : ℕ × ℕ, (p.1 : ℝ) ∂pseudoPoissonMeasure lam1 lam2 =
      ∫ x₁ : ℕ, (x₁ : ℝ) ∂(pseudoPoissonMeasure lam1 lam2).fst := by
    rw [Measure.fst, integral_map measurable_fst.aemeasurable
      measurable_from_nat.aestronglyMeasurable]
  rw [hmap, fst_pseudoPoissonMeasure]
  exact TauCeti.Probability.integral_natCast_poissonMeasure lam1

/-- Variance of the first coordinate: `Var(X₁) = lam1`. -/
@[simp]
theorem variance_fst_pseudoPoissonMeasure (lam1 : ℝ≥0) (lam2 : ℕ → ℝ≥0) :
    Var[fun p : ℕ × ℕ ↦ (p.1 : ℝ); pseudoPoissonMeasure lam1 lam2] = (lam1 : ℝ) := by
  have hvar := TauCeti.Probability.variance_natCast_poissonMeasure lam1
  rw [← fst_pseudoPoissonMeasure lam1 lam2, Measure.fst] at hvar
  rw [variance_map measurable_from_nat.aemeasurable measurable_fst.aemeasurable] at hvar
  exact hvar

/-- Expectation of the second coordinate: `E[X₂] = E[lam2(X₁)]`. -/
theorem integral_snd_pseudoPoissonMeasure (lam1 : ℝ≥0) (lam2 : ℕ → ℝ≥0)
    (hlam2 : Integrable (fun x₁ : ℕ ↦ (lam2 x₁ : ℝ)) (poissonMeasure lam1)) :
    ∫ p : ℕ × ℕ, (p.2 : ℝ) ∂pseudoPoissonMeasure lam1 lam2 =
      ∫ x₁ : ℕ, (lam2 x₁ : ℝ) ∂poissonMeasure lam1 := by
  have hint : Integrable (fun p : ℕ × ℕ ↦ (p.2 : ℝ)) (pseudoPoissonMeasure lam1 lam2) :=
    (integrable_snd_pseudoPoissonMeasure_iff lam1 lam2).mpr hlam2
  rw [pseudoPoissonMeasure_def] at hint ⊢
  rw [Measure.integral_compProd hint]
  congr 1 with x₁
  rw [pseudoPoissonKernel_apply]
  exact TauCeti.Probability.integral_natCast_poissonMeasure (lam2 x₁)

/-- Cross-moment identity: `E[X₁ X₂] = E[X₁ · lam2(X₁)]`. -/
theorem integral_fst_mul_snd_pseudoPoissonMeasure (lam1 : ℝ≥0) (lam2 : ℕ → ℝ≥0)
    (hlam2 : MemLp (fun x₁ : ℕ ↦ (lam2 x₁ : ℝ)) 2 (poissonMeasure lam1)) :
    ∫ p : ℕ × ℕ, (p.1 : ℝ) * (p.2 : ℝ) ∂pseudoPoissonMeasure lam1 lam2 =
      ∫ x₁ : ℕ, (x₁ : ℝ) * (lam2 x₁ : ℝ) ∂poissonMeasure lam1 := by
  have h1 : MemLp (fun p : ℕ × ℕ ↦ (p.1 : ℝ)) 2 (pseudoPoissonMeasure lam1 lam2) :=
    memLp_fst_pseudoPoissonMeasure lam1 lam2
  have h2 : MemLp (fun p : ℕ × ℕ ↦ (p.2 : ℝ)) 2 (pseudoPoissonMeasure lam1 lam2) :=
    (memLp_snd_pseudoPoissonMeasure_iff lam1 lam2).mpr hlam2
  have hint : Integrable (fun p : ℕ × ℕ ↦ (p.1 : ℝ) * (p.2 : ℝ))
      (pseudoPoissonMeasure lam1 lam2) := h1.integrable_mul h2
  rw [pseudoPoissonMeasure_def] at hint ⊢
  rw [Measure.integral_compProd hint]
  congr 1 with x₁
  dsimp only
  rw [integral_const_mul, pseudoPoissonKernel_apply,
    TauCeti.Probability.integral_natCast_poissonMeasure]

/-- Law of total variance for `X₂`: `Var(X₂) = E[X₂] + Var(lam2(X₁))`. -/
theorem variance_snd_pseudoPoissonMeasure (lam1 : ℝ≥0) (lam2 : ℕ → ℝ≥0)
    (hlam2 : MemLp (fun x₁ : ℕ ↦ (lam2 x₁ : ℝ)) 2 (poissonMeasure lam1)) :
    Var[fun p : ℕ × ℕ ↦ (p.2 : ℝ); pseudoPoissonMeasure lam1 lam2] =
      (∫ p : ℕ × ℕ, (p.2 : ℝ) ∂pseudoPoissonMeasure lam1 lam2) +
        Var[fun x₁ : ℕ ↦ (lam2 x₁ : ℝ); poissonMeasure lam1] := by
  have h2 : MemLp (fun p : ℕ × ℕ ↦ (p.2 : ℝ)) 2 (pseudoPoissonMeasure lam1 lam2) :=
    (memLp_snd_pseudoPoissonMeasure_iff lam1 lam2).mpr hlam2
  have hsq_int : Integrable (fun p : ℕ × ℕ ↦ (p.2 : ℝ) ^ 2) (pseudoPoissonMeasure lam1 lam2) :=
    (memLp_two_iff_integrable_sq measurable_natCast_snd.aestronglyMeasurable).mp h2
  have hsq_eval : ∫ p : ℕ × ℕ, (p.2 : ℝ) ^ 2 ∂pseudoPoissonMeasure lam1 lam2 =
      ∫ x₁ : ℕ, ((lam2 x₁ : ℝ) ^ 2 + (lam2 x₁ : ℝ)) ∂poissonMeasure lam1 := by
    rw [pseudoPoissonMeasure_def] at hsq_int ⊢
    rw [Measure.integral_compProd hsq_int]
    congr 1 with x₁
    rw [pseudoPoissonKernel_apply]
    exact integral_sq_poissonMeasure (lam2 x₁)
  have hlam2_sq : Integrable (fun x₁ : ℕ ↦ (lam2 x₁ : ℝ) ^ 2) (poissonMeasure lam1) :=
    (memLp_two_iff_integrable_sq measurable_from_nat.aestronglyMeasurable).mp hlam2
  have hlam2_int : Integrable (fun x₁ : ℕ ↦ (lam2 x₁ : ℝ)) (poissonMeasure lam1) :=
    hlam2.integrable one_le_two
  rw [variance_eq_sub h2, variance_eq_sub hlam2]
  simp only [Pi.pow_apply]
  rw [hsq_eval, integral_add hlam2_sq hlam2_int,
    integral_snd_pseudoPoissonMeasure lam1 lam2 hlam2_int]
  ring

/-- Covariance identity: `Cov(X₁, X₂) = Cov(X₁, lam2(X₁))`. -/
theorem covariance_pseudoPoissonMeasure_eq_covariance_rate (lam1 : ℝ≥0) (lam2 : ℕ → ℝ≥0)
    (hlam2 : MemLp (fun x₁ : ℕ ↦ (lam2 x₁ : ℝ)) 2 (poissonMeasure lam1)) :
    cov[fun p : ℕ × ℕ ↦ (p.1 : ℝ), fun p : ℕ × ℕ ↦ (p.2 : ℝ);
        pseudoPoissonMeasure lam1 lam2] =
      cov[fun x₁ : ℕ ↦ (x₁ : ℝ), fun x₁ : ℕ ↦ (lam2 x₁ : ℝ); poissonMeasure lam1] := by
  have h1 : MemLp (fun p : ℕ × ℕ ↦ (p.1 : ℝ)) 2 (pseudoPoissonMeasure lam1 lam2) :=
    memLp_fst_pseudoPoissonMeasure lam1 lam2
  have h2 : MemLp (fun p : ℕ × ℕ ↦ (p.2 : ℝ)) 2 (pseudoPoissonMeasure lam1 lam2) :=
    (memLp_snd_pseudoPoissonMeasure_iff lam1 lam2).mpr hlam2
  have h1p : MemLp (fun x₁ : ℕ ↦ (x₁ : ℝ)) 2 (poissonMeasure lam1) :=
    memLp_natCast_poissonMeasure lam1
  have hlam2_int : Integrable (fun x₁ : ℕ ↦ (lam2 x₁ : ℝ)) (poissonMeasure lam1) :=
    hlam2.integrable one_le_two
  rw [covariance_eq_sub h1 h2, covariance_eq_sub h1p hlam2]
  simp only [Pi.mul_apply]
  rw [integral_fst_mul_snd_pseudoPoissonMeasure lam1 lam2 hlam2,
    integral_fst_pseudoPoissonMeasure, integral_snd_pseudoPoissonMeasure lam1 lam2 hlam2_int,
    TauCeti.Probability.integral_natCast_poissonMeasure]

/-- Series formula for covariance (`main.tex:148-154`):
`Cov(X₁, X₂) = ∑' i, lam1 * (exp (-lam1) * lam1 ^ i / i !) * (lam2 (i + 1) - lam2 i)`. -/
theorem covariance_pseudoPoissonMeasure_eq_tsum (lam1 : ℝ≥0) (lam2 : ℕ → ℝ≥0)
    (hlam2 : MemLp (fun x₁ : ℕ ↦ (lam2 x₁ : ℝ)) 2 (poissonMeasure lam1)) :
    cov[fun p : ℕ × ℕ ↦ (p.1 : ℝ), fun p : ℕ × ℕ ↦ (p.2 : ℝ);
        pseudoPoissonMeasure lam1 lam2] =
      ∑' i : ℕ, (lam1 : ℝ) * (exp (-(lam1 : ℝ)) * (lam1 : ℝ) ^ i / (i ! : ℝ)) *
        ((lam2 (i + 1) : ℝ) - (lam2 i : ℝ)) := by
  rw [covariance_pseudoPoissonMeasure_eq_covariance_rate lam1 lam2 hlam2]
  have h1p : MemLp (fun x₁ : ℕ ↦ (x₁ : ℝ)) 2 (poissonMeasure lam1) :=
    memLp_natCast_poissonMeasure lam1
  have hlam2_int : Integrable (fun x₁ : ℕ ↦ (lam2 x₁ : ℝ)) (poissonMeasure lam1) :=
    hlam2.integrable one_le_two
  have hmul_int : Integrable (fun x₁ : ℕ ↦ (x₁ : ℝ) * (lam2 x₁ : ℝ)) (poissonMeasure lam1) :=
    h1p.integrable_mul hlam2
  rw [covariance_eq_sub h1p hlam2, TauCeti.Probability.integral_natCast_poissonMeasure]
  simp only [Pi.mul_apply]
  rw [integral_poissonMeasure' hmul_int, integral_poissonMeasure' hlam2_int]
  have hs_shift : HasSum
      (fun i : ℕ ↦ (lam1 : ℝ) * (exp (-(lam1 : ℝ)) * (lam1 : ℝ) ^ i / (i ! : ℝ)) *
        (lam2 (i + 1) : ℝ))
      (∑' i : ℕ, (exp (-(lam1 : ℝ)) * (lam1 : ℝ) ^ i / (i ! : ℝ)) •
        ((i : ℝ) * (lam2 i : ℝ))) := by
    have hsum := hasSum_integral_poissonMeasure hmul_int
    rw [integral_poissonMeasure' hmul_int] at hsum
    rw [← hasSum_nat_add_iff' 1] at hsum
    simp only [Finset.sum_range_one, Nat.cast_zero, zero_mul, smul_zero, sub_zero] at hsum
    refine hsum.congr_fun fun i ↦ ?_
    simp only [smul_eq_mul]
    rw [Nat.factorial_succ]
    push_cast
    have hfac : ((i ! : ℝ)) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
    have hi1 : (i : ℝ) + 1 ≠ 0 := by positivity
    field_simp
    ring
  have hs_base : HasSum
      (fun i : ℕ ↦ (lam1 : ℝ) * (exp (-(lam1 : ℝ)) * (lam1 : ℝ) ^ i / (i ! : ℝ)) *
        (lam2 i : ℝ))
      ((lam1 : ℝ) * ∑' i : ℕ, (exp (-(lam1 : ℝ)) * (lam1 : ℝ) ^ i / (i ! : ℝ)) •
        (lam2 i : ℝ)) := by
    have hsum := (hasSum_integral_poissonMeasure hlam2_int).mul_left (lam1 : ℝ)
    rw [integral_poissonMeasure' hlam2_int] at hsum
    refine hsum.congr_fun fun i ↦ ?_
    simp only [smul_eq_mul]
    ring
  have hsub := hs_shift.sub hs_base
  rw [← hsub.tsum_eq]
  congr 1 with i
  ring

/-! ### Overdispersion and correlation sign theorems (Section 1) -/

/-- **Theorem 2 (`thm:poisson_var`, `main.tex:163-164`)** on `pseudoPoissonMeasure`:
`E[X₂] ≤ Var(X₂)`. -/
theorem mean_le_var_snd_pseudoPoissonMeasure (lam1 : ℝ≥0) (lam2 : ℕ → ℝ≥0)
    (hlam2 : MemLp (fun x₁ : ℕ ↦ (lam2 x₁ : ℝ)) 2 (poissonMeasure lam1)) :
    (∫ p : ℕ × ℕ, (p.2 : ℝ) ∂pseudoPoissonMeasure lam1 lam2) ≤
      Var[fun p : ℕ × ℕ ↦ (p.2 : ℝ); pseudoPoissonMeasure lam1 lam2] := by
  rw [variance_snd_pseudoPoissonMeasure lam1 lam2 hlam2]
  exact le_add_of_nonneg_right (variance_nonneg _ _)

/-- **Theorem 2 (`thm:poisson_var`, `main.tex:163-164`)** first part for general `(X₁, X₂)`:
`Var(X₁) = E[X₁]`. -/
theorem IsBivariatePseudoPoisson.var_fst_eq_mean {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X₁ X₂ : Ω → ℕ} {lam1 : ℝ≥0} {lam2 : ℕ → ℝ≥0}
    (h : IsBivariatePseudoPoisson P X₁ X₂ lam1 lam2) :
    Var[fun ω ↦ (X₁ ω : ℝ); P] = ∫ ω, (X₁ ω : ℝ) ∂P := by
  have h1 : HasLaw X₁ (poissonMeasure lam1) P := h.hasLaw_fst
  have hlaw : HasLaw (fun ω ↦ (X₁ ω : ℝ)) ((poissonMeasure lam1).map (Nat.cast : ℕ → ℝ)) P :=
    (hasLaw_map measurable_from_nat.aemeasurable).fun_comp h1
  rw [hlaw.variance_eq, hlaw.integral_eq,
    TauCeti.Probability.variance_id_map_cast_poissonMeasure,
    TauCeti.Probability.integral_id_map_cast_poissonMeasure]

/-- **Theorem 2 (`thm:poisson_var`, `main.tex:163-164`)** second part for general `(X₁, X₂)`:
under finite second moments of `lam2(X₁)`, `E[X₂] ≤ Var(X₂)`. -/
theorem IsBivariatePseudoPoisson.mean_le_var_snd {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X₁ X₂ : Ω → ℕ} {lam1 : ℝ≥0} {lam2 : ℕ → ℝ≥0}
    (h : IsBivariatePseudoPoisson P X₁ X₂ lam1 lam2)
    (hlam2 : MemLp (fun x₁ : ℕ ↦ (lam2 x₁ : ℝ)) 2 (poissonMeasure lam1)) :
    ∫ ω, (X₂ ω : ℝ) ∂P ≤ Var[fun ω ↦ (X₂ ω : ℝ); P] := by
  have hmeas : AEMeasurable (fun ω ↦ (X₁ ω, X₂ ω)) P := h.aemeasurable
  have hE : ∫ ω, (X₂ ω : ℝ) ∂P =
      ∫ p : ℕ × ℕ, (p.2 : ℝ) ∂pseudoPoissonMeasure lam1 lam2 := by
    rw [← h.map_eq, integral_map hmeas measurable_natCast_snd.aestronglyMeasurable]
  have hV : Var[fun ω ↦ (X₂ ω : ℝ); P] =
      Var[fun p : ℕ × ℕ ↦ (p.2 : ℝ); pseudoPoissonMeasure lam1 lam2] := by
    rw [← h.map_eq, variance_map measurable_natCast_snd.aemeasurable hmeas]
    rfl
  rw [hE, hV]
  exact mean_le_var_snd_pseudoPoissonMeasure lam1 lam2 hlam2

private lemma summable_cov_series (lam1 : ℝ≥0) (lam2 : ℕ → ℝ≥0)
    (hlam2 : MemLp (fun x₁ : ℕ ↦ (lam2 x₁ : ℝ)) 2 (poissonMeasure lam1)) :
    Summable (fun i : ℕ ↦
      (lam1 : ℝ) * (exp (-(lam1 : ℝ)) * (lam1 : ℝ) ^ i / (i ! : ℝ)) *
        ((lam2 (i + 1) : ℝ) - (lam2 i : ℝ))) := by
  have h1p : MemLp (fun x₁ : ℕ ↦ (x₁ : ℝ)) 2 (poissonMeasure lam1) :=
    memLp_natCast_poissonMeasure lam1
  have hlam2_int : Integrable (fun x₁ : ℕ ↦ (lam2 x₁ : ℝ)) (poissonMeasure lam1) :=
    hlam2.integrable one_le_two
  have hmul_int : Integrable (fun x₁ : ℕ ↦ (x₁ : ℝ) * (lam2 x₁ : ℝ)) (poissonMeasure lam1) :=
    h1p.integrable_mul hlam2
  have hs1 := (hasSum_integral_poissonMeasure hmul_int).summable
  rw [← summable_nat_add_iff 1] at hs1
  have hs1' : Summable (fun i : ℕ ↦
      (lam1 : ℝ) * (exp (-(lam1 : ℝ)) * (lam1 : ℝ) ^ i / (i ! : ℝ)) * (lam2 (i + 1) : ℝ)) := by
    refine hs1.congr fun i ↦ ?_
    simp only [smul_eq_mul]
    rw [Nat.factorial_succ]
    push_cast
    have hfac : ((i ! : ℝ)) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
    have hi1 : (i : ℝ) + 1 ≠ 0 := by positivity
    field_simp
    ring
  have hs2 : Summable (fun i : ℕ ↦
      (lam1 : ℝ) * (exp (-(lam1 : ℝ)) * (lam1 : ℝ) ^ i / (i ! : ℝ)) * (lam2 i : ℝ)) := by
    refine ((hasSum_integral_poissonMeasure hlam2_int).summable.mul_left (lam1 : ℝ)).congr
      fun i ↦ ?_
    simp only [smul_eq_mul]
    ring
  refine (hs1'.sub hs2).congr fun i ↦ ?_
  ring

private lemma covariance_pos_of_strictMono (lam1 : ℝ≥0) (lam2 : ℕ → ℝ≥0)
    (hlam1 : 0 < lam1) (hmono : StrictMono lam2)
    (hlam2 : MemLp (fun x₁ : ℕ ↦ (lam2 x₁ : ℝ)) 2 (poissonMeasure lam1)) :
    0 < cov[fun p : ℕ × ℕ ↦ (p.1 : ℝ), fun p : ℕ × ℕ ↦ (p.2 : ℝ);
      pseudoPoissonMeasure lam1 lam2] := by
  rw [covariance_pseudoPoissonMeasure_eq_tsum lam1 lam2 hlam2]
  have hs := summable_cov_series lam1 lam2 hlam2
  have hterm_nonneg : ∀ i : ℕ, 0 ≤ (lam1 : ℝ) * (exp (-(lam1 : ℝ)) * (lam1 : ℝ) ^ i / (i ! : ℝ)) *
      ((lam2 (i + 1) : ℝ) - (lam2 i : ℝ)) := by
    intro i
    have hdiff : 0 < (lam2 (i + 1) : ℝ) - (lam2 i : ℝ) := by
      have := hmono (Nat.lt_succ_self i)
      exact sub_pos.mpr (by exact_mod_cast this)
    positivity
  have h0_pos : 0 < (lam1 : ℝ) * (exp (-(lam1 : ℝ)) * (lam1 : ℝ) ^ 0 / ((0 : ℕ)! : ℝ)) *
      ((lam2 1 : ℝ) - (lam2 0 : ℝ)) := by
    have hdiff : 0 < (lam2 1 : ℝ) - (lam2 0 : ℝ) :=
      sub_pos.mpr (by exact_mod_cast hmono Nat.zero_lt_one)
    have hlam1_pos : (0 : ℝ) < lam1 := by exact_mod_cast hlam1
    positivity
  exact hs.tsum_pos hterm_nonneg 0 h0_pos

private lemma covariance_neg_of_strictAnti (lam1 : ℝ≥0) (lam2 : ℕ → ℝ≥0)
    (hlam1 : 0 < lam1) (hanti : StrictAnti lam2)
    (hlam2 : MemLp (fun x₁ : ℕ ↦ (lam2 x₁ : ℝ)) 2 (poissonMeasure lam1)) :
    cov[fun p : ℕ × ℕ ↦ (p.1 : ℝ), fun p : ℕ × ℕ ↦ (p.2 : ℝ);
      pseudoPoissonMeasure lam1 lam2] < 0 := by
  rw [covariance_pseudoPoissonMeasure_eq_tsum lam1 lam2 hlam2]
  have hs := (summable_cov_series lam1 lam2 hlam2).neg
  have hterm_nonneg : ∀ i : ℕ, 0 ≤ -((lam1 : ℝ) * (exp (-(lam1 : ℝ)) * (lam1 : ℝ) ^ i / (i ! : ℝ)) *
      ((lam2 (i + 1) : ℝ) - (lam2 i : ℝ))) := by
    intro i
    have hdiff : 0 < (lam2 i : ℝ) - (lam2 (i + 1) : ℝ) :=
      sub_pos.mpr (by exact_mod_cast hanti (Nat.lt_succ_self i))
    have hmul : 0 ≤ (lam1 : ℝ) * (exp (-(lam1 : ℝ)) * (lam1 : ℝ) ^ i / (i ! : ℝ)) *
        ((lam2 i : ℝ) - (lam2 (i + 1) : ℝ)) := by positivity
    linarith
  have h0_pos : 0 < -((lam1 : ℝ) * (exp (-(lam1 : ℝ)) * (lam1 : ℝ) ^ 0 / ((0 : ℕ)! : ℝ)) *
      ((lam2 1 : ℝ) - (lam2 0 : ℝ))) := by
    have hdiff : 0 < (lam2 0 : ℝ) - (lam2 1 : ℝ) :=
      sub_pos.mpr (by exact_mod_cast hanti Nat.zero_lt_one)
    have hlam1_pos : (0 : ℝ) < lam1 := by exact_mod_cast hlam1
    have hmul : 0 < (lam1 : ℝ) * (exp (-(lam1 : ℝ)) * (lam1 : ℝ) ^ 0 / ((0 : ℕ)! : ℝ)) *
        ((lam2 0 : ℝ) - (lam2 1 : ℝ)) := by positivity
    linarith
  have hneg : 0 < ∑' i : ℕ, -((lam1 : ℝ) * (exp (-(lam1 : ℝ)) * (lam1 : ℝ) ^ i / (i ! : ℝ)) *
      ((lam2 (i + 1) : ℝ) - (lam2 i : ℝ))) :=
    hs.tsum_pos hterm_nonneg 0 h0_pos
  rw [tsum_neg] at hneg
  linarith

/-- **Theorem 1 (`thm:rho_postive`, `main.tex:142-156`)** on `pseudoPoissonMeasure`:
if `0 < lam1` and `lam2` is strictly increasing (with finite second moment under
`poissonMeasure lam1`), then `0 < pearsonCorr X₁ X₂ (pseudoPoissonMeasure lam1 lam2)`. -/
theorem pearsonCorr_pos_of_strictMono (lam1 : ℝ≥0) (lam2 : ℕ → ℝ≥0)
    (hlam1 : 0 < lam1) (hmono : StrictMono lam2)
    (hlam2 : MemLp (fun x₁ : ℕ ↦ (lam2 x₁ : ℝ)) 2 (poissonMeasure lam1)) :
    0 < pearsonCorr (fun p : ℕ × ℕ ↦ (p.1 : ℝ)) (fun p : ℕ × ℕ ↦ (p.2 : ℝ))
      (pseudoPoissonMeasure lam1 lam2) := by
  have hcov := covariance_pos_of_strictMono lam1 lam2 hlam1 hmono hlam2
  have hv1 : 0 < Var[fun p : ℕ × ℕ ↦ (p.1 : ℝ); pseudoPoissonMeasure lam1 lam2] := by
    rw [variance_fst_pseudoPoissonMeasure]; exact_mod_cast hlam1
  have hv2 : 0 < Var[fun p : ℕ × ℕ ↦ (p.2 : ℝ); pseudoPoissonMeasure lam1 lam2] := by
    have h1 := memLp_fst_pseudoPoissonMeasure lam1 lam2
    have h2 := (memLp_snd_pseudoPoissonMeasure_iff lam1 lam2).mpr hlam2
    have hcs := covariance_sq_le_variance_mul h1 h2
    have hcov_sq : 0 < cov[fun p : ℕ × ℕ ↦ (p.1 : ℝ), fun p : ℕ × ℕ ↦ (p.2 : ℝ);
        pseudoPoissonMeasure lam1 lam2] ^ 2 := sq_pos_of_pos hcov
    have hprod_pos : 0 < Var[fun p : ℕ × ℕ ↦ (p.1 : ℝ); pseudoPoissonMeasure lam1 lam2] *
        Var[fun p : ℕ × ℕ ↦ (p.2 : ℝ); pseudoPoissonMeasure lam1 lam2] := hcov_sq.trans_le hcs
    exact (mul_pos_iff_of_pos_left hv1).mp hprod_pos
  rw [pearsonCorr_def]
  exact div_pos hcov (mul_pos (Real.sqrt_pos.mpr hv1) (Real.sqrt_pos.mpr hv2))

/-- **Theorem 1 (`thm:rho_postive`, `main.tex:142-156`)** lifted to general `(X₁, X₂)`:
if `0 < lam1` and `lam2` is strictly increasing (with finite second moment under
`poissonMeasure lam1`), then `0 < pearsonCorr (fun ω ↦ (X₁ ω : ℝ)) (fun ω ↦ (X₂ ω : ℝ)) P`. -/
theorem IsBivariatePseudoPoisson.pearsonCorr_pos_of_strictMono {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X₁ X₂ : Ω → ℕ} {lam1 : ℝ≥0} {lam2 : ℕ → ℝ≥0}
    (h : IsBivariatePseudoPoisson P X₁ X₂ lam1 lam2)
    (hlam1 : 0 < lam1) (hmono : StrictMono lam2)
    (hlam2 : MemLp (fun x₁ : ℕ ↦ (lam2 x₁ : ℝ)) 2 (poissonMeasure lam1)) :
    0 < pearsonCorr (fun ω ↦ (X₁ ω : ℝ)) (fun ω ↦ (X₂ ω : ℝ)) P := by
  have hmeas : AEMeasurable (fun ω ↦ (X₁ ω, X₂ ω)) P := h.aemeasurable
  have hcov : cov[fun ω ↦ (X₁ ω : ℝ), fun ω ↦ (X₂ ω : ℝ); P] =
      cov[fun p : ℕ × ℕ ↦ (p.1 : ℝ), fun p : ℕ × ℕ ↦ (p.2 : ℝ);
        pseudoPoissonMeasure lam1 lam2] := by
    rw [← h.map_eq, covariance_map measurable_natCast_fst.aestronglyMeasurable
      measurable_natCast_snd.aestronglyMeasurable hmeas]
    rfl
  have hv1 : Var[fun ω ↦ (X₁ ω : ℝ); P] =
      Var[fun p : ℕ × ℕ ↦ (p.1 : ℝ); pseudoPoissonMeasure lam1 lam2] := by
    rw [← h.map_eq, variance_map measurable_natCast_fst.aemeasurable hmeas]
    rfl
  have hv2 : Var[fun ω ↦ (X₂ ω : ℝ); P] =
      Var[fun p : ℕ × ℕ ↦ (p.2 : ℝ); pseudoPoissonMeasure lam1 lam2] := by
    rw [← h.map_eq, variance_map measurable_natCast_snd.aemeasurable hmeas]
    rfl
  rw [pearsonCorr_def, hcov, hv1, hv2, ← pearsonCorr_def]
  exact Papers.arxiv_2511_14741.pearsonCorr_pos_of_strictMono lam1 lam2 hlam1 hmono hlam2

/-- **Theorem 1 converse (`main.tex:157`)**: if `0 < lam1` and `lam2` is strictly decreasing
(with finite second moment), then `pearsonCorr` is strictly negative. -/
theorem IsBivariatePseudoPoisson.pearsonCorr_neg_of_strictAnti {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X₁ X₂ : Ω → ℕ} {lam1 : ℝ≥0} {lam2 : ℕ → ℝ≥0}
    (h : IsBivariatePseudoPoisson P X₁ X₂ lam1 lam2)
    (hlam1 : 0 < lam1) (hanti : StrictAnti lam2)
    (hlam2 : MemLp (fun x₁ : ℕ ↦ (lam2 x₁ : ℝ)) 2 (poissonMeasure lam1)) :
    pearsonCorr (fun ω ↦ (X₁ ω : ℝ)) (fun ω ↦ (X₂ ω : ℝ)) P < 0 := by
  have hmeas : AEMeasurable (fun ω ↦ (X₁ ω, X₂ ω)) P := h.aemeasurable
  have hcov : cov[fun ω ↦ (X₁ ω : ℝ), fun ω ↦ (X₂ ω : ℝ); P] =
      cov[fun p : ℕ × ℕ ↦ (p.1 : ℝ), fun p : ℕ × ℕ ↦ (p.2 : ℝ);
        pseudoPoissonMeasure lam1 lam2] := by
    rw [← h.map_eq, covariance_map measurable_natCast_fst.aestronglyMeasurable
      measurable_natCast_snd.aestronglyMeasurable hmeas]
    rfl
  have hv1 : Var[fun ω ↦ (X₁ ω : ℝ); P] =
      Var[fun p : ℕ × ℕ ↦ (p.1 : ℝ); pseudoPoissonMeasure lam1 lam2] := by
    rw [← h.map_eq, variance_map measurable_natCast_fst.aemeasurable hmeas]
    rfl
  have hv2 : Var[fun ω ↦ (X₂ ω : ℝ); P] =
      Var[fun p : ℕ × ℕ ↦ (p.2 : ℝ); pseudoPoissonMeasure lam1 lam2] := by
    rw [← h.map_eq, variance_map measurable_natCast_snd.aemeasurable hmeas]
    rfl
  have hcov_neg := covariance_neg_of_strictAnti lam1 lam2 hlam1 hanti hlam2
  have hv1_pos : 0 < Var[fun p : ℕ × ℕ ↦ (p.1 : ℝ); pseudoPoissonMeasure lam1 lam2] := by
    rw [variance_fst_pseudoPoissonMeasure]; exact_mod_cast hlam1
  have hv2_pos : 0 < Var[fun p : ℕ × ℕ ↦ (p.2 : ℝ); pseudoPoissonMeasure lam1 lam2] := by
    have h1 := memLp_fst_pseudoPoissonMeasure lam1 lam2
    have h2 := (memLp_snd_pseudoPoissonMeasure_iff lam1 lam2).mpr hlam2
    have hcs := covariance_sq_le_variance_mul h1 h2
    have hcov_sq : 0 < cov[fun p : ℕ × ℕ ↦ (p.1 : ℝ), fun p : ℕ × ℕ ↦ (p.2 : ℝ);
        pseudoPoissonMeasure lam1 lam2] ^ 2 := sq_pos_of_neg hcov_neg
    have hprod_pos : 0 < Var[fun p : ℕ × ℕ ↦ (p.1 : ℝ); pseudoPoissonMeasure lam1 lam2] *
        Var[fun p : ℕ × ℕ ↦ (p.2 : ℝ); pseudoPoissonMeasure lam1 lam2] := hcov_sq.trans_le hcs
    exact (mul_pos_iff_of_pos_left hv1_pos).mp hprod_pos
  rw [pearsonCorr_def, hcov, hv1, hv2]
  exact div_neg_of_neg_of_pos hcov_neg (mul_pos (Real.sqrt_pos.mpr hv1_pos)
    (Real.sqrt_pos.mpr hv2_pos))

/-- **Theorem 1 constant case (`main.tex:158`)**: if `lam2` is constant, then `pearsonCorr = 0`. -/
theorem IsBivariatePseudoPoisson.pearsonCorr_eq_zero_of_const {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X₁ X₂ : Ω → ℕ} {lam1 : ℝ≥0} {lam2 : ℕ → ℝ≥0}
    (h : IsBivariatePseudoPoisson P X₁ X₂ lam1 lam2) (c : ℝ≥0) (hc : ∀ x₁ : ℕ, lam2 x₁ = c) :
    pearsonCorr (fun ω ↦ (X₁ ω : ℝ)) (fun ω ↦ (X₂ ω : ℝ)) P = 0 := by
  have hmem : MemLp (fun x₁ : ℕ ↦ (lam2 x₁ : ℝ)) 2 (poissonMeasure lam1) := by
    have heq : (fun x₁ : ℕ ↦ (lam2 x₁ : ℝ)) = fun _ ↦ (c : ℝ) := funext fun x₁ ↦ by rw [hc]
    rw [heq]
    exact memLp_const (c : ℝ)
  have hmeas : AEMeasurable (fun ω ↦ (X₁ ω, X₂ ω)) P := h.aemeasurable
  have hcov_map : cov[fun ω ↦ (X₁ ω : ℝ), fun ω ↦ (X₂ ω : ℝ); P] =
      cov[fun p : ℕ × ℕ ↦ (p.1 : ℝ), fun p : ℕ × ℕ ↦ (p.2 : ℝ);
        pseudoPoissonMeasure lam1 lam2] := by
    rw [← h.map_eq, covariance_map measurable_natCast_fst.aestronglyMeasurable
      measurable_natCast_snd.aestronglyMeasurable hmeas]
    rfl
  have hcov : cov[fun ω ↦ (X₁ ω : ℝ), fun ω ↦ (X₂ ω : ℝ); P] = 0 := by
    rw [hcov_map, covariance_pseudoPoissonMeasure_eq_covariance_rate lam1 lam2 hmem]
    have heq : (fun x₁ : ℕ ↦ (lam2 x₁ : ℝ)) = fun _ ↦ (c : ℝ) := funext fun x₁ ↦ by rw [hc]
    rw [heq, covariance_const_right]
  rw [pearsonCorr_def, hcov, zero_div]

/-- Non-vacuity witness: `lam1 = 1` and `lam2 i = i + 1` satisfy all hypotheses of
`pearsonCorr_pos_of_strictMono`, yielding strictly positive correlation and overdispersion. -/
theorem pseudoPoisson_nonvacuity_witness :
    0 < pearsonCorr (fun p : ℕ × ℕ ↦ (p.1 : ℝ)) (fun p : ℕ × ℕ ↦ (p.2 : ℝ))
      (pseudoPoissonMeasure 1 (fun i : ℕ ↦ (i : ℝ≥0) + 1)) ∧
    (∫ p : ℕ × ℕ, (p.2 : ℝ) ∂pseudoPoissonMeasure 1 (fun i : ℕ ↦ (i : ℝ≥0) + 1)) ≤
      Var[fun p : ℕ × ℕ ↦ (p.2 : ℝ); pseudoPoissonMeasure 1 (fun i : ℕ ↦ (i : ℝ≥0) + 1)] := by
  have hmem : MemLp (fun x₁ : ℕ ↦ (((x₁ : ℝ≥0) + 1 : ℝ≥0) : ℝ)) 2 (poissonMeasure 1) := by
    have hadd : MemLp (fun x₁ : ℕ ↦ (x₁ : ℝ) + (1 : ℝ)) 2 (poissonMeasure 1) :=
      (memLp_natCast_poissonMeasure 1).add (memLp_const 1)
    simpa only [NNReal.coe_add, NNReal.coe_natCast, NNReal.coe_one] using hadd
  have hmono : StrictMono (fun i : ℕ ↦ (i : ℝ≥0) + 1) := by
    intro a b hab
    exact NNReal.coe_lt_coe.mp (by push_cast; exact_mod_cast Nat.add_lt_add_right hab 1)
  refine ⟨(isBivariatePseudoPoisson_prod 1 _).pearsonCorr_pos_of_strictMono
    zero_lt_one hmono hmem,
    mean_le_var_snd_pseudoPoissonMeasure 1 _ hmem⟩

/-! ### Empirical sample moments for bivariate count data (`main.tex:295-300`) -/

/-- Sample mean `M₁ = (1 / n) ∑ x₁ᵢ` of the first coordinate (`main.tex:296`). -/
noncomputable def sampleMeanFst (n : ℕ) (x : Fin n → ℕ × ℕ) : ℝ :=
  (∑ i : Fin n, ((x i).1 : ℝ)) / (n : ℝ)

/-- Definitional unfolding of `sampleMeanFst`. -/
theorem sampleMeanFst_def (n : ℕ) (x : Fin n → ℕ × ℕ) :
    sampleMeanFst n x = (∑ i : Fin n, ((x i).1 : ℝ)) / (n : ℝ) := by
  rfl

/-- Sample mean `M₂ = (1 / n) ∑ x₂ᵢ` of the second coordinate (`main.tex:297`). -/
noncomputable def sampleMeanSnd (n : ℕ) (x : Fin n → ℕ × ℕ) : ℝ :=
  (∑ i : Fin n, ((x i).2 : ℝ)) / (n : ℝ)

/-- Definitional unfolding of `sampleMeanSnd`. -/
theorem sampleMeanSnd_def (n : ℕ) (x : Fin n → ℕ × ℕ) :
    sampleMeanSnd n x = (∑ i : Fin n, ((x i).2 : ℝ)) / (n : ℝ) := by
  rfl

/-- Sample covariance `S₁₂ = (1 / n) ∑ (x₁ᵢ - M₁)(x₂ᵢ - M₂)` (`main.tex:298`). -/
noncomputable def sampleCov (n : ℕ) (x : Fin n → ℕ × ℕ) : ℝ :=
  (∑ i : Fin n, (((x i).1 : ℝ) - sampleMeanFst n x) *
    (((x i).2 : ℝ) - sampleMeanSnd n x)) / (n : ℝ)

/-- Definitional unfolding of `sampleCov`. -/
theorem sampleCov_def (n : ℕ) (x : Fin n → ℕ × ℕ) :
    sampleCov n x = (∑ i : Fin n, (((x i).1 : ℝ) - sampleMeanFst n x) *
      (((x i).2 : ℝ) - sampleMeanSnd n x)) / (n : ℝ) := by
  rfl

/-- Sample variance `S₂₂ = (1 / n) ∑ (x₂ᵢ - M₂)²` of the second coordinate (`main.tex:299`). -/
noncomputable def sampleVarSnd (n : ℕ) (x : Fin n → ℕ × ℕ) : ℝ :=
  (∑ i : Fin n, (((x i).2 : ℝ) - sampleMeanSnd n x) ^ 2) / (n : ℝ)

/-- Definitional unfolding of `sampleVarSnd`. -/
theorem sampleVarSnd_def (n : ℕ) (x : Fin n → ℕ × ℕ) :
    sampleVarSnd n x = (∑ i : Fin n, (((x i).2 : ℝ) - sampleMeanSnd n x) ^ 2) / (n : ℝ) := by
  rfl

/-- Nonnegativity of `sampleMeanFst`. -/
theorem sampleMeanFst_nonneg (n : ℕ) (x : Fin n → ℕ × ℕ) :
    0 ≤ sampleMeanFst n x := by
  rw [sampleMeanFst_def]
  exact div_nonneg (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- Nonnegativity of `sampleMeanSnd`. -/
theorem sampleMeanSnd_nonneg (n : ℕ) (x : Fin n → ℕ × ℕ) :
    0 ≤ sampleMeanSnd n x := by
  rw [sampleMeanSnd_def]
  exact div_nonneg (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- Nonnegativity of `sampleVarSnd`. -/
theorem sampleVarSnd_nonneg (n : ℕ) (x : Fin n → ℕ × ℕ) :
    0 ≤ sampleVarSnd n x := by
  rw [sampleVarSnd_def]
  exact div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Nat.cast_nonneg _)

end Papers.arxiv_2511_14741

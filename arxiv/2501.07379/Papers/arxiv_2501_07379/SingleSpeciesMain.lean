module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manh Hong Duong, Fabian Spill, Blaine van
   Rensburg, "Eco-evolutionary dynamics of a trait-structured predator-prey model",
   arXiv:2501.07379, https://arxiv.org/abs/2501.07379. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.FiniteMeasure
public import Mathlib.Topology.CompactOpen
public import Papers.arxiv_2501_07379.Defs
public import Papers.arxiv_2501_07379.MeasureConvergence

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Papers.arxiv_2501_07379.GaussianInitialData
import Papers.arxiv_2501_07379.GaussianWasserstein
import Papers.arxiv_2501_07379.GlobalExistence
import Papers.arxiv_2501_07379.HigherMomentBounds
import Papers.arxiv_2501_07379.KPPLemma
import Papers.arxiv_2501_07379.MeanTraitODE
import Papers.arxiv_2501_07379.MomentEquations
import Papers.arxiv_2501_07379.MortalityInterpolations
import Papers.arxiv_2501_07379.ReproductionMoments
import Papers.arxiv_2501_07379.ShiftedMoments
import Papers.arxiv_2501_07379.WassersteinContraction
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.KantorovichRubinstein
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Space

/-!
# Single-Species Main Asymptotic Theorem and Concrete Non-Vacuity Witness

This module formalizes the single-species main results of `arXiv:2501.07379` (*Eco-evolutionary
dynamics of a trait-structured predator-prey model*, by Manh Hong Duong, Fabian Spill, and Blaine
van Rensburg): the Section 3.5 reproduction-term duality estimate, the global-in-time `W₁`
Gaussian approximation theorem (Theorem 1(i)), the quantitative population-size convergence rate
and compact-open weak measure convergence to `t ↦ ρ(t) δ_{Z₀(t)}` (Theorem 1(ii), using the
repaired limiting population formula `ρ(t) = (r₀(t) - m₀(Z₀(t) - X₀(t), t)) / κ`), and a concrete
non-degenerate moving-optimum classical PDE family witnessing joint satisfiability of all
hypotheses `(H0)–(H9)`. All proofs hold under standard Lean axioms.

## Main definitions and results

* `abs_integral_sub_reproduction_traitMeasure_le`: Section 3.5 duality estimate for the
  reproduction difference `T_r` via the intermediate Gaussian centered at `meanTrait`.
* `theorem_singleSpecies_wasserstein`: global-in-time uniform `W₁` Gaussian approximation
  (`sup_{t ≥ 0} W₁(q_ε(t), g_ε(t)) ≤ K (W₁(q_{ε,0}, g_{ε,0}) + ε ^ (1 - δ))`).
* `singleSpeciesLimitPop`, `HasSingleSpeciesLimitConvergence`: limiting population size and
  quantitative convergence predicate for `(r_ε, m_ε, ∂ₓ m_ε, X_ε) → (r₀, m₀, ∂ₓ m₀, X₀)`.
* `theorem_singleSpecies_population_rate`: quantitative boundary-layer population convergence
  `|ρ_ε(t) - ρ(t)| ≤ K_ρ ε ^ (1 - δ)` on `[ε ^ β, ∞)`.
* `theorem_singleSpecies_measure_convergence`: compact-open weak convergence of continuous
  finite-measure curves in `C((0, ∞), FiniteMeasure ℝ)` to `t ↦ ρ(t) δ_{Z₀(t)}`.
* `singleSpecies_nonvacuity_witness`: explicit non-degenerate moving-optimum global solution
  family satisfying `(H0)–(H9)` and instantiating all three main results.
-/

public section

namespace Papers.arxiv_2501_07379

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

/-! ### 1. Reproduction-Term Duality Estimate (`T_r`) -/

private lemma integrable_mul_density_and_eq {f φ : ℝ → ℝ}
    (hf_nn : ∀ x, 0 ≤ f x) (hf_int : Integrable f)
    (hφ_int : Integrable φ (densityMeasure f)) :
    Integrable (fun x ↦ φ x * f x) ∧
      (∫ x, φ x * f x) = ∫ x, φ x ∂(densityMeasure f) := by
  have hf_aem : AEMeasurable (fun x ↦ ENNReal.ofReal (f x)) volume :=
    ENNReal.measurable_ofReal.comp_aemeasurable hf_int.aemeasurable
  have hfin : ∀ᵐ x ∂volume, ENNReal.ofReal (f x) < ∞ :=
    Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top
  rw [densityMeasure_apply] at hφ_int ⊢
  have hcongr : (fun x ↦ (ENNReal.ofReal (f x)).toReal • φ x) = fun x ↦ φ x * f x := by
    ext x; rw [ENNReal.toReal_ofReal (hf_nn x), smul_eq_mul, mul_comm]
  exact ⟨hcongr ▸ (integrable_withDensity_iff_integrable_smul₀' hf_aem hfin).mp hφ_int,
    by rw [integral_withDensity_eq_integral_toReal_smul₀ hf_aem hfin, hcongr]⟩

private lemma hasFiniteMoment_two_traitMeasure
    {ε κ : ℝ} {r : ℝ → ℝ} {mTilde : ℝ → ℝ → ℝ} {n₀ : ℝ → ℝ} {n : ℝ → ℝ → ℝ}
    (hsol : IsSingleSpeciesSolution ε κ r mTilde n₀ n) {t : ℝ} (ht : 0 ≤ t) :
    TauCeti.HasFiniteMoment 2 (traitMeasure n t) := by
  have : IsProbabilityMeasure (traitMeasure n t) := hsol.isProbabilityMeasure_traitMeasure ht
  have hq_nn := traitDist_nonneg hsol ht
  have hq_aem : AEMeasurable (fun x ↦ ENNReal.ofReal (traitDist n x t)) volume :=
    ENNReal.measurable_ofReal.comp_aemeasurable (integrable_traitDist hsol ht).aemeasurable
  rw [TauCeti.hasFiniteMoment_iff_lintegral_edist_rpow_ne_top (by norm_num) (by norm_num) (0 : ℝ),
    ENNReal.toReal_ofNat, traitMeasure_apply, densityMeasure_apply,
    lintegral_withDensity_eq_lintegral_mul₀ hq_aem
      (measurable_edist_right.pow_const 2).aemeasurable]
  have hlint : ∫⁻ x, ((fun x ↦ ENNReal.ofReal (traitDist n x t)) *
      fun x ↦ edist (0 : ℝ) x ^ (2 : ℝ)) x =
      ENNReal.ofReal (∫ x, |x| ^ 2 * traitDist n x t) := by
    rw [ofReal_integral_eq_lintegral_ofReal (integrable_pow_abs_mul_traitDist hsol 2 ht)
      (Eventually.of_forall fun x ↦ mul_nonneg (sq_nonneg _) (hq_nn x))]
    refine lintegral_congr fun x ↦ ?_
    rw [Pi.mul_apply, edist_dist, Real.dist_eq, zero_sub, abs_neg, ENNReal.rpow_two,
      ← ENNReal.ofReal_pow (abs_nonneg _), ← ENNReal.ofReal_mul (hq_nn x), mul_comm]
  rw [hlint]; exact ENNReal.ofReal_ne_top

private lemma integral_id_traitMeasure
    {ε κ : ℝ} {r : ℝ → ℝ} {mTilde : ℝ → ℝ → ℝ} {n₀ : ℝ → ℝ} {n : ℝ → ℝ → ℝ}
    (hsol : IsSingleSpeciesSolution ε κ r mTilde n₀ n) {t : ℝ} (ht : 0 ≤ t) :
    ∫ y, y ∂(traitMeasure n t) = meanTrait (traitDist n) t := by
  have hq_nn := traitDist_nonneg hsol ht
  have hq_aem : AEMeasurable (fun x ↦ ENNReal.ofReal (traitDist n x t)) volume :=
    ENNReal.measurable_ofReal.comp_aemeasurable (integrable_traitDist hsol ht).aemeasurable
  rw [traitMeasure_apply, densityMeasure_apply,
    integral_withDensity_eq_integral_toReal_smul₀ hq_aem
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top),
    meanTrait_apply]
  exact integral_congr_ae (Eventually.of_forall fun x ↦ by
    dsimp only; rw [ENNReal.toReal_ofReal (hq_nn x), smul_eq_mul, mul_comm])

private lemma integrable_reproductionOp_traitDist
    {ε κ : ℝ} {r : ℝ → ℝ} {mTilde : ℝ → ℝ → ℝ} {n₀ : ℝ → ℝ} {n : ℝ → ℝ → ℝ}
    (hsol : IsSingleSpeciesSolution ε κ r mTilde n₀ n) {t : ℝ} (ht : 0 ≤ t) :
    Integrable (reproductionOp ε (fun y ↦ traitDist n y t)) := by
  have hsol_all := hsol
  rcases isSingleSpeciesSolution_iff.mp hsol with
    ⟨hε, _, hpop_pos, _, _, _, ⟨β, hβ, htail⟩, _⟩
  rcases htail t ht with ⟨C, hC, hbound⟩
  have hq_tail : ∀ x, traitDist n x t ≤ (C / popSize n t) * Real.exp (-β * |x|) := fun x ↦ by
    rw [traitDist_apply, div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (hbound t ⟨ht, le_rfl⟩ x) (hpop_pos t ht).le
  simpa only [pow_zero, one_mul] using integrable_abs_pow_mul_reproductionOp_of_exp_decay hε
    (integrable_traitDist hsol_all ht).aestronglyMeasurable (traitDist_nonneg hsol_all ht)
    hβ (div_nonneg hC (hpop_pos t ht).le) hq_tail 0

private lemma hasFiniteMoment_one_reproductionMeasure {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ2 : TauCeti.HasFiniteMoment 2 μ) (ε : ℝ) :
    TauCeti.HasFiniteMoment 1 (reproductionMeasure ε μ) := by
  have : IsProbabilityMeasure (reproductionMeasure ε (approxGaussianMeasure ε 0)) :=
    isProbabilityMeasure_reproductionMeasure ε (approxGaussianMeasure ε 0)
  have : IsProbabilityMeasure (reproductionMeasure ε μ) :=
    isProbabilityMeasure_reproductionMeasure ε μ
  have hμ1 : TauCeti.HasFiniteMoment 1 μ := by
    rw [TauCeti.hasFiniteMoment_iff_memLp_edist (x := (0 : ℝ))
      measurable_edist_right.aestronglyMeasurable] at hμ2 ⊢
    exact hμ2.mono_exponent one_le_two
  have hrep_gauss :
      TauCeti.HasFiniteMoment 1 (reproductionMeasure ε (approxGaussianMeasure ε 0)) := by
    rw [reproductionMeasure_approxGaussianMeasure]
    exact hasFiniteMoment_approxGaussianMeasure ENNReal.one_ne_top ε 0
  have hdist_ne_top :
      TauCeti.wassersteinEDist 1 (reproductionMeasure ε (approxGaussianMeasure ε 0))
        (reproductionMeasure ε μ) ≠ ∞ :=
    ne_of_lt (lt_of_le_of_lt (wassersteinEDist_one_reproductionMeasure_le ε)
      (wassersteinEDist_ne_top_of_hasFiniteMoment
        (hasFiniteMoment_approxGaussianMeasure ENNReal.one_ne_top ε 0) hμ1).lt_top)
  exact (TauCeti.hasFiniteMoment_iff_wassersteinEDist_ne_top_of_hasFiniteMoment
    measurable_edist hrep_gauss).mpr hdist_ne_top

private lemma abs_integral_sub_approxGaussian_le (ε z₁ z₂ : ℝ) {φ : ℝ → ℝ}
    (hφ : LipschitzWith 1 φ) :
    |∫ x, φ x ∂(approxGaussianMeasure ε z₁) - ∫ x, φ x ∂(approxGaussianMeasure ε z₂)| ≤
      |z₁ - z₂| := by
  have h1 :=
    (hasFiniteMoment_approxGaussianMeasure ENNReal.one_ne_top ε z₁).integrable_of_lipschitzWith hφ
  have h2 :=
    (hasFiniteMoment_approxGaussianMeasure ENNReal.one_ne_top ε z₂).integrable_of_lipschitzWith hφ
  have hbound : ∀ (ψ : ℝ → ℝ), LipschitzWith 1 ψ →
      Integrable ψ (approxGaussianMeasure ε z₁) → Integrable ψ (approxGaussianMeasure ε z₂) →
      ∫ x, ψ x ∂(approxGaussianMeasure ε z₁) - ∫ x, ψ x ∂(approxGaussianMeasure ε z₂) ≤
        |z₁ - z₂| := by
    intro ψ hψ hψ₁ hψ₂
    have hle := TauCeti.ofReal_integral_sub_integral_le_wassersteinEDist_one hψ hψ₁ hψ₂
    rw [wassersteinEDist_approxGaussianMeasure_eq le_rfl ε z₁ z₂] at hle
    have htr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
    rw [ENNReal.toReal_ofReal (abs_nonneg _)] at htr
    by_cases hs :
        0 ≤ ∫ x, ψ x ∂(approxGaussianMeasure ε z₁) - ∫ x, ψ x ∂(approxGaussianMeasure ε z₂)
    · rwa [ENNReal.toReal_ofReal hs] at htr
    · push Not at hs; exact hs.le.trans (abs_nonneg _)
  rw [abs_le]
  refine ⟨?_, hbound φ hφ h1 h2⟩
  have h := hbound (fun x ↦ -φ x) (by simpa [LipschitzWith] using hφ) h1.neg h2.neg
  rw [integral_neg, integral_neg] at h; linarith

/-- Reproduction-term duality estimate: for any `1`-Lipschitz observable `φ`, splitting
`∫ φ (T_ε[q_t] - T_ε[g_z])` via the intermediate Gaussian `N(M₁(t), ε²)` yields contraction in
`W₂` against `N(M₁(t), ε²)` plus the mean-shift error `|M₁(t) - z|`. -/
theorem abs_integral_sub_reproduction_traitMeasure_le
    {ε κ : ℝ} {r : ℝ → ℝ} {mTilde : ℝ → ℝ → ℝ} {n₀ : ℝ → ℝ} {n : ℝ → ℝ → ℝ}
    (hsol : IsSingleSpeciesSolution ε κ r mTilde n₀ n)
    {t : ℝ} (ht : 0 ≤ t) (z : ℝ) {φ : ℝ → ℝ} (hφ : LipschitzWith 1 φ) :
    |∫ x, φ x * (reproductionOp ε (fun y ↦ traitDist n y t) x -
        reproductionOp ε (approxGaussianDens ε z) x)| ≤
      (1 / Real.sqrt 2) *
        (TauCeti.wassersteinEDist 2 (traitMeasure n t)
          (approxGaussianMeasure ε (meanTrait (traitDist n) t))).toReal +
      |meanTrait (traitDist n) t - z| := by
  have hε : 0 < ε := (isSingleSpeciesSolution_iff.mp hsol).1
  let q : ℝ → ℝ := fun y ↦ traitDist n y t
  let M₁ : ℝ := meanTrait (traitDist n) t
  have : IsProbabilityMeasure (traitMeasure n t) := hsol.isProbabilityMeasure_traitMeasure ht
  have : IsProbabilityMeasure (reproductionMeasure ε (traitMeasure n t)) :=
    isProbabilityMeasure_reproductionMeasure ε (traitMeasure n t)
  have hμ_fin2 := hasFiniteMoment_two_traitMeasure hsol ht
  have hg_bar_fin2 := hasFiniteMoment_approxGaussianMeasure (p := 2) (by norm_num) ε M₁
  have hmean_eq : ∫ y, y ∂(traitMeasure n t) = ∫ y, y ∂(approxGaussianMeasure ε M₁) := by
    rw [integral_id_traitMeasure hsol ht, approxGaussianMeasure_apply]
    exact (ProbabilityTheory.integral_id_gaussianReal).symm
  have hdens_q :
      densityMeasure (reproductionOp ε q) = reproductionMeasure ε (traitMeasure n t) := by
    rw [traitMeasure_apply,
      densityMeasure_reproductionOp_eq hε (traitDist_nonneg hsol ht) (integrable_traitDist hsol ht)]
  have hdens_g : densityMeasure (reproductionOp ε (approxGaussianDens ε z)) =
      approxGaussianMeasure ε z := by
    rw [densityMeasure_reproductionOp_eq hε (approxGaussianDens_nonneg ε z)
      (integrable_approxGaussianDens ε z), densityMeasure_approxGaussianDens hε z,
      reproductionMeasure_approxGaussianMeasure ε z]
  have hφ_int_q : Integrable φ (densityMeasure (reproductionOp ε q)) := by
    rw [hdens_q]
    exact (hasFiniteMoment_one_reproductionMeasure hμ_fin2 ε).integrable_of_lipschitzWith hφ
  have hφ_int_g : Integrable φ (densityMeasure (reproductionOp ε (approxGaussianDens ε z))) := by
    rw [hdens_g]
    exact (hasFiniteMoment_approxGaussianMeasure ENNReal.one_ne_top ε z).integrable_of_lipschitzWith
      hφ
  have hrep_g_int : Integrable (reproductionOp ε (approxGaussianDens ε z)) := by
    have heq : reproductionOp ε (approxGaussianDens ε z) = approxGaussianDens ε z := by
      ext x; exact reproductionOp_approxGaussianDens hε z x
    rw [heq]; exact integrable_approxGaussianDens ε z
  obtain ⟨hint_q, heq_q⟩ := integrable_mul_density_and_eq
    (reproductionOp_nonneg hε (traitDist_nonneg hsol ht))
    (integrable_reproductionOp_traitDist hsol ht) hφ_int_q
  obtain ⟨hint_g, heq_g⟩ := integrable_mul_density_and_eq
    (reproductionOp_nonneg hε (approxGaussianDens_nonneg ε z)) hrep_g_int hφ_int_g
  have hsplit :
      (∫ x, φ x * (reproductionOp ε q x - reproductionOp ε (approxGaussianDens ε z) x)) =
        (∫ x, φ x ∂(reproductionMeasure ε (traitMeasure n t)) -
          ∫ x, φ x ∂(reproductionMeasure ε (approxGaussianMeasure ε M₁))) +
        (∫ x, φ x ∂(approxGaussianMeasure ε M₁) -
          ∫ x, φ x ∂(approxGaussianMeasure ε z)) := by
    rw [show (fun x ↦ φ x * (reproductionOp ε q x - reproductionOp ε (approxGaussianDens ε z) x)) =
        fun x ↦ φ x * reproductionOp ε q x - φ x * reproductionOp ε (approxGaussianDens ε z) x by
          ext x; ring,
      integral_sub hint_q hint_g, heq_q, heq_g, hdens_q, hdens_g,
      reproductionMeasure_approxGaussianMeasure ε M₁]
    ring
  rw [hsplit]
  exact (abs_add_le _ _).trans (add_le_add
    (abs_integral_sub_reproductionMeasure_le_wasserstein_two hμ_fin2 hg_bar_fin2 hmean_eq ε hφ)
    (abs_integral_sub_approxGaussian_le ε M₁ z hφ))

/-! ### 2. Global-in-Time `W₁` Gaussian Approximation -/

private lemma integrable_sq_sub_mean_mul_traitDist
    {ε κ : ℝ} {r : ℝ → ℝ} {mTilde : ℝ → ℝ → ℝ} {n₀ : ℝ → ℝ} {n : ℝ → ℝ → ℝ}
    (hsol : IsSingleSpeciesSolution ε κ r mTilde n₀ n) {t : ℝ} (ht : 0 ≤ t) :
    Integrable (fun x ↦ (x - meanTrait (traitDist n) t) ^ 2 * traitDist n x t) := by
  let M₁ := meanTrait (traitDist n) t
  have hq_nn := traitDist_nonneg hsol ht
  have hq0 := integrable_traitDist hsol ht
  have hdom := ((integrable_pow_abs_mul_traitDist hsol 2 ht).const_mul 2).add
    (hq0.const_mul (2 * M₁ ^ 2))
  refine hdom.mono'
    (((continuous_id.sub continuous_const).pow 2).aestronglyMeasurable.mul hq0.aestronglyMeasurable)
    (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (hq_nn x))]
  have hsq : (x - M₁) ^ 2 ≤ 2 * |x| ^ 2 + 2 * M₁ ^ 2 := by
    rw [sq_abs]; nlinarith [sq_nonneg (x + M₁)]
  dsimp only [Pi.add_apply]
  linarith [mul_le_mul_of_nonneg_right hsq (hq_nn x)]

private lemma sqrt_centralMoment_two_le {q : ℝ → ℝ → ℝ} {ε K₁ H₁ H₂ t : ℝ}
    (hε : 0 < ε) (hK₁ : 0 < K₁) (hH2_le3 : H₂ ≤ 3) (hH12 : 1 + H₁ ≤ H₂)
    (hM2 : |centralMoment q 2 t - ε ^ 2| < K₁ * ε ^ 2 * H₁) :
    Real.sqrt (centralMoment q 2 t) ≤ Real.sqrt (1 + 2 * K₁) * ε := by
  have hM2_le : centralMoment q 2 t ≤ (1 + 2 * K₁) * ε ^ 2 := by
    have h1 := (abs_lt.mp hM2).2
    have h2 : K₁ * ε ^ 2 * H₁ ≤ K₁ * ε ^ 2 * 2 :=
      mul_le_mul_of_nonneg_left (by linarith only [hH2_le3, hH12]) (by positivity)
    linarith only [h1, h2]
  calc Real.sqrt (centralMoment q 2 t)
      ≤ Real.sqrt ((1 + 2 * K₁) * ε ^ 2) := Real.sqrt_le_sqrt hM2_le
    _ = Real.sqrt (1 + 2 * K₁) * Real.sqrt (ε ^ 2) := Real.sqrt_mul (by positivity) _
    _ = Real.sqrt (1 + 2 * K₁) * ε := by rw [Real.sqrt_sq hε.le]

/-- Global-in-time uniform `W₁` Gaussian approximation for the single-species model: under
structural, concentration, drift, and lag-margin hypotheses, there exist `ε₀ > 0` and `K > 0`
(independent of `ε, κ, r, m, X, n₀, n, Z`) such that for every `0 < ε < ε₀`, the supremum over
`t ∈ [0, ∞)` of `(W₁(traitMeasure n t, approxGaussianMeasure ε (Z t))).toReal` is finite and
bounded by `K * ((W₁(traitMeasure n 0, approxGaussianMeasure ε (Z 0))).toReal + ε ^ (1 - δ))`. -/
theorem theorem_singleSpecies_wasserstein
    (L A₀ r_L A_m C₁ η L_X γ : ℝ) (p k₀ : ℕ) (δ : ℝ)
    (hL : 0 < L) (hA₀ : 0 < A₀) (hrL : 0 < r_L) (hAm : 0 < A_m) (hC₁ : 0 ≤ C₁)
    (hη : 0 < η) (hη_le : η ≤ r_L / 2) (hLX : 0 < L_X) (hγ : 0 < γ)
    (hp : 1 < p) (hk₀ : p + 4 ≤ 2 * k₀) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∃ ε₀ > 0, ∃ K > 0,
      ∀ {ε : ℝ}, 0 < ε → ε < ε₀ →
        ∀ {κ : ℝ} {r : ℝ → ℝ} {m : ℝ → ℝ → ℝ} {X : ℝ → ℝ}
          {n₀ : ℝ → ℝ} {n : ℝ → ℝ → ℝ} {Z : ℝ → ℝ} {C₂ β₀ : ℝ},
          IsSingleSpeciesSolution ε κ r (fun x s ↦ m (x - X s) s) n₀ n →
          HasMortalityRegularity m →
          IsMortalityNonneg m →
          IsMortalityLocallyConvex L A₀ m →
          IsBirthDominating L r_L r m →
          HasThirdDerivPolyGrowth p A_m m →
          IsInitiallyConcentrated ε L r_L η C₁ C₂ β₀ p k₀ m (traitDist n) →
          HasControlledOptimumDrift ε η L_X X →
          HasUniformLagMargin L γ Z X →
          IsApproxMeanTrait m X (meanTrait (traitDist n) 0) Z →
          BddAbove (Set.range fun t : Set.Ici (0 : ℝ) ↦
            (TauCeti.wassersteinEDist 1 (traitMeasure n t.1)
              (approxGaussianMeasure ε (Z t.1))).toReal) ∧
          (∀ t ≥ 0,
            (TauCeti.wassersteinEDist 1 (traitMeasure n t)
              (approxGaussianMeasure ε (Z t))).toReal ≤
              K * ((TauCeti.wassersteinEDist 1 (traitMeasure n 0)
                (approxGaussianMeasure ε (Z 0))).toReal + ε ^ (1 - δ))) ∧
          (⨆ t : Set.Ici (0 : ℝ),
            (TauCeti.wassersteinEDist 1 (traitMeasure n t.1)
              (approxGaussianMeasure ε (Z t.1))).toReal) ≤
            K * ((TauCeti.wassersteinEDist 1 (traitMeasure n 0)
              (approxGaussianMeasure ε (Z 0))).toReal + ε ^ (1 - δ)) := by
  obtain ⟨ε₀_m, hε₀_m, K₀, hK₀, K₁, hK₁, _, _, hmom⟩ :=
    proposition_moment_estimates L A₀ r_L A_m C₁ η L_X γ p k₀ δ
      hL hA₀ hrL hAm hC₁ hη hη_le hLX hγ hp hk₀ hδ0 hδ1
  let K : ℝ := Real.sqrt (1 + 2 * K₁) + K₀ + 1
  refine ⟨min ε₀_m 1, lt_min hε₀_m one_pos, K, by positivity, ?_⟩
  intro ε hε hε_lt κ r m X n₀ n Z C₂ β₀ hsol hreg hH0 hH1 hH2 hH3 hH4 hH7 hH9 hZ
  have hε_m : ε < ε₀_m := lt_of_lt_of_le hε_lt (min_le_left _ _)
  have hε_le1 : ε ≤ 1 := (lt_of_lt_of_le hε_lt (min_le_right _ _)).le
  obtain ⟨hH₂_bd, _, hH₁₂, _, hboot⟩ :=
    hmom hε hε_m hsol hreg hH0 hH1 hH2 hH3 hH4 hH7 hH9 hZ
  have hε_rpow : ε ≤ ε ^ (1 - δ) := by
    calc ε = ε ^ (1 : ℝ) := (Real.rpow_one ε).symm
      _ ≤ ε ^ (1 - δ) := Real.rpow_le_rpow_of_exponent_ge hε hε_le1 (by linarith only [hδ0])
  have hpt : ∀ t ≥ 0,
      (TauCeti.wassersteinEDist 1 (traitMeasure n t)
        (approxGaussianMeasure ε (Z t))).toReal ≤
        K * ((TauCeti.wassersteinEDist 1 (traitMeasure n 0)
          (approxGaussianMeasure ε (Z 0))).toReal + ε ^ (1 - δ)) := by
    intro t ht
    obtain ⟨_, hM2_lt, hM1_lt⟩ := hboot t ht
    have hsqrt_le := sqrt_centralMoment_two_le hε hK₁ (hH₂_bd t ht).2 (hH₁₂ t ht) hM2_lt
    have hW1_tri := toReal_wassersteinEDist_one_densityMeasure_approxGaussian_le
      (traitDist_nonneg hsol ht) (integrable_traitDist hsol ht)
      (hsol.integral_traitDist_eq_one ht) (integrable_sq_sub_mean_mul_traitDist hsol ht) ε (Z t)
    rw [← traitMeasure_apply, ← centralMoment_apply, abs_of_pos hε] at hW1_tri
    have hmain : (TauCeti.wassersteinEDist 1 (traitMeasure n t)
        (approxGaussianMeasure ε (Z t))).toReal ≤ K * ε ^ (1 - δ) := by
      have h1 := mul_le_mul_of_nonneg_left hε_rpow (Real.sqrt_nonneg (1 + 2 * K₁))
      dsimp only [K]; linarith only [hW1_tri, hsqrt_le, hM1_lt, h1, hε_rpow]
    have hW0_nn : 0 ≤ (TauCeti.wassersteinEDist 1 (traitMeasure n 0)
        (approxGaussianMeasure ε (Z 0))).toReal := ENNReal.toReal_nonneg
    nlinarith only [hmain, hW0_nn, show 0 < K by positivity]
  exact ⟨⟨_, by rintro _ ⟨t, rfl⟩; exact hpt t.1 t.2⟩, hpt, ciSup_le fun t ↦ hpt t.1 t.2⟩

/-! ### 3. Limiting Population Size and Quantitative Limit Convergence Predicate -/

/-- Limiting population size `ρ(t) = (r₀(t) - m₀(Z₀(t) - X₀(t), t)) / κ` expressed in the
shifted mortality coordinates `(Z₀(t) - X₀(t), t)`. -/
noncomputable def singleSpeciesLimitPop (κ : ℝ) (r₀ : ℝ → ℝ) (m₀ : ℝ → ℝ → ℝ)
    (X₀ Z₀ : ℝ → ℝ) (t : ℝ) : ℝ :=
  (r₀ t - m₀ (Z₀ t - X₀ t) t) / κ

/-- Unapplied definitional equality for `singleSpeciesLimitPop`. -/
theorem singleSpeciesLimitPop_def :
    singleSpeciesLimitPop =
      fun κ r₀ m₀ X₀ Z₀ t ↦ (r₀ t - m₀ (Z₀ t - X₀ t) t) / κ := by
  rfl

/-- Pointwise evaluation of `singleSpeciesLimitPop`. -/
@[simp]
theorem singleSpeciesLimitPop_apply (κ : ℝ) (r₀ : ℝ → ℝ) (m₀ : ℝ → ℝ → ℝ)
    (X₀ Z₀ : ℝ → ℝ) (t : ℝ) :
    singleSpeciesLimitPop κ r₀ m₀ X₀ Z₀ t = (r₀ t - m₀ (Z₀ t - X₀ t) t) / κ := by
  rfl

/-- Quantitative convergence and limiting regularity predicate for `(r, m, ∂ₓ m, X)` toward
`(r₀, m₀, ∂ₓ m₀, X₀)` on `(-L, L) × [0, ∞)`, together with uniform positive bounds and bounded
time derivative on `singleSpeciesLimitPop κ r₀ m₀ X₀ Z₀`. -/
def HasSingleSpeciesLimitConvergence
    (L κ K_r K_m K_dm K_X ρ_L ρ_U C_ρ ε : ℝ)
    (r r₀ : ℝ → ℝ) (m m₀ : ℝ → ℝ → ℝ) (X X₀ Z₀ : ℝ → ℝ) : Prop :=
  0 < κ ∧ 0 ≤ K_r ∧ 0 ≤ K_m ∧ 0 ≤ K_dm ∧ 0 ≤ K_X ∧ 0 < ρ_L ∧ 0 ≤ C_ρ ∧
  (∀ t ≥ 0, |r t - r₀ t| ≤ K_r * ε) ∧
  (∀ t ≥ 0, ∀ x ∈ Set.Ioo (-L) L, |m x t - m₀ x t| ≤ K_m * ε) ∧
  (∀ t ≥ 0, ∀ x ∈ Set.Ioo (-L) L,
    |deriv (fun w ↦ m w t) x - deriv (fun w ↦ m₀ w t) x| ≤ K_dm * ε) ∧
  (∀ t ≥ 0, |X t - X₀ t| ≤ K_X * ε) ∧
  (∀ t ≥ 0, ∀ x ∈ Set.Ioo (-L) L, ∀ y ∈ Set.Ioo (-L) L, |m₀ x t - m₀ y t| ≤ K_m * |x - y|) ∧
  (∀ t ≥ 0, ∀ x ∈ Set.Ioo (-L) L, ∀ y ∈ Set.Ioo (-L) L,
    |deriv (fun w ↦ m₀ w t) x - deriv (fun w ↦ m₀ w t) y| ≤ K_dm * |x - y|) ∧
  (∀ t ≥ 0, |Z₀ t - X₀ t| < L) ∧
  (∀ t ≥ 0, ρ_L ≤ singleSpeciesLimitPop κ r₀ m₀ X₀ Z₀ t ∧
    singleSpeciesLimitPop κ r₀ m₀ X₀ Z₀ t ≤ ρ_U) ∧
  (∃ ρ' : ℝ → ℝ,
    (∀ t ≥ 0, HasDerivWithinAt (singleSpeciesLimitPop κ r₀ m₀ X₀ Z₀) (ρ' t) (Set.Ici 0) t) ∧
    (∀ t ≥ 0, |ρ' t| ≤ C_ρ))

/-- Unapplied definitional equality for `HasSingleSpeciesLimitConvergence`. -/
theorem hasSingleSpeciesLimitConvergence_def :
    HasSingleSpeciesLimitConvergence =
      fun L κ K_r K_m K_dm K_X ρ_L ρ_U C_ρ ε r r₀ m m₀ X X₀ Z₀ ↦
        0 < κ ∧ 0 ≤ K_r ∧ 0 ≤ K_m ∧ 0 ≤ K_dm ∧ 0 ≤ K_X ∧ 0 < ρ_L ∧ 0 ≤ C_ρ ∧
        (∀ t ≥ 0, |r t - r₀ t| ≤ K_r * ε) ∧
        (∀ t ≥ 0, ∀ x ∈ Set.Ioo (-L) L, |m x t - m₀ x t| ≤ K_m * ε) ∧
        (∀ t ≥ 0, ∀ x ∈ Set.Ioo (-L) L,
          |deriv (fun w ↦ m w t) x - deriv (fun w ↦ m₀ w t) x| ≤ K_dm * ε) ∧
        (∀ t ≥ 0, |X t - X₀ t| ≤ K_X * ε) ∧
        (∀ t ≥ 0, ∀ x ∈ Set.Ioo (-L) L, ∀ y ∈ Set.Ioo (-L) L,
          |m₀ x t - m₀ y t| ≤ K_m * |x - y|) ∧
        (∀ t ≥ 0, ∀ x ∈ Set.Ioo (-L) L, ∀ y ∈ Set.Ioo (-L) L,
          |deriv (fun w ↦ m₀ w t) x - deriv (fun w ↦ m₀ w t) y| ≤ K_dm * |x - y|) ∧
        (∀ t ≥ 0, |Z₀ t - X₀ t| < L) ∧
        (∀ t ≥ 0, ρ_L ≤ singleSpeciesLimitPop κ r₀ m₀ X₀ Z₀ t ∧
          singleSpeciesLimitPop κ r₀ m₀ X₀ Z₀ t ≤ ρ_U) ∧
        (∃ ρ' : ℝ → ℝ,
          (∀ t ≥ 0, HasDerivWithinAt (singleSpeciesLimitPop κ r₀ m₀ X₀ Z₀) (ρ' t) (Set.Ici 0) t) ∧
          (∀ t ≥ 0, |ρ' t| ≤ C_ρ)) := by
  rfl

/-- Logical characterization of `HasSingleSpeciesLimitConvergence`. -/
@[simp]
theorem hasSingleSpeciesLimitConvergence_iff
    {L κ K_r K_m K_dm K_X ρ_L ρ_U C_ρ ε : ℝ}
    {r r₀ : ℝ → ℝ} {m m₀ : ℝ → ℝ → ℝ} {X X₀ Z₀ : ℝ → ℝ} :
    HasSingleSpeciesLimitConvergence L κ K_r K_m K_dm K_X ρ_L ρ_U C_ρ ε r r₀ m m₀ X X₀ Z₀ ↔
      0 < κ ∧ 0 ≤ K_r ∧ 0 ≤ K_m ∧ 0 ≤ K_dm ∧ 0 ≤ K_X ∧ 0 < ρ_L ∧ 0 ≤ C_ρ ∧
      (∀ t ≥ 0, |r t - r₀ t| ≤ K_r * ε) ∧
      (∀ t ≥ 0, ∀ x ∈ Set.Ioo (-L) L, |m x t - m₀ x t| ≤ K_m * ε) ∧
      (∀ t ≥ 0, ∀ x ∈ Set.Ioo (-L) L,
        |deriv (fun w ↦ m w t) x - deriv (fun w ↦ m₀ w t) x| ≤ K_dm * ε) ∧
      (∀ t ≥ 0, |X t - X₀ t| ≤ K_X * ε) ∧
      (∀ t ≥ 0, ∀ x ∈ Set.Ioo (-L) L, ∀ y ∈ Set.Ioo (-L) L,
        |m₀ x t - m₀ y t| ≤ K_m * |x - y|) ∧
      (∀ t ≥ 0, ∀ x ∈ Set.Ioo (-L) L, ∀ y ∈ Set.Ioo (-L) L,
        |deriv (fun w ↦ m₀ w t) x - deriv (fun w ↦ m₀ w t) y| ≤ K_dm * |x - y|) ∧
      (∀ t ≥ 0, |Z₀ t - X₀ t| < L) ∧
      (∀ t ≥ 0, ρ_L ≤ singleSpeciesLimitPop κ r₀ m₀ X₀ Z₀ t ∧
        singleSpeciesLimitPop κ r₀ m₀ X₀ Z₀ t ≤ ρ_U) ∧
      (∃ ρ' : ℝ → ℝ,
        (∀ t ≥ 0, HasDerivWithinAt (singleSpeciesLimitPop κ r₀ m₀ X₀ Z₀) (ρ' t) (Set.Ici 0) t) ∧
        (∀ t ≥ 0, |ρ' t| ≤ C_ρ)) := by
  rfl

/-! ### 4. Population Convergence Rate and Compact-Open Weak Measure Convergence -/

private lemma abs_mortality_sub_le_on_Icc
    {L A₀ r_L A_m : ℝ} {p : ℕ} {r : ℝ → ℝ} {m : ℝ → ℝ → ℝ}
    (hreg : HasMortalityRegularity m) (hH0 : IsMortalityNonneg m)
    (hH1 : IsMortalityLocallyConvex L A₀ m) (hH2 : IsBirthDominating L r_L r m)
    (hH3 : HasThirdDerivPolyGrowth p A_m m) {t a b : ℝ} (ht : 0 ≤ t)
    (ha : |a| ≤ L) (hb : |b| ≤ L) :
    |m a t - m b t| ≤ mortalityD1Bound L r_L A_m p * (L + L ^ (p + 1)) * |a - b| := by
  have hf_diff : Differentiable ℝ (fun y ↦ m y t) := by
    simpa [iteratedDeriv_zero] using
      ((hasMortalityRegularity_iff.mp hreg).1 t ht).differentiable_iteratedDeriv 0 (by norm_num)
  have hC1_nn : 0 ≤ mortalityD1Bound L r_L A_m p :=
    (mortalityD1Bound_pos (isMortalityLocallyConvex_iff.mp hH1).1
      (isBirthDominating_iff.mp hH2).1 (hasThirdDerivPolyGrowth_iff.mp hH3).2.1).le
  have hmv := Convex.norm_image_sub_le_of_norm_deriv_le (s := Set.Icc (-L) L)
    (f := fun y ↦ m y t) (C := mortalityD1Bound L r_L A_m p * (L + L ^ (p + 1)))
    (fun y _ ↦ hf_diff y)
    (fun y hy ↦ by
      rw [Real.norm_eq_abs]
      have hy_abs : |y| ≤ L := abs_le.mpr hy
      exact (abs_deriv_mortality_le hreg hH0 hH1 hH2 hH3 ht y).trans (by gcongr))
    (convex_Icc (-L) L) (abs_le.mp hb) (abs_le.mp ha)
  simpa only [Real.norm_eq_abs] using hmv

private lemma abs_approxMeanTrait_sub_limiting_le
    {L A₀ γ x₀ K_init κ K_r K_m K_dm K_X ρ_L ρ_U C_ρ ε : ℝ}
    (hA₀ : 0 < A₀) (hε : 0 < ε)
    {r r₀ : ℝ → ℝ} {m m₀ : ℝ → ℝ → ℝ} {X X₀ Z Z₀ : ℝ → ℝ} {q : ℝ → ℝ → ℝ}
    (hreg₀ : HasMortalityRegularity m₀) (hH1₀ : IsMortalityLocallyConvex L A₀ m₀)
    (hH5 : HasInitialMeanNearLimit L x₀ K_init ε q)
    (hH8 : HasSingleSpeciesLimitConvergence L κ K_r K_m K_dm K_X ρ_L ρ_U C_ρ ε
      r r₀ m m₀ X X₀ Z₀)
    (hH9 : HasUniformLagMargin L γ Z X)
    (hZ : IsApproxMeanTrait m X (meanTrait q 0) Z) (hZ₀ : IsLimitingMeanTrait m₀ X₀ x₀ Z₀)
    {t : ℝ} (ht : 0 ≤ t) :
    |Z t - Z₀ t| ≤ (K_init + (K_dm + K_dm * K_X) / A₀) * ε := by
  rcases hasSingleSpeciesLimitConvergence_iff.mp hH8 with
    ⟨_, _, _, hKdm, hKX, _, _, _, _, hdm_diff, hX_diff, _, hdm₀_lip, hlag₀, _, _⟩
  rcases hasUniformLagMargin_iff.mp hH9 with ⟨hγ, _, hlag_eps⟩
  have h1 := approxMeanTrait_sub_limiting_le_exp_on_Ici hKdm (mul_nonneg hKdm hε.le)
    (mul_nonneg hKX hε.le) hreg₀ hH1₀ hZ hZ₀
    (fun τ hτ ↦ lt_of_le_of_lt (hlag_eps τ hτ) (by linarith only [hγ]))
    hlag₀ hdm₀_lip hdm_diff hX_diff ht
  have h2 : |meanTrait q 0 - x₀| * Real.exp (-A₀ * t) ≤ K_init * ε :=
    (mul_le_of_le_one_right (abs_nonneg _) (Real.exp_le_one_iff.mpr (by nlinarith))).trans
      (hasInitialMeanNearLimit_iff.mp hH5).2
  have h3 : (K_dm * ε + K_dm * (K_X * ε)) / A₀ = ((K_dm + K_dm * K_X) / A₀) * ε := by ring
  linarith only [h1, h2, h3]

private lemma abs_taylor_mortality_err_le
    {ε κ L A₀ r_L A_m K₁ K₂ H₁ H₂ δ : ℝ} {p k₀ : ℕ}
    {r : ℝ → ℝ} {m : ℝ → ℝ → ℝ} {X : ℝ → ℝ} {n₀ : ℝ → ℝ} {n : ℝ → ℝ → ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hK₁ : 0 < K₁) (hp : 1 < p) (hk₀ : p + 4 ≤ 2 * k₀)
    (hδ0 : 0 < δ)
    (hsol : IsSingleSpeciesSolution ε κ r (fun x s ↦ m (x - X s) s) n₀ n)
    (hreg : HasMortalityRegularity m) (hH0 : IsMortalityNonneg m)
    (hH1 : IsMortalityLocallyConvex L A₀ m) (hH2 : IsBirthDominating L r_L r m)
    (hH3 : HasThirdDerivPolyGrowth p A_m m)
    {s : ℝ} (hs : 0 ≤ s) (hH2_ge1 : 1 ≤ H₂) (hH2_le3 : H₂ ≤ 3) (hH12 : 1 + H₁ ≤ H₂)
    (hM1t_le : |shiftedMean (traitDist n) X s| ≤ L)
    (hM2k : centralMoment (traitDist n) (2 * k₀) s < K₂ * ε ^ (2 * k₀) * H₂)
    (hM2 : |centralMoment (traitDist n) 2 s - ε ^ 2| < K₁ * ε ^ 2 * H₁) :
    let K₁' := max (1 + K₁) 1
    let K₂' := max K₂ K₁'
    let M₁tilde := shiftedMean (traitDist n) X s
    |∫ y, (y - M₁tilde) ^ 2 * taylorRemainder2 (fun z ↦ m z s) M₁tilde y *
        shiftedDist (traitDist n) X y s| ≤
      mortalityRem2Bound L r_L A_m p * ((1 + L ^ p) * (3 * K₁') + 3 * K₂') * ε ^ (1 - δ) := by
  intro K₁' K₂' M₁tilde
  have hK1'_ge1 : 1 ≤ K₁' := le_max_right _ _
  have hK1'_le2' : K₁' ≤ K₂' := le_max_right _ _
  have hK2'_nn : 0 ≤ K₂' := le_trans (by positivity) hK1'_le2'
  have hH1_leH2 : H₁ ≤ H₂ := by linarith only [hH12]
  have hM2_le : centralMoment (traitDist n) 2 s ≤ K₁' * ε ^ 2 * H₂ := by
    have h1 := (abs_lt.mp hM2).2
    have h3 : K₁ * ε ^ 2 * H₁ ≤ K₁ * ε ^ 2 * H₂ :=
      mul_le_mul_of_nonneg_left hH1_leH2 (by positivity)
    have h4 : ε ^ 2 ≤ ε ^ 2 * H₂ := le_mul_of_one_le_right (sq_nonneg ε) hH2_ge1
    have h5 : (1 + K₁) * ε ^ 2 * H₂ ≤ K₁' * ε ^ 2 * H₂ :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left (1 + K₁) 1) (sq_nonneg ε))
        (by linarith only [hH2_ge1])
    linarith only [h1, h3, h4, h5]
  have hM2k_le : centralMoment (traitDist n) (2 * k₀) s ≤ K₂' * ε ^ (2 * k₀) * H₂ := by
    have h5 : K₂ * ε ^ (2 * k₀) * H₂ ≤ K₂' * ε ^ (2 * k₀) * H₂ :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left K₂ K₁') (pow_nonneg hε.le _))
        (by linarith only [hH2_ge1])
    linarith only [hM2k, h5]
  have hM2_abs : absCentralMoment (traitDist n) 2 s ≤ 3 * K₁' * ε ^ 2 := by
    rw [← centralMoment_even_eq_absCentralMoment (traitDist n) 1 s]
    have h1 : K₁' * ε ^ 2 * H₂ ≤ K₁' * ε ^ 2 * 3 :=
      mul_le_mul_of_nonneg_left hH2_le3 (by positivity)
    linarith only [hM2_le, h1]
  have hM2p_abs : absCentralMoment (traitDist n) (2 + p) s ≤ 3 * K₂' * ε ^ 2 := by
    have hinterp := absCentralMoment_le_mul_pow_mul hε hK1'_ge1 hK1'_le2' hH2_ge1
      (integrable_traitDist hsol hs) (traitDist_nonneg hsol hs)
      (by omega : 1 < k₀) (by omega : 2 ≤ 2 + p) (by omega : 2 + p ≤ 2 * k₀)
      (integrable_pow_abs_mul_traitDist hsol (2 * k₀) hs) hM2_le hM2k_le
    have hpow_le : ε ^ (2 + p) ≤ ε ^ 2 := by
      rw [pow_add]; exact mul_le_of_le_one_right (sq_nonneg ε) (pow_le_one₀ hε.le hε1)
    have h1 : K₂' * ε ^ (2 + p) * H₂ ≤ K₂' * ε ^ 2 * 3 :=
      mul_le_mul (mul_le_mul_of_nonneg_left hpow_le hK2'_nn) hH2_le3
        (by linarith only [hH2_ge1]) (by positivity)
    linarith only [hinterp, h1]
  have hraw := abs_integral_sub_pow_mul_taylorRemainder2_le hsol hreg hH0 hH1 hH2 hH3 hs 0
  dsimp only at hraw; simp only [zero_add] at hraw
  have hL : 0 < L := (isMortalityLocallyConvex_iff.mp hH1).1
  have hK1'_nn : 0 ≤ K₁' := by linarith only [hK1'_ge1]
  have hCrem_nn : 0 ≤ mortalityRem2Bound L r_L A_m p :=
    (mortalityRem2Bound_pos hL (isBirthDominating_iff.mp hH2).1
      (hasThirdDerivPolyGrowth_iff.mp hH3).2.1).le
  have hε2_rpow : ε ^ 2 ≤ ε ^ (1 - δ) := by
    have hε2_le : ε ^ 2 ≤ ε := by nlinarith
    exact hε2_le.trans ((Real.rpow_one ε).symm.trans_le
      (Real.rpow_le_rpow_of_exponent_ge hε hε1 (by linarith only [hδ0])))
  have h1p : 1 + |M₁tilde| ^ p ≤ 1 + L ^ p := by gcongr
  have hterm : (1 + |M₁tilde| ^ p) * absCentralMoment (traitDist n) 2 s +
      absCentralMoment (traitDist n) (2 + p) s ≤
      ((1 + L ^ p) * (3 * K₁') + 3 * K₂') * ε ^ 2 := by
    have h1 := mul_le_mul h1p hM2_abs (absCentralMoment_nonneg (traitDist_nonneg hsol hs) 2)
      (by positivity)
    linarith only [h1, hM2p_abs]
  refine (hraw.trans (mul_le_mul_of_nonneg_left hterm hCrem_nn)).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_left hε2_rpow (by positivity)

/-- Quantitative population-size convergence rate on `[ε ^ β, ∞)` (`β < 2`, hence in particular
`1 < β < 2`, `0 < δ < 1`): under mortality regularity/nonnegativity/convexity, birth dominance,
third-derivative growth, initial concentration and mean bounds, controlled optimum drift,
quantitative limit convergence, and uniform lag margin, there exist `ε₀ > 0` and `K_ρ > 0`
(independent of `ε` and of the specific solution family) such that for all `0 < ε < ε₀` and all
`t ≥ ε ^ β`, `|popSize n t - singleSpeciesLimitPop κ r₀ m₀ X₀ Z₀ t| ≤ K_ρ * ε ^ (1 - δ)`. -/
theorem theorem_singleSpecies_population_rate
    (L A₀ r_L A_m C₁ η L_X γ x₀ K_init ρ_m ρ_M κ K_r K_m K_dm K_X ρ_L ρ_U C_ρ : ℝ)
    (p k₀ : ℕ) (δ β : ℝ)
    (hL : 0 < L) (hA₀ : 0 < A₀) (hrL : 0 < r_L) (hAm : 0 < A_m) (hC₁ : 0 ≤ C₁)
    (hη : 0 < η) (hη_le : η ≤ r_L / 2) (hLX : 0 < L_X) (hγ : 0 < γ)
    (hKinit : 0 ≤ K_init) (hρm : 0 < ρ_m) (hκ : 0 < κ) (hKr : 0 ≤ K_r) (hKm : 0 ≤ K_m)
    (hKdm : 0 ≤ K_dm) (hKX : 0 ≤ K_X) (hρL : 0 < ρ_L) (hCρ : 0 ≤ C_ρ)
    (hp : 1 < p) (hk₀ : p + 4 ≤ 2 * k₀) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hβ2 : β < 2) :
    ∃ ε₀ > 0, ∃ K_ρ > 0,
      ∀ {ε : ℝ}, 0 < ε → ε < ε₀ →
        ∀ {r r₀ : ℝ → ℝ} {m m₀ : ℝ → ℝ → ℝ} {X X₀ : ℝ → ℝ}
          {n₀ : ℝ → ℝ} {n : ℝ → ℝ → ℝ} {Z Z₀ : ℝ → ℝ} {C₂ β₀ : ℝ},
          IsSingleSpeciesSolution ε κ r (fun x s ↦ m (x - X s) s) n₀ n →
          HasMortalityRegularity m →
          HasMortalityRegularity m₀ →
          IsMortalityNonneg m →
          IsMortalityLocallyConvex L A₀ m →
          IsMortalityLocallyConvex L A₀ m₀ →
          IsBirthDominating L r_L r m →
          HasThirdDerivPolyGrowth p A_m m →
          IsInitiallyConcentrated ε L r_L η C₁ C₂ β₀ p k₀ m (traitDist n) →
          HasInitialMeanNearLimit L x₀ K_init ε (traitDist n) →
          HasBoundedInitialMass ρ_m ρ_M n →
          HasControlledOptimumDrift ε η L_X X →
          HasSingleSpeciesLimitConvergence L κ K_r K_m K_dm K_X ρ_L ρ_U C_ρ ε
            r r₀ m m₀ X X₀ Z₀ →
          HasUniformLagMargin L γ Z X →
          IsApproxMeanTrait m X (meanTrait (traitDist n) 0) Z →
          IsLimitingMeanTrait m₀ X₀ x₀ Z₀ →
          ∀ t ≥ ε ^ β,
            |popSize n t - singleSpeciesLimitPop κ r₀ m₀ X₀ Z₀ t| ≤ K_ρ * ε ^ (1 - δ) := by
  obtain ⟨ε₀_m, hε₀_m, K₀, hK₀, K₁, hK₁, K₂, _, hmom⟩ :=
    proposition_moment_estimates L A₀ r_L A_m C₁ η L_X γ p k₀ δ
      hL hA₀ hrL hAm hC₁ hη hη_le hLX hγ hp hk₀ hδ0 hδ1
  obtain ⟨C_β, hCβ_nn, hkpp⟩ :=
    perturbed_abs_sub_le_on_Ici_rpow_of_bounded_init_global (H_U := ρ_U) (ρ_M := ρ_M)
      hβ2 hκ hρL hρm hCρ
  let K₁' : ℝ := max (1 + K₁) 1
  let K₂' : ℝ := max K₂ K₁'
  let C_Z : ℝ := K_init + (K_dm + K_dm * K_X) / A₀
  let C_D1 : ℝ := mortalityD1Bound L r_L A_m p * (L + L ^ (p + 1))
  let C_rem : ℝ := mortalityRem2Bound L r_L A_m p
  have hCD1_nn : 0 ≤ C_D1 := mul_nonneg (mortalityD1Bound_pos hL hrL hAm).le (by positivity)
  have hCrem_nn : 0 ≤ C_rem := (mortalityRem2Bound_pos hL hrL hAm).le
  have hK2'_nn : 0 ≤ K₂' := le_trans (by positivity) (le_max_right K₂ K₁')
  let C_err : ℝ :=
    (K_r + K_m * (C_Z + K_X) + K_m + C_D1 * K₀ +
      C_rem * ((1 + L ^ p) * (3 * K₁') + 3 * K₂')) / κ + 1
  have hCerr_pos : 0 < C_err := by
    have hCZ_nn : 0 ≤ C_Z := by positivity
    have hnum_nn : 0 ≤ K_r + K_m * (C_Z + K_X) + K_m + C_D1 * K₀ +
        C_rem * ((1 + L ^ p) * (3 * K₁') + 3 * K₂') := by positivity
    linarith only [div_nonneg hnum_nn hκ.le]
  have h1mδ_pos : 0 < 1 - δ := by linarith only [hδ1]
  let ε_lag : ℝ := (γ / K₀) ^ ((1 - δ)⁻¹)
  let ε_err : ℝ := (ρ_L / (2 * C_err)) ^ ((1 - δ)⁻¹)
  let ε₀ : ℝ := min (min ε₀_m 1) (min ε_lag ε_err)
  let K_ρ : ℝ := Real.sqrt 2 * C_err + C_β + 1
  refine ⟨ε₀, lt_min (lt_min hε₀_m one_pos)
    (lt_min (Real.rpow_pos_of_pos (div_pos hγ hK₀) _)
      (Real.rpow_pos_of_pos (div_pos hρL (by positivity)) _)),
    K_ρ, by positivity, ?_⟩
  intro ε hε hε_lt r r₀ m m₀ X X₀ n₀ n Z Z₀ C₂ β₀
    hsol hreg hreg₀ hH0 hH1 hH1₀ hH2 hH3 hH4 hH5 hH6 hH7 hH8 hH9 hZ hZ₀ t htβ
  have hε_m : ε < ε₀_m := lt_of_lt_of_le hε_lt ((min_le_left _ _).trans (min_le_left _ _))
  have hε_le1 : ε ≤ 1 := (lt_of_lt_of_le hε_lt ((min_le_left _ _).trans (min_le_right _ _))).le
  have hε_lag_lt : ε < ε_lag := lt_of_lt_of_le hε_lt ((min_le_right _ _).trans (min_le_left _ _))
  have hε_err_lt : ε < ε_err := lt_of_lt_of_le hε_lt ((min_le_right _ _).trans (min_le_right _ _))
  have hε_rpow : ε ≤ ε ^ (1 - δ) :=
    (Real.rpow_one ε).symm.trans_le
      (Real.rpow_le_rpow_of_exponent_ge hε hε_le1 (by linarith only [hδ0]))
  have hε2_rpow : ε ^ 2 ≤ ε ^ (1 - δ) := (by nlinarith : ε ^ 2 ≤ ε).trans hε_rpow
  have hK0_rpow_le : K₀ * ε ^ (1 - δ) ≤ γ := by
    have h1 := Real.rpow_le_rpow hε.le hε_lag_lt.le h1mδ_pos.le
    rw [show ε_lag ^ (1 - δ) = γ / K₀ by
      dsimp only [ε_lag]; rw [← Real.rpow_mul (div_pos hγ hK₀).le,
        inv_mul_cancel₀ h1mδ_pos.ne', Real.rpow_one]] at h1
    exact (le_div_iff₀' hK₀).mp h1
  have hCerr_rpow_le : C_err * ε ^ (1 - δ) ≤ ρ_L / 2 := by
    have h1 := Real.rpow_le_rpow hε.le hε_err_lt.le h1mδ_pos.le
    rw [show ε_err ^ (1 - δ) = ρ_L / (2 * C_err) by
      dsimp only [ε_err]; rw [← Real.rpow_mul (div_pos hρL (by positivity)).le,
        inv_mul_cancel₀ h1mδ_pos.ne', Real.rpow_one]] at h1
    have hmul := mul_le_mul_of_nonneg_left h1 hCerr_pos.le
    rw [show C_err * (ρ_L / (2 * C_err)) = ρ_L / 2 by field_simp [hCerr_pos.ne']] at hmul
    exact hmul
  obtain ⟨hH₂_bd, _, hH₁₂, _, hboot⟩ :=
    hmom hε hε_m hsol hreg hH0 hH1 hH2 hH3 hH4 hH7 hH9 hZ
  rcases hasSingleSpeciesLimitConvergence_iff.mp hH8 with
    ⟨_, _, _, _, _, _, _, hr_diff, hm_diff, _, hX_diff, hm₀_lip, _, hlag₀, hρ_bds,
      ⟨ρ', hρ_deriv, hρ'_bd⟩⟩
  have hlag_eps := (hasUniformLagMargin_iff.mp hH9).2.2
  have hX_cont : Continuous X := (hasControlledOptimumDrift_iff.mp hH7).2.2.1.continuous
  have hρ_cont : ContinuousOn (singleSpeciesLimitPop κ r₀ m₀ X₀ Z₀) (Ici 0) :=
    fun s hs ↦ (hρ_deriv s hs).continuousWithinAt
  let H : ℝ → ℝ := singleSpeciesLimitPop κ r₀ m₀ X₀ Z₀
  let err : ℝ → ℝ := fun s ↦
    ((r s - r₀ s) + (m₀ (Z₀ s - X₀ s) s - ∫ y, m (y - X s) s * traitDist n y s)) / κ
  have herr_cont : ContinuousOn err (Ici 0) := by
    have hint_cont : ContinuousOn (fun s ↦ ∫ y, m (y - X s) s * traitDist n y s) (Ici 0) :=
      continuousOn_Ici_of_Icc fun T hT ↦ by
        simpa only [one_mul] using continuousOn_integral_poly_mortality_traitDist_Icc hT hsol hreg
          hH0 hH1 hH2 hH3 hX_cont.continuousOn (φ := fun _ ↦ 1) continuous_const
          (C_φ := 1) (d := 0) zero_le_one (fun _ ↦ by simp)
    exact ((((isBirthDominating_iff.mp hH2).2.1.sub hint_cont).div_const κ).sub hρ_cont).congr
      fun s _ ↦ by dsimp only [err, H, Pi.sub_apply]; rw [singleSpeciesLimitPop_apply]; ring
  have herr_ub : ∀ s ≥ 0, |err s| ≤ C_err * ε ^ (1 - δ) := by
    intro s hs
    have hZ_diff : |Z s - Z₀ s| ≤ C_Z * ε :=
      abs_approxMeanTrait_sub_limiting_le hA₀ hε hreg₀ hH1₀ hH5 hH8 hH9 hZ hZ₀ hs
    have hlag_diff : |(Z₀ s - X₀ s) - (Z s - X s)| ≤ (C_Z + K_X) * ε := by
      have htri := abs_add_le (-(Z s - Z₀ s)) (X s - X₀ s)
      rw [abs_neg] at htri
      have heq : (Z₀ s - X₀ s) - (Z s - X s) = -(Z s - Z₀ s) + (X s - X₀ s) := by ring
      rw [heq]; linarith only [htri, hZ_diff, hX_diff s hs]
    have hZX_mem : Z s - X s ∈ Ioo (-L) L :=
      abs_lt.mp (lt_of_le_of_lt (hlag_eps s hs) (by linarith only [hγ]))
    have ht1 : |r s - r₀ s| ≤ K_r * ε ^ (1 - δ) :=
      (hr_diff s hs).trans (mul_le_mul_of_nonneg_left hε_rpow hKr)
    have ht2 : |m₀ (Z₀ s - X₀ s) s - m₀ (Z s - X s) s| ≤ K_m * (C_Z + K_X) * ε ^ (1 - δ) := by
      have h1 := (hm₀_lip s hs _ (abs_lt.mp (hlag₀ s hs)) _ hZX_mem).trans
        (mul_le_mul_of_nonneg_left hlag_diff hKm)
      have hCZ_nn : 0 ≤ C_Z := by positivity
      have h2 := mul_le_mul_of_nonneg_left hε_rpow (mul_nonneg hKm (add_nonneg hCZ_nn hKX))
      linarith only [h1, h2]
    have ht3 : |m₀ (Z s - X s) s - m (Z s - X s) s| ≤ K_m * ε ^ (1 - δ) := by
      rw [abs_sub_comm]
      exact (hm_diff s hs _ hZX_mem).trans (mul_le_mul_of_nonneg_left hε_rpow hKm)
    obtain ⟨hM2k_lt, hM2_lt, hM1_lt⟩ := hboot s hs
    let M₁tilde : ℝ := shiftedMean (traitDist n) X s
    have hM1t_sub : M₁tilde - (Z s - X s) = meanTrait (traitDist n) s - Z s := by
      dsimp only [M₁tilde]; rw [shiftedMean_apply]; ring
    have hM1t_le : |M₁tilde| ≤ L := by
      have htri : |M₁tilde| ≤ |Z s - X s| + |M₁tilde - (Z s - X s)| := by
        simpa [add_sub_cancel] using abs_add_le (Z s - X s) (M₁tilde - (Z s - X s))
      rw [hM1t_sub] at htri
      linarith only [htri, hlag_eps s hs, hM1_lt, hK0_rpow_le]
    have ht4 : |m (Z s - X s) s - m M₁tilde s| ≤ C_D1 * K₀ * ε ^ (1 - δ) := by
      have hmv := abs_mortality_sub_le_on_Icc hreg hH0 hH1 hH2 hH3 hs
        (le_trans (hlag_eps s hs) (by linarith only [hγ])) hM1t_le
      rw [abs_sub_comm (Z s - X s) M₁tilde, hM1t_sub] at hmv
      calc |m (Z s - X s) s - m M₁tilde s|
          ≤ C_D1 * |meanTrait (traitDist n) s - Z s| := hmv
        _ ≤ C_D1 * (K₀ * ε ^ (1 - δ)) := mul_le_mul_of_nonneg_left hM1_lt.le hCD1_nn
        _ = C_D1 * K₀ * ε ^ (1 - δ) := by ring
    have ht5 := abs_taylor_mortality_err_le hε hε_le1 hK₁ hp hk₀ hδ0 hsol hreg
      hH0 hH1 hH2 hH3 hs (hH₂_bd s hs).1 (hH₂_bd s hs).2 (hH₁₂ s hs) hM1t_le hM2k_lt hM2_lt
    have hshift_eq : (∫ y, m (y - X s) s * traitDist n y s) =
        m M₁tilde s + ∫ y, (y - M₁tilde) ^ 2 * taylorRemainder2 (fun z ↦ m z s) M₁tilde y *
          shiftedDist (traitDist n) X y s := by
      rw [integral_mortality_shift_mul m X (traitDist n) s]
      exact integral_mortality_mul_shiftedDist_eq hsol hreg hH0 hH1 hH2 hH3 hs
    have hnum_abs :
        |(r s - r₀ s) + (m₀ (Z₀ s - X₀ s) s - ∫ y, m (y - X s) s * traitDist n y s)| ≤
          (K_r + K_m * (C_Z + K_X) + K_m + C_D1 * K₀ +
            C_rem * ((1 + L ^ p) * (3 * K₁') + 3 * K₂')) * ε ^ (1 - δ) := by
      have hnum_eq :
          (r s - r₀ s) + (m₀ (Z₀ s - X₀ s) s - ∫ y, m (y - X s) s * traitDist n y s) =
            (r s - r₀ s) + (m₀ (Z₀ s - X₀ s) s - m₀ (Z s - X s) s) +
            (m₀ (Z s - X s) s - m (Z s - X s) s) + (m (Z s - X s) s - m M₁tilde s) -
            ∫ y, (y - M₁tilde) ^ 2 * taylorRemainder2 (fun z ↦ m z s) M₁tilde y *
              shiftedDist (traitDist n) X y s := by rw [hshift_eq]; ring
      rw [hnum_eq]
      have htri1 := abs_sub_le
        ((r s - r₀ s) + (m₀ (Z₀ s - X₀ s) s - m₀ (Z s - X s) s) +
          (m₀ (Z s - X s) s - m (Z s - X s) s) + (m (Z s - X s) s - m M₁tilde s)) 0
        (∫ y, (y - M₁tilde) ^ 2 * taylorRemainder2 (fun z ↦ m z s) M₁tilde y *
          shiftedDist (traitDist n) X y s)
      rw [sub_zero, zero_sub, abs_neg] at htri1
      have htri2 := abs_add_le
        ((r s - r₀ s) + (m₀ (Z₀ s - X₀ s) s - m₀ (Z s - X s) s) +
          (m₀ (Z s - X s) s - m (Z s - X s) s)) (m (Z s - X s) s - m M₁tilde s)
      have htri3 := abs_add_le
        ((r s - r₀ s) + (m₀ (Z₀ s - X₀ s) s - m₀ (Z s - X s) s))
        (m₀ (Z s - X s) s - m (Z s - X s) s)
      have htri4 := abs_add_le (r s - r₀ s) (m₀ (Z₀ s - X₀ s) s - m₀ (Z s - X s) s)
      dsimp only [C_rem, K₁', K₂'] at ht5 ⊢
      linarith only [htri1, htri2, htri3, htri4, ht1, ht2, ht3, ht4, ht5]
    dsimp only [err]; rw [abs_div, abs_of_pos hκ]
    have hdiv := div_le_div_of_nonneg_right hnum_abs hκ.le
    have hpos_rpow := Real.rpow_pos_of_pos hε (1 - δ)
    have hrew : ((K_r + K_m * (C_Z + K_X) + K_m + C_D1 * K₀ +
        C_rem * ((1 + L ^ p) * (3 * K₁') + 3 * K₂')) * ε ^ (1 - δ)) / κ =
        ((K_r + K_m * (C_Z + K_X) + K_m + C_D1 * K₀ +
        C_rem * ((1 + L ^ p) * (3 * K₁') + 3 * K₂')) / κ) * ε ^ (1 - δ) := by ring
    dsimp only [C_err]; linarith only [hdiv, hrew, hpos_rpow]
  have hy_deriv : ∀ s ≥ 0,
      HasDerivWithinAt (popSize n) (κ * (H s - popSize n s + err s) * popSize n s / ε ^ 2)
        (Ici 0) s := by
    intro s hs
    have hT : 0 ≤ s + 1 := by linarith only [hs]
    have hd := hasDerivWithinAt_popSize hsol hT
      ((isBirthDominating_iff.mp hH2).2.1.mono Icc_subset_Ici_self)
      (continuousOn_shiftedMortality hreg hX_cont.continuousOn)
      (exists_poly_bound_shiftedMortality hT hreg hH0 hH1 hH2 hH3 hX_cont.continuousOn)
      ⟨hs, by linarith only [hs]⟩
    refine hd.congr_deriv ?_
    dsimp only [H, err]; rw [singleSpeciesLimitPop_apply]; field_simp [hκ.ne', hε.ne']; ring
  have hbound := hkpp hε hε_le1 (mul_nonneg hCerr_pos.le (Real.rpow_nonneg hε.le _))
    hCerr_rpow_le (continuousOn_popSize hsol) continuousOn_const hρ_cont herr_cont
    (fun _ _ ↦ le_rfl) hρ_bds herr_ub hρ_deriv hρ'_bd
    ⟨(hasBoundedInitialMass_iff.mp hH6).2.1, (hasBoundedInitialMass_iff.mp hH6).2.2⟩
    hy_deriv t htβ
  have h1 : C_β * ε ^ 2 ≤ C_β * ε ^ (1 - δ) := mul_le_mul_of_nonneg_left hε2_rpow hCβ_nn
  have hpos_rpow := Real.rpow_pos_of_pos hε (1 - δ)
  dsimp only [K_ρ, H] at hbound ⊢
  linarith only [hbound, h1, hpos_rpow]

/-- Compact-open weak measure convergence for the single-species model: for a family
`(r_ε, m_ε, X_ε, n₀_ε, n_ε, Z_ε)` satisfying the standing structural, initial concentration,
drift, quantitative limit, and lag hypotheses on `(0, ε_init)`, the continuous finite-measure
solution curves `popMeasureCurve` converge in `C((0, ∞), FiniteMeasure ℝ)` as `ε → 0⁺` to the
monomorphic Dirac curve `t ↦ singleSpeciesLimitPop κ r₀ m₀ X₀ Z₀ t • δ_{Z₀(t)}`. -/
theorem theorem_singleSpecies_measure_convergence
    {L A₀ r_L A_m C₁ η L_X γ x₀ K_init ρ_m ρ_M κ K_r K_m K_dm K_X ρ_L ρ_U C_ρ ε_init : ℝ}
    {p k₀ : ℕ}
    (hL : 0 < L) (hA₀ : 0 < A₀) (hrL : 0 < r_L) (hAm : 0 < A_m) (hC₁ : 0 ≤ C₁)
    (hη : 0 < η) (hη_le : η ≤ r_L / 2) (hLX : 0 < L_X) (hγ : 0 < γ)
    (hKinit : 0 ≤ K_init) (hρm : 0 < ρ_m) (hκ : 0 < κ) (hKr : 0 ≤ K_r) (hKm : 0 ≤ K_m)
    (hKdm : 0 ≤ K_dm) (hKX : 0 ≤ K_X) (hρL : 0 < ρ_L) (hCρ : 0 ≤ C_ρ) (hε_init : 0 < ε_init)
    (hp : 1 < p) (hk₀ : p + 4 ≤ 2 * k₀)
    {r : ℝ → ℝ → ℝ} {r₀ : ℝ → ℝ} {m : ℝ → ℝ → ℝ → ℝ} {m₀ : ℝ → ℝ → ℝ}
    {X : ℝ → ℝ → ℝ} {X₀ : ℝ → ℝ} {n₀ : ℝ → ℝ → ℝ} {n : ℝ → ℝ → ℝ → ℝ}
    {Z : ℝ → ℝ → ℝ} {Z₀ : ℝ → ℝ} {C₂ β₀ : ℝ → ℝ}
    (hreg₀ : HasMortalityRegularity m₀)
    (hH1₀ : IsMortalityLocallyConvex L A₀ m₀)
    (hZ₀ : IsLimitingMeanTrait m₀ X₀ x₀ Z₀)
    (hsol : ∀ {ε : ℝ}, 0 < ε → ε < ε_init →
      IsSingleSpeciesSolution ε κ (r ε) (fun x s ↦ m ε (x - X ε s) s) (n₀ ε) (n ε))
    (hreg : ∀ {ε : ℝ}, 0 < ε → ε < ε_init → HasMortalityRegularity (m ε))
    (hH0 : ∀ {ε : ℝ}, 0 < ε → ε < ε_init → IsMortalityNonneg (m ε))
    (hH1 : ∀ {ε : ℝ}, 0 < ε → ε < ε_init → IsMortalityLocallyConvex L A₀ (m ε))
    (hH2 : ∀ {ε : ℝ}, 0 < ε → ε < ε_init → IsBirthDominating L r_L (r ε) (m ε))
    (hH3 : ∀ {ε : ℝ}, 0 < ε → ε < ε_init → HasThirdDerivPolyGrowth p A_m (m ε))
    (hH4 : ∀ {ε : ℝ}, 0 < ε → ε < ε_init →
      IsInitiallyConcentrated ε L r_L η C₁ (C₂ ε) (β₀ ε) p k₀ (m ε) (traitDist (n ε)))
    (hH5 : ∀ {ε : ℝ}, 0 < ε → ε < ε_init →
      HasInitialMeanNearLimit L x₀ K_init ε (traitDist (n ε)))
    (hH6 : ∀ {ε : ℝ}, 0 < ε → ε < ε_init → HasBoundedInitialMass ρ_m ρ_M (n ε))
    (hH7 : ∀ {ε : ℝ}, 0 < ε → ε < ε_init → HasControlledOptimumDrift ε η L_X (X ε))
    (hH8 : ∀ {ε : ℝ}, 0 < ε → ε < ε_init →
      HasSingleSpeciesLimitConvergence L κ K_r K_m K_dm K_X ρ_L ρ_U C_ρ ε
        (r ε) r₀ (m ε) m₀ (X ε) X₀ Z₀)
    (hH9 : ∀ {ε : ℝ}, 0 < ε → ε < ε_init → HasUniformLagMargin L γ (Z ε) (X ε))
    (hZ : ∀ {ε : ℝ}, 0 < ε → ε < ε_init →
      IsApproxMeanTrait (m ε) (X ε) (meanTrait (traitDist (n ε)) 0) (Z ε))
    {popCurve : ℝ → C(Set.Ioi (0 : ℝ), MeasureTheory.FiniteMeasure ℝ)}
    (hcurve : ∀ {ε : ℝ} (hε : 0 < ε) (hε_lt : ε < ε_init),
      popCurve ε = popMeasureCurve (hsol hε hε_lt))
    (hρ_nn : ∀ t > 0, 0 ≤ singleSpeciesLimitPop κ r₀ m₀ X₀ Z₀ t)
    (hρ_cont : ContinuousOn (singleSpeciesLimitPop κ r₀ m₀ X₀ Z₀) (Set.Ioi 0))
    (hZ₀_cont : ContinuousOn Z₀ (Set.Ioi 0)) :
    Tendsto popCurve (𝓝[>] (0 : ℝ))
      (𝓝 (limitingPopMeasureCurve hρ_nn hρ_cont hZ₀_cont)) := by
  let ε_ref : ℝ := ε_init / 2
  have hε_ref_pos : 0 < ε_ref := half_pos hε_init
  have hε_ref_lt : ε_ref < ε_init := half_lt_self hε_init
  let n_ext : ℝ → ℝ → ℝ → ℝ := fun ε ↦
    if h : 0 < ε ∧ ε < ε_init then n ε else n ε_ref
  let popCurve_ext : ℝ → C(Set.Ioi (0 : ℝ), MeasureTheory.FiniteMeasure ℝ) := fun ε ↦
    if h : 0 < ε ∧ ε < ε_init then popMeasureCurve (hsol h.1 h.2)
    else popMeasureCurve (hsol hε_ref_pos hε_ref_lt)
  have hsol_ext : ∀ ε > 0, ∃ r' mTilde' n₀',
      IsSingleSpeciesSolution (if 0 < ε ∧ ε < ε_init then ε else ε_ref)
        κ r' mTilde' n₀' (n_ext ε) := fun ε _ ↦ by
    dsimp only [n_ext]; split_ifs with h
    · exact ⟨r ε, _, n₀ ε, hsol h.1 h.2⟩
    · exact ⟨r ε_ref, _, n₀ ε_ref, hsol hε_ref_pos hε_ref_lt⟩
  have hcongr_curve : popCurve_ext =ᶠ[𝓝[>] (0 : ℝ)] popCurve := by
    filter_upwards [Ioo_mem_nhdsGT hε_init] with ε hε
    dsimp only [popCurve_ext]; split_ifs with h
    · exact (hcurve h.1 h.2).symm
    · exact absurd ⟨hε.1, hε.2⟩ h
  refine Tendsto.congr' hcongr_curve ?_
  refine tendsto_popMeasureCurve_compactOpen_of_wasserstein
    (n := n_ext) (popCurve := popCurve_ext)
    (fun ε _ t ↦ by
      dsimp only [popCurve_ext, n_ext]; split_ifs <;> exact popMeasureCurve_toMeasure _ t)
    (fun ε hε x t ht ↦ by
      rcases hsol_ext ε hε with ⟨_, _, _, hs⟩
      exact (isSingleSpeciesSolution_iff.mp hs).2.1 x t ht.le)
    (fun ε hε t ht ↦ by
      rcases hsol_ext ε hε with ⟨_, _, _, hs⟩; exact hs.integrable ht.le)
    (fun ε hε t ht ↦ by
      rcases hsol_ext ε hε with ⟨_, _, _, hs⟩
      exact (isSingleSpeciesSolution_iff.mp hs).2.2.1 t ht.le)
    (fun ε hε t ht ↦ by
      rcases hsol_ext ε hε with ⟨_, _, _, hs⟩
      simpa only [pow_one] using hs.integrable_pow_abs_mul 1 ht.le)
    hρ_nn hρ_cont hZ₀_cont ?_ ?_
  · intro K hK hKsub
    rcases K.eq_empty_or_nonempty with rfl | hKne
    · simp [Metric.tendstoUniformlyOn_iff]
    obtain ⟨t_min, ht_min_mem, ht_min_le⟩ := hK.exists_isMinOn hKne continuousOn_id
    obtain ⟨ε₀_ρ, hε₀_ρ, K_ρ, hKρ_pos, hrate⟩ :=
      theorem_singleSpecies_population_rate L A₀ r_L A_m C₁ η L_X γ x₀ K_init ρ_m ρ_M κ K_r K_m
        K_dm K_X ρ_L ρ_U C_ρ p k₀ (1 / 2) (3 / 2)
        hL hA₀ hrL hAm hC₁ hη hη_le hLX hγ hKinit hρm hκ hKr hKm hKdm hKX hρL hCρ hp hk₀
        (by norm_num) (by norm_num) (by norm_num)
    rw [Metric.tendstoUniformlyOn_iff]
    intro η_tol hη_tol
    let ε_cut : ℝ :=
      min (min ε_init ε₀_ρ) (min (min t_min 1) ((η_tol / (2 * K_ρ)) ^ 2))
    have hε_cut_pos : 0 < ε_cut :=
      lt_min (lt_min hε_init hε₀_ρ) (lt_min (lt_min (hKsub ht_min_mem) one_pos) (by positivity))
    filter_upwards [Ioo_mem_nhdsGT hε_cut_pos] with ε hε t ht
    have hε_init_lt : ε < ε_init := lt_of_lt_of_le hε.2 ((min_le_left _ _).trans (min_le_left _ _))
    have hε_ρ_lt : ε < ε₀_ρ := lt_of_lt_of_le hε.2 ((min_le_left _ _).trans (min_le_right _ _))
    have hε_tmin : ε < t_min :=
      lt_of_lt_of_le hε.2 (((min_le_right _ _).trans (min_le_left _ _)).trans (min_le_left _ _))
    have hε_lt1 : ε < 1 :=
      lt_of_lt_of_le hε.2 (((min_le_right _ _).trans (min_le_left _ _)).trans (min_le_right _ _))
    have hε_tol : ε < (η_tol / (2 * K_ρ)) ^ 2 :=
      lt_of_lt_of_le hε.2 ((min_le_right _ _).trans (min_le_right _ _))
    have ht_ge : ε ^ (3 / 2 : ℝ) ≤ t :=
      ((Real.rpow_le_rpow_of_exponent_ge hε.1 hε_lt1.le (by norm_num)).trans_eq
        (Real.rpow_one ε)).trans (hε_tmin.le.trans (ht_min_le ht))
    have hbd := hrate hε.1 hε_ρ_lt (hsol hε.1 hε_init_lt) (hreg hε.1 hε_init_lt) hreg₀
      (hH0 hε.1 hε_init_lt) (hH1 hε.1 hε_init_lt) hH1₀ (hH2 hε.1 hε_init_lt)
      (hH3 hε.1 hε_init_lt) (hH4 hε.1 hε_init_lt) (hH5 hε.1 hε_init_lt)
      (hH6 hε.1 hε_init_lt) (hH7 hε.1 hε_init_lt) (hH8 hε.1 hε_init_lt)
      (hH9 hε.1 hε_init_lt) (hZ hε.1 hε_init_lt) hZ₀ t ht_ge
    have hn_eq : n_ext ε = n ε := by
      dsimp only [n_ext]; split_ifs with h
      · rfl
      · exact absurd ⟨hε.1, hε_init_lt⟩ h
    rw [hn_eq, Real.dist_eq, abs_sub_comm]
    have hsqrt_lt : ε ^ (1 - (1 / 2 : ℝ)) < η_tol / (2 * K_ρ) := by
      rw [show (1 - (1 / 2 : ℝ)) = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow]
      exact (Real.sqrt_lt_sqrt hε.1.le hε_tol).trans_eq (Real.sqrt_sq (by positivity))
    have hmul := mul_lt_mul_of_pos_left hsqrt_lt hKρ_pos
    rw [show K_ρ * (η_tol / (2 * K_ρ)) = η_tol / 2 by field_simp [hKρ_pos.ne']] at hmul
    linarith only [hbd, hmul, hη_tol]
  · intro K _ hKsub
    obtain ⟨ε₀_W, hε₀_W, K_W, hKW_pos, hW⟩ :=
      theorem_singleSpecies_wasserstein L A₀ r_L A_m C₁ η L_X γ p k₀ (1 / 2)
        hL hA₀ hrL hAm hC₁ hη hη_le hLX hγ hp hk₀ (by norm_num) (by norm_num)
    obtain ⟨ε₀_m, hε₀_m, _, _, K₁, hK₁, _, _, hmom⟩ :=
      proposition_moment_estimates L A₀ r_L A_m C₁ η L_X γ p k₀ (1 / 2)
        hL hA₀ hrL hAm hC₁ hη hη_le hLX hγ hp hk₀ (by norm_num) (by norm_num)
    let C_Z : ℝ := K_init + (K_dm + K_dm * K_X) / A₀
    let C_W : ℝ := K_W * (Real.sqrt (1 + 2 * K₁) + 2) + 1 + C_Z
    have hCZ_nn : 0 ≤ C_Z := by positivity
    have hCW_pos : 0 < C_W := by positivity
    rw [Metric.tendstoUniformlyOn_iff]
    intro η_tol hη_tol
    let ε_cut : ℝ :=
      min (min ε_init (min ε₀_W ε₀_m)) (min 1 ((η_tol / (2 * C_W)) ^ 2))
    have hε_cut_pos : 0 < ε_cut :=
      lt_min (lt_min hε_init (lt_min hε₀_W hε₀_m)) (lt_min one_pos (by positivity))
    filter_upwards [Ioo_mem_nhdsGT hε_cut_pos] with ε hε t ht
    have hε_init_lt : ε < ε_init := lt_of_lt_of_le hε.2 ((min_le_left _ _).trans (min_le_left _ _))
    have hε_W_lt : ε < ε₀_W :=
      lt_of_lt_of_le hε.2 (((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_left _ _))
    have hε_m_lt : ε < ε₀_m :=
      lt_of_lt_of_le hε.2 (((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_right _ _))
    have hε_le1 : ε ≤ 1 := (lt_of_lt_of_le hε.2 ((min_le_right _ _).trans (min_le_left _ _))).le
    have hε_tol : ε < (η_tol / (2 * C_W)) ^ 2 :=
      lt_of_lt_of_le hε.2 ((min_le_right _ _).trans (min_le_right _ _))
    have ht0 : 0 ≤ t := (hKsub ht).le
    have hn_eq : n_ext ε = n ε := by
      dsimp only [n_ext]; split_ifs with h
      · rfl
      · exact absurd ⟨hε.1, hε_init_lt⟩ h
    rw [hn_eq, Real.dist_eq, zero_sub, abs_neg, abs_of_nonneg ENNReal.toReal_nonneg]
    have hsol_ε := hsol hε.1 hε_init_lt
    have hW_bd := (hW hε.1 hε_W_lt hsol_ε (hreg hε.1 hε_init_lt) (hH0 hε.1 hε_init_lt)
      (hH1 hε.1 hε_init_lt) (hH2 hε.1 hε_init_lt) (hH3 hε.1 hε_init_lt)
      (hH4 hε.1 hε_init_lt) (hH7 hε.1 hε_init_lt) (hH9 hε.1 hε_init_lt)
      (hZ hε.1 hε_init_lt)).2.1 t ht0
    obtain ⟨hH₂_bd, _, hH₁₂, _, hboot⟩ :=
      hmom hε.1 hε_m_lt hsol_ε (hreg hε.1 hε_init_lt) (hH0 hε.1 hε_init_lt)
        (hH1 hε.1 hε_init_lt) (hH2 hε.1 hε_init_lt) (hH3 hε.1 hε_init_lt)
        (hH4 hε.1 hε_init_lt) (hH7 hε.1 hε_init_lt) (hH9 hε.1 hε_init_lt)
        (hZ hε.1 hε_init_lt)
    have hε_rpow : ε ≤ ε ^ (1 - (1 / 2 : ℝ)) :=
      (Real.rpow_one ε).symm.trans_le (Real.rpow_le_rpow_of_exponent_ge hε.1 hε_le1 (by norm_num))
    have hW0_bd :
        (TauCeti.wassersteinEDist 1 (traitMeasure (n ε) 0)
          (approxGaussianMeasure ε (Z ε 0))).toReal ≤
          (Real.sqrt (1 + 2 * K₁) + 1) * ε := by
      have hZ0_eq : Z ε 0 = meanTrait (traitDist (n ε)) 0 :=
        (isApproxMeanTrait_iff.mp (hZ hε.1 hε_init_lt)).1
      rw [hZ0_eq]
      have h0_tri := toReal_wassersteinEDist_one_densityMeasure_approxGaussian_le
        (traitDist_nonneg hsol_ε le_rfl) (integrable_traitDist hsol_ε le_rfl)
        (hsol_ε.integral_traitDist_eq_one le_rfl)
        (integrable_sq_sub_mean_mul_traitDist hsol_ε le_rfl) ε (meanTrait (traitDist (n ε)) 0)
      rw [← traitMeasure_apply, ← centralMoment_apply, sub_self, abs_zero, add_zero,
        abs_of_pos hε.1] at h0_tri
      have hsqrt_le := sqrt_centralMoment_two_le hε.1 hK₁ (hH₂_bd 0 le_rfl).2 (hH₁₂ 0 le_rfl)
        (hboot 0 le_rfl).2.1
      linarith only [h0_tri, hsqrt_le]
    have hZ_diff : |Z ε t - Z₀ t| ≤ C_Z * ε :=
      abs_approxMeanTrait_sub_limiting_le hA₀ hε.1 hreg₀ hH1₀ (hH5 hε.1 hε_init_lt)
        (hH8 hε.1 hε_init_lt) (hH9 hε.1 hε_init_lt) (hZ hε.1 hε_init_lt) hZ₀ ht0
    have : IsProbabilityMeasure (traitMeasure (n ε) t) :=
      hsol_ε.isProbabilityMeasure_traitMeasure ht0
    have hW1_fin : TauCeti.wassersteinEDist 1 (traitMeasure (n ε) t)
        (approxGaussianMeasure ε (Z ε t)) ≠ ∞ :=
      wassersteinEDist_ne_top_of_hasFiniteMoment
        (by
          have h2 := hasFiniteMoment_two_traitMeasure hsol_ε ht0
          rw [TauCeti.hasFiniteMoment_iff_memLp_edist (x := (0 : ℝ))
            measurable_edist_right.aestronglyMeasurable] at h2 ⊢
          exact h2.mono_exponent one_le_two)
        (hasFiniteMoment_approxGaussianMeasure ENNReal.one_ne_top ε (Z ε t))
    have hW_tri :
        (TauCeti.wassersteinEDist 1 (traitMeasure (n ε) t) (Measure.dirac (Z₀ t))).toReal ≤
          (TauCeti.wassersteinEDist 1 (traitMeasure (n ε) t)
            (approxGaussianMeasure ε (Z ε t))).toReal + ε + |Z ε t - Z₀ t| := by
      have ht1 := TauCeti.wassersteinEDist_triangle measurable_edist (p := 1) le_rfl
        (traitMeasure (n ε) t) (approxGaussianMeasure ε (Z ε t)) (Measure.dirac (Z₀ t))
      have ht2 := TauCeti.wassersteinEDist_triangle measurable_edist (p := 1) le_rfl
        (approxGaussianMeasure ε (Z ε t)) (Measure.dirac (Z ε t)) (Measure.dirac (Z₀ t))
      have hgd := wassersteinEDist_one_approxGaussian_dirac_le ε (Z ε t)
      rw [abs_of_pos hε.1] at hgd
      have hdd : TauCeti.wassersteinEDist 1 (Measure.dirac (Z ε t)) (Measure.dirac (Z₀ t)) =
          ENNReal.ofReal |Z ε t - Z₀ t| := by
        rw [TauCeti.wassersteinEDist_dirac_dirac one_ne_zero, edist_dist, Real.dist_eq]
      have hcomb := ht1.trans (add_le_add le_rfl (ht2.trans (add_le_add hgd hdd.le)))
      have htr := ENNReal.toReal_mono
        (ENNReal.add_ne_top.mpr ⟨hW1_fin, ENNReal.add_ne_top.mpr
          ⟨ENNReal.ofReal_ne_top, ENNReal.ofReal_ne_top⟩⟩) hcomb
      rw [ENNReal.toReal_add hW1_fin
        (ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, ENNReal.ofReal_ne_top⟩),
        ENNReal.toReal_add ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top,
        ENNReal.toReal_ofReal hε.1.le, ENNReal.toReal_ofReal (abs_nonneg _)] at htr
      linarith only [htr]
    have htotal :
        (TauCeti.wassersteinEDist 1 (traitMeasure (n ε) t) (Measure.dirac (Z₀ t))).toReal ≤
          C_W * ε ^ (1 - (1 / 2 : ℝ)) := by
      have hW0_rpow :=
        mul_le_mul_of_nonneg_left hε_rpow (by positivity : 0 ≤ Real.sqrt (1 + 2 * K₁) + 1)
      have hCZ_rpow := mul_le_mul_of_nonneg_left hε_rpow hCZ_nn
      have h1 : K_W * ((TauCeti.wassersteinEDist 1 (traitMeasure (n ε) 0)
            (approxGaussianMeasure ε (Z ε 0))).toReal + ε ^ (1 - (1 / 2 : ℝ))) ≤
          K_W * (Real.sqrt (1 + 2 * K₁) + 2) * ε ^ (1 - (1 / 2 : ℝ)) := by
        nlinarith only [hKW_pos, hW0_bd, hW0_rpow]
      dsimp only [C_W]; linarith only [hW_tri, hW_bd, h1, hε_rpow, hZ_diff, hCZ_rpow]
    have hsqrt_lt : ε ^ (1 - (1 / 2 : ℝ)) < η_tol / (2 * C_W) := by
      rw [show (1 - (1 / 2 : ℝ)) = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow]
      exact (Real.sqrt_lt_sqrt hε.1.le hε_tol).trans_eq (Real.sqrt_sq (by positivity))
    have hmul := mul_lt_mul_of_pos_left hsqrt_lt hCW_pos
    rw [show C_W * (η_tol / (2 * C_W)) = η_tol / 2 by field_simp [hCW_pos.ne']] at hmul
    linarith only [htotal, hmul, hη_tol]

/-! ### 5. Concrete Non-Degenerate Moving-Optimum Non-Vacuity Witness -/

private lemma witness_denom_pos (x : ℝ) : 0 < 1 + x ^ 2 := by positivity

private lemma hasDerivAt_witnessMortality (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ y ^ 2 / (1 + y ^ 2)) (2 * x / (1 + x ^ 2) ^ 2) x := by
  have h1 : HasDerivAt (fun y : ℝ ↦ y ^ 2) (2 * x) x := by simpa using hasDerivAt_pow 2 x
  refine (h1.div (h1.const_add 1) (witness_denom_pos x).ne').congr_deriv ?_; ring

private lemma hasDerivAt_witnessMortality_d1 (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ 2 * y / (1 + y ^ 2) ^ 2)
      ((2 - 6 * x ^ 2) / (1 + x ^ 2) ^ 3) x := by
  have hnum : HasDerivAt (fun y : ℝ ↦ 2 * y) 2 x := by
    simpa using (hasDerivAt_id x).const_mul (2 : ℝ)
  have hbase : HasDerivAt (fun y : ℝ ↦ 1 + y ^ 2) (2 * x) x :=
    (by simpa using hasDerivAt_pow 2 x : HasDerivAt (fun y : ℝ ↦ y ^ 2) (2 * x) x).const_add 1
  refine (hnum.div (hbase.pow 2) (pow_ne_zero 2 (witness_denom_pos x).ne')).congr_deriv ?_
  have hpos := (witness_denom_pos x).ne'
  simp only [Pi.pow_apply]; field_simp [hpos]; ring

private lemma hasDerivAt_witnessMortality_d2 (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ (2 - 6 * y ^ 2) / (1 + y ^ 2) ^ 3)
      (24 * x * (x ^ 2 - 1) / (1 + x ^ 2) ^ 4) x := by
  have hsq : HasDerivAt (fun y : ℝ ↦ y ^ 2) (2 * x) x := by simpa using hasDerivAt_pow 2 x
  have hnum : HasDerivAt (fun y : ℝ ↦ 2 - 6 * y ^ 2) (-(12 * x)) x :=
    ((hsq.const_mul (6 : ℝ)).const_sub 2).congr_deriv (by ring)
  refine (hnum.div ((hsq.const_add 1).pow 3)
    (pow_ne_zero 3 (witness_denom_pos x).ne')).congr_deriv ?_
  have hpos := (witness_denom_pos x).ne'
  simp only [Pi.pow_apply]; field_simp [hpos]; ring

private lemma abs_witness_d1_le_one (w : ℝ) : |2 * w / (1 + w ^ 2) ^ 2| ≤ 1 := by
  rw [abs_div, abs_of_pos (pow_pos (witness_denom_pos w) 2),
    div_le_one (pow_pos (witness_denom_pos w) 2)]
  have h1 : |2 * w| ≤ 1 + w ^ 2 := abs_le.mpr
    ⟨by nlinarith [sq_nonneg (w + 1)], by nlinarith [sq_nonneg (w - 1)]⟩
  have h2 : 1 + w ^ 2 ≤ (1 + w ^ 2) ^ 2 := by nlinarith [sq_nonneg w]
  linarith only [h1, h2]

private lemma witnessMortality_structural :
    let m : ℝ → ℝ → ℝ := fun x _ ↦ x ^ 2 / (1 + x ^ 2)
    HasMortalityRegularity m ∧ IsMortalityNonneg m ∧
    IsMortalityLocallyConvex (1 / 2) (1 / 4) m ∧
    IsBirthDominating (1 / 2) 4 (fun _ ↦ 5) m ∧
    HasThirdDerivPolyGrowth 2 24 m := by
  intro m
  have hd1 : ∀ t x, deriv (fun y ↦ m y t) x = 2 * x / (1 + x ^ 2) ^ 2 :=
    fun _ x ↦ (hasDerivAt_witnessMortality x).deriv
  have hd2 : ∀ t x, iteratedDeriv 2 (fun y ↦ m y t) x = (2 - 6 * x ^ 2) / (1 + x ^ 2) ^ 3 :=
    fun t x ↦ by
      rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one,
        show deriv (fun y ↦ m y t) = fun y ↦ 2 * y / (1 + y ^ 2) ^ 2 from funext (hd1 t)]
      exact (hasDerivAt_witnessMortality_d1 x).deriv
  have hd3 : ∀ t x, iteratedDeriv 3 (fun y ↦ m y t) x = 24 * x * (x ^ 2 - 1) / (1 + x ^ 2) ^ 4 :=
    fun t x ↦ by
      rw [show (3 : ℕ) = 2 + 1 from rfl, iteratedDeriv_succ,
        show iteratedDeriv 2 (fun y ↦ m y t) = fun y ↦ (2 - 6 * y ^ 2) / (1 + y ^ 2) ^ 3 from
          funext (hd2 t)]
      exact (hasDerivAt_witnessMortality_d2 x).deriv
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hasMortalityRegularity_iff]
    refine ⟨fun _ _ ↦ (contDiff_id.pow 2).div (contDiff_const.add (contDiff_id.pow 2))
        fun y ↦ (witness_denom_pos y).ne',
      (((continuous_pow 2).div (continuous_const.add (continuous_pow 2))
        fun y ↦ (witness_denom_pos y).ne').comp continuous_fst).continuousOn, ?_⟩
    rw [show (fun p : ℝ × ℝ ↦ deriv (fun x ↦ m x p.2) p.1) =
        fun p : ℝ × ℝ ↦ 2 * p.1 / (1 + p.1 ^ 2) ^ 2 from funext fun p ↦ hd1 p.2 p.1]
    exact ((continuous_const.mul continuous_fst).div
      ((continuous_const.add (continuous_fst.pow 2)).pow 2)
      fun p ↦ pow_ne_zero 2 (witness_denom_pos p.1).ne').continuousOn
  · rw [isMortalityNonneg_iff]
    refine ⟨fun x _ _ ↦ by dsimp only [m]; positivity, fun _ _ ↦ le_antisymm
      (csInf_le ⟨0, by rintro _ ⟨x, rfl⟩; dsimp only [m]; positivity⟩ ⟨0, by simp [m]⟩)
      (le_csInf ⟨0, ⟨0, by simp [m]⟩⟩ (by rintro _ ⟨x, rfl⟩; dsimp only [m]; positivity))⟩
  · rw [isMortalityLocallyConvex_iff]
    refine ⟨by norm_num, by norm_num, fun t _ ↦ by rw [hd1 t]; simp, fun t _ x hx ↦ ?_⟩
    rw [hd2 t, le_div_iff₀ (pow_pos (witness_denom_pos x) 3)]
    have hx2 : x ^ 2 < 1 / 4 := by nlinarith [hx.1, hx.2]
    have h1 : (1 + x ^ 2) ^ 2 ≤ (5 / 4 : ℝ) ^ 2 := by nlinarith [sq_nonneg x]
    have h2 : (1 + x ^ 2) ^ 3 ≤ 2 := by nlinarith [sq_nonneg x]
    linarith only [hx2, h2]
  · rw [isBirthDominating_iff]
    refine ⟨by norm_num, continuousOn_const, fun _ _ x _ ↦ ?_, fun _ _ ↦ by norm_num⟩
    dsimp only [m]; rw [div_lt_iff₀ (witness_denom_pos x)]; nlinarith [sq_nonneg x]
  · rw [hasThirdDerivPolyGrowth_iff]
    refine ⟨by norm_num, by norm_num, fun t _ x ↦ ?_⟩
    rw [hd3 t, abs_div, abs_of_pos (pow_pos (witness_denom_pos x) 4),
      div_le_iff₀ (pow_pos (witness_denom_pos x) 4)]
    have h1 : |x| ≤ 1 + x ^ 2 := abs_le.mpr
      ⟨by nlinarith [sq_nonneg (x + 1)], by nlinarith [sq_nonneg (x - 1)]⟩
    have h2 : |x ^ 2 - 1| ≤ 1 + x ^ 2 := abs_le.mpr ⟨by nlinarith, by nlinarith⟩
    have habs : |24 * x * (x ^ 2 - 1)| ≤ 24 * (1 + x ^ 2) ^ 2 := by
      calc |24 * x * (x ^ 2 - 1)| = 24 * |x| * |x ^ 2 - 1| := by
            rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 24)]
        _ ≤ 24 * (1 + x ^ 2) * (1 + x ^ 2) := by gcongr
        _ = 24 * (1 + x ^ 2) ^ 2 := by ring
    have hpow : (1 + x ^ 2) ^ 2 ≤ (1 + x ^ 2) ^ 4 :=
      pow_le_pow_right₀ (by nlinarith [sq_nonneg x]) (by norm_num)
    have h1x : (1 : ℝ) ≤ 1 + |x| ^ (2 - 1) := by linarith [pow_nonneg (abs_nonneg x) (2 - 1)]
    nlinarith only [habs, hpow, h1x, pow_pos (witness_denom_pos x) 4]

private lemma hasDerivAt_witnessOptimum (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (1 / 20 : ℝ) * (1 - Real.exp (-s)))
      ((1 / 20 : ℝ) * Real.exp (-t)) t :=
  (((hasDerivAt_neg t).exp.const_sub 1).const_mul (1 / 20 : ℝ)).congr_deriv (by ring)

private lemma witnessOptimum_drift {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    HasControlledOptimumDrift ε 1 (1 / 10) (fun t ↦ (1 / 20 : ℝ) * (1 - Real.exp (-t))) := by
  let X : ℝ → ℝ := fun t ↦ (1 / 20 : ℝ) * (1 - Real.exp (-t))
  rw [hasControlledOptimumDrift_iff]
  refine ⟨by norm_num, by simp, by fun_prop, fun t ht ↦ ?_⟩
  have hd : ∀ s, |deriv X s| = (1 / 20 : ℝ) * Real.exp (-s) := fun s ↦ by
    rw [(hasDerivAt_witnessOptimum s).deriv, abs_of_pos (by positivity)]
  have hmono :
      ∫ s in (0 : ℝ)..t, |deriv X s| * Real.exp (-(1 / ε ^ 2) * (t - s)) ≤
        ∫ s in (0 : ℝ)..t, (1 / 20 : ℝ) * Real.exp (-(1 / ε ^ 2) * (t - s)) := by
    refine intervalIntegral.integral_mono_on ht
      (Continuous.intervalIntegrable ((by simp_rw [hd]; fun_prop : Continuous _).mul (by fun_prop))
        0 t) (Continuous.intervalIntegrable (by fun_prop) 0 t) fun s hs ↦ ?_
    rw [hd s]
    exact mul_le_mul_of_nonneg_right
      (by linarith [Real.exp_le_one_iff.mpr (by linarith [hs.1] : -s ≤ 0)]) (Real.exp_pos _).le
  have hftc :
      (∫ s in (0 : ℝ)..t, (1 / 20 : ℝ) * Real.exp (-(1 / ε ^ 2) * (t - s))) =
        (1 / 20 : ℝ) * ε ^ 2 * (1 - Real.exp (-(1 / ε ^ 2) * t)) := by
    let F : ℝ → ℝ := fun s ↦ (1 / 20 : ℝ) * ε ^ 2 * Real.exp (-(1 / ε ^ 2) * (t - s))
    have hF : ∀ s ∈ uIcc (0 : ℝ) t,
        HasDerivAt F ((1 / 20 : ℝ) * Real.exp (-(1 / ε ^ 2) * (t - s))) s := fun s _ ↦ by
      have hlin : HasDerivAt (fun u : ℝ ↦ -(1 / ε ^ 2) * (t - u)) (1 / ε ^ 2) s :=
        (((hasDerivAt_id s).const_sub t).const_mul (-(1 / ε ^ 2))).congr_deriv (by ring)
      exact (hlin.exp.const_mul ((1 / 20 : ℝ) * ε ^ 2)).congr_deriv (by field_simp [hε.ne'])
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF
      (Continuous.intervalIntegrable (by fun_prop) 0 t)]
    dsimp only [F]; simp only [sub_self, mul_zero, Real.exp_zero, sub_zero]; ring
  rw [hftc] at hmono
  have hexp_pos : 0 < Real.exp (-(1 / ε ^ 2) * t) := Real.exp_pos _
  nlinarith [sq_pos_of_pos hε]

/-- Concrete, non-degenerate moving-optimum non-vacuity witness for the single-species main
theorems: constructs a global classical solution family `n ε` (`ε > 0`) on
`m(x, t) = x ^ 2 / (1 + x ^ 2)`, `r(t) = 5`, `κ = 1`, `X(t) = (1 / 20) * (1 - exp (-t))`,
`n₀ ε x = approxGaussianDens ε (1 / 8) x` together with the limiting mean-trait ODE solution
`Z₀`, verifies joint satisfiability of all single-species hypotheses
(`HasMortalityRegularity` through `HasUniformLagMargin` and
`HasSingleSpeciesLimitConvergence`) on `(0, 1]`, and explicitly instantiates the `W₁` Gaussian
approximation bound, quantitative population-size rate, and compact-open measure convergence. -/
theorem singleSpecies_nonvacuity_witness :
    let m : ℝ → ℝ → ℝ := fun x _ ↦ x ^ 2 / (1 + x ^ 2)
    let X : ℝ → ℝ := fun t ↦ (1 / 20 : ℝ) * (1 - Real.exp (-t))
    ∃ (n : ℝ → ℝ → ℝ → ℝ) (Z₀ : ℝ → ℝ) (ε₀_W K_W ε₀_ρ K_ρ : ℝ)
      (hρ_nn : ∀ t > 0, 0 ≤ singleSpeciesLimitPop 1 (fun _ ↦ 5) m X Z₀ t)
      (hρ_cont : ContinuousOn (singleSpeciesLimitPop 1 (fun _ ↦ 5) m X Z₀) (Set.Ioi 0))
      (hZ₀_cont : ContinuousOn Z₀ (Set.Ioi 0))
      (hsol : ∀ {ε : ℝ}, 0 < ε →
        IsSingleSpeciesSolution ε 1 (fun _ ↦ 5) (fun x s ↦ m (x - X s) s)
          (approxGaussianDens ε (1 / 8)) (n ε)),
      0 < ε₀_W ∧ 0 < K_W ∧ 0 < ε₀_ρ ∧ 0 < K_ρ ∧
      X 1 ≠ X 0 ∧
      IsLimitingMeanTrait m X (1 / 8) Z₀ ∧
      HasUniformLagMargin (1 / 2) (1 / 4) Z₀ X ∧
      (∀ {ε : ℝ}, 0 < ε → ε ≤ 1 →
        HasSingleSpeciesLimitConvergence (1 / 2) 1 0 1 6 0 4 5 2 ε
          (fun _ ↦ 5) (fun _ ↦ 5) m m X X Z₀) ∧
      (∀ {ε : ℝ}, 0 < ε → ε < min ε₀_W 1 → ∀ t ≥ 0,
        (TauCeti.wassersteinEDist 1 (traitMeasure (n ε) t)
          (approxGaussianMeasure ε (Z₀ t))).toReal ≤
          K_W * ((TauCeti.wassersteinEDist 1 (traitMeasure (n ε) 0)
            (approxGaussianMeasure ε (Z₀ 0))).toReal + ε ^ (1 - (1 / 2 : ℝ)))) ∧
      (∀ {ε : ℝ}, 0 < ε → ε < min ε₀_ρ 1 → ∀ t ≥ ε ^ (3 / 2 : ℝ),
        |popSize (n ε) t - singleSpeciesLimitPop 1 (fun _ ↦ 5) m X Z₀ t| ≤
          K_ρ * ε ^ (1 - (1 / 2 : ℝ))) ∧
      Tendsto
        (fun ε ↦ if h : 0 < ε then popMeasureCurve (hsol h)
          else limitingPopMeasureCurve hρ_nn hρ_cont hZ₀_cont)
        (𝓝[>] (0 : ℝ))
        (𝓝 (limitingPopMeasureCurve hρ_nn hρ_cont hZ₀_cont)) := by
  intro m X
  obtain ⟨hreg, hH0, hH1, hH2, hH3⟩ := witnessMortality_structural
  have hX_cont : Continuous X := by dsimp only [X]; fun_prop
  have hm_lip : ∀ t x y : ℝ, |m x t - m y t| ≤ 1 * |x - y| := fun t x y ↦ by
    simpa only [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_deriv_le (s := univ)
      (f := fun w ↦ m w t) (C := 1)
      (fun w _ ↦ (hasDerivAt_witnessMortality w).differentiableAt)
      (fun w _ ↦ by
        rw [Real.norm_eq_abs, (hasDerivAt_witnessMortality w).deriv]
        exact abs_witness_d1_le_one w)
      convex_univ (mem_univ y) (mem_univ x)
  have hdm_lip : ∀ t x y : ℝ,
      |deriv (fun w ↦ m w t) x - deriv (fun w ↦ m w t) y| ≤ 6 * |x - y| := fun t x y ↦ by
    rw [show deriv (fun w ↦ m w t) = fun w ↦ 2 * w / (1 + w ^ 2) ^ 2 from
      funext fun w ↦ (hasDerivAt_witnessMortality w).deriv]
    simpa only [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_deriv_le (s := univ)
      (f := fun w ↦ 2 * w / (1 + w ^ 2) ^ 2) (C := 6)
      (fun w _ ↦ (hasDerivAt_witnessMortality_d1 w).differentiableAt)
      (fun w _ ↦ by
        rw [Real.norm_eq_abs, (hasDerivAt_witnessMortality_d1 w).deriv, abs_div,
          abs_of_pos (pow_pos (witness_denom_pos w) 3),
          div_le_iff₀ (pow_pos (witness_denom_pos w) 3)]
        have hnum : |2 - 6 * w ^ 2| ≤ 6 * (1 + w ^ 2) :=
          abs_le.mpr ⟨by nlinarith [sq_nonneg w], by nlinarith [sq_nonneg w]⟩
        have hden : 1 + w ^ 2 ≤ (1 + w ^ 2) ^ 3 :=
          (pow_one (1 + w ^ 2)).symm.trans_le
            (pow_le_pow_right₀ (by nlinarith [sq_nonneg w]) (by norm_num))
        nlinarith only [hnum, hden])
      convex_univ (mem_univ y) (mem_univ x)
  obtain ⟨Z₀, hZ₀_approx, hZ₀_lag⟩ :=
    exists_isApproxMeanTrait_of_locallyConvex_drift (L := 1 / 2) (A₀ := 1 / 4) (γ := 1 / 4)
      (m := m) (X := X) (X' := fun t ↦ (1 / 20 : ℝ) * Real.exp (-t)) (z₀ := 1 / 8)
      hreg hH1 (by norm_num) (by norm_num) hX_cont.continuousOn
      (fun t _ ↦ (hasDerivAt_witnessOptimum t).hasDerivWithinAt)
      (fun t ht ↦ by
        rw [abs_of_pos (by positivity)]
        linarith [Real.exp_le_one_iff.mpr (by linarith : -t ≤ 0)])
      (by simp [X]; norm_num)
      (fun _ _ _ _ ↦ ⟨6, fun t _ ↦ LipschitzOnWith.of_dist_le_mul fun x _ y _ ↦ by
        simpa [Real.dist_eq] using hdm_lip t x y⟩)
  have hZ₀_lim : IsLimitingMeanTrait m X (1 / 8) Z₀ :=
    isLimitingMeanTrait_iff_isApproxMeanTrait.mpr hZ₀_approx
  have hex_sol : ∀ ε : ℝ, 0 < ε → ∃ n_ε : ℝ → ℝ → ℝ,
      IsSingleSpeciesSolution ε 1 (fun _ ↦ 5) (fun x s ↦ m (x - X s) s)
        (approxGaussianDens ε (1 / 8)) n_ε := fun ε hε ↦
    exists_isSingleSpeciesSolution_of_bounded_mortality hε zero_le_one
      continuousOn_const (fun _ _ ↦ by norm_num)
      ((hasMortalityRegularity_iff.mp hreg).2.1.comp
        ((continuous_fst.sub (hX_cont.comp continuous_snd)).continuousOn.prodMk
          continuous_snd.continuousOn) (fun _ hp ↦ ⟨trivial, hp.2⟩))
      (fun x _ _ ↦ by dsimp only [m]; positivity)
      (fun _ _ ↦ ⟨1, zero_le_one, fun _ _ x ↦ by
        dsimp only [m]; rw [div_le_one (witness_denom_pos _)]; linarith⟩)
      (continuous_approxGaussianDens ε (1 / 8)) (approxGaussianDens_nonneg ε (1 / 8))
      (by rw [integral_approxGaussianDens_eq_one hε (1 / 8)]; exact one_pos)
      ⟨1, one_pos, approxGaussianDens_le_mul_exp_neg_abs hε (1 / 8) one_pos⟩
  let n : ℝ → ℝ → ℝ → ℝ := fun ε ↦
    if h : 0 < ε then Classical.choose (hex_sol ε h) else fun _ _ ↦ 0
  have hsol : ∀ {ε : ℝ}, 0 < ε →
      IsSingleSpeciesSolution ε 1 (fun _ ↦ 5) (fun x s ↦ m (x - X s) s)
        (approxGaussianDens ε (1 / 8)) (n ε) := fun {ε} hε ↦ by
    dsimp only [n]; split_ifs; exact Classical.choose_spec (hex_sol ε hε)
  have hq0_eq : ∀ {ε : ℝ} (hε : 0 < ε) (x : ℝ),
      traitDist (n ε) x 0 = approxGaussianDens ε (1 / 8) x :=
    fun hε x ↦ traitDist_eq_approxGaussianDens_of_mul hε one_pos
      (fun y ↦ by rw [(isSingleSpeciesSolution_iff.mp (hsol hε)).2.2.2.2.2.1 y, one_mul]) x
  have hmean0 : ∀ {ε : ℝ} (hε : 0 < ε), meanTrait (traitDist (n ε)) 0 = 1 / 8 := fun hε ↦
    meanTrait_of_approxGaussianDens hε (hq0_eq hε)
  have hpop0 : ∀ {ε : ℝ} (hε : 0 < ε), popSize (n ε) 0 = 1 := fun {ε} hε ↦ by
    rw [popSize_apply, show (fun y ↦ n ε y 0) = approxGaussianDens ε (1 / 8) from
      funext (isSingleSpeciesSolution_iff.mp (hsol hε)).2.2.2.2.2.1,
      integral_approxGaussianDens_eq_one hε (1 / 8)]
  let ρ : ℝ → ℝ := singleSpeciesLimitPop 1 (fun _ ↦ 5) m X Z₀
  have hρ_bds : ∀ t ≥ 0, 4 ≤ ρ t ∧ ρ t ≤ 5 := fun t _ ↦ by
    dsimp only [ρ, m]; rw [singleSpeciesLimitPop_apply, div_one]
    have hnn : 0 ≤ (Z₀ t - X t) ^ 2 / (1 + (Z₀ t - X t) ^ 2) := by positivity
    have hle : (Z₀ t - X t) ^ 2 / (1 + (Z₀ t - X t) ^ 2) ≤ 1 := by
      rw [div_le_one (witness_denom_pos _)]; linarith
    exact ⟨by linarith only [hle], by linarith only [hnn]⟩
  let ρ' : ℝ → ℝ := fun t ↦
    -(deriv (fun y ↦ m y t) (Z₀ t - X t) *
      (-deriv (fun y ↦ m y t) (Z₀ t - X t) - (1 / 20 : ℝ) * Real.exp (-t)))
  have hρ_deriv : ∀ t ≥ 0, HasDerivWithinAt ρ (ρ' t) (Ici 0) t := fun t ht ↦ by
    have hfull := (hasDerivWithinAt_const t (Ici 0) (5 : ℝ)).sub
      ((hasDerivAt_witnessMortality (Z₀ t - X t)).comp_hasDerivWithinAt t
        (((isApproxMeanTrait_iff.mp hZ₀_approx).2.2 t ht).sub
          ((hasDerivAt_witnessOptimum t).hasDerivWithinAt (s := Ici 0))))
    rw [show ρ = fun s ↦ 5 - (fun y : ℝ ↦ y ^ 2 / (1 + y ^ 2)) (Z₀ s - X s) from
      funext fun s ↦ by dsimp only [ρ, m]; rw [singleSpeciesLimitPop_apply, div_one]]
    refine hfull.congr_deriv ?_
    dsimp only [ρ']; rw [(hasDerivAt_witnessMortality (Z₀ t - X t)).deriv]; ring
  have hρ'_bd : ∀ t ≥ 0, |ρ' t| ≤ 2 := fun t ht ↦ by
    dsimp only [ρ']; rw [abs_neg, abs_mul]
    have hd1 : |deriv (fun y ↦ m y t) (Z₀ t - X t)| ≤ 1 := by
      rw [(hasDerivAt_witnessMortality _).deriv]; exact abs_witness_d1_le_one _
    have hexp : (1 / 20 : ℝ) * Real.exp (-t) ≤ 1 / 20 := by
      linarith [Real.exp_le_one_iff.mpr (by linarith : -t ≤ 0)]
    have h2 : |-deriv (fun y ↦ m y t) (Z₀ t - X t) - (1 / 20 : ℝ) * Real.exp (-t)| ≤ 2 := by
      have htri := abs_sub_le (-deriv (fun y ↦ m y t) (Z₀ t - X t)) 0
        ((1 / 20 : ℝ) * Real.exp (-t))
      rw [sub_zero, zero_sub, abs_neg, abs_neg,
        abs_of_pos (show 0 < (1 / 20 : ℝ) * Real.exp (-t) by positivity)] at htri
      linarith only [htri, hd1, hexp]
    exact (mul_le_mul hd1 h2 (abs_nonneg _) zero_le_one).trans_eq (one_mul 2)
  have hH8 : ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 →
      HasSingleSpeciesLimitConvergence (1 / 2) 1 0 1 6 0 4 5 2 ε
        (fun _ ↦ 5) (fun _ ↦ 5) m m X X Z₀ := fun {ε} hε _ ↦ by
    rw [hasSingleSpeciesLimitConvergence_iff]
    exact ⟨one_pos, le_rfl, zero_le_one, by norm_num, le_rfl, by norm_num, by norm_num,
      fun _ _ ↦ by simp, fun _ _ _ _ ↦ by rw [sub_self, abs_zero, one_mul]; exact hε.le,
      fun _ _ _ _ ↦ by rw [sub_self, abs_zero]; positivity, fun _ _ ↦ by simp,
      fun t _ x _ y _ ↦ hm_lip t x y, fun t _ x _ y _ ↦ hdm_lip t x y,
      fun t ht ↦ lt_of_le_of_lt ((hasUniformLagMargin_iff.mp hZ₀_lag).2.2 t ht) (by norm_num),
      hρ_bds, ⟨ρ', hρ_deriv, hρ'_bd⟩⟩
  have hH4_ex : ∀ {ε : ℝ}, 0 < ε →
      ∃ C₂ ≥ 0, IsInitiallyConcentrated ε (1 / 2) 4 1
        ((2 : ℝ) ^ 3 * gaussianEvenMoment 3) C₂ 1 2 3 m (traitDist (n ε)) := fun hε ↦
    isInitiallyConcentrated_approxGaussianDens hε (by omega) one_pos
      (by norm_num : (1 / 8 : ℝ) ∈ Ioo (-(1 / 2)) (1 / 2))
      (fun _ _ x _ ↦ by
        have h1 : m x 0 ≤ 1 := by dsimp only [m]; rw [div_le_one (witness_denom_pos x)]; linarith
        linarith [show (4 : ℝ) * (1 - 2 / (4 : ℝ) ^ 3) - 1 = 23 / 8 by norm_num])
      (hq0_eq hε)
  have hH5 : ∀ {ε : ℝ}, 0 < ε → HasInitialMeanNearLimit (1 / 2) (1 / 8) 0 ε (traitDist (n ε)) :=
    fun hε ↦ by rw [hasInitialMeanNearLimit_iff, hmean0 hε]; exact ⟨by norm_num, by simp⟩
  have hH6 : ∀ {ε : ℝ}, 0 < ε → HasBoundedInitialMass 1 1 (n ε) :=
    fun hε ↦ by rw [hasBoundedInitialMass_iff, hpop0 hε]; exact ⟨one_pos, le_rfl, le_rfl⟩
  have hρ_nn : ∀ t > 0, 0 ≤ ρ t := fun t ht ↦ by linarith only [(hρ_bds t ht.le).1]
  have hρ_cont : ContinuousOn ρ (Ioi 0) :=
    (show ContinuousOn ρ (Ici 0) from fun t ht ↦ (hρ_deriv t ht).continuousWithinAt).mono
      Ioi_subset_Ici_self
  have hZ₀_cont : ContinuousOn Z₀ (Ioi 0) :=
    (isLimitingMeanTrait_iff.mp hZ₀_lim).2.1.mono Ioi_subset_Ici_self
  have hC1_nn : 0 ≤ (2 : ℝ) ^ 3 * gaussianEvenMoment 3 :=
    mul_nonneg (by positivity) (gaussianEvenMoment_nonneg 3)
  obtain ⟨ε₀_W, hε₀_W, K_W, hKW_pos, hW_thm⟩ :=
    theorem_singleSpecies_wasserstein (1 / 2) (1 / 4) 4 24
      ((2 : ℝ) ^ 3 * gaussianEvenMoment 3) 1 (1 / 10) (1 / 4) 2 3 (1 / 2)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) hC1_nn
      one_pos (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by omega) (by norm_num) (by norm_num)
  obtain ⟨ε₀_ρ, hε₀_ρ, K_ρ, hKρ_pos, hρ_thm⟩ :=
    theorem_singleSpecies_population_rate (1 / 2) (1 / 4) 4 24
      ((2 : ℝ) ^ 3 * gaussianEvenMoment 3) 1 (1 / 10) (1 / 4) (1 / 8) 0 1 1 1 0 1 6 0 4 5 2
      2 3 (1 / 2) (3 / 2)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) hC1_nn
      one_pos (by norm_num) (by norm_num) (by norm_num)
      le_rfl one_pos one_pos le_rfl zero_le_one (by norm_num) le_rfl (by norm_num) (by norm_num)
      (by norm_num) (by omega) (by norm_num) (by norm_num) (by norm_num)
  have hconv := theorem_singleSpecies_measure_convergence
    (L := 1 / 2) (A₀ := 1 / 4) (r_L := 4) (A_m := 24)
    (C₁ := (2 : ℝ) ^ 3 * gaussianEvenMoment 3) (η := 1) (L_X := 1 / 10) (γ := 1 / 4)
    (x₀ := 1 / 8) (K_init := 0) (ρ_m := 1) (ρ_M := 1) (κ := 1) (K_r := 0) (K_m := 1)
    (K_dm := 6) (K_X := 0) (ρ_L := 4) (ρ_U := 5) (C_ρ := 2) (ε_init := 1) (p := 2) (k₀ := 3)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hC1_nn
    one_pos (by norm_num) (by norm_num) (by norm_num)
    le_rfl one_pos one_pos le_rfl zero_le_one (by norm_num) le_rfl (by norm_num) (by norm_num)
    one_pos (by norm_num) (by omega)
    (r := fun _ _ ↦ 5) (r₀ := fun _ ↦ 5) (m := fun _ ↦ m) (m₀ := m)
    (X := fun _ ↦ X) (X₀ := X) (n₀ := fun ε ↦ approxGaussianDens ε (1 / 8)) (n := n)
    (Z := fun _ ↦ Z₀) (Z₀ := Z₀)
    (C₂ := fun ε ↦ if h : 0 < ε then Classical.choose (hH4_ex h) else 0) (β₀ := fun _ ↦ 1)
    hreg hH1 hZ₀_lim (fun hε _ ↦ hsol hε) (fun _ _ ↦ hreg) (fun _ _ ↦ hH0) (fun _ _ ↦ hH1)
    (fun _ _ ↦ hH2) (fun _ _ ↦ hH3)
    (fun {ε} hε _ ↦ by split_ifs; exact (Classical.choose_spec (hH4_ex hε)).2)
    (fun hε _ ↦ hH5 hε) (fun hε _ ↦ hH6 hε)
    (fun hε hε1 ↦ witnessOptimum_drift hε hε1.le) (fun hε hε1 ↦ hH8 hε hε1.le)
    (fun _ _ ↦ hZ₀_lag) (fun hε _ ↦ by rw [hmean0 hε]; exact hZ₀_approx)
    (popCurve := fun ε ↦ if h : 0 < ε then popMeasureCurve (hsol h)
      else limitingPopMeasureCurve hρ_nn hρ_cont hZ₀_cont)
    (fun hε _ ↦ by split_ifs; rfl)
    hρ_nn hρ_cont hZ₀_cont
  have hX_nonconst : X 1 ≠ X 0 := fun heq ↦ by
    dsimp only [X] at heq
    have hlt : Real.exp (-1 : ℝ) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    linarith [Real.exp_zero]
  refine ⟨n, Z₀, ε₀_W, K_W, ε₀_ρ, K_ρ, hρ_nn, hρ_cont, hZ₀_cont, hsol,
    hε₀_W, hKW_pos, hε₀_ρ, hKρ_pos, hX_nonconst, hZ₀_lim, hZ₀_lag, hH8, ?_, ?_, hconv⟩
  · intro ε hε hε_lt t ht
    obtain ⟨_, _, hH4_ε⟩ := hH4_ex hε
    exact (hW_thm hε (lt_of_lt_of_le hε_lt (min_le_left _ _)) (hsol hε) hreg hH0 hH1 hH2 hH3
      hH4_ε (witnessOptimum_drift hε (lt_of_lt_of_le hε_lt (min_le_right _ _)).le) hZ₀_lag
      (by rw [hmean0 hε]; exact hZ₀_approx)).2.1 t ht
  · intro ε hε hε_lt t ht
    obtain ⟨_, _, hH4_ε⟩ := hH4_ex hε
    have hε_1 : ε ≤ 1 := (lt_of_lt_of_le hε_lt (min_le_right _ _)).le
    exact hρ_thm hε (lt_of_lt_of_le hε_lt (min_le_left _ _)) (hsol hε) hreg hreg hH0 hH1 hH1 hH2
      hH3 hH4_ε (hH5 hε) (hH6 hε) (witnessOptimum_drift hε hε_1) (hH8 hε hε_1) hZ₀_lag
      (by rw [hmean0 hε]; exact hZ₀_approx) hZ₀_lim t ht

end Papers.arxiv_2501_07379

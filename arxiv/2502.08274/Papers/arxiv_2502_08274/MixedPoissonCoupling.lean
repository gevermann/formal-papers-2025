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
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic

import PaperLib.Probability.Renewal.FiniteTimeZeroReserveRuin.MixedPoisson
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Distributions.Poisson.Basic

/-!
# Mixed Poisson Couplings, Variance, Independent-Copy Shift, and Cox Processes

This module proves the joint product moment $\mathbb{E}[X Y] = \rho \mathbb{E}[X^2]$ and
centered second moment $\mathbb{E}[(Y/\rho - X)^2] = \mathbb{E}[X]/\rho$ for a coupled
mixed Poisson pair $(X, Y)$ with $Y \mid X \sim \mathrm{Po}(\rho X)$, contrasts this with the
excess $2\,\mathrm{Var}(X)$ incurred when centering by an independent copy $X^\ast$, and constructs
a universal simultaneous Cox-process coupling $(X, (Y_\rho)_{\rho \ge 0})$ for any nonnegative
mixing law $\mu_X$.

## Main declarations

- `Papers.arxiv_2502_08274.integrable_mul_natCast_of_hasCondDistrib_poissonRateKernel`,
  `Papers.arxiv_2502_08274.integral_mul_natCast_of_hasCondDistrib_poissonRateKernel`,
  `Papers.arxiv_2502_08274.integrable_div_sub_of_hasCondDistrib_poissonRateKernel`,
  `Papers.arxiv_2502_08274.integral_div_sub_of_hasCondDistrib_poissonRateKernel`,
  `Papers.arxiv_2502_08274.integrable_div_sub_sq_of_hasCondDistrib_poissonRateKernel`,
  `Papers.arxiv_2502_08274.integral_div_sub_sq_of_hasCondDistrib_poissonRateKernel`.
- `Papers.arxiv_2502_08274.integrable_mul_natCast_of_indepFun_identDistrib`,
  `Papers.arxiv_2502_08274.integral_mul_natCast_of_indepFun_identDistrib`,
  `Papers.arxiv_2502_08274.integrable_div_sub_indep_sq`,
  `Papers.arxiv_2502_08274.integral_div_sub_indep_sq`.
- `Papers.arxiv_2502_08274.exists_cox_hasCondDistrib_family`.

## Source correspondence

Source file: `MomSeqLimit.tex` (`arXiv:2502.08274v1`).

- Section 1, simultaneous realization of $Y \mid X \sim \mathrm{Po}(\rho X)$ (lines 143–147):
  `exists_cox_hasCondDistrib_family`.
- Section 2, Remark 2 on independent-copy shifting (lines 195–207):
  `integral_mul_natCast_of_indepFun_identDistrib`, `integral_div_sub_indep_sq`.
- Section 2, proof of `\label{the1}` tower calculation $\mathbb{E}[X Y] = \rho \mu_2$ and
  $\mathbb{E}[(Y / \rho - X)^2] = \mu_1 / \rho$ (lines 255–279):
  `integral_mul_natCast_of_hasCondDistrib_poissonRateKernel`,
  `integral_div_sub_of_hasCondDistrib_poissonRateKernel`,
  `integral_div_sub_sq_of_hasCondDistrib_poissonRateKernel`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Finset Function MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal MeasureTheory NNReal Nat ProbabilityTheory

namespace Papers.arxiv_2502_08274

/-! ### Joint product moment and centered second moment -/

/-- Under `HasCondDistrib Y X (poissonRateKernel ρ) P` on a finite measure space, if `X ^ 2` is
`P`-integrable, then the product `ω ↦ X ω * (Y ω : ℝ)` is `P`-integrable. -/
theorem integrable_mul_natCast_of_hasCondDistrib_poissonRateKernel {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {X : Ω → ℝ} {Y : Ω → ℕ} {ρ : ℝ≥0}
    (h : HasCondDistrib Y X (poissonRateKernel ρ) P) (hX2 : Integrable (fun ω ↦ X ω ^ 2) P) :
    Integrable (fun ω ↦ X ω * (Y ω : ℝ)) P := by
  have hm : Measurable (fun p : ℝ × ℕ ↦ p.1 * (p.2 : ℝ)) := by fun_prop
  rw [integrable_poissonRateKernel_iff_of_hasCondDistrib h hm]
  refine ⟨ae_of_all _ fun x ↦ ?_, ?_⟩
  · have hint1 : Integrable (fun ℓ : ℕ ↦ (ℓ : ℝ)) (poissonMeasure (ρ * Real.toNNReal x)) := by
      simpa only [Real.rpow_one] using
        TauCeti.Probability.integrable_natCast_rpow_poissonMeasure (ρ * Real.toNNReal x) zero_le_one
    exact hint1.const_mul x
  · refine (hX2.const_mul (ρ : ℝ)).mono'
      (((h.aemeasurable_fst.norm).mul
        ((NNReal.continuous_coe.measurable.comp_aemeasurable
          (((measurable_const (a := ρ)).mul measurable_real_toNNReal).comp_aemeasurable
            h.aemeasurable_fst))))
          |>.aestronglyMeasurable.congr ?_) (ae_of_all _ fun ω ↦ ?_)
    · refine ae_of_all _ fun ω ↦ ?_
      simp only [norm_mul, Real.norm_of_nonneg (Nat.cast_nonneg _)]
      rw [integral_const_mul, TauCeti.Probability.integral_natCast_poissonMeasure]
      rfl
    · simp only [norm_mul, Real.norm_of_nonneg (Nat.cast_nonneg _)]
      rw [integral_const_mul, TauCeti.Probability.integral_natCast_poissonMeasure,
        Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (NNReal.coe_nonneg _)),
        Real.norm_eq_abs, NNReal.coe_mul]
      have hle : (Real.toNNReal (X ω) : ℝ) ≤ |X ω| := by
        rw [Real.coe_toNNReal']
        exact max_le (le_abs_self (X ω)) (abs_nonneg (X ω))
      calc |X ω| * ((ρ : ℝ) * (Real.toNNReal (X ω) : ℝ))
        _ ≤ |X ω| * ((ρ : ℝ) * |X ω|) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hle (NNReal.coe_nonneg ρ))
              (abs_nonneg _)
        _ = (ρ : ℝ) * |X ω| ^ 2 := by ring
        _ = (ρ : ℝ) * X ω ^ 2 := by rw [sq_abs]

/-- Joint product moment identity `∫ ω, X ω * (Y ω : ℝ) ∂P = ρ * ∫ ω, X ω ^ 2 ∂P` under
`HasCondDistrib Y X (poissonRateKernel ρ.toNNReal) P`, `0 ≤ ρ`, `0 ≤ᵐ[P] X`, and `X ^ 2 ∈ L¹(P)`. -/
theorem integral_mul_natCast_of_hasCondDistrib_poissonRateKernel {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {X : Ω → ℝ} {Y : Ω → ℕ} {ρ : ℝ}
    (h : HasCondDistrib Y X (poissonRateKernel ρ.toNNReal) P) (hρ : 0 ≤ ρ) (hX_nn : 0 ≤ᵐ[P] X)
    (hX2 : Integrable (fun ω ↦ X ω ^ 2) P) :
    ∫ ω, X ω * (Y ω : ℝ) ∂P = ρ * ∫ ω, X ω ^ 2 ∂P := by
  have hint := integrable_mul_natCast_of_hasCondDistrib_poissonRateKernel h hX2
  rw [integral_poissonRateKernel_of_hasCondDistrib h (f := fun p : ℝ × ℕ ↦ p.1 * (p.2 : ℝ))
      (by fun_prop) hint,
    ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [hX_nn] with ω hω
  rw [integral_const_mul, TauCeti.Probability.integral_natCast_poissonMeasure, NNReal.coe_mul,
    Real.coe_toNNReal ρ hρ, Real.coe_toNNReal (X ω) hω]
  ring

/-- Under `HasCondDistrib Y X (poissonRateKernel ρ) P` and `X ∈ L¹(P)`, the rescaled difference
`ω ↦ (Y ω : ℝ) / (ρ : ℝ) - X ω` is `P`-integrable. -/
theorem integrable_div_sub_of_hasCondDistrib_poissonRateKernel {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {X : Ω → ℝ} {Y : Ω → ℕ} {ρ : ℝ≥0}
    (h : HasCondDistrib Y X (poissonRateKernel ρ) P) (hX_int : Integrable X P) :
    Integrable (fun ω ↦ (Y ω : ℝ) / (ρ : ℝ) - X ω) P := by
  have hY_int : Integrable (fun ω ↦ (Y ω : ℝ)) P := by
    simpa only [pow_one] using
      (integrable_pow_natCast_of_hasLaw_mixedPoissonRealLaw
        (hasLaw_mixedPoissonRealLaw_of_hasCondDistrib h)
        h.aemeasurable_fst (s := 1) (by simpa only [pow_one] using hX_int)).1
  exact (hY_int.div_const (ρ : ℝ)).sub hX_int

/-- Mean-zero centering identity `∫ ω, ((Y ω : ℝ) / ρ - X ω) ∂P = 0` under
`HasCondDistrib Y X (poissonRateKernel ρ.toNNReal) P`, `0 < ρ`, `0 ≤ᵐ[P] X`, and `X ∈ L¹(P)`. -/
theorem integral_div_sub_of_hasCondDistrib_poissonRateKernel {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {X : Ω → ℝ} {Y : Ω → ℕ} {ρ : ℝ}
    (h : HasCondDistrib Y X (poissonRateKernel ρ.toNNReal) P) (hρ : 0 < ρ) (hX_nn : 0 ≤ᵐ[P] X)
    (hX_int : Integrable X P) :
    ∫ ω, ((Y ω : ℝ) / ρ - X ω) ∂P = 0 := by
  have hY_int : Integrable (fun ω ↦ (Y ω : ℝ)) P := by
    simpa only [pow_one] using
      (integrable_pow_natCast_of_hasLaw_mixedPoissonRealLaw
        (hasLaw_mixedPoissonRealLaw_of_hasCondDistrib h)
        h.aemeasurable_fst (s := 1) (by simpa only [pow_one] using hX_int)).1
  have hY_mean : ∫ ω, (Y ω : ℝ) ∂P = ρ * ∫ ω, X ω ∂P := by
    simpa only [factorialMoment_one, moment_one, pow_one] using
      factorialMoment_natCast_of_hasLaw_mixedPoissonRealLaw
        (hasLaw_mixedPoissonRealLaw_of_hasCondDistrib h)
        h.aemeasurable_fst hρ.le hX_nn 1
  rw [integral_sub (hY_int.div_const ρ) hX_int, integral_div, hY_mean,
    mul_div_cancel_left₀ _ hρ.ne', sub_self]

private lemma integrable_sub_sq_poissonMeasure (r : ℝ≥0) (ρ x : ℝ) :
    Integrable (fun ℓ : ℕ ↦ ((ℓ : ℝ) / ρ - x) ^ 2) (poissonMeasure r) := by
  have h1 : Integrable (fun ℓ : ℕ ↦ (ℓ : ℝ) ^ 2) (poissonMeasure r) := by
    simpa only [Real.rpow_ofNat] using
      TauCeti.Probability.integrable_natCast_rpow_poissonMeasure r (p := 2) (by norm_num)
  have h2 : Integrable (fun ℓ : ℕ ↦ (ℓ : ℝ)) (poissonMeasure r) := by
    simpa only [Real.rpow_one] using
      TauCeti.Probability.integrable_natCast_rpow_poissonMeasure r zero_le_one
  have hexp : (fun ℓ : ℕ ↦ ((ℓ : ℝ) / ρ - x) ^ 2) =
      fun ℓ : ℕ ↦ (1 / ρ ^ 2) * (ℓ : ℝ) ^ 2 - (2 * x / ρ) * (ℓ : ℝ) + x ^ 2 := by
    ext ℓ; ring
  rw [hexp]
  exact ((h1.const_mul _).sub (h2.const_mul _)).add (integrable_const _)

private lemma integral_div_sub_sq_poissonMeasure {ρ x : ℝ} (hρ : 0 < ρ) (hx : 0 ≤ x) :
    ∫ ℓ : ℕ, ((ℓ : ℝ) / ρ - x) ^ 2 ∂poissonMeasure (ρ.toNNReal * Real.toNNReal x) = x / ρ := by
  set r : ℝ≥0 := ρ.toNNReal * Real.toNNReal x
  have hr : (r : ℝ) = ρ * x := by
    simp only [r, NNReal.coe_mul, Real.coe_toNNReal ρ hρ.le, Real.coe_toNNReal x hx]
  have hfun : (fun ℓ : ℕ ↦ ((ℓ : ℝ) / ρ - x) ^ 2) =
      fun ℓ : ℕ ↦ (1 / ρ ^ 2) * ((ℓ : ℝ) - (r : ℝ)) ^ 2 := by
    ext ℓ
    rw [hr]
    field_simp [hρ.ne']
  rw [hfun, integral_const_mul]
  have hvar : ∫ ℓ : ℕ, ((ℓ : ℝ) - (r : ℝ)) ^ 2 ∂poissonMeasure r = (r : ℝ) := by
    have hv := TauCeti.Probability.variance_natCast_poissonMeasure r
    rw [variance_eq_integral Measurable.of_discrete.aemeasurable,
      TauCeti.Probability.integral_natCast_poissonMeasure] at hv
    exact hv
  rw [hvar, hr]
  field_simp [hρ.ne']

/-- Under `HasCondDistrib Y X (poissonRateKernel ρ.toNNReal) P`, `0 < ρ`, `0 ≤ᵐ[P] X`, and merely
`X ∈ L¹(P)` (requiring no second-moment assumption on `X`), the squared centered ratio
`ω ↦ ((Y ω : ℝ) / ρ - X ω) ^ 2` is `P`-integrable. -/
theorem integrable_div_sub_sq_of_hasCondDistrib_poissonRateKernel {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {X : Ω → ℝ} {Y : Ω → ℕ} {ρ : ℝ}
    (h : HasCondDistrib Y X (poissonRateKernel ρ.toNNReal) P) (hρ : 0 < ρ) (hX_nn : 0 ≤ᵐ[P] X)
    (hX_int : Integrable X P) :
    Integrable (fun ω ↦ ((Y ω : ℝ) / ρ - X ω) ^ 2) P := by
  have hm : Measurable (fun p : ℝ × ℕ ↦ ((p.2 : ℝ) / ρ - p.1) ^ 2) := by fun_prop
  rw [integrable_poissonRateKernel_iff_of_hasCondDistrib h hm]
  refine ⟨ae_of_all _ fun x ↦ integrable_sub_sq_poissonMeasure _ ρ x, ?_⟩
  refine (hX_int.div_const ρ).congr ?_
  filter_upwards [hX_nn] with ω hω
  simp only [Real.norm_of_nonneg (sq_nonneg _)]
  exact (integral_div_sub_sq_poissonMeasure hρ hω).symm

/-- Centered second-moment identity `∫ ω, ((Y ω : ℝ) / ρ - X ω) ^ 2 ∂P = (∫ ω, X ω ∂P) / ρ` under
`HasCondDistrib Y X (poissonRateKernel ρ.toNNReal) P`, `0 < ρ`, `0 ≤ᵐ[P] X`, and `X ∈ L¹(P)`. -/
theorem integral_div_sub_sq_of_hasCondDistrib_poissonRateKernel {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {X : Ω → ℝ} {Y : Ω → ℕ} {ρ : ℝ}
    (h : HasCondDistrib Y X (poissonRateKernel ρ.toNNReal) P) (hρ : 0 < ρ) (hX_nn : 0 ≤ᵐ[P] X)
    (hX_int : Integrable X P) :
    ∫ ω, ((Y ω : ℝ) / ρ - X ω) ^ 2 ∂P = (∫ ω, X ω ∂P) / ρ := by
  have hint := integrable_div_sub_sq_of_hasCondDistrib_poissonRateKernel h hρ hX_nn hX_int
  rw [integral_poissonRateKernel_of_hasCondDistrib h
      (f := fun p : ℝ × ℕ ↦ ((p.2 : ℝ) / ρ - p.1) ^ 2) (by fun_prop) hint, ← integral_div]
  refine integral_congr_ae ?_
  filter_upwards [hX_nn] with ω hω
  exact integral_div_sub_sq_poissonMeasure hρ hω

/-! ### Independent-copy shift failure -/

/-- If `Y` has law `mixedPoissonRealLaw ρ (P.map X)`, `X ∈ L¹(P)`, `IdentDistrib X_star X P P`,
and `IndepFun X_star Y P`, then `ω ↦ X_star ω * (Y ω : ℝ)` is `P`-integrable. -/
theorem integrable_mul_natCast_of_indepFun_identDistrib {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {X X_star : Ω → ℝ} {Y : Ω → ℕ} {ρ : ℝ≥0}
    (hY : HasLaw Y (mixedPoissonRealLaw ρ (P.map X)) P) (hX : AEMeasurable X P)
    (hX_int : Integrable X P) (hX_star : IdentDistrib X_star X P P)
    (h_indep : IndepFun X_star Y P) :
    Integrable (fun ω ↦ X_star ω * (Y ω : ℝ)) P := by
  have hXstar_int : Integrable X_star P := hX_star.symm.integrable_snd hX_int
  have hY_int : Integrable (fun ω ↦ (Y ω : ℝ)) P := by
    simpa only [pow_one] using
      (integrable_pow_natCast_of_hasLaw_mixedPoissonRealLaw hY hX (s := 1)
        (by simpa only [pow_one] using hX_int)).1
  have hind_real : IndepFun X_star (fun ω ↦ (Y ω : ℝ)) P :=
    h_indep.comp measurable_id Measurable.of_discrete
  exact hind_real.integrable_mul hXstar_int hY_int

/-- For an independent copy `X_star` of `X` independent of
`Y ∼ mixedPoissonRealLaw ρ.toNNReal (P.map X)`, the product expectation factorizes as
`∫ ω, X_star ω * (Y ω : ℝ) ∂P = ρ * (∫ ω, X ω ∂P) ^ 2`. -/
theorem integral_mul_natCast_of_indepFun_identDistrib {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X X_star : Ω → ℝ} {Y : Ω → ℕ} {ρ : ℝ}
    (hY : HasLaw Y (mixedPoissonRealLaw ρ.toNNReal (P.map X)) P) (hX : AEMeasurable X P)
    (hρ : 0 ≤ ρ) (hX_nn : 0 ≤ᵐ[P] X) (hX_int : Integrable X P)
    (hX_star : IdentDistrib X_star X P P) (h_indep : IndepFun X_star Y P) :
    ∫ ω, X_star ω * (Y ω : ℝ) ∂P = ρ * (∫ ω, X ω ∂P) ^ 2 := by
  let Y_real : Ω → ℝ := fun ω ↦ (Y ω : ℝ)
  have hY_ae : AEMeasurable Y_real P := Measurable.of_discrete.comp_aemeasurable hY.aemeasurable
  have hind_real : IndepFun X_star Y_real P :=
    h_indep.comp measurable_id Measurable.of_discrete
  have hprod_map : P.map (fun ω ↦ (X_star ω, Y_real ω)) =
      (P.map X_star).prod (P.map Y_real) :=
    hind_real.map_prod_eq_prod_map_map hX_star.aemeasurable_fst hY_ae
  have hint_mul : Integrable (fun ω ↦ X_star ω * Y_real ω) P :=
    integrable_mul_natCast_of_indepFun_identDistrib hY hX hX_int hX_star h_indep
  have hint_prod : Integrable (fun z : ℝ × ℝ ↦ z.1 * z.2)
      ((P.map X_star).prod (P.map Y_real)) := by
    rw [← hprod_map]
    exact (integrable_map_measure (by fun_prop)
      (hX_star.aemeasurable_fst.prodMk hY_ae)).mpr hint_mul
  let _ : IsProbabilityMeasure (P.map X_star) :=
    ⟨by
      rw [Measure.map_apply_of_aemeasurable hX_star.aemeasurable_fst .univ, Set.preimage_univ,
        measure_univ]⟩
  let _ : IsProbabilityMeasure (P.map Y_real) :=
    ⟨by rw [Measure.map_apply_of_aemeasurable hY_ae .univ, Set.preimage_univ, measure_univ]⟩
  have hY_mean : ∫ ω, Y_real ω ∂P = ρ * ∫ ω, X ω ∂P := by
    simpa only [Y_real, factorialMoment_one, moment_one, pow_one] using
      factorialMoment_natCast_of_hasLaw_mixedPoissonRealLaw hY hX hρ hX_nn 1
  calc ∫ ω, X_star ω * (Y ω : ℝ) ∂P
    _ = ∫ z : ℝ × ℝ, z.1 * z.2 ∂(P.map fun ω ↦ (X_star ω, Y_real ω)) :=
        (integral_map (hX_star.aemeasurable_fst.prodMk hY_ae)
          (f := fun z : ℝ × ℝ ↦ z.1 * z.2) (by fun_prop)).symm
    _ = ∫ z : ℝ × ℝ, z.1 * z.2 ∂((P.map X_star).prod (P.map Y_real)) := by rw [hprod_map]
    _ = ∫ x : ℝ, (∫ y : ℝ, x * y ∂P.map Y_real) ∂P.map X_star := integral_prod _ hint_prod
    _ = (∫ x : ℝ, x ∂P.map X_star) * (∫ y : ℝ, y ∂P.map Y_real) := by
        have hin : ∀ x : ℝ, (∫ y : ℝ, x * y ∂P.map Y_real) = x * ∫ y : ℝ, y ∂P.map Y_real :=
          fun x ↦ integral_const_mul x id
        simp_rw [hin]
        exact integral_mul_const (∫ y : ℝ, y ∂P.map Y_real) id
    _ = (∫ ω, X_star ω ∂P) * (∫ ω, Y_real ω ∂P) := by
        rw [integral_map hX_star.aemeasurable_fst (by fun_prop),
          integral_map hY_ae (by fun_prop)]
    _ = ρ * (∫ ω, X ω ∂P) ^ 2 := by
        rw [hX_star.integral_eq, hY_mean]
        ring

/-- Square-integrability of `(Y : ℝ) / ρ - X_star` when `X ^ 2 ∈ L¹(P)` and `X_star` has the same
law as `X`. -/
theorem integrable_div_sub_indep_sq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {X X_star : Ω → ℝ} {Y : Ω → ℕ} {ρ : ℝ}
    (hY : HasLaw Y (mixedPoissonRealLaw ρ.toNNReal (P.map X)) P) (hX : AEMeasurable X P)
    (hX2 : Integrable (fun ω ↦ X ω ^ 2) P) (hX_star : IdentDistrib X_star X P P)
    (h_indep : IndepFun X_star Y P) :
    Integrable (fun ω ↦ ((Y ω : ℝ) / ρ - X_star ω) ^ 2) P := by
  have hX1 : Integrable X P := by
    simpa only [pow_one] using integrable_pow_le_of_integrable_pow hX hX2 one_le_two
  have hY2 : Integrable (fun ω ↦ (Y ω : ℝ) ^ 2) P :=
    (integrable_pow_natCast_of_hasLaw_mixedPoissonRealLaw hY hX hX2).1
  have hXY : Integrable (fun ω ↦ X_star ω * (Y ω : ℝ)) P :=
    integrable_mul_natCast_of_indepFun_identDistrib hY hX hX1 hX_star h_indep
  have hXstar2 : Integrable (fun ω ↦ X_star ω ^ 2) P :=
    (hX_star.symm.comp (measurable_id.pow_const 2)).integrable_snd hX2
  have hexp : (fun ω ↦ ((Y ω : ℝ) / ρ - X_star ω) ^ 2) =
      fun ω ↦ (Y ω : ℝ) ^ 2 / ρ ^ 2 - (2 / ρ) * (X_star ω * (Y ω : ℝ)) + X_star ω ^ 2 := by
    ext ω; ring
  rw [hexp]
  exact ((hY2.div_const (ρ ^ 2)).sub (hXY.const_mul (2 / ρ))).add hXstar2

/-- Shifting `(Y : ℝ) / ρ` by an independent copy `X_star` of `X` yields second moment
`2 * variance X P + (∫ ω, X ω ∂P) / ρ`, retaining an excess `2 * variance X P` over the coupled
second moment `(∫ ω, X ω ∂P) / ρ`. -/
theorem integral_div_sub_indep_sq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X X_star : Ω → ℝ} {Y : Ω → ℕ} {ρ : ℝ}
    (hY : HasLaw Y (mixedPoissonRealLaw ρ.toNNReal (P.map X)) P) (hX : AEMeasurable X P)
    (hρ : 0 < ρ) (hX_nn : 0 ≤ᵐ[P] X) (hX2 : Integrable (fun ω ↦ X ω ^ 2) P)
    (hX_star : IdentDistrib X_star X P P) (h_indep : IndepFun X_star Y P) :
    ∫ ω, ((Y ω : ℝ) / ρ - X_star ω) ^ 2 ∂P = 2 * variance X P + (∫ ω, X ω ∂P) / ρ := by
  have hX1 : Integrable X P := by
    simpa only [pow_one] using integrable_pow_le_of_integrable_pow hX hX2 one_le_two
  have hY2_int : Integrable (fun ω ↦ (Y ω : ℝ) ^ 2) P :=
    (integrable_pow_natCast_of_hasLaw_mixedPoissonRealLaw hY hX hX2).1
  have hXY_int : Integrable (fun ω ↦ X_star ω * (Y ω : ℝ)) P :=
    integrable_mul_natCast_of_indepFun_identDistrib hY hX hX1 hX_star h_indep
  have hXstar2_int : Integrable (fun ω ↦ X_star ω ^ 2) P :=
    (hX_star.symm.comp (measurable_id.pow_const 2)).integrable_snd hX2
  have h12_int : Integrable
      (fun ω ↦ (Y ω : ℝ) ^ 2 / ρ ^ 2 - (2 / ρ) * (X_star ω * (Y ω : ℝ))) P :=
    (hY2_int.div_const (ρ ^ 2)).sub (hXY_int.const_mul (2 / ρ))
  have hexp : (fun ω ↦ ((Y ω : ℝ) / ρ - X_star ω) ^ 2) =
      fun ω ↦ ((Y ω : ℝ) ^ 2 / ρ ^ 2 - (2 / ρ) * (X_star ω * (Y ω : ℝ))) + X_star ω ^ 2 := by
    ext ω; ring
  rw [hexp, integral_add h12_int hXstar2_int,
    integral_sub (hY2_int.div_const (ρ ^ 2)) (hXY_int.const_mul (2 / ρ)),
    integral_div, integral_const_mul]
  have hY2_eq : ∫ ω, (Y ω : ℝ) ^ 2 ∂P =
      ρ * (∫ ω, X ω ∂P) + ρ ^ 2 * ∫ ω, X ω ^ 2 ∂P := by
    rw [integral_pow_natCast_of_hasLaw_mixedPoissonRealLaw hY hX hρ.le hX_nn hX2]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.stirlingSecond]
    norm_num
  have hXstar2_eq : ∫ ω, X_star ω ^ 2 ∂P = ∫ ω, X ω ^ 2 ∂P :=
    (hX_star.comp (measurable_id.pow_const 2)).integral_eq
  have hLp2 : MemLp X 2 P := (memLp_two_iff_integrable_sq hX.aestronglyMeasurable).mpr hX2
  have hvar : variance X P = (∫ ω, X ω ^ 2 ∂P) - (∫ ω, X ω ∂P) ^ 2 := by
    simpa only [Pi.pow_apply] using variance_eq_sub hLp2
  rw [hY2_eq, integral_mul_natCast_of_indepFun_identDistrib hY hX hρ.le hX_nn hX1 hX_star h_indep,
    hXstar2_eq, hvar]
  field_simp [hρ.ne']
  ring

/-! ### Universal simultaneous Cox-process coupling -/

private lemma canonical_exp1_ae_pos_and_tendsto :
    let P_E := Measure.infinitePi fun _ : ℕ ↦ expMeasure (1 : ℝ)
    ∀ᵐ w ∂P_E, (∀ k, 0 < w k) ∧ Tendsto (fun k ↦ ∑ j ∈ Finset.range k, w j) atTop atTop := by
  intro P_E
  let _ : IsProbabilityMeasure (expMeasure (1 : ℝ)) := isProbabilityMeasure_expMeasure one_pos
  let S_arr : ℕ → (ℕ → ℝ) → ℝ := fun k w ↦ ∑ j ∈ Finset.range k, w j
  have hind_E : iIndepFun (fun k (w : ℕ → ℝ) ↦ S_arr (k + 1) w - S_arr k w) P_E := by
    simpa [S_arr, Finset.sum_range_succ] using
      iIndepFun_infinitePi (P := fun _ : ℕ ↦ expMeasure (1 : ℝ)) (X := fun _ x ↦ x)
        fun _ ↦ measurable_id
  have hstep := ae_tendsto_arrival_atTop_of_exp (P := P_E) (T_arr := S_arr) one_pos
    (fun _ ↦ Finset.sum_range_zero _) hind_E
    (fun k ↦ by
      simpa [S_arr, Finset.sum_range_succ] using
        (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ expMeasure (1 : ℝ)) k).hasLaw)
  filter_upwards [hstep] with w ⟨hpos, htop⟩
  exact ⟨fun k ↦ by simpa [S_arr, Finset.sum_range_succ] using hpos k, htop⟩

private lemma exp1_count_cell_eq_poissonMeasure {r : ℝ≥0} (n : ℕ) :
    (Measure.infinitePi fun _ : ℕ ↦ expMeasure (1 : ℝ))
        {w : ℕ → ℝ | (∀ k, 0 < w k) ∧ (∑ j ∈ Finset.range n, w j) ≤ (r : ℝ) ∧
          (r : ℝ) < ∑ j ∈ Finset.range (n + 1), w j} =
      poissonMeasure r {n} := by
  let _ : IsProbabilityMeasure (expMeasure (1 : ℝ)) := isProbabilityMeasure_expMeasure one_pos
  let P_E := Measure.infinitePi fun _ : ℕ ↦ expMeasure (1 : ℝ)
  by_cases hr : r = 0
  · subst hr
    have hae_pos : ∀ᵐ w ∂P_E, ∀ k, 0 < w k :=
      ae_all_iff.mpr fun k ↦
        TauCeti.Probability.ae_pos_of_hasLaw_expMeasure
          (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ expMeasure (1 : ℝ)) k).hasLaw
    cases n with
    | zero =>
        have h_ae : {w : ℕ → ℝ | (∀ k, 0 < w k) ∧ (∑ j ∈ Finset.range 0, w j) ≤ (0 : ℝ) ∧
            (0 : ℝ) < ∑ j ∈ Finset.range 1, w j} =ᵐ[P_E] Set.univ := by
          filter_upwards [hae_pos] with w hpos
          simp [hpos]
        rw [NNReal.coe_zero, measure_congr h_ae, measure_univ,
          TauCeti.Probability.poissonMeasure_zero,
          Measure.dirac_apply' _ (measurableSet_singleton 0)]
        simp
    | succ m =>
        have h_empty : {w : ℕ → ℝ | (∀ k, 0 < w k) ∧ (∑ j ∈ Finset.range (m + 1), w j) ≤ (0 : ℝ) ∧
            (0 : ℝ) < ∑ j ∈ Finset.range (m + 2), w j} = ∅ := by
          ext w
          simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
          intro hpos hle _
          have hpos_sum : 0 < ∑ j ∈ Finset.range (m + 1), w j := by
            rw [Finset.sum_range_succ']
            linarith [hpos 0, Finset.sum_nonneg (s := Finset.range m) fun j _ ↦ (hpos (j + 1)).le]
          linarith
        rw [NNReal.coe_zero, h_empty, measure_empty, TauCeti.Probability.poissonMeasure_zero,
          Measure.dirac_apply' _ (measurableSet_singleton (m + 1))]
        simp
  · have hr_pos : 0 < (r : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hr)
    have hc := canonical_poisson_count_prob one_pos hr_pos n
    simpa only [one_mul, poissonMeasure_singleton] using hc

/-- **Universal simultaneous Cox-process coupling**: for every probability measure `μX` on `ℝ`
supported on `[0, ∞)` (`0 ≤ᵐ[μX] id`), there exists a probability space `(Ω, P)` carrying a
measurable random variable `X : Ω → ℝ` of law `μX` with `0 ≤ᵐ[P] X` and a family
`Y : ℝ → Ω → ℕ` such that `HasCondDistrib (Y ρ) X (poissonRateKernel ρ.toNNReal) P` holds
simultaneously for every `0 ≤ ρ`. -/
theorem exists_cox_hasCondDistrib_family (μX : Measure ℝ) [IsProbabilityMeasure μX]
    (hμX : 0 ≤ᵐ[μX] (id : ℝ → ℝ)) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (X : Ω → ℝ) (Y : ℝ → Ω → ℕ),
      Measurable X ∧ HasLaw X μX P ∧ (0 ≤ᵐ[P] X) ∧
        ∀ ρ : ℝ, 0 ≤ ρ → HasCondDistrib (Y ρ) X (poissonRateKernel ρ.toNNReal) P := by
  let _ : IsProbabilityMeasure (expMeasure (1 : ℝ)) := isProbabilityMeasure_expMeasure one_pos
  let P_E : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦ expMeasure (1 : ℝ)
  let P : Measure (ℝ × (ℕ → ℝ)) := μX.prod P_E
  let X : ℝ × (ℕ → ℝ) → ℝ := Prod.fst
  let Y : ℝ → ℝ × (ℕ → ℝ) → ℕ :=
    fun ρ q ↦ mixedPoissonCount (fun r : ℝ × (ℕ → ℝ) ↦ Real.toNNReal r.1) (fun k r ↦ r.2 k) ρ q
  have hX_law : HasLaw X μX P := (measurePreserving_fst (μ := μX) (ν := P_E)).hasLaw
  have hX_nn : 0 ≤ᵐ[P] X := Measure.quasiMeasurePreserving_fst.ae hμX
  refine ⟨ℝ × (ℕ → ℝ), inferInstance, P, inferInstance, X, Y, measurable_fst, hX_law, hX_nn,
    fun ρ hρ ↦ ?_⟩
  let S_arr : ℕ → (ℕ → ℝ) → ℝ := fun k w ↦ ∑ j ∈ Finset.range k, w j
  let A_cell : ℕ → Set (ℝ × (ℕ → ℝ)) := fun n ↦
    {q | (∀ k, 0 < q.2 k) ∧ S_arr n q.2 ≤ (Real.toNNReal q.1 : ℝ) * ρ ∧
      (Real.toNNReal q.1 : ℝ) * ρ < S_arr (n + 1) q.2}
  have hpos_m : MeasurableSet {q : ℝ × (ℕ → ℝ) | ∀ k, 0 < q.2 k} := by
    rw [show {q : ℝ × (ℕ → ℝ) | ∀ k, 0 < q.2 k} = ⋂ k, {q | 0 < q.2 k} by ext; simp]
    exact MeasurableSet.iInter fun k ↦
      measurableSet_lt measurable_const ((measurable_pi_apply k).comp measurable_snd)
  have hS_m : ∀ m, Measurable fun q : ℝ × (ℕ → ℝ) ↦ S_arr m q.2 := fun m ↦
    Finset.measurable_sum _ fun j _ ↦ (measurable_pi_apply j).comp measurable_snd
  have hrate_m : Measurable fun q : ℝ × (ℕ → ℝ) ↦ (Real.toNNReal q.1 : ℝ) * ρ := by fun_prop
  have hA_meas : ∀ n, MeasurableSet (A_cell n) := fun n ↦
    hpos_m.inter ((measurableSet_le (hS_m n) hrate_m).inter
      (measurableSet_lt hrate_m (hS_m (n + 1))))
  have hA_disj : Pairwise (Disjoint on A_cell) := fun m n hmn ↦
    Set.disjoint_left.mpr fun q hm hn ↦ by
      have hsm : StrictMono (fun k ↦ S_arr k q.2) := strictMono_nat_of_lt_succ fun k ↦ by
        simp only [S_arr, Finset.sum_range_succ]; linarith [hm.1 k]
      rcases lt_or_gt_of_ne hmn with hlt | hlt
      · linarith [hm.2.2, hn.2.1, hsm.monotone (show m + 1 ≤ n by omega)]
      · linarith [hn.2.2, hm.2.1, hsm.monotone (show n + 1 ≤ m by omega)]
  let N_m : ℝ × (ℕ → ℝ) → ℕ := fun q ↦ ⨆ n : ℕ, (A_cell n).indicator (fun _ ↦ n) q
  have hNm_meas : Measurable N_m :=
    Measurable.iSup fun n ↦ measurable_const.indicator (hA_meas n)
  have hNm_on_A : ∀ n q, q ∈ A_cell n → N_m q = n := fun n q hq ↦ by
    refine le_antisymm ?_ ?_
    · refine ciSup_le fun k ↦ ?_
      by_cases hk : q ∈ A_cell k
      · obtain rfl : k = n := by
          by_contra hne; exact Set.disjoint_left.mp (hA_disj hne) hk hq
        rw [Set.indicator_of_mem hk]
      · rw [Set.indicator_of_notMem hk]; exact Nat.zero_le n
    · have hbdd : BddAbove (Set.range fun k ↦ (A_cell k).indicator (fun _ ↦ k) q) := by
        refine ⟨n, ?_⟩
        rintro _ ⟨k, rfl⟩
        by_cases hk : q ∈ A_cell k
        · obtain rfl : k = n := by
            by_contra hne; exact Set.disjoint_left.mp (hA_disj hne) hk hq
          dsimp only; rw [Set.indicator_of_mem hk]
        · dsimp only; rw [Set.indicator_of_notMem hk]; exact Nat.zero_le n
      exact le_trans (by rw [Set.indicator_of_mem hq]) (le_ciSup hbdd n)
  have hae_P : ∀ᵐ q ∂P, (∀ k, 0 < q.2 k) ∧ Tendsto (fun k ↦ S_arr k q.2) atTop atTop :=
    Measure.quasiMeasurePreserving_snd.ae canonical_exp1_ae_pos_and_tendsto
  have hY_in_A : ∀ᵐ q ∂P, Y ρ q = N_m q ∧ ∀ n, (N_m q = n ↔ q ∈ A_cell n) := by
    filter_upwards [hae_P] with q ⟨hpos, htop⟩
    obtain ⟨K, hK⟩ := (tendsto_atTop.mp htop ((Real.toNNReal q.1 : ℝ) * ρ + 1))
      |>.exists_forall_of_atTop
    have hbdd : BddAbove {k : ℕ | S_arr k q.2 ≤ (Real.toNNReal q.1 : ℝ) * ρ} :=
      ⟨K, fun k (hk : S_arr k q.2 ≤ (Real.toNNReal q.1 : ℝ) * ρ) ↦ by
        by_contra! hgt; linarith [hK k hgt.le]⟩
    have h0_mem : 0 ∈ {k : ℕ | S_arr k q.2 ≤ (Real.toNNReal q.1 : ℝ) * ρ} := by
      simp only [Set.mem_ofPred_eq, S_arr, Finset.sum_range_zero]
      exact mul_nonneg (NNReal.coe_nonneg _) hρ
    set n0 := Y ρ q
    have hn0_def : n0 = sSup {k : ℕ | S_arr k q.2 ≤ (Real.toNNReal q.1 : ℝ) * ρ} := by
      change mixedPoissonCount (fun r : ℝ × (ℕ → ℝ) ↦ Real.toNNReal r.1) (fun k r ↦ r.2 k) ρ q = _
      rw [mixedPoissonCount_apply, arrivalEpochCount_apply]
    have hq_n0 : q ∈ A_cell n0 := by
      refine ⟨hpos, hn0_def ▸ Nat.sSup_mem ⟨0, h0_mem⟩ hbdd, ?_⟩
      by_contra! hle
      rw [hn0_def] at hle
      exact Nat.not_succ_le_self _ (le_csSup hbdd hle)
    have hNm_n0 : N_m q = n0 := hNm_on_A n0 q hq_n0
    refine ⟨hNm_n0.symm, fun n ↦ ⟨fun hEq ↦ ?_, hNm_on_A n q⟩⟩
    obtain rfl : n = n0 := hNm_n0.symm.trans hEq |>.symm
    exact hq_n0
  have hpair_ae : (fun q : ℝ × (ℕ → ℝ) ↦ (X q, Y ρ q)) =ᵐ[P] fun q ↦ (q.1, N_m q) :=
    hY_in_A.mono fun q hq ↦ Prod.ext rfl hq.1
  have hpair_meas : Measurable (fun q : ℝ × (ℕ → ℝ) ↦ (q.1, N_m q)) :=
    measurable_fst.prodMk hNm_meas
  refine ⟨hpair_meas.aemeasurable.congr hpair_ae.symm, ?_⟩
  rw [Measure.map_congr hpair_ae, hX_law.map_eq]
  ext B hB
  let B_slice : ℕ → Set ℝ := fun n ↦ (fun x : ℝ ↦ (x, n)) ⁻¹' B
  have hB_slice_m : ∀ n, MeasurableSet (B_slice n) := fun n ↦
    hB.preimage (measurable_id.prodMk measurable_const)
  have hB_decomp : B = ⋃ n : ℕ, B_slice n ×ˢ ({n} : Set ℕ) := by
    ext ⟨x, n⟩
    simp [B_slice]
  have hB_disj : Pairwise (Disjoint on fun n : ℕ ↦ B_slice n ×ˢ ({n} : Set ℕ)) :=
    fun m n hmn ↦ Set.disjoint_left.mpr fun ⟨_, k⟩ hm hn ↦
      hmn ((Set.mem_singleton_iff.mp hm.2).symm.trans (Set.mem_singleton_iff.mp hn.2))
  have hrect_m : ∀ n, MeasurableSet (B_slice n ×ˢ ({n} : Set ℕ)) := fun n ↦
    (hB_slice_m n).prod (measurableSet_singleton n)
  rw [hB_decomp, measure_iUnion hB_disj hrect_m, measure_iUnion hB_disj hrect_m]
  refine tsum_congr fun n ↦ ?_
  rw [Measure.map_apply hpair_meas (hrect_m n),
    Measure.compProd_apply_prod (hB_slice_m n) (measurableSet_singleton n)]
  have hpre_ae : (fun q : ℝ × (ℕ → ℝ) ↦ (q.1, N_m q)) ⁻¹' (B_slice n ×ˢ ({n} : Set ℕ)) =ᵐ[P]
      {q | q.1 ∈ B_slice n ∧ q ∈ A_cell n} := by
    filter_upwards [hY_in_A] with q hq
    simp only [Set.mem_preimage, Set.mem_prod, Set.mem_singleton_iff, hq.2 n]
  have hset_m : MeasurableSet {q : ℝ × (ℕ → ℝ) | q.1 ∈ B_slice n ∧ q ∈ A_cell n} :=
    ((hB_slice_m n).preimage measurable_fst).inter (hA_meas n)
  rw [measure_congr hpre_ae, Measure.prod_apply hset_m, ← lintegral_indicator (hB_slice_m n)]
  refine lintegral_congr fun x ↦ ?_
  by_cases hx : x ∈ B_slice n
  · rw [Set.indicator_of_mem hx, poissonRateKernel_apply]
    have hpre_x : Prod.mk x ⁻¹' {q : ℝ × (ℕ → ℝ) | q.1 ∈ B_slice n ∧ q ∈ A_cell n} =
        {w : ℕ → ℝ | (∀ k, 0 < w k) ∧ S_arr n w ≤ ((ρ.toNNReal * Real.toNNReal x : ℝ≥0) : ℝ) ∧
          ((ρ.toNNReal * Real.toNNReal x : ℝ≥0) : ℝ) < S_arr (n + 1) w} := by
      ext w
      have hmul : (Real.toNNReal x : ℝ) * ρ = ((ρ.toNNReal * Real.toNNReal x : ℝ≥0) : ℝ) := by
        rw [NNReal.coe_mul, Real.coe_toNNReal ρ hρ, mul_comm]
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, hx, true_and, A_cell]
      rw [hmul]
    rw [hpre_x]
    exact exp1_count_cell_eq_poissonMeasure n
  · rw [Set.indicator_of_notMem hx]
    have hempty : Prod.mk x ⁻¹' {q : ℝ × (ℕ → ℝ) | q.1 ∈ B_slice n ∧ q ∈ A_cell n} = ∅ := by
      ext w; simp [hx]
    rw [hempty, measure_empty]

end Papers.arxiv_2502_08274

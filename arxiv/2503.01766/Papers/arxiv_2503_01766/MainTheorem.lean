module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Valentio Iverson, Gautam Kamath, Argyris
   Mouzakis, "Optimal Differentially Private Sampling of Unbounded Gaussians", arXiv:2503.01766
   (v1), https://arxiv.org/abs/2503.01766v1. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2503_01766.DivergenceAndPrivacy
public import Papers.arxiv_2503_01766.EstimatorDefs
public import Papers.arxiv_2503_01766.LinearAlgebra
public import Papers.arxiv_2503_01766.PTRMechanism
public import Papers.arxiv_2503_01766.PrivacyCovBase
public import Papers.arxiv_2503_01766.PrivacyMean
public import Papers.arxiv_2503_01766.StableMeanAndSensitivity
public import Papers.arxiv_2503_01766.UtilityAnalysis

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Full Privacy Guarantee and Main Sampling Theorems (Sections 4.3.4 and 4.4)

This module formalizes the end-to-end privacy theorem (Theorem 4.23), the formal and informal
main sample-complexity theorems (Theorem 4.1 and Theorem 1.1), and a joint non-vacuity witness on
non-scalar $2 \times 2$ Gaussian data for *Optimal Differentially Private Sampling of Unbounded
Gaussians* (`arXiv:2503.01766v1`) under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2503_01766.C₁_priv`, `Papers.arxiv_2503_01766.C₁_priv_def`,
  `Papers.arxiv_2503_01766.C₂_priv`, `Papers.arxiv_2503_01766.C₂_priv_def`,
  `Papers.arxiv_2503_01766.priv_guarantee_of_bounds`,
  `Papers.arxiv_2503_01766.priv_guarantee` (Theorem 4.23).
- `Papers.arxiv_2503_01766.C_lam`, `Papers.arxiv_2503_01766.mainLam0`,
  `Papers.arxiv_2503_01766.mainK`, `Papers.arxiv_2503_01766.mainN1`,
  `Papers.arxiv_2503_01766.mainN2`, `Papers.arxiv_2503_01766.mainM`,
  `Papers.arxiv_2503_01766.C_sample`,
  `Papers.arxiv_2503_01766.main_thm_formal` (Theorem 4.1),
  `Papers.arxiv_2503_01766.main_thm_informal` (Theorem 1.1).
- `Papers.arxiv_2503_01766.main_thm_nonvacuity_witness`.

## Source correspondence

- `sampling_algo.tex`:
  - Theorem 4.23 (lines 1021–1034).
  - Theorem 4.1 (lines 52–67) and Section 4.4 proof (lines 1036–1052).
- `intro.tex`:
  - Theorem 1.1 (lines 40–47).

## Formalization Notes

- `priv_guarantee` and `main_thm_formal` use the repaired sensitivity-2 PTR discretization
  $k = \mathrm{ptrDiscretizationK}(\varepsilon, \delta) =
  \lceil 12 \log(6/\delta)/\varepsilon \rceil + 4$ (see `PTRMechanism.lean`) and the repaired
  $\lambda_0$ threshold from `UtilityAnalysis.uti_guarantee` (see `UtilityAnalysis.lean`).
- The polynomial runtime clause in Theorem 4.1 (`sampling_algo.tex`, line 65) and Remark 4.3
  (`sampling_algo.tex`, lines 78–82) are outside the measure-theoretic kernel model; this module
  formalizes the differential privacy, total variation utility, and sample complexity guarantees.
-/

public section
noncomputable section

open InformationTheory Matrix MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2503_01766

/-! ### 1. Full Privacy Guarantee (Theorem 4.23) -/

section PrivacyGuarantee

/-- Explicit absolute sample-complexity constant $C_{1,\mathrm{priv}} = 3 C_{1,\mathrm{full}} =
99000$ for Theorem 4.23 (`priv_guarantee`). -/
@[expose] def C₁_priv : ℝ := 3 * C₁_full

/-- Unfolding identity for `C₁_priv`. -/
theorem C₁_priv_def : C₁_priv = 3 * C₁_full := rfl

private lemma C₁_priv_pos : 0 < C₁_priv := by rw [C₁_priv_def]; linarith [C₁_full_pos]

private lemma one_le_C₁_priv : 1 ≤ C₁_priv := by rw [C₁_priv_def]; linarith [one_le_C₁_full]

/-- Explicit absolute sample-complexity constant
$C_{2,\mathrm{priv}} = 3 C_{2,\mathrm{full}} = 2100000\, e^4$ for Theorem 4.23
(`priv_guarantee`). -/
@[expose] def C₂_priv : ℝ := 3 * C₂_full

/-- Unfolding identity for `C₂_priv`. -/
theorem C₂_priv_def : C₂_priv = 3 * C₂_full := rfl

private lemma C₂_priv_pos : 0 < C₂_priv := by rw [C₂_priv_def]; linarith [C₂_full_pos]

private lemma one_le_C₂_priv : 1 ≤ C₂_priv := by rw [C₂_priv_def]; linarith [one_le_C₂_full]

private lemma ptrDiscretizationK_bounds {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hδ0 : 0 < δ) (hδε : δ ≤ ε / 10) :
    1 ≤ ptrDiscretizationK ε δ ∧
      (ptrDiscretizationK ε δ : ℝ) ≤ 27 * (Real.log (1 / δ) / ε) := by
  refine ⟨by rw [ptrDiscretizationK_def]; omega, ?_⟩
  have hlog2 : 2 ≤ Real.log (1 / δ) := (log_one_div_bounds_of_le_tenth hδ0 (by linarith)).1
  have he1 : 2.71 ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have h6_exp2 : (6 : ℝ) < Real.exp 2 := by
    rw [show (2 : ℝ) = (2 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
    nlinarith [he1]
  have hlog6 : Real.log 6 ≤ 2 :=
    (Real.log_lt_log (by norm_num) h6_exp2).le.trans_eq (Real.log_exp 2)
  have hlog6δ : Real.log (6 / δ) ≤ 2 * Real.log (1 / δ) := by
    rw [show 6 / δ = 6 * (1 / δ) by ring, Real.log_mul (by norm_num) (by positivity)]
    linarith
  have hlog6_nn : 0 ≤ Real.log (6 / δ) :=
    Real.log_nonneg ((one_le_div hδ0).mpr (by linarith))
  have hceil : (Nat.ceil (12 * Real.log (6 / δ) / ε) : ℝ) <
      12 * Real.log (6 / δ) / ε + 1 :=
    Nat.ceil_lt_add_one (div_nonneg (mul_nonneg (by norm_num) hlog6_nn) hε0.le)
  have hk_eq : (ptrDiscretizationK ε δ : ℝ) =
      (Nat.ceil (12 * Real.log (6 / δ) / ε) : ℝ) + 4 := by
    rw [ptrDiscretizationK_def]; push_cast; rfl
  have hdiv_le : 12 * Real.log (6 / δ) / ε ≤ 24 * (Real.log (1 / δ) / ε) := by
    rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right (by linarith) hε0.le
  have hT2 : 2 ≤ Real.log (1 / δ) / ε := (le_div_iff₀ hε0).mpr (by nlinarith)
  linarith

private lemma six_mul_lt_refSetSizeM {n k : ℕ} (hn : 0 < n) {ε δ : ℝ}
    (hε1 : ε ≤ 1) (hδ0 : 0 < δ) (hδε : δ ≤ ε / 10) :
    6 * k < refSetSizeM n k δ := by
  have h16 : 1 < 16 * (n : ℝ) / δ := by
    rw [lt_div_iff₀ hδ0]
    have h1n : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
    linarith
  have hceil_pos : 0 < Nat.ceil (18 * Real.log (16 * (n : ℝ) / δ)) :=
    Nat.ceil_pos.mpr (mul_pos (by norm_num) (Real.log_pos h16))
  rw [refSetSizeM_def]; omega

private lemma isProbabilityMeasure_sphericalReleaseMeasure' {n₁ n₂ d : ℕ} (hn₂ : 0 < n₂)
    (μ_hat : EuclideanSpace ℝ (Fin d)) (W : Matrix (Fin d) (Fin n₂) ℝ) :
    IsProbabilityMeasure (sphericalReleaseMeasure n₁ n₂ d μ_hat W) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin n₂)) := ⟨⟨0, EuclideanSpace.single ⟨0, hn₂⟩ 1,
    fun h ↦ by simpa using congrArg (fun x ↦ x ⟨0, hn₂⟩) h⟩⟩
  rw [sphericalReleaseMeasure_def]
  exact (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance

private lemma measurable_option_unit {β : Type*} [MeasurableSpace β] (f : Option Unit → β) :
    Measurable f := fun S _ ↦ by
  change MeasurableSet (Option.some ⁻¹' (f ⁻¹' S))
  exact MeasurableSet.of_discrete

private lemma measurable_option_some_main {α : Type*} [MeasurableSpace α] :
    Measurable (@Option.some α) := fun _ h ↦ h

private lemma isFiniteMeasure_unboundedGaussianSampler_all {n₁ n₂ d : ℕ}
    (Δ lam0 : ℝ) (k M : ℕ) (ε δ : ℝ) (X : Fin (n₁ + 2 * n₂) → EuclideanSpace ℝ (Fin d)) :
    IsFiniteMeasure (unboundedGaussianSampler Δ lam0 k M ε δ X) := by
  refine ⟨?_⟩
  let S_ref := (Finset.univ : Finset (Fin n₁)).powersetCard (min M n₁)
  have hS_ne : S_ref.Nonempty := by
    rw [Finset.powersetCard_nonempty, Finset.card_univ, Fintype.card_fin]
    exact min_le_right M n₁
  let U₀ : ℝ≥0∞ := (uniformSphereMeasure (EuclideanSpace ℝ (Fin n₂))) Set.univ
  have hU₀_lt : U₀ < ⊤ := measure_lt_top _ _
  have hgiven_le : ∀ R : Finset (Fin n₁),
      unboundedGaussianSamplerGivenRef Δ lam0 k ε δ R X Set.univ ≤ 1 + U₀ := fun R ↦ by
    rw [unboundedGaussianSamplerGivenRef_def, composeWithHalting_def,
      Measure.bind_apply MeasurableSet.univ (measurable_option_unit _).aemeasurable]
    rcases hcov : stableCov (covSlice X) lam0 k with ⟨W, s₁⟩
    rcases hmean : stableMean (meanSlice X) (stableCovEst W) lam0 k R with ⟨v, s₂⟩
    dsimp only
    have _ : IsProbabilityMeasure (bhsPTRGate Δ (ε / 3) (δ / 6) ((max s₁ s₂ : ℕ) : ℝ)) :=
      isProbabilityMeasure_bhsPTRGate _ _ _ _
    have hpt : ∀ o : Option Unit,
        (o.elim (Measure.dirac (none : Option (EuclideanSpace ℝ (Fin d)))) fun _ ↦
          (sphericalReleaseMeasure n₁ n₂ d (weightedMean v (meanSlice X)) W).map Option.some)
          Set.univ ≤ max 1 U₀ := by
      rintro (⟨⟩ | ⟨⟩)
      · simp
      · simp only [Option.elim]
        rw [Measure.map_apply measurable_option_some_main MeasurableSet.univ, Set.preimage_univ,
          sphericalReleaseMeasure_def, Measure.map_apply (by fun_prop) MeasurableSet.univ,
          Set.preimage_univ]
        exact le_max_right 1 U₀
    have hcalc : ∫⁻ o, (o.elim (Measure.dirac (none : Option (EuclideanSpace ℝ (Fin d)))) fun _ ↦
            (sphericalReleaseMeasure n₁ n₂ d (weightedMean v (meanSlice X)) W).map Option.some)
            Set.univ ∂bhsPTRGate Δ (ε / 3) (δ / 6) ((max s₁ s₂ : ℕ) : ℝ) ≤ 1 + U₀ := by
      calc ∫⁻ o, (o.elim (Measure.dirac (none : Option (EuclideanSpace ℝ (Fin d)))) fun _ ↦
              (sphericalReleaseMeasure n₁ n₂ d (weightedMean v (meanSlice X)) W).map Option.some)
              Set.univ ∂bhsPTRGate Δ (ε / 3) (δ / 6) ((max s₁ s₂ : ℕ) : ℝ)
        _ ≤ ∫⁻ _, max 1 U₀ ∂bhsPTRGate Δ (ε / 3) (δ / 6) ((max s₁ s₂ : ℕ) : ℝ) :=
          lintegral_mono hpt
        _ = max 1 U₀ := by rw [lintegral_const, measure_univ, mul_one]
        _ ≤ 1 + U₀ := max_le le_self_add le_add_self
    simpa [hcov, hmean] using hcalc
  rw [unboundedGaussianSampler_def,
    Measure.bind_apply MeasurableSet.univ (measurable_of_countable _).aemeasurable]
  calc ∫⁻ R, unboundedGaussianSamplerGivenRef Δ lam0 k ε δ R X Set.univ
        ∂uniformRefSetMeasure n₁ M
    _ ≤ ∫⁻ _, (1 + U₀) ∂uniformRefSetMeasure n₁ M := lintegral_mono hgiven_le
    _ = 1 + U₀ := by
      have _ : IsProbabilityMeasure (uniformRefSetMeasure n₁ M) :=
        isProbabilityMeasure_uniformRefSetMeasure n₁ M
      rw [lintegral_const, measure_univ, mul_one]
    _ < ⊤ := ENNReal.add_lt_top.mpr ⟨ENNReal.one_lt_top, hU₀_lt⟩

private lemma unboundedGaussianSamplerGivenRef_priv {n₁ n₂ d k : ℕ}
    {ε δ lam0 : ℝ} (hk_ge : ptrDiscretizationK ε δ ≤ k) {R : Finset (Fin n₁)} (hR : 6 * k < R.card)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hδ0 : 0 < δ) (hδε : δ ≤ ε / 10)
    (hlam0 : max 1 (d : ℝ) ≤ lam0)
    (hn₁_ptr : 32 * Real.exp 2 * (k : ℝ) ≤ (n₁ : ℝ))
    (hn₂_ptr : 16 * Real.exp 2 * lam0 * (k : ℝ) ≤ (n₂ : ℝ))
    (hn₁_priv : C₁_priv * (Real.sqrt lam0 * Real.log (1 / δ) / ε) ≤ (n₁ : ℝ))
    (hn₂_priv : C₂_priv * (lam0 * Real.log (1 / δ) / ε) ≤ (n₂ : ℝ)) :
    IsDifferentiallyPrivate
      (unboundedGaussianSamplerGivenRef (n₁ := n₁) (n₂ := n₂) (d := d) 2 lam0 k ε δ R) ε δ := by
  have hk1 : 1 ≤ k :=
    le_trans (by rw [ptrDiscretizationK_def]; omega : 1 ≤ ptrDiscretizationK ε δ) hk_ge
  have hlam1 : 1 ≤ lam0 := (le_max_left 1 (d : ℝ)).trans hlam0
  have hn₂_pos : 0 < n₂ := by
    have : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk1
    exact (Nat.cast_pos (α := ℝ)).mp (lt_of_lt_of_le (by positivity) hn₂_ptr)
  let M₁ : (Fin (n₁ + 2 * n₂) → EuclideanSpace ℝ (Fin d)) → Measure (Option Unit) := fun X ↦
    bhsPTRGate 2 (ε / 3) (δ / 6)
      ((max (stableCov (covSlice X) lam0 k).2
        (stableMean (meanSlice X) (stableCovEst (stableCov (covSlice X) lam0 k).1)
          lam0 k R).2 : ℕ) : ℝ)
  let M₂ : (Fin (n₁ + 2 * n₂) → EuclideanSpace ℝ (Fin d)) → Unit →
      Measure (EuclideanSpace ℝ (Fin d)) := fun X _ ↦
    let (W, _) := stableCov (covSlice X) lam0 k
    let (v, _) := stableMean (meanSlice X) (stableCovEst W) lam0 k R
    sphericalReleaseMeasure n₁ n₂ d (weightedMean v (meanSlice X)) W
  have _ : ∀ X, IsProbabilityMeasure (M₁ X) := fun _ ↦ isProbabilityMeasure_bhsPTRGate _ _ _ _
  have hM₂_prob : ∀ X u, IsProbabilityMeasure (M₂ X u) :=
    fun _ _ ↦ isProbabilityMeasure_sphericalReleaseMeasure' hn₂_pos _ _
  let Ψ : (Fin (n₁ + 2 * n₂) → EuclideanSpace ℝ (Fin d)) → Prop := fun X ↦
    (stableCov (covSlice X) lam0 k).2 < k ∧
      (stableMean (meanSlice X) (stableCovEst (stableCov (covSlice X) lam0 k).1)
        lam0 k R).2 < k
  have hΨ : ∀ X, ¬ Ψ X → M₁ X ({none}ᶜ : Set (Option Unit)) = 0 := fun X hnot ↦ by
    have hk_le_max : k ≤ max (stableCov (covSlice X) lam0 k).2
        (stableMean (meanSlice X) (stableCovEst (stableCov (covSlice X) lam0 k).1)
          lam0 k R).2 := by
      by_contra hlt
      push Not at hlt
      exact hnot ⟨lt_of_le_of_lt (le_max_left _ _) hlt, lt_of_le_of_lt (le_max_right _ _) hlt⟩
    have hz : (ptrDiscretizationK ε δ : ℝ) ≤
        ((max (stableCov (covSlice X) lam0 k).2
          (stableMean (meanSlice X) (stableCovEst (stableCov (covSlice X) lam0 k).1)
            lam0 k R).2 : ℕ) : ℝ) :=
      Nat.cast_le.mpr (hk_ge.trans hk_le_max)
    have hcompl_m : MeasurableSet ({none}ᶜ : Set (Option Unit)) := by
      change MeasurableSet (Option.some ⁻¹' ({none}ᶜ : Set (Option Unit)))
      exact MeasurableSet.of_discrete
    dsimp [M₁]
    rw [bhsPTRGate_eq_dirac_none_of_ge_ptrDiscretizationK hε0 hε1 hδ0 hδε hz,
      Measure.dirac_apply' _ hcompl_m]
    simp
  have hM₁ : IsDifferentiallyPrivate M₁ (ε / 3) (δ / 6) :=
    isDifferentiallyPrivate_bhsPTRGate two_pos (by positivity) (by positivity)
      fun X X' hAdj ↦ stable_conditions_ptr hk1 hlam1 hn₁_ptr hn₂_ptr R hAdj
  have hM₂ : ∀ u : Unit, IsDPWorkedUnderCondition (fun X ↦ M₂ X u) Ψ (2 * ε / 3) (2 * δ / 3) :=
      fun _ ↦ by
    have _ : ∀ X : Fin (n₁ + 2 * n₂) → EuclideanSpace ℝ (Fin d),
        IsFiniteMeasure (M₂ X ()) := fun X ↦
      have _ : IsProbabilityMeasure (M₂ X ()) := hM₂_prob X ()
      inferInstance
    rw [isDPWorkedUnderCondition_iff_hockeyStickDiv_le]
    intro X X' hAdj hΨX hΨX'
    have hε2_0 : 0 < 2 * ε / 3 := by positivity
    have hε2_1 : 2 * ε / 3 ≤ 1 := by linarith
    have hδ2_0 : 0 < 2 * δ / 3 := by positivity
    have hδ2_ε : 2 * δ / 3 ≤ (2 * ε / 3) / 10 := by linarith
    have hlog_sub : Real.log (1 / (2 * δ / 3)) ≤ 2 * Real.log (1 / δ) := by
      have hbounds := log_one_div_bounds_of_le_tenth hδ0 (by linarith)
      have hle : 1 / (2 * δ / 3) ≤ 2 / δ := by
        rw [one_div_div, div_le_div_iff₀ (by positivity) hδ0]; linarith
      exact (Real.log_le_log (by positivity) hle).trans hbounds.2.1
    have hn₁_sub : C₁_full * (Real.sqrt lam0 * Real.log (1 / (2 * δ / 3)) / (2 * ε / 3)) ≤
        (n₁ : ℝ) := by
      calc C₁_full * (Real.sqrt lam0 * Real.log (1 / (2 * δ / 3)) / (2 * ε / 3))
        _ ≤ C₁_full * (Real.sqrt lam0 * (2 * Real.log (1 / δ)) / (2 * ε / 3)) :=
          mul_le_mul_of_nonneg_left
            (div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_left hlog_sub (Real.sqrt_nonneg _)) (by positivity))
            C₁_full_pos.le
        _ = C₁_priv * (Real.sqrt lam0 * Real.log (1 / δ) / ε) := by
          rw [C₁_priv_def]; field_simp [hε0.ne']
        _ ≤ (n₁ : ℝ) := hn₁_priv
    have hn₂_sub : C₂_full * (lam0 * Real.log (1 / (2 * δ / 3)) / (2 * ε / 3)) ≤ (n₂ : ℝ) := by
      calc C₂_full * (lam0 * Real.log (1 / (2 * δ / 3)) / (2 * ε / 3))
        _ ≤ C₂_full * (lam0 * (2 * Real.log (1 / δ)) / (2 * ε / 3)) :=
          mul_le_mul_of_nonneg_left
            (div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_left hlog_sub (by linarith)) (by positivity))
            C₂_full_pos.le
        _ = C₂_priv * (lam0 * Real.log (1 / δ) / ε) := by
          rw [C₂_priv_def]; field_simp [hε0.ne']
        _ ≤ (n₂ : ℝ) := hn₂_priv
    have hwt := weak_triangle_ineq_full_ub_of_score_lt hk1 hR hε2_0 hε2_1 hδ2_0 hδ2_ε
      hlam0 hn₁_ptr hn₂_ptr hn₁_sub hn₂_sub hAdj hΨX.1 hΨX'.1 hΨX.2 hΨX'.2
    simpa only [M₂, samplerMeanEst_def] using hwt
  have hcomp := @composition_halting_add _ _ _ _ _ (n₁ + 2 * n₂)
    M₁ (fun _ ↦ isProbabilityMeasure_bhsPTRGate _ _ _ _)
    M₂ hM₂_prob
    (fun X _ _ ↦ by
      change Measurable (fun _ : Unit ↦ M₂ X () _)
      exact measurable_const)
    Ψ hΨ (ε / 3) (δ / 6) (2 * ε / 3) (2 * δ / 3)
    (by positivity) (by positivity) (by positivity) (by positivity) hM₁ hM₂
  have hdp := hcomp.mono (by linarith : ε / 3 + 2 * ε / 3 ≤ ε)
    (by linarith : δ / 6 + 2 * δ / 3 ≤ δ)
  have hfun_eq : composeWithHalting M₁ M₂ =
      unboundedGaussianSamplerGivenRef (n₁ := n₁) (n₂ := n₂) (d := d) 2 lam0 k ε δ R := by
    ext X S; rfl
  exact hfun_eq ▸ hdp

private lemma isDifferentiallyPrivate_bind_uniformRefSetMeasure {n₁ n₂ d M : ℕ}
    {Y : Type*} [MeasurableSpace Y]
    (K : Finset (Fin n₁) → (Fin (n₁ + 2 * n₂) → EuclideanSpace ℝ (Fin d)) → Measure Y)
    [∀ R X, IsProbabilityMeasure (K R X)] {ε δ : ℝ}
    (hK : ∀ R ∈ (Finset.univ : Finset (Fin n₁)).powersetCard (min M n₁),
      IsDifferentiallyPrivate (K R) ε δ) :
    IsDifferentiallyPrivate (fun X ↦ (uniformRefSetMeasure n₁ M).bind fun R ↦ K R X) ε δ := by
  let S_ref := (Finset.univ : Finset (Fin n₁)).powersetCard (min M n₁)
  have hS_ne : S_ref.Nonempty := by
    rw [Finset.powersetCard_nonempty, Finset.card_univ, Fintype.card_fin]
    exact min_le_right M n₁
  have hS_pos : (0 : ℝ) < (S_ref.card : ℝ) := Nat.cast_pos.mpr hS_ne.card_pos
  have _ : ∀ X, IsProbabilityMeasure ((uniformRefSetMeasure n₁ M).bind fun R ↦ K R X) := fun X ↦
    ⟨by
      have := isProbabilityMeasure_uniformRefSetMeasure n₁ M
      rw [Measure.bind_apply MeasurableSet.univ (measurable_of_countable _).aemeasurable]
      simp⟩
  have hreal_bind : ∀ X (E : Set Y), MeasurableSet E →
      ((uniformRefSetMeasure n₁ M).bind fun R ↦ K R X).real E =
        (S_ref.card : ℝ)⁻¹ * ∑ R ∈ S_ref, (K R X).real E := fun X E hE ↦ by
    have hK_top : ∀ R ∈ S_ref, K R X E ≠ ⊤ := fun R _ ↦ measure_ne_top _ _
    have hS_ne_top : (S_ref.card : ℝ≥0∞)⁻¹ ≠ ⊤ :=
      ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr hS_ne.card_pos.ne')
    have hbind : ((uniformRefSetMeasure n₁ M).bind fun R ↦ K R X) E =
        (S_ref.card : ℝ≥0∞)⁻¹ * ∑ R ∈ S_ref, K R X E := by
      rw [Measure.bind_apply hE (measurable_of_countable _).aemeasurable,
        uniformRefSetMeasure_def, lintegral_smul_measure, lintegral_finsetSum_measure]
      simp [smul_eq_mul, S_ref]
    rw [Measure.real_def, hbind, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
      ENNReal.toReal_sum hK_top]
    rfl
  rw [isDifferentiallyPrivate_iff_forall_adjacent_event]
  intro X X' hAdj E hE
  rw [hreal_bind X E hE, hreal_bind X' E hE]
  have hsum : ∑ R ∈ S_ref, (K R X).real E ≤
      ∑ R ∈ S_ref, (Real.exp ε * (K R X').real E + δ) :=
    Finset.sum_le_sum fun R hR ↦
      (isDifferentiallyPrivate_iff_forall_adjacent_event (K R) ε δ).mp (hK R hR) X X' hAdj E hE
  have hrhs : (S_ref.card : ℝ)⁻¹ * ∑ R ∈ S_ref, (Real.exp ε * (K R X').real E + δ) =
      Real.exp ε * ((S_ref.card : ℝ)⁻¹ * ∑ R ∈ S_ref, (K R X').real E) + δ := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, mul_add,
      ← mul_assoc (S_ref.card : ℝ)⁻¹, mul_comm (S_ref.card : ℝ)⁻¹ (Real.exp ε), mul_assoc,
      inv_mul_cancel_left₀ hS_pos.ne']
  exact (mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hS_pos.le)).trans_eq hrhs

/-- **Theorem 4.23 (`\label{thm:priv_guarantee}`, general PTR parameters)**: `UnbndGaussSampl`
is $(\varepsilon, \delta)$-DP whenever $k \ge \mathrm{ptrDiscretizationK}(\varepsilon, \delta)$,
$M > 6 k$, $\lambda_0 \ge d$, $n_1 \ge \max(32 e^2 k, C_{1,\mathrm{priv}} \sqrt{\lambda_0}
\log(1/\delta) / \varepsilon)$, and $n_2 \ge \max(16 e^2 \lambda_0 k, C_{2,\mathrm{priv}}
\lambda_0 \log(1/\delta) / \varepsilon)$. -/
theorem priv_guarantee_of_bounds {n₁ n₂ d k M : ℕ} {ε δ lam0 : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hδ0 : 0 < δ) (hδε : δ ≤ ε / 10)
    (hlam0 : (d : ℝ) ≤ lam0) (hk_ge : ptrDiscretizationK ε δ ≤ k) (hM : 6 * k < M)
    (hn₁_ptr : 32 * Real.exp 2 * (k : ℝ) ≤ (n₁ : ℝ))
    (hn₂_ptr : 16 * Real.exp 2 * lam0 * (k : ℝ) ≤ (n₂ : ℝ))
    (hn₁_priv : C₁_priv * (Real.sqrt lam0 * Real.log (1 / δ) / ε) ≤ (n₁ : ℝ))
    (hn₂_priv : C₂_priv * (lam0 * Real.log (1 / δ) / ε) ≤ (n₂ : ℝ)) :
    IsDifferentiallyPrivate (unboundedGaussianSampler (n₁ := n₁) (n₂ := n₂) (d := d)
      2 lam0 k M ε δ) ε δ := by
  rcases Nat.eq_zero_or_pos d with rfl | hd0
  · rw [isDifferentiallyPrivate_iff]
    intro X X' _
    have _ := isFiniteMeasure_unboundedGaussianSampler_all (n₁ := n₁) (n₂ := n₂) 2 lam0 k M ε δ X
    rw [Subsingleton.elim X' X]
    exact isApproxIndistinguishable_refl _ hε0.le hδ0.le
  have hlam0_max : max 1 (d : ℝ) ≤ lam0 :=
    max_le (le_trans (by exact_mod_cast hd0) hlam0) hlam0
  have hk1 : 1 ≤ k :=
    le_trans (by rw [ptrDiscretizationK_def]; omega : 1 ≤ ptrDiscretizationK ε δ) hk_ge
  have hk1r : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk1
  have hexp2_ge3 : (3 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
  have hn₁_6k : 6 * k < n₁ := by
    have h6 : (6 : ℝ) * (k : ℝ) < 32 * Real.exp 2 * (k : ℝ) := by nlinarith [hexp2_ge3, hk1r]
    exact_mod_cast h6.trans_le hn₁_ptr
  have hn₂_pos : 0 < n₂ := by
    have hlam1 : 1 ≤ lam0 := (le_max_left 1 (d : ℝ)).trans hlam0_max
    exact (Nat.cast_pos (α := ℝ)).mp (lt_of_lt_of_le (by positivity) hn₂_ptr)
  have _ : ∀ R X, IsProbabilityMeasure
      (unboundedGaussianSamplerGivenRef (n₁ := n₁) (n₂ := n₂) (d := d) 2 lam0 k ε δ R X) := by
    intro R X
    let M₁ : (Fin (n₁ + 2 * n₂) → EuclideanSpace ℝ (Fin d)) → Measure (Option Unit) := fun X' ↦
      bhsPTRGate 2 (ε / 3) (δ / 6) ((max (stableCov (covSlice X') lam0 k).2
        (stableMean (meanSlice X') (stableCovEst (stableCov (covSlice X') lam0 k).1)
          lam0 k R).2 : ℕ) : ℝ)
    let M₂ : (Fin (n₁ + 2 * n₂) → EuclideanSpace ℝ (Fin d)) → Unit →
        Measure (EuclideanSpace ℝ (Fin d)) := fun X' _ ↦
      let (W, _) := stableCov (covSlice X') lam0 k
      let (v, _) := stableMean (meanSlice X') (stableCovEst W) lam0 k R
      sphericalReleaseMeasure n₁ n₂ d (weightedMean v (meanSlice X')) W
    have hM₂_prob : ∀ X' u, IsProbabilityMeasure (M₂ X' u) :=
      fun _ _ ↦ isProbabilityMeasure_sphericalReleaseMeasure' hn₂_pos _ _
    have hfun : composeWithHalting M₁ M₂ =
        unboundedGaussianSamplerGivenRef (n₁ := n₁) (n₂ := n₂) (d := d) 2 lam0 k ε δ R := by
      ext X' S; rfl
    rw [← hfun]
    exact @isProbabilityMeasure_composeWithHalting _ _ _ _ _ (n₁ + 2 * n₂)
      M₁ (fun _ ↦ isProbabilityMeasure_bhsPTRGate _ _ _ _)
      M₂ hM₂_prob
      (fun X' _ _ ↦ by
        change Measurable (fun _ : Unit ↦ M₂ X' () _)
        exact measurable_const) X
  have hdp_bind :=
    isDifferentiallyPrivate_bind_uniformRefSetMeasure
      (fun R X ↦ unboundedGaussianSamplerGivenRef (n₁ := n₁) (n₂ := n₂) (d := d) 2 lam0 k ε δ R X)
      fun R hR ↦ by
        rw [Finset.mem_powersetCard] at hR
        have hR_card : 6 * k < R.card := by
          rw [hR.2]; exact lt_min hM hn₁_6k
        exact unboundedGaussianSamplerGivenRef_priv hk_ge hR_card
          hε0 hε1 hδ0 hδε hlam0_max hn₁_ptr hn₂_ptr hn₁_priv hn₂_priv
  have hfun_eq : (fun X ↦ (uniformRefSetMeasure n₁ M).bind fun R ↦
        unboundedGaussianSamplerGivenRef (n₁ := n₁) (n₂ := n₂) (d := d) 2 lam0 k ε δ R X) =
      unboundedGaussianSampler (n₁ := n₁) (n₂ := n₂) (d := d) 2 lam0 k M ε δ := by
    ext X S; rfl
  exact hfun_eq ▸ hdp_bind

/-- **Theorem 4.23**: for $\varepsilon \in (0, 1]$,
$\delta \in (0, \varepsilon / 10]$, $\lambda_0 \ge d$, $n_1 \ge C_{1,\mathrm{priv}}
\frac{\sqrt{\lambda_0} \log(1/\delta)}{\varepsilon}$, and $n_2 \ge C_{2,\mathrm{priv}}
\frac{\lambda_0 \log(1/\delta)}{\varepsilon}$, Algorithm 2 (`unboundedGaussianSampler`) with
$k = \mathrm{ptrDiscretizationK}(\varepsilon, \delta)$ and $M = \mathrm{refSetSizeM}(n_1 + 2 n_2,
k, \delta)$ is $(\varepsilon, \delta)$-differentially private. -/
theorem priv_guarantee {n₁ n₂ d : ℕ} {ε δ lam0 : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hδ0 : 0 < δ) (hδε : δ ≤ ε / 10)
    (hlam0 : (d : ℝ) ≤ lam0)
    (hn₁_priv : C₁_priv * (Real.sqrt lam0 * Real.log (1 / δ) / ε) ≤ (n₁ : ℝ))
    (hn₂_priv : C₂_priv * (lam0 * Real.log (1 / δ) / ε) ≤ (n₂ : ℝ)) :
    let k := ptrDiscretizationK ε δ
    let M := refSetSizeM (n₁ + 2 * n₂) k δ
    IsDifferentiallyPrivate (unboundedGaussianSampler (n₁ := n₁) (n₂ := n₂) (d := d)
      2 lam0 k M ε δ) ε δ := by
  intro k M
  rcases Nat.eq_zero_or_pos d with rfl | hd0
  · rw [isDifferentiallyPrivate_iff]
    intro X X' _
    have _ := isFiniteMeasure_unboundedGaussianSampler_all (n₁ := n₁) (n₂ := n₂) 2 lam0 k M ε δ X
    rw [Subsingleton.elim X' X]
    exact isApproxIndistinguishable_refl _ hε0.le hδ0.le
  have hlam1 : 1 ≤ lam0 := (le_trans (by exact_mod_cast hd0 : (1 : ℝ) ≤ (d : ℝ)) hlam0)
  have hsqrt1 : 1 ≤ Real.sqrt lam0 := Real.one_le_sqrt.mpr hlam1
  obtain ⟨hk1, hk_le⟩ := ptrDiscretizationK_bounds hε0 hε1 hδ0 hδε
  have he1 : Real.exp 1 ≤ 3 := Real.exp_one_lt_d9.le.trans (by norm_num)
  have hexp2_le9 : Real.exp 2 ≤ 9 := by
    rw [show Real.exp 2 = Real.exp 1 ^ 2 by rw [sq, ← Real.exp_add]; norm_num]
    exact (pow_le_pow_left₀ (Real.exp_pos 1).le he1 2).trans (by norm_num)
  have hlog2 : 2 ≤ Real.log (1 / δ) := (log_one_div_bounds_of_le_tenth hδ0 (by linarith)).1
  have hT_nn : 0 ≤ Real.log (1 / δ) / ε := div_nonneg (by linarith) hε0.le
  have hn₁_ptr : 32 * Real.exp 2 * (k : ℝ) ≤ (n₁ : ℝ) := by
    calc 32 * Real.exp 2 * (k : ℝ)
      _ ≤ 32 * 9 * (27 * (Real.log (1 / δ) / ε)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hexp2_le9 (by norm_num)) hk_le
          (Nat.cast_nonneg k) (by positivity)
      _ = 7776 * (1 * Real.log (1 / δ) / ε) := by ring
      _ ≤ C₁_priv * (Real.sqrt lam0 * Real.log (1 / δ) / ε) := by
        have hC₁ : (7776 : ℝ) ≤ C₁_priv := by
          rw [C₁_priv_def, C₁_full_def, C₁_mean_def]; norm_num
        exact mul_le_mul hC₁
          (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hsqrt1 (by linarith)) hε0.le)
          (by positivity) C₁_priv_pos.le
      _ ≤ (n₁ : ℝ) := hn₁_priv
  have hn₂_ptr : 16 * Real.exp 2 * lam0 * (k : ℝ) ≤ (n₂ : ℝ) := by
    calc 16 * Real.exp 2 * lam0 * (k : ℝ)
      _ ≤ 16 * 9 * lam0 * (27 * (Real.log (1 / δ) / ε)) :=
        mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp2_le9
          (by norm_num)) (by linarith)) hk_le (Nat.cast_nonneg k) (by positivity)
      _ = 3888 * (lam0 * Real.log (1 / δ) / ε) := by ring
      _ ≤ C₂_priv * (lam0 * Real.log (1 / δ) / ε) := by
        have hexp4_ge1 : (1 : ℝ) ≤ Real.exp 4 := Real.one_le_exp (by norm_num)
        have hC₂ : (3888 : ℝ) ≤ C₂_priv := by
          rw [C₂_priv_def, C₂_full_def, C₂_mean_def, C₂_multi_def]
          have : 350000 ≤ 350000 * Real.exp 4 := by linarith
          linarith [le_max_right (200 : ℝ) (350000 * Real.exp 4)]
        exact mul_le_mul_of_nonneg_right hC₂ (by positivity)
      _ ≤ (n₂ : ℝ) := hn₂_priv
  have hn₁_pos : 0 < n₁ := by
    have hk1r : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk1
    exact (Nat.cast_pos (α := ℝ)).mp (lt_of_lt_of_le (by positivity) hn₁_ptr)
  exact priv_guarantee_of_bounds hε0 hε1 hδ0 hδε hlam0 le_rfl
    (six_mul_lt_refSetSizeM (by omega : 0 < n₁ + 2 * n₂) hε1 hδ0 hδε)
    hn₁_ptr hn₂_ptr hn₁_priv hn₂_priv

end PrivacyGuarantee

/-! ### 2. Main Sample-Complexity Theorems (Theorems 4.1 and 1.1) -/

section MainTheorems

/-- Explicit absolute threshold multiplier $C_\lambda = 3000$ for $\lambda_0$ in
Theorem 4.1 (`main_thm_formal`). -/
@[expose] def C_lam : ℝ := 3000

/-- Unfolding identity for `C_lam`. -/
theorem C_lam_def : C_lam = 3000 := rfl

/-- Strict positivity of `C_lam`. -/
theorem C_lam_pos : 0 < C_lam := by rw [C_lam_def]; norm_num

/-- Outlier threshold $\lambda_0(d, \alpha, \varepsilon, \delta) =
C_\lambda \left(d + \log\frac{\log(1/\delta)}{\alpha \varepsilon}\right)$ used in
Theorem 4.1 (`main_thm_formal`). -/
@[expose] def mainLam0 (d : ℕ) (α ε δ : ℝ) : ℝ :=
  C_lam * ((d : ℝ) + Real.log (Real.log (1 / δ) / (α * ε)))

/-- Unfolding identity for `mainLam0`. -/
theorem mainLam0_def (d : ℕ) (α ε δ : ℝ) :
    mainLam0 d α ε δ = C_lam * ((d : ℝ) + Real.log (Real.log (1 / δ) / (α * ε))) := rfl

/-- Discretization depth $k(\varepsilon, \delta) = \mathrm{ptrDiscretizationK}(\varepsilon,
\delta)$ used in Theorem 4.1 (`main_thm_formal`). -/
@[expose] def mainK (ε δ : ℝ) : ℕ := ptrDiscretizationK ε δ

/-- Unfolding identity for `mainK`. -/
theorem mainK_def (ε δ : ℝ) : mainK ε δ = ptrDiscretizationK ε δ := rfl

/-- Mean-slice sample count $n_1 = \lceil C_{1,\mathrm{priv}} \sqrt{\lambda_0}
\log(1/\delta) / \varepsilon \rceil$ in Theorem 4.1 (`main_thm_formal`). -/
@[expose] def mainN1 (d : ℕ) (α ε δ : ℝ) : ℕ :=
  Nat.ceil (C₁_priv * (Real.sqrt (mainLam0 d α ε δ) * Real.log (1 / δ) / ε))

/-- Unfolding identity for `mainN1`. -/
theorem mainN1_def (d : ℕ) (α ε δ : ℝ) :
    mainN1 d α ε δ =
      Nat.ceil (C₁_priv * (Real.sqrt (mainLam0 d α ε δ) * Real.log (1 / δ) / ε)) := rfl

/-- Covariance-pair sample count $n_2 = \lceil C_{2,\mathrm{priv}} \lambda_0
\log(1/\delta) / \varepsilon \rceil$ in Theorem 4.1 (`main_thm_formal`). -/
@[expose] def mainN2 (d : ℕ) (α ε δ : ℝ) : ℕ :=
  Nat.ceil (C₂_priv * (mainLam0 d α ε δ * Real.log (1 / δ) / ε))

/-- Unfolding identity for `mainN2`. -/
theorem mainN2_def (d : ℕ) (α ε δ : ℝ) :
    mainN2 d α ε δ =
      Nat.ceil (C₂_priv * (mainLam0 d α ε δ * Real.log (1 / δ) / ε)) := rfl

/-- Reference-set cardinality $M = \mathrm{refSetSizeM}(n_1 + 2 n_2, k, \delta)$ in Theorem 4.1
(`main_thm_formal`). -/
@[expose] def mainM (d : ℕ) (α ε δ : ℝ) : ℕ :=
  refSetSizeM (mainN1 d α ε δ + 2 * mainN2 d α ε δ) (mainK ε δ) δ

/-- Unfolding identity for `mainM`. -/
theorem mainM_def (d : ℕ) (α ε δ : ℝ) :
    mainM d α ε δ = refSetSizeM (mainN1 d α ε δ + 2 * mainN2 d α ε δ) (mainK ε δ) δ := rfl

/-- Explicit universal sample-complexity constant
$C_{\mathrm{sample}} = (2 C_{1,\mathrm{priv}} + 4 C_{2,\mathrm{priv}}) C_\lambda$ in Theorem 4.1
(`main_thm_formal`). -/
@[expose] def C_sample : ℝ := (2 * C₁_priv + 4 * C₂_priv) * C_lam

/-- Unfolding identity for `C_sample`. -/
theorem C_sample_def : C_sample = (2 * C₁_priv + 4 * C₂_priv) * C_lam := rfl

/-- Strict positivity of `C_sample`. -/
theorem C_sample_pos : 0 < C_sample := by
  rw [C_sample_def]
  exact mul_pos (add_pos (mul_pos two_pos C₁_priv_pos) (mul_pos (by norm_num) C₂_priv_pos))
    C_lam_pos

private lemma main_params_bounds {α ε δ : ℝ} {d : ℕ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hδ0 : 0 < δ) (hδε : δ ≤ ε / 10) :
    let lam0 := mainLam0 d α ε δ
    let n₁ := mainN1 d α ε δ
    let n₂ := mainN2 d α ε δ
    let k := mainK ε δ
    0 < n₁ ∧ 0 < k ∧ (d : ℝ) ≤ lam0 ∧
      C₁_priv * (Real.sqrt lam0 * Real.log (1 / δ) / ε) ≤ (n₁ : ℝ) ∧
      C₂_priv * (lam0 * Real.log (1 / δ) / ε) ≤ (n₂ : ℝ) ∧
      c_uti_cov * ((d : ℝ) + Real.log (6 / α)) ≤ (n₂ : ℝ) ∧
      12 * (d : ℝ) +
          24 * Real.sqrt ((d : ℝ) * Real.log (3 * ((n₁ + 2 * n₂ : ℕ) : ℝ) / α)) +
          24 * Real.log (3 * ((n₁ + 2 * n₂ : ℕ) : ℝ) / α) ≤ lam0 ∧
      ((n₁ + 2 * n₂ : ℕ) : ℝ) ≤
        C_sample * ((Real.log (1 / δ) / ε) *
          ((d : ℝ) + Real.log (Real.log (1 / δ) / (α * ε)))) := by
  intro lam0 n₁ n₂ k
  have hlog2 : 2 ≤ Real.log (1 / δ) := (log_one_div_bounds_of_le_tenth hδ0 (by linarith)).1
  set T : ℝ := Real.log (1 / δ) / ε
  have hT2 : 2 ≤ T := (le_div_iff₀ hε0).mpr (by nlinarith)
  have hT_α : 2 ≤ T / α := (le_div_iff₀ hα0).mpr (by nlinarith)
  have hlog_Tα_gt : 2 / 3 ≤ Real.log (T / α) := by
    have h1 : (2 / 3 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    exact h1.trans (Real.log_le_log zero_lt_two hT_α)
  set B : ℝ := (d : ℝ) + Real.log (T / α)
  have hB_eq : B = (d : ℝ) + Real.log (Real.log (1 / δ) / (α * ε)) := by
    dsimp [B, T]; rw [div_div, mul_comm ε α]
  have hB_lb : 2 / 3 ≤ B := by
    have hd_nn : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
    linarith
  have hd_B : (d : ℝ) ≤ B := by linarith
  have hlam0_eq : lam0 = C_lam * B := by dsimp [lam0]; rw [mainLam0_def, ← hB_eq]
  have hlam0_ge : 2000 ≤ lam0 := by rw [hlam0_eq, C_lam_def]; linarith
  have hlam1 : 1 ≤ lam0 := by linarith
  have hd_lam : (d : ℝ) ≤ lam0 := by rw [hlam0_eq, C_lam_def]; linarith
  have hsqrt_le : Real.sqrt lam0 ≤ lam0 := by
    rw [Real.sqrt_le_iff]; exact ⟨by positivity, by nlinarith⟩
  have hsqrt1 : 1 ≤ Real.sqrt lam0 := Real.one_le_sqrt.mpr hlam1
  have hn₁_priv : C₁_priv * (Real.sqrt lam0 * Real.log (1 / δ) / ε) ≤ (n₁ : ℝ) := by
    dsimp [n₁]; rw [mainN1_def]; exact Nat.le_ceil _
  have hn₂_priv : C₂_priv * (lam0 * Real.log (1 / δ) / ε) ≤ (n₂ : ℝ) := by
    dsimp [n₂]; rw [mainN2_def]; exact Nat.le_ceil _
  have hn₁_ge1 : 1 ≤ C₁_priv * (Real.sqrt lam0 * Real.log (1 / δ) / ε) := by
    rw [mul_div_assoc]; change 1 ≤ C₁_priv * (Real.sqrt lam0 * T)
    have : 1 ≤ Real.sqrt lam0 * T := by nlinarith
    nlinarith [one_le_C₁_priv]
  have hn₂_ge1 : 1 ≤ C₂_priv * (lam0 * Real.log (1 / δ) / ε) := by
    rw [mul_div_assoc]; change 1 ≤ C₂_priv * (lam0 * T)
    have : 1 ≤ lam0 * T := by nlinarith
    nlinarith [one_le_C₂_priv]
  have hn₁_pos : 0 < n₁ := Nat.cast_pos.mp (lt_of_lt_of_le zero_lt_one (hn₁_ge1.trans hn₁_priv))
  have hk_pos : 0 < k := by dsimp [k]; rw [mainK_def, ptrDiscretizationK_def]; omega
  have hn₁_ub : (n₁ : ℝ) ≤ 2 * C₁_priv * lam0 * T := by
    have hc : (n₁ : ℝ) < C₁_priv * (Real.sqrt lam0 * Real.log (1 / δ) / ε) + 1 := by
      dsimp [n₁]; rw [mainN1_def]; exact Nat.ceil_lt_add_one (by linarith)
    have hmul : C₁_priv * (Real.sqrt lam0 * Real.log (1 / δ) / ε) ≤ C₁_priv * (lam0 * T) := by
      refine mul_le_mul_of_nonneg_left ?_ C₁_priv_pos.le
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_right hsqrt_le (by positivity)
    linarith
  have hn₂_ub : (n₂ : ℝ) ≤ 2 * C₂_priv * lam0 * T := by
    have hc : (n₂ : ℝ) < C₂_priv * (lam0 * Real.log (1 / δ) / ε) + 1 := by
      dsimp [n₂]; rw [mainN2_def]; exact Nat.ceil_lt_add_one (by linarith)
    have heq : C₂_priv * (lam0 * Real.log (1 / δ) / ε) = C₂_priv * lam0 * T := by
      dsimp [T]; ring
    linarith
  have hn_ub : ((n₁ + 2 * n₂ : ℕ) : ℝ) ≤ C_sample * (T * B) := by
    push_cast
    calc (n₁ : ℝ) + 2 * (n₂ : ℝ)
      _ ≤ 2 * C₁_priv * lam0 * T + 2 * (2 * C₂_priv * lam0 * T) := by linarith
      _ = (2 * C₁_priv + 4 * C₂_priv) * lam0 * T := by ring
      _ = C_sample * (T * B) := by rw [hlam0_eq, C_sample_def]; ring
  have hc_uti : c_uti_cov * ((d : ℝ) + Real.log (6 / α)) ≤ (n₂ : ℝ) := by
    have he2 : (3 : ℝ) < Real.exp 2 := by
      have h := Real.add_one_lt_exp (show (2 : ℝ) ≠ 0 by norm_num); linarith
    have hlog3 : Real.log 3 ≤ 2 :=
      (Real.log_lt_log (by norm_num) he2).le.trans_eq (Real.log_exp 2)
    have h6_le : 6 / α ≤ 3 * (T / α) := by
      rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right (by linarith) hα0.le
    have hlog6 : Real.log (6 / α) ≤ 4 * B := by
      calc Real.log (6 / α)
        _ ≤ Real.log (3 * (T / α)) := Real.log_le_log (by positivity) h6_le
        _ = Real.log 3 + Real.log (T / α) := Real.log_mul (by norm_num) (by positivity)
        _ ≤ 4 * B := by linarith
    have hc1296 : c_uti_cov = 1296 := by rw [c_uti_cov_def, c_spec_conc_def]; norm_num
    have hC₂_lb : 2100000 ≤ C₂_priv := by
      rw [C₂_priv_def, C₂_full_def, C₂_mean_def, C₂_multi_def]
      have hexp4 : (1 : ℝ) ≤ Real.exp 4 := Real.one_le_exp (by norm_num)
      have : 350000 ≤ 350000 * Real.exp 4 := by linarith
      linarith [le_max_right (200 : ℝ) (350000 * Real.exp 4)]
    have hlhs : c_uti_cov * ((d : ℝ) + Real.log (6 / α)) ≤ 6480 * B := by
      rw [hc1296]; nlinarith
    have hrhs : 12600000000 * B ≤ (n₂ : ℝ) := by
      have hlamT : 6000 * B ≤ lam0 * T := by
        rw [hlam0_eq, C_lam_def]
        have h1 : 2 * (3000 * B) ≤ T * (3000 * B) :=
          mul_le_mul_of_nonneg_right hT2 (by linarith)
        linarith
      calc 12600000000 * B = 2100000 * (6000 * B) := by ring
        _ ≤ C₂_priv * (lam0 * T) := mul_le_mul hC₂_lb hlamT (by linarith) C₂_priv_pos.le
        _ = C₂_priv * (lam0 * Real.log (1 / δ) / ε) := by dsimp [T]; ring
        _ ≤ (n₂ : ℝ) := hn₂_priv
    linarith
  have hlam_uti : 12 * (d : ℝ) +
      24 * Real.sqrt ((d : ℝ) * Real.log (3 * ((n₁ + 2 * n₂ : ℕ) : ℝ) / α)) +
      24 * Real.log (3 * ((n₁ + 2 * n₂ : ℕ) : ℝ) / α) ≤ lam0 := by
    have he1_le3 : Real.exp 1 ≤ 3 := Real.exp_one_lt_d9.le.trans (by norm_num)
    have hexp4_le81 : Real.exp 4 ≤ 81 := by
      rw [show Real.exp 4 = Real.exp 1 ^ 4 by rw [← Real.exp_nat_mul]; norm_num]
      exact (pow_le_pow_left₀ (Real.exp_pos 1).le he1_le3 4).trans (by norm_num)
    have hC₁_eq : C₁_priv = 99000 := by rw [C₁_priv_def, C₁_full_def, C₁_mean_def]; norm_num
    have hC₂_ub : C₂_priv ≤ 170100000 := by
      rw [C₂_priv_def, C₂_full_def, C₂_mean_def, C₂_multi_def]
      have h200 : (200 : ℝ) ≤ 350000 * Real.exp 4 := by
        have : (1 : ℝ) ≤ Real.exp 4 := Real.one_le_exp (by norm_num)
        linarith
      rw [max_eq_right h200]; linarith
    have hC_sample_ub : 3 * C_sample ≤ 6125382000000 := by
      rw [C_sample_def, C_lam_def, hC₁_eq]; linarith
    have hpow2 : (6125382000000 : ℝ) < (2 : ℝ) ^ 43 := by norm_num
    have h2_lt_e : (2 : ℝ) < Real.exp 1 := by
      have := Real.add_one_lt_exp (show (1 : ℝ) ≠ 0 by norm_num); linarith
    have hexp43 : (2 : ℝ) ^ 43 < Real.exp 43 := by
      rw [show (43 : ℝ) = (43 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
      exact pow_lt_pow_left₀ h2_lt_e zero_le_two (by norm_num)
    have hlog_3Cs : Real.log (3 * C_sample) ≤ 43 :=
      (Real.log_lt_log (by linarith [C_sample_pos]) (hC_sample_ub.trans_lt
        (hpow2.trans hexp43))).le.trans_eq (Real.log_exp 43)
    have hn_pos_r : (0 : ℝ) < ((n₁ + 2 * n₂ : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have h3n_le : 3 * ((n₁ + 2 * n₂ : ℕ) : ℝ) / α ≤ (3 * C_sample) * B * (T / α) := by
      rw [div_le_iff₀ hα0]
      have : (3 * C_sample) * B * (T / α) * α = 3 * (C_sample * (T * B)) := by
        field_simp [hα0.ne']
      linarith
    have hn_ge1 : (1 : ℝ) ≤ ((n₁ + 2 * n₂ : ℕ) : ℝ) := Nat.one_le_cast.mpr (by omega)
    set L : ℝ := Real.log (3 * ((n₁ + 2 * n₂ : ℕ) : ℝ) / α)
    have hL_nn : 0 ≤ L := Real.log_nonneg ((one_le_div hα0).mpr (by linarith))
    have hlogB : Real.log B ≤ B := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
    have hL_le : L ≤ 67 * B := by
      calc L
        _ ≤ Real.log ((3 * C_sample) * B * (T / α)) := Real.log_le_log (by positivity) h3n_le
        _ = Real.log (3 * C_sample * B) + Real.log (T / α) := by
          rw [Real.log_mul (mul_pos (by linarith [C_sample_pos]) (by linarith)).ne'
            (by positivity)]
        _ = Real.log (3 * C_sample) + Real.log B + Real.log (T / α) := by
          rw [Real.log_mul (by linarith [C_sample_pos]) (by linarith)]
        _ ≤ 43 + B + (B - (d : ℝ)) := by dsimp [B]; linarith
        _ ≤ 67 * B := by have : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d; linarith
    have hamgm : 2 * Real.sqrt ((d : ℝ) * L) ≤ (d : ℝ) + L := by
      have hd_nn : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
      rw [Real.sqrt_mul hd_nn]
      have h1 : 0 ≤ (Real.sqrt (d : ℝ) - Real.sqrt L) ^ 2 := sq_nonneg _
      have h2 : Real.sqrt (d : ℝ) ^ 2 = (d : ℝ) := Real.sq_sqrt hd_nn
      have h3 : Real.sqrt L ^ 2 = L := Real.sq_sqrt hL_nn
      nlinarith only [h1, h2, h3]
    rw [hlam0_eq, C_lam_def]
    linarith only [hd_B, hL_le, hamgm]
  exact ⟨hn₁_pos, hk_pos, hd_lam, hn₁_priv, hn₂_priv, hc_uti, hlam_uti,
    by simpa [B, T, div_div, mul_comm ε α] using hn_ub⟩

/-- **Theorem 4.1 (`sampling_algo.tex`, lines 52–67)**: for any $\alpha \in (0, 1]$,
$\varepsilon \in (0, 1]$, $\delta \in (0, \varepsilon / 10]$, and dimension $d \in \mathbb{N}$,
Algorithm 2 (`unboundedGaussianSampler`) instantiated at `mainLam0`, `mainK`, `mainN1`, `mainN2`,
`mainM` uses at most $C_{\mathrm{sample}} \frac{\log(1/\delta)}{\varepsilon} \bigl(d +
\log\frac{\log(1/\delta)}{\alpha \varepsilon}\bigr)$ samples, is $(\varepsilon, \delta)$-DP, and
for every $\mu \in \mathbb{R}^d$ and $\Sigma \succ 0$ achieves total variation distance at most
$\alpha$ to $\mathcal{N}(\mu, \Sigma)$. (The polynomial runtime clause of Theorem 4.1 is outside
the measure-theoretic kernel model.) -/
theorem main_thm_formal {α ε δ : ℝ} {d : ℕ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hδ0 : 0 < δ) (hδε : δ ≤ ε / 10) :
    let lam0 := mainLam0 d α ε δ
    let n₁ := mainN1 d α ε δ
    let n₂ := mainN2 d α ε δ
    let k := mainK ε δ
    let M := mainM d α ε δ
    0 < n₁ + 2 * n₂ ∧
      ((n₁ + 2 * n₂ : ℕ) : ℝ) ≤
        C_sample * ((Real.log (1 / δ) / ε) *
          ((d : ℝ) + Real.log (Real.log (1 / δ) / (α * ε)))) ∧
      IsDifferentiallyPrivate (unboundedGaussianSampler (n₁ := n₁) (n₂ := n₂) (d := d)
        2 lam0 k M ε δ) ε δ ∧
      ∀ (μ : EuclideanSpace ℝ (Fin d)) (S_cov : Matrix (Fin d) (Fin d) ℝ),
        S_cov.PosDef →
        dTV ((gaussianDatasetMeasure (n₁ + 2 * n₂) d μ S_cov).bind
              (unboundedGaussianSampler (n₁ := n₁) (n₂ := n₂) (d := d) 2 lam0 k M ε δ))
            ((multivariateGaussian μ S_cov).map Option.some) ≤ α := by
  intro lam0 n₁ n₂ k M
  obtain ⟨hn₁_pos, hk_pos, hd_lam, hn₁_priv, hn₂_priv, hc_uti, hlam_uti, hn_ub⟩ :=
    main_params_bounds hα0 hα1 hε0 hε1 hδ0 hδε
  refine ⟨by omega, hn_ub, ?_, ?_⟩
  · simpa only [k, M, mainK_def, mainM_def] using
      priv_guarantee hε0 hε1 hδ0 hδε hd_lam hn₁_priv hn₂_priv
  · intro μ S_cov hS
    exact uti_guarantee hα0 hα1 hn₁_pos hk_pos hS hc_uti hlam_uti

/-- **Theorem 1.1 (`intro.tex`, lines 40–47)**: there exists a universal constant $C > 0$
such that for all $\alpha \in (0, 1]$, $\varepsilon \in (0, 1]$, $\delta \in (0, \varepsilon / 10]$,
and dimensions $d \in \mathbb{N}$, there exists an $(\varepsilon, \delta)$-DP algorithm using
$n \le C \frac{\log(1/\delta)}{\varepsilon}\bigl(d + \log\frac{\log(1/\delta)}{\alpha
\varepsilon}\bigr)$ i.i.d. samples that outputs a sample from a distribution within total
variation distance $\alpha$ of $\mathcal{N}(\mu, \Sigma)$ for any $\mu \in \mathbb{R}^d$ and
$\Sigma \succ 0$. -/
theorem main_thm_informal :
    ∃ (C : ℝ), 0 < C ∧ ∀ {α ε δ : ℝ} {d : ℕ},
      0 < α → α ≤ 1 → 0 < ε → ε ≤ 1 → 0 < δ → δ ≤ ε / 10 →
      ∃ (n : ℕ) (M : (Fin n → EuclideanSpace ℝ (Fin d)) →
          Measure (Option (EuclideanSpace ℝ (Fin d)))),
        0 < n ∧
          (n : ℝ) ≤ C * ((Real.log (1 / δ) / ε) *
            ((d : ℝ) + Real.log (Real.log (1 / δ) / (α * ε)))) ∧
          IsDifferentiallyPrivate M ε δ ∧
          ∀ (μ : EuclideanSpace ℝ (Fin d)) (S_cov : Matrix (Fin d) (Fin d) ℝ),
            S_cov.PosDef →
            dTV ((gaussianDatasetMeasure n d μ S_cov).bind M)
              ((multivariateGaussian μ S_cov).map Option.some) ≤ α := by
  refine ⟨C_sample, C_sample_pos, fun hα0 hα1 hε0 hε1 hδ0 hδε ↦ ?_⟩
  obtain ⟨hn_pos, hn_ub, hpriv, huti⟩ := main_thm_formal hα0 hα1 hε0 hε1 hδ0 hδε
  exact ⟨mainN1 _ _ _ _ + 2 * mainN2 _ _ _ _,
    unboundedGaussianSampler 2 (mainLam0 _ _ _ _) (mainK _ _) (mainM _ _ _ _) _ _,
    hn_pos, hn_ub, hpriv, huti⟩

end MainTheorems

/-! ### 3. Joint Non-Vacuity Witness -/

section NonVacuity

/-- **Joint non-vacuity witness**: in dimension $d = 2$ with non-zero mean $\mu = (1, -2)$ and
non-scalar positive-definite covariance $\Sigma = \mathrm{diag}(2, 5)$ ($\Sigma \ne I_2$),
all hypotheses of `main_thm_formal`, `priv_guarantee`, and `uti_guarantee` hold jointly at
$\alpha = 1, \varepsilon = 1, \delta = 1 / 10$. -/
theorem main_thm_nonvacuity_witness :
    let d : ℕ := 2
    let α : ℝ := 1
    let ε : ℝ := 1
    let δ : ℝ := 1 / 10
    let μ : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 ![1, -2]
    let S_cov : Matrix (Fin d) (Fin d) ℝ := Matrix.diagonal ![2, 5]
    let lam0 := mainLam0 d α ε δ
    let n₁ := mainN1 d α ε δ
    let n₂ := mainN2 d α ε δ
    let k := mainK ε δ
    let M := mainM d α ε δ
    μ ≠ 0 ∧ S_cov.PosDef ∧ S_cov ≠ 1 ∧
      0 < n₁ + 2 * n₂ ∧
      ((n₁ + 2 * n₂ : ℕ) : ℝ) ≤
        C_sample * ((Real.log (1 / δ) / ε) *
          ((d : ℝ) + Real.log (Real.log (1 / δ) / (α * ε)))) ∧
      IsDifferentiallyPrivate (unboundedGaussianSampler (n₁ := n₁) (n₂ := n₂) (d := d)
        2 lam0 k M ε δ) ε δ ∧
      dTV ((gaussianDatasetMeasure (n₁ + 2 * n₂) d μ S_cov).bind
            (unboundedGaussianSampler (n₁ := n₁) (n₂ := n₂) (d := d) 2 lam0 k M ε δ))
          ((multivariateGaussian μ S_cov).map Option.some) ≤ α := by
  intro d α ε δ μ S_cov lam0 n₁ n₂ k M
  have hμ : μ ≠ 0 := by
    intro h
    have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) h
    simp [μ] at h0
  have hS : S_cov.PosDef := Matrix.PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hS_ne : S_cov ≠ 1 := by
    intro h
    have h0 := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℝ ↦ A 0 0) h
    simp [S_cov] at h0
  obtain ⟨hn_pos, hn_ub, hpriv, huti⟩ :=
    main_thm_formal (d := 2) (α := 1) (ε := 1) (δ := 1 / 10)
      zero_lt_one le_rfl zero_lt_one le_rfl (by norm_num) (by norm_num)
  exact ⟨hμ, hS, hS_ne, hn_pos, hn_ub, hpriv, huti μ S_cov hS⟩

end NonVacuity

end Papers.arxiv_2503_01766
end

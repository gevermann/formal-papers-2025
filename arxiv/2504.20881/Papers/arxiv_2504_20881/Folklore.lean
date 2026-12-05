module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. -R. Chazottes, T. Kucherenko, A. Quas,
   "Freezing Phase Transitions for Lattice Systems and Higher-Dimensional Subshifts",
   arXiv:2504.20881, https://arxiv.org/abs/2504.20881v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2504_20881.Defs

import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Folklore Results on Zero-Temperature Limits, Affine Pressure Segments, and Gibbs Support

This module formalizes all foundational thermodynamic-formalism results proved in Section 2.1,
Section 3.3, and Section 6 (`appendix-folklore`) of Chazottes--Kucherenko--Quas
(arXiv:2504.20881):

## Main declarations

* `zdZeroTempAccum_subset_zdMaximizingMeasures`,
  `zdMeasureEntropy_eq_zdResidualEntropy_of_mem_zdZeroTempAccum`,
  `tendsto_zdPressureFn_sub_slant_asymptote`: Theorem 6.2 (`thm:folklore`).
* `prop_affine_parts_pressure`: Proposition 6.3 (`prop:affine-parts-pressure`).
* `prop_freezing_iff_slant_asymptote`: Proposition 2.3 (`prop:freezing=slant-asymptote`).
* `disjoint_zdEquilibriumStates_of_hasFreezingPhaseTransition`,
  `zdEquilibriumStates_eq_zdZeroTempAccum_of_eq_above`: Remark 2.2 (`rem:ESdisjoint`).
* `prop_special_class`: Proposition 3.5 (`lem:special-class`).
* `gibbsState_cylinder_lower_bound`, `hasFullSupport_of_isGibbsState`:
  Proposition 6.4 (`lbGm`, Section 6.4).
* `hasFreezingPhaseTransition_smul`, `zdZeroTempAccum_smul`, `freezesOn_smul`:
  positive-scaling invariance of freezing phase transitions.

## Source correspondence

* Remark 2.2 (`rem:ESdisjoint`), Proposition 2.3 (`prop:freezing=slant-asymptote`),
  Proposition 3.5 (`lem:special-class`), Theorem 6.2 (`thm:folklore`),
  Proposition 6.3 (`prop:affine-parts-pressure`), and Proposition 6.4 (`lbGm`) of
  `arXiv:2504.20881`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Function MeasureTheory Set SymbolicDynamics.FullShift Dynamics
open scoped Topology ENNReal BigOperators

namespace Papers.arxiv_2504_20881

/-! ### 1. Theorem 6.2 (`thm:folklore`): Zero-Temperature Limits and Slant Asymptote -/

section FolkloreThm

variable {A : Type*} [Fintype A] [Nonempty A] [TopologicalSpace A] [DiscreteTopology A]
  [MeasurableSpace A] [BorelSpace A] {d : ℕ}

private lemma zdPressureFn_ge_entropy_add_mul {φ : ((Fin d → ℤ) → A) → ℝ} (hφ : Continuous φ)
    {μ : ProbabilityMeasure ((Fin d → ℤ) → A)} (hμ : μ ∈ zdInvariantProb A d) (β : ℝ) :
    zdMeasureEntropy (μ : Measure ((Fin d → ℤ) → A)) +
      β * ∫ x, φ x ∂(μ : Measure ((Fin d → ℤ) → A)) ≤ zdPressureFn φ β := by
  have hle := le_zdPressure (φ := fun x ↦ β * φ x) (continuous_const.mul hφ) hμ
  rw [integral_const_mul] at hle
  simpa [zdPressureFn_def] using hle

private lemma zdPressureFn_le_log_card_add_mul {φ : ((Fin d → ℤ) → A) → ℝ} (hφ : Continuous φ)
    {β : ℝ} (hβ : 0 ≤ β) :
    zdPressureFn φ β ≤ Real.log (Fintype.card A) + β * zdMaxIntegral φ := by
  obtain ⟨μ, hμ⟩ := zdEquilibriumStates_nonempty (φ := fun x ↦ β * φ x)
    (continuous_const.mul hφ)
  rw [mem_zdEquilibriumStates_iff] at hμ
  rw [zdPressureFn_def, ← hμ.2, integral_const_mul]
  have h1 := zdMeasureEntropy_le_log_card (μ : Measure ((Fin d → ℤ) → A))
  have h2 := integral_le_zdMaxIntegral hφ hμ.1
  nlinarith

private lemma zdPressureFn_sub_slant_ge {φ : ((Fin d → ℤ) → A) → ℝ} (hφ : Continuous φ)
    {η : ProbabilityMeasure ((Fin d → ℤ) → A)} (hη : η ∈ zdMaximizingMeasures φ) (β : ℝ) :
    zdMeasureEntropy (η : Measure ((Fin d → ℤ) → A)) ≤ zdPressureFn φ β - zdMaxIntegral φ * β := by
  rw [mem_zdMaximizingMeasures_iff] at hη
  have h := zdPressureFn_ge_entropy_add_mul hφ hη.1 β
  rw [hη.2] at h
  linarith

private lemma zdPressureFn_sub_slant_antitone {φ : ((Fin d → ℤ) → A) → ℝ} (hφ : Continuous φ) :
    Antitone (fun β : ℝ ↦ zdPressureFn φ β - zdMaxIntegral φ * β) := by
  intro β₁ β₂ hle
  obtain ⟨μ, hμ⟩ := zdEquilibriumStates_nonempty (φ := fun x ↦ β₂ * φ x)
    (continuous_const.mul hφ)
  have hsub := zdPressureFn_subgradient hφ hμ (β₂ := β₁)
  have hmax := integral_le_zdMaxIntegral hφ (mem_zdEquilibriumStates_iff.mp hμ).1
  nlinarith

omit [Nonempty A] [DiscreteTopology A] [BorelSpace A] in
private lemma zdPressureFn_sub_slant_le_entropy {φ : ((Fin d → ℤ) → A) → ℝ} (hφ : Continuous φ)
    {β : ℝ} (hβ : 0 ≤ β) {μ : ProbabilityMeasure ((Fin d → ℤ) → A)}
    (hμ : μ ∈ zdEquilibriumStates (fun x ↦ β * φ x)) :
    zdPressureFn φ β - zdMaxIntegral φ * β ≤
      zdMeasureEntropy (μ : Measure ((Fin d → ℤ) → A)) := by
  rw [mem_zdEquilibriumStates_iff] at hμ
  have hmax := integral_le_zdMaxIntegral hφ hμ.1
  rw [zdPressureFn_def, ← hμ.2, integral_const_mul]
  nlinarith

/-- Theorem 6.2 (i), part 1 (`thm:folklore`): every zero-temperature accumulation point is a
maximizing measure: `ZTA(φ) ⊆ MM(φ)`. -/
theorem zdZeroTempAccum_subset_zdMaximizingMeasures {φ : ((Fin d → ℤ) → A) → ℝ}
    (hφ : Continuous φ) :
    zdZeroTempAccum φ ⊆ zdMaximizingMeasures φ := by
  intro μ hμ
  rw [mem_zdZeroTempAccum_iff] at hμ
  obtain ⟨β, μs, hβ_top, hμs_es, hμs_lim⟩ := hμ
  have hμ_inv : μ ∈ zdInvariantProb A d :=
    zdZeroTempAccum_subset_zdInvariantProb φ (mem_zdZeroTempAccum_iff.mpr
      ⟨β, μs, hβ_top, hμs_es, hμs_lim⟩)
  rw [mem_zdMaximizingMeasures_iff]
  refine ⟨hμ_inv, le_antisymm (integral_le_zdMaxIntegral hφ hμ_inv) ?_⟩
  obtain ⟨η, hη⟩ := zdMaximizingMeasures_nonempty hφ
  have hη_inv : η ∈ zdInvariantProb A d := (mem_zdMaximizingMeasures_iff.mp hη).1
  have hη_int : ∫ x, φ x ∂(η : Measure _) = zdMaxIntegral φ :=
    (mem_zdMaximizingMeasures_iff.mp hη).2
  have h_ineq : ∀ᶠ n in atTop,
      zdMaxIntegral φ ≤ (∫ x, φ x ∂(μs n : Measure _)) + Real.log (Fintype.card A) / β n := by
    filter_upwards [hβ_top.eventually_gt_atTop 0] with n hβpos
    have hes := mem_zdEquilibriumStates_iff.mp (hμs_es n)
    have hge := zdPressureFn_ge_entropy_add_mul hφ hη_inv (β n)
    rw [hη_int, zdPressureFn_def, ← hes.2, integral_const_mul] at hge
    have h0 := zdMeasureEntropy_nonneg (η : Measure ((Fin d → ℤ) → A))
    have hlog := zdMeasureEntropy_le_log_card (μs n : Measure ((Fin d → ℤ) → A))
    have hstep : β n * zdMaxIntegral φ ≤
        β n * (∫ x, φ x ∂(μs n : Measure _)) + Real.log (Fintype.card A) := by linarith
    have hdiv := div_le_div_of_nonneg_right hstep hβpos.le
    rw [mul_div_cancel_left₀ _ hβpos.ne', add_div, mul_div_cancel_left₀ _ hβpos.ne'] at hdiv
    exact hdiv
  have hlim_int : Tendsto (fun n ↦ ∫ x, φ x ∂(μs n : Measure _)) atTop
      (𝓝 (∫ x, φ x ∂(μ : Measure _))) :=
    (continuous_integral_of_continuous hφ).continuousAt.tendsto.comp hμs_lim
  have hlim_div : Tendsto (fun n ↦ Real.log (Fintype.card A) / β n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hβ_top
  have hlim := hlim_int.add hlim_div
  rw [add_zero] at hlim
  exact ge_of_tendsto hlim h_ineq

/-- Theorem 6.2 (ii) (`thm:folklore`): the pressure function has slant asymptote
`s_φ * β + h_φ`, i.e. `p_φ(β) - (s_φ * β + h_φ) → 0` as `β → +∞`. -/
theorem tendsto_zdPressureFn_sub_slant_asymptote {φ : ((Fin d → ℤ) → A) → ℝ}
    (hφ : Continuous φ) :
    Tendsto (fun β : ℝ ↦ zdPressureFn φ β - (zdMaxIntegral φ * β + zdResidualEntropy φ))
      atTop (𝓝 0) := by
  let g : ℝ → ℝ := fun β ↦ zdPressureFn φ β - zdMaxIntegral φ * β
  have hg_anti : Antitone g := zdPressureFn_sub_slant_antitone hφ
  obtain ⟨η₀, hη₀_mm, hη₀_ent⟩ := zdResidualEntropy_attained hφ
  have hg_ge : ∀ β, zdResidualEntropy φ ≤ g β := fun β ↦ by
    rw [← hη₀_ent]; exact zdPressureFn_sub_slant_ge hφ hη₀_mm β
  have hg_bdd : BddBelow (Set.range g) := ⟨zdResidualEntropy φ, by rintro _ ⟨β, rfl⟩; exact hg_ge β⟩
  let L : ℝ := ⨅ β : ℝ, g β
  have hg_tendsto : Tendsto g atTop (𝓝 L) := tendsto_atTop_ciInf hg_anti hg_bdd
  have hL_ge : zdResidualEntropy φ ≤ L := le_ciInf hg_ge
  -- Show `L ≤ zdResidualEntropy φ` via any `μ* ∈ ZTA(φ)`
  obtain ⟨μ, hμ_zta⟩ := zdZeroTempAccum_nonempty hφ
  have hμ_mm : μ ∈ zdMaximizingMeasures φ := zdZeroTempAccum_subset_zdMaximizingMeasures hφ hμ_zta
  obtain ⟨β, μs, hβ_top, hμs_es, hμs_lim⟩ := (mem_zdZeroTempAccum_iff.mp hμ_zta)
  have hL_le_ent : L ≤ zdMeasureEntropy (μ : Measure ((Fin d → ℤ) → A)) := by
    by_contra hlt
    push Not at hlt
    have husc := upperSemicontinuous_zdMeasureEntropy (A := A) (d := d) μ
    have hmem : ∀ᶠ ν : ProbabilityMeasure ((Fin d → ℤ) → A) in 𝓝 μ,
        zdMeasureEntropy (ν : Measure ((Fin d → ℤ) → A)) < L := husc L hlt
    have hev1 : ∀ᶠ n in atTop, zdMeasureEntropy (μs n : Measure ((Fin d → ℤ) → A)) < L :=
      hμs_lim.eventually hmem
    have hev2 : ∀ᶠ n in atTop, 0 ≤ β n := hβ_top.eventually_ge_atTop 0
    obtain ⟨n, hn1, hn2⟩ := (hev1.and hev2).exists
    have hge1 : L ≤ g (β n) := ciInf_le hg_bdd (β n)
    have hle1 : g (β n) ≤ zdMeasureEntropy (μs n : Measure ((Fin d → ℤ) → A)) :=
      zdPressureFn_sub_slant_le_entropy hφ hn2 (hμs_es n)
    linarith
  have hent_le_res : zdMeasureEntropy (μ : Measure ((Fin d → ℤ) → A)) ≤ zdResidualEntropy φ := by
    rw [zdResidualEntropy_def]
    refine le_csSup ?_ ⟨μ, hμ_mm, rfl⟩
    exact ⟨Real.log (Fintype.card A), by
      rintro _ ⟨ν, _, rfl⟩; exact zdMeasureEntropy_le_log_card (ν : Measure ((Fin d → ℤ) → A))⟩
  have hL_eq : L = zdResidualEntropy φ := le_antisymm (hL_le_ent.trans hent_le_res) hL_ge
  rw [hL_eq] at hg_tendsto
  have hsub := hg_tendsto.sub_const (zdResidualEntropy φ)
  rw [sub_self] at hsub
  exact hsub.congr fun β ↦ by simp only [g]; ring

/-- Theorem 6.2 (i), part 2 (`thm:folklore`): every zero-temperature accumulation point attains
the residual entropy `h_φ = sup { h(ν) : ν ∈ MM(φ) }`. -/
theorem zdMeasureEntropy_eq_zdResidualEntropy_of_mem_zdZeroTempAccum
    {φ : ((Fin d → ℤ) → A) → ℝ} (hφ : Continuous φ)
    {μ : ProbabilityMeasure ((Fin d → ℤ) → A)} (hμ : μ ∈ zdZeroTempAccum φ) :
    zdMeasureEntropy (μ : Measure ((Fin d → ℤ) → A)) = zdResidualEntropy φ := by
  have hμ_mm : μ ∈ zdMaximizingMeasures φ := zdZeroTempAccum_subset_zdMaximizingMeasures hφ hμ
  refine le_antisymm ?_ ?_
  · rw [zdResidualEntropy_def]
    refine le_csSup ?_ ⟨μ, hμ_mm, rfl⟩
    exact ⟨Real.log (Fintype.card A), by
      rintro _ ⟨ν, _, rfl⟩; exact zdMeasureEntropy_le_log_card (ν : Measure ((Fin d → ℤ) → A))⟩
  · obtain ⟨β, μs, hβ_top, hμs_es, hμs_lim⟩ := mem_zdZeroTempAccum_iff.mp hμ
    by_contra hlt
    push Not at hlt
    have husc := upperSemicontinuous_zdMeasureEntropy (A := A) (d := d) μ
    have hev1 : ∀ᶠ n in atTop,
        zdMeasureEntropy (μs n : Measure ((Fin d → ℤ) → A)) < zdResidualEntropy φ :=
      hμs_lim.eventually (husc (zdResidualEntropy φ) hlt)
    have hev2 : ∀ᶠ n in atTop, 0 ≤ β n := hβ_top.eventually_ge_atTop 0
    obtain ⟨n, hn1, hn2⟩ := (hev1.and hev2).exists
    obtain ⟨η₀, hη₀_mm, hη₀_ent⟩ := zdResidualEntropy_attained hφ
    have h1 := zdPressureFn_sub_slant_ge hφ hη₀_mm (β n)
    rw [hη₀_ent] at h1
    have h2 := zdPressureFn_sub_slant_le_entropy hφ hn2 (hμs_es n)
    linarith

end FolkloreThm

/-! ### 2. Proposition 6.3 (`prop:affine-parts-pressure`), Proposition 2.3, and Remark 2.2 -/

section AffinePressureAndFreezing

variable {A : Type*} [Fintype A] [Nonempty A] [TopologicalSpace A] [DiscreteTopology A]
  [MeasurableSpace A] [BorelSpace A] {d : ℕ}

/-- Proposition 6.3 (`prop:affine-parts-pressure`): for continuous `φ` and `β₁ < β₂`, the
following are equivalent:
1. `ES(β₁ φ) ∩ ES(β₂ φ)` is nonempty;
2. `p_φ` is affine on `[β₁, β₂]`;
3. `ES(β φ) = ES(β₁ φ) ∩ ES(β₂ φ)` for all `β ∈ (β₁, β₂)`. -/
theorem prop_affine_parts_pressure {φ : ((Fin d → ℤ) → A) → ℝ} (hφ : Continuous φ)
    {β₁ β₂ : ℝ} (hβ : β₁ < β₂) :
    List.TFAE [
      (zdEquilibriumStates (fun x ↦ β₁ * φ x) ∩ zdEquilibriumStates (fun x ↦ β₂ * φ x)).Nonempty,
      IsAffineOn (zdPressureFn φ) (Set.Icc β₁ β₂),
      ∀ β ∈ Set.Ioo β₁ β₂,
        zdEquilibriumStates (fun x ↦ β * φ x) =
          zdEquilibriumStates (fun x ↦ β₁ * φ x) ∩ zdEquilibriumStates (fun x ↦ β₂ * φ x)
    ] := by
  tfae_have 1 → 2 := by
    rintro ⟨μ, hμ₁, hμ₂⟩
    have h1 := mem_zdEquilibriumStates_iff.mp hμ₁
    have h2 := mem_zdEquilibriumStates_iff.mp hμ₂
    rw [isAffineOn_iff]
    refine ⟨∫ x, φ x ∂(μ : Measure ((Fin d → ℤ) → A)),
      zdMeasureEntropy (μ : Measure ((Fin d → ℤ) → A)), fun β hβmem ↦ ?_⟩
    have hconv := zdPressureFn_convexOn hφ
    have hpos : 0 < β₂ - β₁ := sub_pos.mpr hβ
    let s : ℝ := (β - β₁) / (β₂ - β₁)
    have hs0 : 0 ≤ s := div_nonneg (sub_nonneg.mpr hβmem.1) hpos.le
    have hs1 : 0 ≤ 1 - s := by
      have : s ≤ 1 := (div_le_one hpos).mpr (sub_le_sub_right hβmem.2 β₁)
      linarith
    have hcomb : (1 - s) • β₁ + s • β₂ = β := by
      simp only [smul_eq_mul, s]; field_simp [hpos.ne']; ring
    have hupper := hconv.2 (Set.mem_univ β₁) (Set.mem_univ β₂) hs1 hs0 (by ring)
    rw [hcomb] at hupper
    have hlower := zdPressureFn_ge_entropy_add_mul hφ h1.1 β
    have hp1 : zdPressureFn φ β₁ =
        zdMeasureEntropy (μ : Measure ((Fin d → ℤ) → A)) + β₁ * ∫ x, φ x ∂(μ : Measure _) := by
      rw [zdPressureFn_def, ← h1.2, integral_const_mul]
    have hp2 : zdPressureFn φ β₂ =
        zdMeasureEntropy (μ : Measure ((Fin d → ℤ) → A)) + β₂ * ∫ x, φ x ∂(μ : Measure _) := by
      rw [zdPressureFn_def, ← h2.2, integral_const_mul]
    rw [hp1, hp2] at hupper
    have hrhs : (1 - s) • (zdMeasureEntropy (μ : Measure ((Fin d → ℤ) → A)) +
          β₁ * ∫ x, φ x ∂(μ : Measure _)) +
        s • (zdMeasureEntropy (μ : Measure ((Fin d → ℤ) → A)) +
          β₂ * ∫ x, φ x ∂(μ : Measure _)) =
        (∫ x, φ x ∂(μ : Measure _)) * β + zdMeasureEntropy (μ : Measure ((Fin d → ℤ) → A)) := by
      simp only [smul_eq_mul, s]; field_simp [hpos.ne']; ring
    rw [hrhs] at hupper
    linarith
  tfae_have 2 → 3 := by
    intro haff β hβmem
    obtain ⟨a, b, haff⟩ := isAffineOn_iff.mp haff
    ext μ
    constructor
    · intro hμ
      have hμ' := mem_zdEquilibriumStates_iff.mp hμ
      have hsub1 := zdPressureFn_subgradient hφ hμ (β₂ := β₁)
      have hsub2 := zdPressureFn_subgradient hφ hμ (β₂ := β₂)
      rw [haff β₁ ⟨le_rfl, hβ.le⟩, haff β ⟨hβmem.1.le, hβmem.2.le⟩] at hsub1
      rw [haff β₂ ⟨hβ.le, le_rfl⟩, haff β ⟨hβmem.1.le, hβmem.2.le⟩] at hsub2
      have hslope : ∫ x, φ x ∂(μ : Measure _) = a := by
        have h1 : (β - β₁) * a ≤ (β - β₁) * ∫ x, φ x ∂(μ : Measure _) := by linarith
        have h2 : (β₂ - β) * ∫ x, φ x ∂(μ : Measure _) ≤ (β₂ - β) * a := by linarith
        have hle1 : a ≤ ∫ x, φ x ∂(μ : Measure _) :=
          le_of_mul_le_mul_left h1 (sub_pos.mpr hβmem.1)
        have hle2 : ∫ x, φ x ∂(μ : Measure _) ≤ a :=
          le_of_mul_le_mul_left h2 (sub_pos.mpr hβmem.2)
        exact le_antisymm hle2 hle1
      have hent : zdMeasureEntropy (μ : Measure ((Fin d → ℤ) → A)) = b := by
        have hp := haff β ⟨hβmem.1.le, hβmem.2.le⟩
        rw [zdPressureFn_def, ← hμ'.2, integral_const_mul, hslope] at hp
        linarith
      refine ⟨mem_zdEquilibriumStates_iff.mpr ⟨hμ'.1, ?_⟩,
        mem_zdEquilibriumStates_iff.mpr ⟨hμ'.1, ?_⟩⟩
      · rw [integral_const_mul, hslope, hent, ← zdPressureFn_def, haff β₁ ⟨le_rfl, hβ.le⟩]; ring
      · rw [integral_const_mul, hslope, hent, ← zdPressureFn_def, haff β₂ ⟨hβ.le, le_rfl⟩]; ring
    · rintro ⟨hμ₁, hμ₂⟩
      have h1 := mem_zdEquilibriumStates_iff.mp hμ₁
      have h2 := mem_zdEquilibriumStates_iff.mp hμ₂
      have hp1 : zdMeasureEntropy (μ : Measure ((Fin d → ℤ) → A)) +
          β₁ * ∫ x, φ x ∂(μ : Measure _) = a * β₁ + b := by
        rw [← integral_const_mul, h1.2, ← zdPressureFn_def, haff β₁ ⟨le_rfl, hβ.le⟩]
      have hp2 : zdMeasureEntropy (μ : Measure ((Fin d → ℤ) → A)) +
          β₂ * ∫ x, φ x ∂(μ : Measure _) = a * β₂ + b := by
        rw [← integral_const_mul, h2.2, ← zdPressureFn_def, haff β₂ ⟨hβ.le, le_rfl⟩]
      have hslope : ∫ x, φ x ∂(μ : Measure _) = a := by
        have hdiff : (β₂ - β₁) * ∫ x, φ x ∂(μ : Measure _) = (β₂ - β₁) * a := by linarith
        exact mul_left_cancel₀ (sub_ne_zero.mpr hβ.ne') hdiff
      have hent : zdMeasureEntropy (μ : Measure ((Fin d → ℤ) → A)) = b := by
        rw [hslope] at hp1; linarith
      rw [mem_zdEquilibriumStates_iff]
      refine ⟨h1.1, ?_⟩
      rw [integral_const_mul, hslope, hent, ← zdPressureFn_def, haff β ⟨hβmem.1.le, hβmem.2.le⟩]
      ring
  tfae_have 3 → 1 := by
    intro h3
    have hmid : (β₁ + β₂) / 2 ∈ Set.Ioo β₁ β₂ := ⟨by linarith, by linarith⟩
    rw [← h3 ((β₁ + β₂) / 2) hmid]
    exact zdEquilibriumStates_nonempty (continuous_const.mul hφ)
  tfae_finish

/-- If `p_φ` is affine on `[βc, ∞)`, then it coincides with the slant asymptote
`s_φ * β + h_φ` for all `β ≥ βc`. -/
theorem zdPressureFn_eq_slant_asymptote_of_isAffineOn_Ici {φ : ((Fin d → ℤ) → A) → ℝ}
    (hφ : Continuous φ) {βc : ℝ} (haff : IsAffineOn (zdPressureFn φ) (Set.Ici βc)) :
    ∀ β ≥ βc, zdPressureFn φ β = zdMaxIntegral φ * β + zdResidualEntropy φ := by
  obtain ⟨a, b, hab⟩ := isAffineOn_iff.mp haff
  have htend := tendsto_zdPressureFn_sub_slant_asymptote hφ
  have hdiff_ev : (fun β : ℝ ↦ zdPressureFn φ β - (zdMaxIntegral φ * β + zdResidualEntropy φ))
      =ᶠ[atTop] fun β : ℝ ↦ (a - zdMaxIntegral φ) * β + (b - zdResidualEntropy φ) := by
    filter_upwards [eventually_ge_atTop βc] with β hβ
    rw [hab β hβ]; ring
  have hlin_tendsto : Tendsto (fun β : ℝ ↦ (a - zdMaxIntegral φ) * β + (b - zdResidualEntropy φ))
      atTop (𝓝 0) := htend.congr' hdiff_ev
  have ha : a = zdMaxIntegral φ := by
    have h1 := hlin_tendsto.comp (tendsto_id.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))
    have hsub := h1.sub hlin_tendsto
    rw [sub_self] at hsub
    have hconst : (fun β : ℝ ↦
        ((fun t : ℝ ↦ (a - zdMaxIntegral φ) * t + (b - zdResidualEntropy φ)) ∘
          (fun t : ℝ ↦ id t + 1)) β -
        ((a - zdMaxIntegral φ) * β + (b - zdResidualEntropy φ))) =
        fun _ ↦ a - zdMaxIntegral φ := funext fun β ↦ by simp only [Function.comp_apply, id]; ring
    rw [hconst] at hsub
    have := tendsto_nhds_unique hsub tendsto_const_nhds
    linarith
  have hb : b = zdResidualEntropy φ := by
    simp only [ha, sub_self, zero_mul, zero_add] at hlin_tendsto
    have := tendsto_nhds_unique hlin_tendsto tendsto_const_nhds
    linarith
  intro β hβ
  rw [hab β hβ, ha, hb]

/-- Proposition 2.3 (`prop:freezing=slant-asymptote`): a continuous potential `φ` has a freezing
phase transition at `βc` if and only if `p_φ` is affine on `[βc, ∞)` and not affine on any
strictly larger right-unbounded interval `[β, ∞)` with `β < βc` (equivalently, not on any interval
containing `[βc, ∞)` properly). Moreover, in this case `p_φ(β) = s_φ * β + h_φ` for all `β ≥ βc`. -/
theorem prop_freezing_iff_slant_asymptote {φ : ((Fin d → ℤ) → A) → ℝ} (hφ : Continuous φ)
    (βc : ℝ) :
    HasFreezingPhaseTransition φ βc ↔
      IsAffineOn (zdPressureFn φ) (Set.Ici βc) ∧
        ∀ β < βc, ¬ IsAffineOn (zdPressureFn φ) (Set.Ici β) := by
  rw [hasFreezingPhaseTransition_iff]
  constructor
  · rintro ⟨heq_above, hne_cross⟩
    have haff_Ioi : IsAffineOn (zdPressureFn φ) (Set.Ioi βc) := by
      rw [isAffineOn_iff]
      obtain ⟨μ₀, hμ₀⟩ := zdEquilibriumStates_nonempty (φ := fun x ↦ (βc + 1) * φ x)
        (continuous_const.mul hφ)
      refine ⟨∫ x, φ x ∂(μ₀ : Measure ((Fin d → ℤ) → A)),
        zdMeasureEntropy (μ₀ : Measure ((Fin d → ℤ) → A)), fun β hβ ↦ ?_⟩
      have hμ_β : μ₀ ∈ zdEquilibriumStates (fun x ↦ β * φ x) := by
        rw [heq_above β (βc + 1) hβ (by linarith)]; exact hμ₀
      have h := (mem_zdEquilibriumStates_iff.mp hμ_β).2
      rw [zdPressureFn_def, ← h, integral_const_mul]; ring
    obtain ⟨a, b, hab⟩ := isAffineOn_iff.mp haff_Ioi
    have haff_Ici : IsAffineOn (zdPressureFn φ) (Set.Ici βc) := by
      rw [isAffineOn_iff]
      refine ⟨a, b, fun β hβ ↦ ?_⟩
      rcases eq_or_lt_of_le hβ with rfl | hlt
      · have hcont : ContinuousAt (zdPressureFn φ) βc :=
          (zdPressureFn_continuous hφ).continuousAt
        have h1 : Tendsto (zdPressureFn φ) (𝓝[>] βc) (𝓝 (zdPressureFn φ βc)) :=
          hcont.tendsto.mono_left nhdsWithin_le_nhds
        have h2 : Tendsto (fun t : ℝ ↦ a * t + b) (𝓝[>] βc) (𝓝 (a * βc + b)) :=
          ((continuous_const.mul continuous_id).add continuous_const).continuousAt.tendsto.mono_left
            nhdsWithin_le_nhds
        have heq_ev : (zdPressureFn φ) =ᶠ[𝓝[>] βc] (fun t : ℝ ↦ a * t + b) :=
          eventually_nhdsWithin_of_forall fun t ht ↦ hab t ht
        exact tendsto_nhds_unique (h1.congr' heq_ev) h2
      · exact hab β hlt
    refine ⟨haff_Ici, fun β hβ haff_big ↦ ?_⟩
    have h12 : β < βc + 2 := by linarith
    obtain ⟨a', b', h'⟩ := isAffineOn_iff.mp haff_big
    have haff_cc : IsAffineOn (zdPressureFn φ) (Set.Icc β (βc + 2)) :=
      isAffineOn_iff.mpr ⟨a', b', fun t ht ↦ h' t ht.1⟩
    have h3 := ((prop_affine_parts_pressure hφ h12).out 2 3).mp haff_cc
    have hβ₁_mem : (β + βc) / 2 ∈ Set.Ioo β (βc + 2) := ⟨by linarith, by linarith⟩
    have hβ₂_mem : βc + 1 ∈ Set.Ioo β (βc + 2) := ⟨by linarith, by linarith⟩
    exact hne_cross ((β + βc) / 2) (βc + 1) (by linarith) (by linarith)
      ((h3 _ hβ₁_mem).trans (h3 _ hβ₂_mem).symm)
  · rintro ⟨haff_Ici, hnot_larger⟩
    refine ⟨fun β β' hβ hβ' ↦ ?_, fun β β' hβ hβ' heq ↦ ?_⟩
    · let M : ℝ := max β β' + 1
      have hlt : βc < M := by dsimp [M]; linarith [le_max_left β β']
      obtain ⟨a, b, hab⟩ := isAffineOn_iff.mp haff_Ici
      have haff_cc : IsAffineOn (zdPressureFn φ) (Set.Icc βc M) :=
        isAffineOn_iff.mpr ⟨a, b, fun t ht ↦ hab t ht.1⟩
      have h3 := ((prop_affine_parts_pressure hφ hlt).out 2 3).mp haff_cc
      have hβ_mem : β ∈ Set.Ioo βc M := ⟨hβ, by dsimp [M]; linarith [le_max_left β β']⟩
      have hβ'_mem : β' ∈ Set.Ioo βc M := ⟨hβ', by dsimp [M]; linarith [le_max_right β β']⟩
      exact (h3 β hβ_mem).trans (h3 β' hβ'_mem).symm
    · have hne_inter : (zdEquilibriumStates (fun x ↦ β * φ x) ∩
          zdEquilibriumStates (fun x ↦ β' * φ x)).Nonempty := by
        rw [heq, Set.inter_self]
        exact zdEquilibriumStates_nonempty (continuous_const.mul hφ)
      have haff_seg : IsAffineOn (zdPressureFn φ) (Set.Icc β β') :=
        ((prop_affine_parts_pressure hφ (hβ.trans hβ')).out 1 2).mp hne_inter
      obtain ⟨a₁, b₁, hab₁⟩ := isAffineOn_iff.mp haff_seg
      obtain ⟨a₂, b₂, hab₂⟩ := isAffineOn_iff.mp haff_Ici
      have hpt1 : a₁ * βc + b₁ = a₂ * βc + b₂ :=
        (hab₁ βc ⟨hβ.le, hβ'.le⟩).symm.trans (hab₂ βc le_rfl)
      have hpt2 : a₁ * β' + b₁ = a₂ * β' + b₂ :=
        (hab₁ β' ⟨(hβ.trans hβ').le, le_rfl⟩).symm.trans (hab₂ β' hβ'.le)
      have ha : a₁ = a₂ := by
        have : (β' - βc) * a₁ = (β' - βc) * a₂ := by linarith
        exact mul_left_cancel₀ (sub_ne_zero.mpr hβ'.ne') this
      have hb : b₁ = b₂ := by rw [ha] at hpt1; linarith
      refine hnot_larger β hβ (isAffineOn_iff.mpr ⟨a₂, b₂, fun t ht ↦ ?_⟩)
      by_cases htc : βc ≤ t
      · exact hab₂ t htc
      · rw [hab₁ t ⟨ht, (not_le.mp htc).le.trans hβ'.le⟩, ha, hb]

/-- Remark 2.2, part 1 (`rem:ESdisjoint`): if `φ` has a freezing phase transition at `βc`, then
`ES(β φ)` and `ES(β' φ)` are disjoint whenever `β < βc < β'`. -/
theorem disjoint_zdEquilibriumStates_of_hasFreezingPhaseTransition {φ : ((Fin d → ℤ) → A) → ℝ}
    (hφ : Continuous φ) {βc : ℝ} (hfreeze : HasFreezingPhaseTransition φ βc)
    {β β' : ℝ} (hβ : β < βc) (hβ' : βc < β') :
    Disjoint (zdEquilibriumStates (fun x ↦ β * φ x))
      (zdEquilibriumStates (fun x ↦ β' * φ x)) := by
  rw [Set.disjoint_iff_inter_eq_empty]
  by_contra hne
  have hnonemp : (zdEquilibriumStates (fun x ↦ β * φ x) ∩
      zdEquilibriumStates (fun x ↦ β' * φ x)).Nonempty := Set.nonempty_iff_ne_empty.mpr hne
  have h3 := ((prop_affine_parts_pressure hφ (hβ.trans hβ')).out 1 3).mp hnonemp
  have h1 : (β + βc) / 2 ∈ Set.Ioo β β' := ⟨by linarith, by linarith⟩
  have h2 : (βc + β') / 2 ∈ Set.Ioo β β' := ⟨by linarith, by linarith⟩
  exact (hasFreezingPhaseTransition_iff.mp hfreeze).2 ((β + βc) / 2) ((βc + β') / 2)
    (by linarith) (by linarith) ((h3 _ h1).trans (h3 _ h2).symm)

/-- Remark 2.2, part 2 (`rem:ESdisjoint`): if `ES(β φ) = ES(β' φ)` for all `β, β' > βc`, then
`ES(β φ) = ZTA(φ)` for every `β > βc`. -/
theorem zdEquilibriumStates_eq_zdZeroTempAccum_of_eq_above {φ : ((Fin d → ℤ) → A) → ℝ}
    (hφ : Continuous φ) {βc : ℝ}
    (heq : ∀ β β' : ℝ, βc < β → βc < β' →
      zdEquilibriumStates (fun x ↦ β * φ x) = zdEquilibriumStates (fun x ↦ β' * φ x))
    {β : ℝ} (hβ : βc < β) :
    zdEquilibriumStates (fun x ↦ β * φ x) = zdZeroTempAccum φ := by
  ext μ
  constructor
  · intro hμ
    rw [mem_zdZeroTempAccum_iff]
    refine ⟨fun n : ℕ ↦ β + n, fun _ ↦ μ,
      tendsto_const_nhds.add_atTop tendsto_natCast_atTop_atTop, fun n ↦ ?_, tendsto_const_nhds⟩
    rw [heq (β + n) β (by linarith [Nat.cast_nonneg (α := ℝ) n]) hβ]
    exact hμ
  · intro hμ
    obtain ⟨βs, μs, hβs_top, hμs_es, hμs_lim⟩ := mem_zdZeroTempAccum_iff.mp hμ
    have hclosed : IsClosed (zdEquilibriumStates (fun x ↦ β * φ x)) :=
      isClosed_zdEquilibriumStates (continuous_const.mul hφ)
    refine hclosed.mem_of_tendsto hμs_lim ?_
    filter_upwards [hβs_top.eventually_gt_atTop βc] with n hn
    rw [heq β (βs n) hβ hn]
    exact hμs_es n

end AffinePressureAndFreezing

/-! ### 3. Positive-Scaling Invariance of Freezing Phase Transitions -/

section ScalingInvariance

variable {A : Type*} {d : ℕ}

/-- Rescaling a potential by a positive constant `c > 0` preserves freezing phase transitions,
scaling the critical parameter by `c⁻¹`. -/
theorem hasFreezingPhaseTransition_smul [Fintype A] [MeasurableSpace A]
    {φ : ((Fin d → ℤ) → A) → ℝ} {c βc : ℝ} (hc : 0 < c) :
    HasFreezingPhaseTransition (fun x ↦ c * φ x) βc ↔
      HasFreezingPhaseTransition φ (c * βc) := by
  simp only [hasFreezingPhaseTransition_iff]
  have hmul : ∀ β : ℝ, (fun x ↦ β * (c * φ x)) = fun x ↦ (β * c) * φ x := fun β ↦ by
    ext x; ring
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun β β' hβ hβ' ↦ ?_, fun β β' hβ hβ' ↦ ?_⟩
    · have h := h1 (β / c) (β' / c) ((lt_div_iff₀ hc).mpr (by linarith))
        ((lt_div_iff₀ hc).mpr (by linarith))
      simpa [hmul, div_mul_cancel₀ _ hc.ne'] using h
    · have h := h2 (β / c) (β' / c) ((div_lt_iff₀ hc).mpr (by linarith))
        ((lt_div_iff₀ hc).mpr (by linarith))
      simpa [hmul, div_mul_cancel₀ _ hc.ne'] using h
  · rintro ⟨h1, h2⟩
    refine ⟨fun β β' hβ hβ' ↦ ?_, fun β β' hβ hβ' ↦ ?_⟩
    · simpa [hmul] using h1 (β * c) (β' * c) (by nlinarith) (by nlinarith)
    · simpa [hmul] using h2 (β * c) (β' * c) (by nlinarith) (by nlinarith)

/-- Rescaling a potential by `c > 0` leaves `ZTA(φ)` invariant. -/
theorem zdZeroTempAccum_smul [Fintype A] [TopologicalSpace A] [MeasurableSpace A]
    [OpensMeasurableSpace ((Fin d → ℤ) → A)]
    {φ : ((Fin d → ℤ) → A) → ℝ} {c : ℝ} (hc : 0 < c) :
    zdZeroTempAccum (fun x ↦ c * φ x) = zdZeroTempAccum φ := by
  ext μ
  simp only [mem_zdZeroTempAccum_iff]
  constructor
  · rintro ⟨β, μs, htop, hes, hlim⟩
    refine ⟨fun n ↦ β n * c, μs, htop.atTop_mul_const hc, fun n ↦ ?_, hlim⟩
    simpa [mul_assoc] using hes n
  · rintro ⟨β, μs, htop, hes, hlim⟩
    refine ⟨fun n ↦ β n / c, μs, htop.atTop_div_const hc, fun n ↦ ?_, hlim⟩
    have heq : (fun x ↦ β n / c * (c * φ x)) = fun x ↦ β n * φ x := by
      ext x; rw [← mul_assoc, div_mul_cancel₀ _ hc.ne']
    rw [heq]; exact hes n

/-- Rescaling a potential by `c > 0` preserves freezing on `X₀`. -/
theorem freezesOn_smul [Fintype A] [TopologicalSpace A] [MeasurableSpace A]
    [OpensMeasurableSpace ((Fin d → ℤ) → A)]
    {X₀ : Subshift A (Fin d → ℤ)} {φ : ((Fin d → ℤ) → A) → ℝ}
    {c : ℝ} (hc : 0 < c) :
    FreezesOn X₀ (fun x ↦ c * φ x) ↔ FreezesOn X₀ φ := by
  simp only [freezesOn_iff, freezesOnAt_iff, zdZeroTempAccum_smul hc]
  constructor
  · rintro ⟨βc, h1, h2⟩
    exact ⟨c * βc, (hasFreezingPhaseTransition_smul hc).mp h1, h2⟩
  · rintro ⟨βc, h1, h2⟩
    refine ⟨βc / c, (hasFreezingPhaseTransition_smul hc).mpr ?_, h2⟩
    rwa [mul_div_cancel₀ _ hc.ne']

end ScalingInvariance

/-! ### 4. Proposition 3.5 (`lem:special-class`): Sufficient Conditions for Freezing -/

section SpecialClass

private lemma integral_eq_zero_of_eq_zero_on_subshift {A : Type*} [TopologicalSpace A]
    [MeasurableSpace A] {d : ℕ} {X₀ : Subshift A (Fin d → ℤ)}
    {φ : ((Fin d → ℤ) → A) → ℝ} (hzero : ∀ x ∈ X₀.carrier, φ x = 0)
    {μ : Measure ((Fin d → ℤ) → A)} (hsupp : μ X₀.carrierᶜ = 0) :
    ∫ x, φ x ∂μ = 0 := by
  have hae : φ =ᵐ[μ] fun _ ↦ (0 : ℝ) := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp hsupp] with x hx
    exact hzero x (not_not.mp hx)
  rw [integral_congr_ae hae, integral_zero]

variable {A : Type*} [Fintype A] [Nonempty A] [TopologicalSpace A] [DiscreteTopology A]
  [MeasurableSpace A] [BorelSpace A] {d : ℕ}

private lemma measure_subshift_eq_zero_of_pressure_gt (hd : 0 < d)
    {X₀ : Subshift A (Fin d → ℤ)} (hX₀ : X₀.carrier.Nonempty)
    {φ : ((Fin d → ℤ) → A) → ℝ} (hφ : Continuous φ)
    (hzero : ∀ x ∈ X₀.carrier, φ x = 0)
    {β : ℝ} (hgt : zdTopEntropy X₀ < zdPressureFn φ β)
    {μ : ProbabilityMeasure ((Fin d → ℤ) → A)}
    (hμ : μ ∈ zdEquilibriumStates (fun x ↦ β * φ x)) :
    (μ : Measure ((Fin d → ℤ) → A)) X₀.carrier = 0 := by
  have hμ_inv : μ ∈ zdInvariantProb A d := (mem_zdEquilibriumStates_iff.mp hμ).1
  have hmeas_X0 : MeasurableSet X₀.carrier := X₀.isClosed.measurableSet
  by_contra hpos_ne
  have hpos : 0 < (μ : Measure _) X₀.carrier := pos_iff_ne_zero.mpr hpos_ne
  by_cases hfull : (μ : Measure _) X₀.carrierᶜ = 0
  · have hint := integral_eq_zero_of_eq_zero_on_subshift hzero hfull
    have hent := zdMeasureEntropy_le_zdTopEntropy hX₀
      (hμ := mem_zdInvariantProb_iff.mp hμ_inv) hfull
    have hes := (mem_zdEquilibriumStates_iff.mp hμ).2
    rw [integral_const_mul, hint, mul_zero, add_zero, ← zdPressureFn_def] at hes
    linarith
  · have hlt_one : (μ : Measure _) X₀.carrier < 1 := by
      have hsum : (μ : Measure _) X₀.carrier + (μ : Measure _) X₀.carrierᶜ = 1 := by
        rw [measure_add_measure_compl hmeas_X0, measure_univ]
      have hfin_c : (μ : Measure _) X₀.carrierᶜ ≠ ⊤ := measure_ne_top _ _
      exact lt_of_le_of_ne (prob_le_one) fun heq ↦ by
        rw [heq] at hsum
        have : (μ : Measure _) X₀.carrierᶜ = 0 := by
          have := congrArg ENNReal.toReal hsum
          rw [ENNReal.toReal_add ENNReal.one_ne_top hfin_c, ENNReal.toReal_one] at this
          have hc0 : ((μ : Measure _) X₀.carrierᶜ).toReal = 0 := by linarith
          exact ((ENNReal.toReal_eq_zero_iff _).mp hc0).resolve_right hfin_c
        exact hfull this
    let t : NNReal := ((μ : Measure _) X₀.carrier).toNNReal
    have ht_pos : (0 : NNReal) < t := ENNReal.toNNReal_pos hpos.ne' (measure_ne_top _ _)
    have ht_lt_one : t < 1 := by
      have : (t : ℝ≥0∞) < 1 := by
        rwa [ENNReal.coe_toNNReal (measure_ne_top _ _)]
      exact_mod_cast this
    let s : NNReal := 1 - t
    have hs_pos : (0 : NNReal) < s := tsub_pos_of_lt ht_lt_one
    have hts : t + s = 1 := add_tsub_cancel_of_le ht_lt_one.le
    have ht_coe : (t : ℝ≥0∞) = (μ : Measure _) X₀.carrier :=
      ENNReal.coe_toNNReal (measure_ne_top _ _)
    have hs_coe : (s : ℝ≥0∞) = (μ : Measure _) X₀.carrierᶜ := by
      have hsum : (μ : Measure _) X₀.carrier + (μ : Measure _) X₀.carrierᶜ = 1 := by
        rw [measure_add_measure_compl hmeas_X0, measure_univ]
      have hts_e : (t : ℝ≥0∞) + (s : ℝ≥0∞) = 1 := by exact_mod_cast hts
      rw [ht_coe] at hts_e
      exact (ENNReal.add_right_inj (measure_ne_top _ _)).mp (hts_e.trans hsum.symm)
    let m₁ : Measure ((Fin d → ℤ) → A) := (t : ℝ≥0∞)⁻¹ • (μ : Measure _).restrict X₀.carrier
    let m₂ : Measure ((Fin d → ℤ) → A) := (s : ℝ≥0∞)⁻¹ • (μ : Measure _).restrict X₀.carrierᶜ
    have hm₁_prob : IsProbabilityMeasure m₁ := ⟨by
      simp only [m₁, smul_apply, Measure.restrict_apply_univ, smul_eq_mul, ← ht_coe]
      exact ENNReal.inv_mul_cancel (by exact_mod_cast ht_pos.ne') ENNReal.coe_ne_top⟩
    have hm₂_prob : IsProbabilityMeasure m₂ := ⟨by
      simp only [m₂, smul_apply, Measure.restrict_apply_univ, smul_eq_mul, ← hs_coe]
      exact ENNReal.inv_mul_cancel (by exact_mod_cast hs_pos.ne') ENNReal.coe_ne_top⟩
    let μ₁ : ProbabilityMeasure ((Fin d → ℤ) → A) := ⟨m₁, hm₁_prob⟩
    let μ₂ : ProbabilityMeasure ((Fin d → ℤ) → A) := ⟨m₂, hm₂_prob⟩
    have hshift_pre : ∀ v : Fin d → ℤ, shift (A := A) v ⁻¹' X₀.carrier = X₀.carrier := fun v ↦ by
      ext x; simp only [Set.mem_preimage]
      refine ⟨fun h ↦ ?_, fun h ↦ X₀.mapsTo v h⟩
      have hback := X₀.mapsTo (-v) h
      have hcancel : shift (-v) (shift v x) = x := by
        ext k; simp [shift_apply]
      rwa [hcancel] at hback
    have hμ₁_inv : μ₁ ∈ zdInvariantProb A d := by
      rw [mem_zdInvariantProb_iff, isZdShiftInvariant_iff]
      intro v
      have hv := (isZdShiftInvariant_iff.mp (mem_zdInvariantProb_iff.mp hμ_inv)) v
      refine ⟨hv.measurable, ?_⟩
      ext E hE
      rw [Measure.map_apply hv.measurable hE]
      simp only [μ₁, ProbabilityMeasure.coe_mk, m₁, smul_apply,
        Measure.restrict_apply hE, Measure.restrict_apply (hv.measurable hE), smul_eq_mul]
      congr 1
      calc
        (μ : Measure _) (shift v ⁻¹' E ∩ X₀.carrier)
            = (μ : Measure _) (shift v ⁻¹' (E ∩ X₀.carrier)) := by
              rw [Set.preimage_inter, hshift_pre v]
        _ = (μ : Measure _) (E ∩ X₀.carrier) :=
              hv.measure_preimage (hE.inter hmeas_X0).nullMeasurableSet
    have hμ₂_inv : μ₂ ∈ zdInvariantProb A d := by
      rw [mem_zdInvariantProb_iff, isZdShiftInvariant_iff]
      intro v
      have hv := (isZdShiftInvariant_iff.mp (mem_zdInvariantProb_iff.mp hμ_inv)) v
      refine ⟨hv.measurable, ?_⟩
      ext E hE
      rw [Measure.map_apply hv.measurable hE]
      simp only [μ₂, ProbabilityMeasure.coe_mk, m₂, smul_apply,
        Measure.restrict_apply hE, Measure.restrict_apply (hv.measurable hE), smul_eq_mul]
      congr 1
      have hpre_c : shift (A := A) v ⁻¹' X₀.carrierᶜ = X₀.carrierᶜ := by
        rw [Set.preimage_compl, hshift_pre v]
      calc
        (μ : Measure _) (shift v ⁻¹' E ∩ X₀.carrierᶜ)
            = (μ : Measure _) (shift v ⁻¹' (E ∩ X₀.carrierᶜ)) := by
              rw [Set.preimage_inter, hpre_c]
        _ = (μ : Measure _) (E ∩ X₀.carrierᶜ) :=
              hv.measure_preimage (hE.inter hmeas_X0.compl).nullMeasurableSet
    have hcomb : (μ : Measure ((Fin d → ℤ) → A)) =
        t • (μ₁ : Measure ((Fin d → ℤ) → A)) + s • (μ₂ : Measure ((Fin d → ℤ) → A)) := by
      ext E hE
      simp only [add_apply, μ₁, μ₂, ProbabilityMeasure.coe_mk,
        m₁, m₂, smul_apply, smul_eq_mul, Measure.restrict_apply hE, ENNReal.smul_def]
      rw [← mul_assoc, ENNReal.mul_inv_cancel (by exact_mod_cast ht_pos.ne') ENNReal.coe_ne_top,
        one_mul, ← mul_assoc,
        ENNReal.mul_inv_cancel (by exact_mod_cast hs_pos.ne') ENNReal.coe_ne_top, one_mul,
        ← Set.sdiff_eq, measure_inter_add_sdiff E hmeas_X0]
    have hμ₁_es : μ₁ ∈ zdEquilibriumStates (fun x ↦ β * φ x) :=
      zdEquilibriumStates_isFace hd (φ := fun x ↦ β * φ x) (continuous_const.mul hφ) hμ
        hμ₁_inv hμ₂_inv ht_pos hs_pos hts hcomb
    have hμ₁_supp : (μ₁ : Measure _) X₀.carrierᶜ = 0 := by
      simp [μ₁, m₁, Measure.restrict_apply hmeas_X0.compl]
    have hint := integral_eq_zero_of_eq_zero_on_subshift hzero hμ₁_supp
    have hent := zdMeasureEntropy_le_zdTopEntropy hX₀
      (hμ := mem_zdInvariantProb_iff.mp hμ₁_inv) hμ₁_supp
    have hes := (mem_zdEquilibriumStates_iff.mp hμ₁_es).2
    rw [integral_const_mul, hint, mul_zero, add_zero, ← zdPressureFn_def] at hes
    linarith

/-- Proposition 3.5 (`lem:special-class`): let `X₀` be a proper nonempty subshift of `X = A^(ℤ^d)`
(`d ≥ 1`) and `φ : X → ℝ` a continuous potential satisfying:
1. `φ = 0` on `X₀` and `φ < 0` outside `X₀`;
2. `p_φ(1) = h_top(X₀)`;
3. `ES(φ) = MME(X₀)`.
Then there exists `βc ∈ (0, 1]` such that:
* `φ` has a freezing phase transition at `βc`;
* for every `β > βc`, `ES(β φ) = MME(X₀) = ZTA(φ)`;
* for every `β < βc`, `μ(X₀) = 0` for all `μ ∈ ES(β φ)`;
* if `X₀` is the smallest subshift containing the supports of all measures in `MME(X₀)`, then
  `φ` freezes on `X₀` at `βc`. -/
theorem prop_special_class (hd : 0 < d) {X₀ : Subshift A (Fin d → ℤ)}
    (hX₀ : X₀.carrier.Nonempty) (hproper : X₀.carrier ≠ Set.univ)
    {φ : ((Fin d → ℤ) → A) → ℝ} (hφ : Continuous φ)
    (hzero : ∀ x ∈ X₀.carrier, φ x = 0)
    (hneg : ∀ x ∉ X₀.carrier, φ x < 0)
    (hp1 : zdPressureFn φ 1 = zdTopEntropy X₀)
    (hes1 : zdEquilibriumStates φ = zdMME X₀) :
    ∃ βc ∈ Set.Ioc (0 : ℝ) 1,
      HasFreezingPhaseTransition φ βc ∧
      (∀ β > βc, zdEquilibriumStates (fun x ↦ β * φ x) = zdMME X₀) ∧
      zdZeroTempAccum φ = zdMME X₀ ∧
      (∀ β < βc, ∀ μ ∈ zdEquilibriumStates (fun x ↦ β * φ x),
        (μ : Measure ((Fin d → ℤ) → A)) X₀.carrier = 0) ∧
      (IsSmallestSubshiftContainingSupports X₀ (zdMME X₀) → FreezesOnAt X₀ φ βc) := by
  have hnonpos : ∀ x, φ x ≤ 0 := fun x ↦ by
    by_cases hx : x ∈ X₀.carrier
    · rw [hzero x hx]
    · exact (hneg x hx).le
  have hanti : Antitone (zdPressureFn φ) := zdPressureFn_antitone_of_nonpos hφ hnonpos
  obtain ⟨μ₀, hμ₀_mme⟩ := zdMME_nonempty hX₀
  have hμ₀_on : μ₀ ∈ zdInvariantProbOn X₀ := (mem_zdMME_iff.mp hμ₀_mme).1
  have hμ₀_inv : μ₀ ∈ zdInvariantProb A d := (mem_zdInvariantProbOn_iff.mp hμ₀_on).1
  have hμ₀_supp : (μ₀ : Measure _) X₀.carrierᶜ = 0 := (mem_zdInvariantProbOn_iff.mp hμ₀_on).2
  have hμ₀_ent : zdMeasureEntropy (μ₀ : Measure ((Fin d → ℤ) → A)) = zdTopEntropy X₀ :=
    (mem_zdMME_iff.mp hμ₀_mme).2
  have hμ₀_int : ∫ x, φ x ∂(μ₀ : Measure _) = 0 :=
    integral_eq_zero_of_eq_zero_on_subshift hzero hμ₀_supp
  -- Pressure lower bound `p_φ(β) ≥ h_top(X₀)` for all `β`
  have hp_ge : ∀ β : ℝ, zdTopEntropy X₀ ≤ zdPressureFn φ β := fun β ↦ by
    have h := zdPressureFn_ge_entropy_add_mul hφ hμ₀_inv β
    rw [hμ₀_ent, hμ₀_int, mul_zero, add_zero] at h
    exact h
  -- Pressure equals `h_top(X₀)` for all `β ≥ 1`
  have hp_eq_ge_one : ∀ β ≥ (1 : ℝ), zdPressureFn φ β = zdTopEntropy X₀ := fun β hβ ↦
    le_antisymm ((hanti hβ).trans_eq hp1) (hp_ge β)
  -- At `β = 0`, `p_φ(0) = log |A| > h_top(X₀)`
  have hp0 : zdPressureFn φ 0 = Real.log (Fintype.card A) := by
    simp [zdPressureFn_def]
  have hgap : zdTopEntropy X₀ < Real.log (Fintype.card A) :=
    zdTopEntropy_lt_log_card_of_ne_top hX₀ hproper
  -- Define `βc = inf { β : p_φ(β) = h_top(X₀) }`
  let S : Set ℝ := {β : ℝ | zdPressureFn φ β = zdTopEntropy X₀}
  have hS_ne : S.Nonempty := ⟨1, hp1⟩
  have hS_bdd : BddBelow S := ⟨0, fun β hβ ↦ by
    by_contra hlt; push Not at hlt
    have h1 : zdPressureFn φ 0 ≤ zdPressureFn φ β := hanti hlt.le
    rw [hp0, hβ] at h1
    linarith⟩
  let βc : ℝ := sInf S
  have hβc_le : βc ≤ 1 := csInf_le hS_bdd hp1
  have hβc_eq : zdPressureFn φ βc = zdTopEntropy X₀ := by
    have hclosed : IsClosed S :=
      isClosed_eq (zdPressureFn_continuous hφ) continuous_const
    exact hclosed.csInf_mem hS_ne hS_bdd
  have hβc_pos : 0 < βc := by
    by_contra hle; push Not at hle
    have h1 : zdPressureFn φ 0 ≤ zdPressureFn φ βc := hanti hle
    rw [hp0, hβc_eq] at h1
    linarith
  have hp_eq_Ici : ∀ β ≥ βc, zdPressureFn φ β = zdTopEntropy X₀ := fun β hβ ↦
    le_antisymm ((hanti hβ).trans_eq hβc_eq) (hp_ge β)
  have hp_gt_lt : ∀ β < βc, zdTopEntropy X₀ < zdPressureFn φ β := fun β hβ ↦ by
    refine lt_of_le_of_ne (hp_ge β) fun heq ↦ ?_
    exact not_le_of_gt hβ (csInf_le hS_bdd heq.symm)
  -- `p_φ` is affine on `[βc, ∞)` and on no larger `[β, ∞)`
  have haff_Ici : IsAffineOn (zdPressureFn φ) (Set.Ici βc) :=
    isAffineOn_iff.mpr ⟨0, zdTopEntropy X₀, fun β hβ ↦ by rw [hp_eq_Ici β hβ]; ring⟩
  have hnot_larger : ∀ β < βc, ¬ IsAffineOn (zdPressureFn φ) (Set.Ici β) := by
    intro β hβ haff
    obtain ⟨a, b, hab⟩ := isAffineOn_iff.mp haff
    have h1 : a * βc + b = zdTopEntropy X₀ := (hab βc hβ.le).symm.trans hβc_eq
    have h2 : a * (βc + 1) + b = zdTopEntropy X₀ :=
      (hab (βc + 1) (show β ≤ βc + 1 by linarith)).symm.trans (hp_eq_Ici (βc + 1) (by linarith))
    have ha : a = 0 := by linarith
    have hb : b = zdTopEntropy X₀ := by rw [ha] at h1; linarith
    have hβ_eq : zdPressureFn φ β = zdTopEntropy X₀ := by rw [hab β le_rfl, ha, hb]; ring
    exact (hp_gt_lt β hβ).ne' hβ_eq
  have hfreeze : HasFreezingPhaseTransition φ βc :=
    (prop_freezing_iff_slant_asymptote hφ βc).mpr ⟨haff_Ici, hnot_larger⟩
  -- For `β > βc`, `ES(β φ) = MME(X₀)`
  have hes_above : ∀ β > βc, zdEquilibriumStates (fun x ↦ β * φ x) = zdMME X₀ := by
    intro β hβ
    have hp1' : zdPressure φ = zdTopEntropy X₀ := by
      simpa [zdPressureFn_def] using hp1
    have h2 : zdEquilibriumStates (fun x ↦ (2 : ℝ) * φ x) = zdMME X₀ := by
      ext μ
      constructor
      · intro hμ
        have hμ' := mem_zdEquilibriumStates_iff.mp hμ
        have hle1 := le_zdPressure hφ hμ'.1
        rw [hp1'] at hle1
        have h2eq := hμ'.2
        rw [integral_const_mul, ← zdPressureFn_def, hp_eq_ge_one 2 (by norm_num)] at h2eq
        have hint_nonpos : ∫ x, φ x ∂(μ : Measure _) ≤ 0 :=
          integral_nonpos hnonpos
        have hint_zero : ∫ x, φ x ∂(μ : Measure _) = 0 := by linarith
        have hμ1 : μ ∈ zdEquilibriumStates φ := by
          rw [mem_zdEquilibriumStates_iff]
          refine ⟨hμ'.1, ?_⟩
          rw [hp1', hint_zero, add_zero]
          linarith
        rwa [hes1] at hμ1
      · intro hμ
        have hμ' := mem_zdMME_iff.mp hμ
        have hinv := (mem_zdInvariantProbOn_iff.mp hμ'.1).1
        have hsupp := (mem_zdInvariantProbOn_iff.mp hμ'.1).2
        rw [mem_zdEquilibriumStates_iff]
        refine ⟨hinv, ?_⟩
        rw [integral_const_mul, integral_eq_zero_of_eq_zero_on_subshift hzero hsupp, mul_zero,
          add_zero, hμ'.2, ← zdPressureFn_def, hp_eq_ge_one 2 (by norm_num)]
    rw [(hasFreezingPhaseTransition_iff.mp hfreeze).1 β 2 hβ (by linarith), h2]
  have hzta : zdZeroTempAccum φ = zdMME X₀ := by
    rw [← zdEquilibriumStates_eq_zdZeroTempAccum_of_eq_above hφ
      (hasFreezingPhaseTransition_iff.mp hfreeze).1 (β := 2) (by linarith)]
    exact hes_above 2 (by linarith)
  refine ⟨βc, ⟨hβc_pos, hβc_le⟩, hfreeze, hes_above, hzta, fun β hβ μ hμ ↦
    measure_subshift_eq_zero_of_pressure_gt hd hX₀ hφ hzero (hp_gt_lt β hβ) hμ, fun hsmall ↦ ?_⟩
  rw [freezesOnAt_iff, hzta]
  exact ⟨hfreeze, hsmall⟩

end SpecialClass

/-! ### 5. Proposition 6.4 (`lbGm`): Gibbs States Have Full Support -/

section GibbsSupport

private lemma summable_prod_zeroFinset {A : Type*} {d : ℕ} {Φ : ZdInteraction A d}
    (hΦ : IsInSpaceS Φ) (Λ : Finset (Fin d → ℤ)) :
    Summable fun p : Λ × ZeroFinset d ↦ interactionSupNorm Φ p.2.1 := by
  have hΦ' : Summable fun Λ₀ : ZeroFinset d ↦ interactionSupNorm Φ Λ₀.1 := by
    rwa [← isInSpaceS_def]
  have hconst : Summable fun _ : Λ ↦ (1 : ℝ) := (hasSum_fintype _).summable
  simpa [one_mul] using hconst.mul_of_nonneg hΦ' (fun _ ↦ zero_le_one)
    (fun Λ₀ ↦ interactionSupNorm_nonneg Φ Λ₀.1)

variable {A : Type*} [Finite A] [Nonempty A] {d : ℕ}

private lemma summable_interFinset_of_isInSpaceS {Φ : ZdInteraction A d} (hΦ : IsInSpaceS Φ)
    (Λ : Finset (Fin d → ℤ)) :
    Summable fun Λ' : InterFinset d Λ ↦ interactionSupNorm Φ Λ'.1 := by
  classical
  -- Map each `Λ'` intersecting `Λ` to `(v, Λ' - v)` for a chosen `v ∈ Λ' ∩ Λ`
  let φ : InterFinset d Λ → Λ × ZeroFinset d := fun Λ' ↦
    let v : Fin d → ℤ := Λ'.2.choose
    have hv : v ∈ Λ'.1 ∩ Λ := Λ'.2.choose_spec
    ⟨⟨v, (Finset.mem_inter.mp hv).2⟩,
      ⟨Λ'.1.image (· + (-v)), Finset.mem_image.mpr
        ⟨v, (Finset.mem_inter.mp hv).1, add_neg_cancel v⟩⟩⟩
  have hφ_inj : Function.Injective φ := by
    intro Λ₁ Λ₂ heq
    have hv_eq : Λ₁.2.choose = Λ₂.2.choose :=
      congrArg (fun p : Λ × ZeroFinset d ↦ p.1.1) heq
    have hset_eq : Λ₁.1.image (· + (-Λ₁.2.choose)) = Λ₂.1.image (· + (-Λ₂.2.choose)) :=
      congrArg (fun p : Λ × ZeroFinset d ↦ p.2.1) heq
    rw [hv_eq] at hset_eq
    apply Subtype.ext
    ext u
    have hiff : u + (-Λ₂.2.choose) ∈ Λ₁.1.image (· + (-Λ₂.2.choose)) ↔
        u + (-Λ₂.2.choose) ∈ Λ₂.1.image (· + (-Λ₂.2.choose)) := by rw [hset_eq]
    simpa [Finset.mem_image] using hiff
  have hnorm_eq : ∀ Λ' : InterFinset d Λ,
      interactionSupNorm Φ Λ'.1 = interactionSupNorm Φ (φ Λ').2.1 := fun Λ' ↦
    (interactionSupNorm_image_add Φ Λ'.1 (-Λ'.2.choose)).symm
  exact ((summable_prod_zeroFinset hΦ Λ).comp_injective hφ_inj).congr fun Λ' ↦ (hnorm_eq Λ').symm

private lemma tsum_interFinset_le_card_mul_normS {Φ : ZdInteraction A d} (hΦ : IsInSpaceS Φ)
    (Λ : Finset (Fin d → ℤ)) :
    (∑' Λ' : InterFinset d Λ, interactionSupNorm Φ Λ'.1) ≤ (Λ.card : ℝ) * normS Φ := by
  classical
  let φ : InterFinset d Λ → Λ × ZeroFinset d := fun Λ' ↦
    let v : Fin d → ℤ := Λ'.2.choose
    have hv : v ∈ Λ'.1 ∩ Λ := Λ'.2.choose_spec
    ⟨⟨v, (Finset.mem_inter.mp hv).2⟩,
      ⟨Λ'.1.image (· + (-v)), Finset.mem_image.mpr
        ⟨v, (Finset.mem_inter.mp hv).1, add_neg_cancel v⟩⟩⟩
  have hφ_inj : Function.Injective φ := by
    intro Λ₁ Λ₂ heq
    have hv_eq : Λ₁.2.choose = Λ₂.2.choose :=
      congrArg (fun p : Λ × ZeroFinset d ↦ p.1.1) heq
    have hset_eq : Λ₁.1.image (· + (-Λ₁.2.choose)) = Λ₂.1.image (· + (-Λ₂.2.choose)) :=
      congrArg (fun p : Λ × ZeroFinset d ↦ p.2.1) heq
    rw [hv_eq] at hset_eq
    apply Subtype.ext
    ext u
    have hiff : u + (-Λ₂.2.choose) ∈ Λ₁.1.image (· + (-Λ₂.2.choose)) ↔
        u + (-Λ₂.2.choose) ∈ Λ₂.1.image (· + (-Λ₂.2.choose)) := by rw [hset_eq]
    simpa [Finset.mem_image] using hiff
  have hsum_prod : Summable fun p : Λ × ZeroFinset d ↦ interactionSupNorm Φ p.2.1 :=
    summable_prod_zeroFinset hΦ Λ
  calc
    ∑' Λ' : InterFinset d Λ, interactionSupNorm Φ Λ'.1
        = ∑' Λ' : InterFinset d Λ, interactionSupNorm Φ (φ Λ').2.1 := by
          congr 1; ext Λ'
          exact (interactionSupNorm_image_add Φ Λ'.1 (-Λ'.2.choose)).symm
    _ ≤ ∑' p : Λ × ZeroFinset d, interactionSupNorm Φ p.2.1 :=
      tsum_comp_le_tsum_of_inj hsum_prod (fun p ↦ interactionSupNorm_nonneg Φ p.2.1) hφ_inj
    _ = ∑ v : Λ, ∑' Λ₀ : ZeroFinset d, interactionSupNorm Φ Λ₀.1 := by
      rw [hsum_prod.tsum_prod, tsum_fintype]
    _ = (Λ.card : ℝ) * normS Φ := by
      simp [normS_def]

/-- Uniform Hamiltonian energy bound `|U^Φ_Λ(x|y)| ≤ |Λ| * ‖Φ‖_𝒮` for `Φ ∈ 𝒮`. -/
lemma abs_gibbsEnergy_le {Φ : ZdInteraction A d} (hΦ : IsInSpaceS Φ)
    (Λ : Finset (Fin d → ℤ)) (x : Λ → A) (y : (Fin d → ℤ) → A) :
    |gibbsEnergy Φ Λ x y| ≤ (Λ.card : ℝ) * normS Φ := by
  have hsum := summable_interFinset_of_isInSpaceS hΦ Λ
  have hpt : ∀ Λ' : InterFinset d Λ,
      |Φ.eval Λ'.1 (spliceConfig Λ x y)| ≤ interactionSupNorm Φ Λ'.1 := fun Λ' ↦
    abs_eval_le_interactionSupNorm Φ Λ'.1 _
  have habs_sum : Summable fun Λ' : InterFinset d Λ ↦
      |Φ.eval Λ'.1 (spliceConfig Λ x y)| :=
    Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) hpt hsum
  have hnorm_le : |∑' Λ' : InterFinset d Λ, Φ.eval Λ'.1 (spliceConfig Λ x y)| ≤
      ∑' Λ' : InterFinset d Λ, |Φ.eval Λ'.1 (spliceConfig Λ x y)| := by
    have := norm_tsum_le_tsum_norm (f := fun Λ' : InterFinset d Λ ↦
      Φ.eval Λ'.1 (spliceConfig Λ x y)) (by simpa [Real.norm_eq_abs] using habs_sum)
    simpa [Real.norm_eq_abs] using this
  calc
    |gibbsEnergy Φ Λ x y|
        = |∑' Λ' : InterFinset d Λ, Φ.eval Λ'.1 (spliceConfig Λ x y)| := by rw [gibbsEnergy_def]
    _ ≤ ∑' Λ' : InterFinset d Λ, |Φ.eval Λ'.1 (spliceConfig Λ x y)| := hnorm_le
    _ ≤ ∑' Λ' : InterFinset d Λ, interactionSupNorm Φ Λ'.1 := habs_sum.tsum_le_tsum hpt hsum
    _ ≤ (Λ.card : ℝ) * normS Φ := tsum_interFinset_le_card_mul_normS hΦ Λ

/-- Continuity of `y ↦ gibbsEnergy Φ Λ w y` for `Φ ∈ 𝒮`. -/
private lemma continuous_gibbsEnergy [TopologicalSpace A] [DiscreteTopology A]
    {Φ : ZdInteraction A d} (hΦ : IsInSpaceS Φ)
    (Λ : Finset (Fin d → ℤ)) (w : Λ → A) :
    Continuous (fun y ↦ gibbsEnergy Φ Λ w y) := by
  have hsplice : Continuous (fun y ↦ spliceConfig Λ w y) := by
    rw [continuous_pi_iff]
    intro v
    by_cases hv : v ∈ Λ
    · simpa [spliceConfig_def, hv] using continuous_const
    · simpa [spliceConfig_def, hv] using continuous_apply v
  have hcont : Continuous (fun y ↦ ∑' Λ' : InterFinset d Λ, Φ.eval Λ'.1 (spliceConfig Λ w y)) := by
    refine continuous_tsum (f := fun (Λ' : InterFinset d Λ) y ↦ Φ.eval Λ'.1 (spliceConfig Λ w y))
      (fun Λ' ↦ (continuous_eval_interaction Φ Λ'.1).comp hsplice)
      (summable_interFinset_of_isInSpaceS hΦ Λ) fun Λ' y ↦ ?_
    rw [Real.norm_eq_abs]
    exact abs_eval_le_interactionSupNorm Φ Λ'.1 _
  simpa only [← gibbsEnergy_def] using hcont

end GibbsSupport

section GibbsFintype

variable {A : Type*} [Fintype A] [Nonempty A] {d : ℕ}

/-- Uniform positive lower bound on the Gibbsian specification kernel `γ^Φ_Λ(x|y)` for `Φ ∈ 𝒮`. -/
lemma gibbsKernel_ge {Φ : ZdInteraction A d} (hΦ : IsInSpaceS Φ)
    (Λ : Finset (Fin d → ℤ)) (x : Λ → A) (y : (Fin d → ℤ) → A) :
    ((Fintype.card A : ℝ)⁻¹ * Real.exp (-2 * normS Φ)) ^ Λ.card ≤ gibbsKernel Φ Λ x y := by
  have hU_lb : -((Λ.card : ℝ) * normS Φ) ≤ gibbsEnergy Φ Λ x y :=
    (abs_le.mp (abs_gibbsEnergy_le hΦ Λ x y)).1
  have hZ_ub : gibbsPartitionFn Φ Λ y ≤
      (Fintype.card A : ℝ) ^ Λ.card * Real.exp ((Λ.card : ℝ) * normS Φ) := by
    rw [gibbsPartitionFn_def]
    calc
      ∑ w : Λ → A, Real.exp (gibbsEnergy Φ Λ w y)
          ≤ ∑ _w : Λ → A, Real.exp ((Λ.card : ℝ) * normS Φ) :=
        Finset.sum_le_sum fun w _ ↦
          Real.exp_le_exp.mpr (abs_le.mp (abs_gibbsEnergy_le hΦ Λ w y)).2
      _ = (Fintype.card A : ℝ) ^ Λ.card * Real.exp ((Λ.card : ℝ) * normS Φ) := by
        simp
  have hZ_pos : 0 < gibbsPartitionFn Φ Λ y := by
    rw [gibbsPartitionFn_def]
    exact Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty
  have hcard_pos : (0 : ℝ) < (Fintype.card A : ℝ) ^ Λ.card := by positivity
  rw [gibbsKernel_def, le_div_iff₀ hZ_pos]
  calc
    ((Fintype.card A : ℝ)⁻¹ * Real.exp (-2 * normS Φ)) ^ Λ.card * gibbsPartitionFn Φ Λ y
        ≤ ((Fintype.card A : ℝ)⁻¹ * Real.exp (-2 * normS Φ)) ^ Λ.card *
            ((Fintype.card A : ℝ) ^ Λ.card * Real.exp ((Λ.card : ℝ) * normS Φ)) :=
      mul_le_mul_of_nonneg_left hZ_ub (by positivity)
    _ = Real.exp (-((Λ.card : ℝ) * normS Φ)) := by
      rw [mul_pow, inv_pow, ← Real.exp_nat_mul]
      have hcancel : ((Fintype.card A : ℝ) ^ Λ.card)⁻¹ * (Fintype.card A : ℝ) ^ Λ.card = 1 :=
        inv_mul_cancel₀ hcard_pos.ne'
      calc
        ((Fintype.card A : ℝ) ^ Λ.card)⁻¹ * Real.exp (↑Λ.card * (-2 * normS Φ)) *
            ((Fintype.card A : ℝ) ^ Λ.card * Real.exp (↑Λ.card * normS Φ))
            = (((Fintype.card A : ℝ) ^ Λ.card)⁻¹ * (Fintype.card A : ℝ) ^ Λ.card) *
              (Real.exp (↑Λ.card * (-2 * normS Φ)) * Real.exp (↑Λ.card * normS Φ)) := by ring
        _ = Real.exp (-((Λ.card : ℝ) * normS Φ)) := by
          rw [hcancel, one_mul, ← Real.exp_add]; congr 1; ring
    _ ≤ Real.exp (gibbsEnergy Φ Λ x y) := Real.exp_le_exp.mpr hU_lb

variable [TopologicalSpace A] [DiscreteTopology A]

private lemma continuous_gibbsKernel {Φ : ZdInteraction A d} (hΦ : IsInSpaceS Φ)
    (Λ : Finset (Fin d → ℤ)) (w : Λ → A) :
    Continuous (fun y ↦ gibbsKernel Φ Λ w y) := by
  have hnum : Continuous (fun y ↦ Real.exp (gibbsEnergy Φ Λ w y)) :=
    Real.continuous_exp.comp (continuous_gibbsEnergy hΦ Λ w)
  have hden : Continuous (fun y ↦ gibbsPartitionFn Φ Λ y) := by
    have hsum : Continuous (fun y ↦ ∑ u : Λ → A, Real.exp (gibbsEnergy Φ Λ u y)) := by
      have : ∀ u : Λ → A, Continuous (fun y ↦ Real.exp (gibbsEnergy Φ Λ u y)) := fun u ↦
        Real.continuous_exp.comp (continuous_gibbsEnergy hΦ Λ u)
      fun_prop
    simpa only [← gibbsPartitionFn_def] using hsum
  have hdiv : Continuous (fun y ↦ Real.exp (gibbsEnergy Φ Λ w y) / gibbsPartitionFn Φ Λ y) := by
    refine hnum.div hden fun y ↦ ?_
    rw [gibbsPartitionFn_def]
    exact (Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty).ne'
  simpa only [← gibbsKernel_def] using hdiv

variable [MeasurableSpace A] [BorelSpace A]

/-- Cylinder lower bound for a Gibbs state on any finite subset `Λ ⊆ ℤ^d`. -/
lemma gibbsState_boxCylinder_ge {Φ : ZdInteraction A d} (hΦ : IsInSpaceS Φ)
    {μ : Measure ((Fin d → ℤ) → A)} (hμ : IsGibbsState Φ μ)
    (Λ : Finset (Fin d → ℤ)) (w : Λ → A) :
    ((Fintype.card A : ℝ)⁻¹ * Real.exp (-2 * normS Φ)) ^ Λ.card ≤
      μ.real (boxCylinder Λ w) := by
  obtain ⟨hprob, hdlr_all⟩ := isGibbsState_iff.mp hμ
  have hdlr := hdlr_all Λ (boxCylinder Λ w) (measurableSet_boxCylinder Λ w)
  have hsum_eq : ∀ y : (Fin d → ℤ) → A,
      (∑ u : Λ → A, gibbsKernel Φ Λ u y *
        (boxCylinder Λ w).indicator (fun _ ↦ (1 : ℝ)) (spliceConfig Λ u y)) =
      gibbsKernel Φ Λ w y := fun y ↦ by
    rw [Finset.sum_eq_single w]
    · have hmem : spliceConfig Λ w y ∈ boxCylinder Λ w :=
        mem_boxCylinder.mpr fun v ↦ spliceConfig_mem v.2
      simp [Set.indicator_of_mem hmem]
    · intro u _ huw
      have hnot : spliceConfig Λ u y ∉ boxCylinder Λ w := fun hmem ↦ huw <| funext fun v ↦ by
        have := mem_boxCylinder.mp hmem v
        rwa [spliceConfig_mem v.2] at this
      simp [Set.indicator_of_notMem hnot]
    · intro h; exact absurd (Finset.mem_univ w) h
  rw [hdlr]
  simp_rw [hsum_eq]
  have hint : Integrable (fun y ↦ gibbsKernel Φ Λ w y) μ :=
    integrable_of_continuous_zd (continuous_gibbsKernel hΦ Λ w) μ
  calc
    ((Fintype.card A : ℝ)⁻¹ * Real.exp (-2 * normS Φ)) ^ Λ.card
        = ∫ _y, ((Fintype.card A : ℝ)⁻¹ * Real.exp (-2 * normS Φ)) ^ Λ.card ∂μ := by
          simp
    _ ≤ ∫ y, gibbsKernel Φ Λ w y ∂μ :=
      integral_mono (integrable_const _) hint (fun y ↦ gibbsKernel_ge hΦ Λ w y)

/-- Proposition 6.4 (`lbGm`): if `Φ ∈ 𝒮` and `μ` is a Gibbs state for `Φ`, then there exists
`ρ ∈ (0, 1)` such that `μ(C_n(x)) ≥ ρ ^ |Λ_n|` for all `x ∈ A^(ℤ^d)` and `n ≥ 1`. -/
theorem gibbsState_cylinder_lower_bound {Φ : ZdInteraction A d} (hΦ : IsInSpaceS Φ)
    {μ : Measure ((Fin d → ℤ) → A)} (hμ : IsGibbsState Φ μ) :
    ∃ ρ ∈ Set.Ioo (0 : ℝ) 1, ∀ (x : (Fin d → ℤ) → A) (n : ℕ), 1 ≤ n →
      ρ ^ (statBox d n).card ≤ μ.real (boxCylinder (statBox d n) (fun v ↦ x v.1)) := by
  let ρ₀ : ℝ := (Fintype.card A : ℝ)⁻¹ * Real.exp (-2 * normS Φ)
  let ρ : ℝ := min (1 / 2) ρ₀
  have hρ₀_pos : 0 < ρ₀ := by positivity
  refine ⟨ρ, ⟨lt_min (by norm_num) hρ₀_pos, lt_of_le_of_lt (min_le_left _ _) (by norm_num)⟩,
    fun x n _ ↦ ?_⟩
  have hpow : ρ ^ (statBox d n).card ≤ ρ₀ ^ (statBox d n).card :=
    pow_le_pow_left₀ (lt_min (by norm_num) hρ₀_pos).le (min_le_right _ _) _
  exact hpow.trans (gibbsState_boxCylinder_ge hΦ hμ (statBox d n) (fun v ↦ x v.1))

/-- Every Gibbs state for an absolutely summable interaction `Φ ∈ 𝒮` has full support. -/
theorem hasFullSupport_of_isGibbsState {Φ : ZdInteraction A d} (hΦ : IsInSpaceS Φ)
    {μ : Measure ((Fin d → ℤ) → A)} (hμ : IsGibbsState Φ μ) :
    HasFullSupport μ := by
  have hprob : IsProbabilityMeasure μ := (isGibbsState_iff.mp hμ).1
  rw [hasFullSupport_iff]
  intro Λ w
  have hlb := gibbsState_boxCylinder_ge hΦ hμ Λ w
  have hpos : (0 : ℝ) < μ.real (boxCylinder Λ w) :=
    lt_of_lt_of_le (by positivity) hlb
  exact (ENNReal.toReal_pos_iff.mp hpos).1

end GibbsFintype

end Papers.arxiv_2504_20881

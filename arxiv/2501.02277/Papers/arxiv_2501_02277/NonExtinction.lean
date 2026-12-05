module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kosto V. Mitov, Nikolay M. Yanev, "On a
   class of critical Markov branching processes with non-homogeneous Poisson immigration",
   arXiv:2501.02277, https://arxiv.org/abs/2501.02277v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_02277.BranchingAsymptotics
public import Papers.arxiv_2501_02277.PoissonImmigration

import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Probability of Non-Visiting the State Zero

This module formalizes Section 4 of Kosto V. Mitov and Nikolay M. Yanev,
*On a class of critical Markov branching processes with non-homogeneous Poisson immigration*
(`arXiv:2501.02277`), establishing the exact non-extinction probability formula and its asymptotic
limits as $t \to \infty$:

- Almost-everywhere measurability of an MBPNPI process $Y(t)$ (`mbpnpiProcess_aemeasurable`).
- Exact zero-state and non-extinction probabilities:
  $\mathbf{P}\{Y(t) = 0\} = \Phi(t; 0)$ (`prob_zero_eq`) and
  $\mathbf{P}\{Y(t) > 0\} = 1 - \Phi(t; 0) = 1 - \exp(-I(t; 0))$
  (`prob_pos_eq`, `prob_pos_eq_one_sub_exp`).
- Asymptotic behavior of the exponent integral $I(t; 0) = \int_0^t r(t - u) q(u)\,\mathrm{d}u$ in
  both regimes for the cumulative survival tail $Q(t) = \int_0^t q(u)\,\mathrm{d}u$:
  - When $Q(t) \to \infty$, $I(t; 0) \sim \rho Q(t)$ and $I(t; 0) \to \infty$
    (`isEquivalent_mbpnpiExponentI_zero_cumSurvivalTailQ`,
    `tendsto_mbpnpiExponentI_zero_atTop_of_tendsto`).
  - When $Q = \int_0^\infty q(u)\,\mathrm{d}u < \infty$, $I(t; 0) \to \rho Q$ with $Q > 0$
    (`tendsto_mbpnpiExponentI_zero_atTop_of_integrableOn`,
    `integral_zeroSurvivalTailQ_pos_of_integrableOn`).
- Asymptotic limits: $\mathbf{P}\{Y(t) > 0\} \to 1$ when $Q(t) \to \infty$
  (`tendsto_prob_pos_one_of_tendsto_cumSurvivalTailQ`), and
  $\mathbf{P}\{Y(t) > 0\} \to 1 - e^{-\rho Q} > 0$ when $Q < \infty$
  (`tendsto_prob_pos_of_integrableOn_zeroSurvivalTailQ`,
  `eventually_prob_pos_pos_of_integrableOn`).

All results are proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2501_02277.mbpnpiProcess_aemeasurable`: a.e.-measurability of $Y(t)$.
- `Papers.arxiv_2501_02277.prob_zero_eq`, `Papers.arxiv_2501_02277.prob_pos_eq`,
  `Papers.arxiv_2501_02277.prob_pos_eq_one_sub_exp`: exact formulas.
- `Papers.arxiv_2501_02277.isEquivalent_mbpnpiExponentI_zero_cumSurvivalTailQ`,
  `Papers.arxiv_2501_02277.tendsto_mbpnpiExponentI_zero_atTop_of_tendsto`,
  `Papers.arxiv_2501_02277.tendsto_mbpnpiExponentI_zero_atTop_of_integrableOn`: exponent
  asymptotics for $I(t; 0)$.
- `Papers.arxiv_2501_02277.tendsto_prob_pos_one_of_tendsto_cumSurvivalTailQ`,
  `Papers.arxiv_2501_02277.tendsto_prob_pos_of_integrableOn_zeroSurvivalTailQ`,
  `Papers.arxiv_2501_02277.eventually_prob_pos_pos_of_integrableOn`: non-extinction limits.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2501.02277`, Section 4):
- `\label{yanev1}`: `prob_zero_eq`, `prob_pos_eq`, `prob_pos_eq_one_sub_exp`.
- `\label{thm-2-5}` (Theorem 4.1 in Section 4, cited as "Theorem 3.1" in Section 5 proof text):
  `tendsto_prob_pos_one_of_tendsto_cumSurvivalTailQ`,
  `tendsto_prob_pos_of_integrableOn_zeroSurvivalTailQ`, `eventually_prob_pos_pos_of_integrableOn`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology Asymptotics

namespace Papers.arxiv_2501_02277

/-! ### 1. Measurability and Exact Non-Extinction Probability -/

/-- At every time $t \ge 0$, an MBPNPI process $Y(t)$ is almost-everywhere measurable with respect
to the underlying probability measure $P$. -/
theorem mbpnpiProcess_aemeasurable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {μ : ℝ} {ν_ξ ν_I : Measure ℕ} {r : ℝ → ℝ} {Y : ℝ → Ω → ℕ}
    (hY : MBPNPIProcess P μ ν_ξ ν_I r Y) {t : ℝ} (ht : 0 ≤ t) :
    AEMeasurable (Y t) P :=
  (hY.measurable ht).aemeasurable

/-- Exact probability of occupying state zero:
$\mathbf{P}\{Y(t) = 0\} = \Phi(t; 0)$ for all $t \ge 0$. -/
theorem prob_zero_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {μ γ α ρ : ℝ} {ν_ξ ν_I : Measure ℕ} {L l r : ℝ → ℝ}
    {Y : ℝ → Ω → ℕ} (hμ : 0 < μ) (hoff : IsCriticalInfiniteVarOffspring ν_ξ γ L)
    (himm : IsInfiniteMeanImmigrant ν_I α l) (hrate : IsAsymptoticPoissonRate r ρ)
    (hY : MBPNPIProcess P μ ν_ξ ν_I r Y) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | Y t ω = 0} = mbpnpiPgf μ ν_ξ ν_I r t 0 := by
  have hmeas := mbpnpiProcess_aemeasurable hY ht
  let N := hmeas.mk (Y t)
  have hN_meas : Measurable N := hmeas.measurable_mk
  have hae : Y t =ᵐ[P] N := hmeas.ae_eq_mk
  have hset_ae : ({ω | Y t ω = 0} : Set Ω) =ᵐ[P] N ⁻¹' {0} :=
    hae.mono fun ω hω ↦ by simp [hω]
  rw [measureReal_congr hset_ae, Measure.real_def,
    ← Measure.map_apply hN_meas (measurableSet_singleton 0), ← Measure.real_def,
    ← TauCeti.Probability.pgf_zero (P.map N),
    TauCeti.Probability.pgf_map hN_meas.aemeasurable 0,
    ← TauCeti.Probability.pgf_congr_ae hae]
  exact hY.pgf_eq hμ hoff himm hrate ht ⟨le_rfl, zero_le_one⟩

/-- Exact probability of non-visiting state zero:
$\mathbf{P}\{Y(t) > 0\} = 1 - \Phi(t; 0)$ for all $t \ge 0$. -/
theorem prob_pos_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {μ γ α ρ : ℝ} {ν_ξ ν_I : Measure ℕ} {L l r : ℝ → ℝ}
    {Y : ℝ → Ω → ℕ} (hμ : 0 < μ) (hoff : IsCriticalInfiniteVarOffspring ν_ξ γ L)
    (himm : IsInfiniteMeanImmigrant ν_I α l) (hrate : IsAsymptoticPoissonRate r ρ)
    (hY : MBPNPIProcess P μ ν_ξ ν_I r Y) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | 0 < Y t ω} = 1 - mbpnpiPgf μ ν_ξ ν_I r t 0 := by
  have hmeas := mbpnpiProcess_aemeasurable hY ht
  let N := hmeas.mk (Y t)
  have hN_meas : Measurable N := hmeas.measurable_mk
  have hae : Y t =ᵐ[P] N := hmeas.ae_eq_mk
  have hset_ae : ({ω | 0 < Y t ω} : Set Ω) =ᵐ[P] (N ⁻¹' {0})ᶜ :=
    hae.mono fun ω hω ↦ by simp [hω, Nat.pos_iff_ne_zero]
  have hzero_ae : ({ω | Y t ω = 0} : Set Ω) =ᵐ[P] N ⁻¹' {0} :=
    hae.mono fun ω hω ↦ by simp [hω]
  rw [measureReal_congr hset_ae, measureReal_compl (hN_meas (measurableSet_singleton 0)),
    probReal_univ, ← measureReal_congr hzero_ae, prob_zero_eq hμ hoff himm hrate hY ht]

/-- Exponential representation of the non-extinction probability:
$\mathbf{P}\{Y(t) > 0\} = 1 - \exp(-I(t; 0))$ for all $t \ge 0$. -/
theorem prob_pos_eq_one_sub_exp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {μ γ α ρ : ℝ} {ν_ξ ν_I : Measure ℕ} {L l r : ℝ → ℝ}
    {Y : ℝ → Ω → ℕ} (hμ : 0 < μ) (hoff : IsCriticalInfiniteVarOffspring ν_ξ γ L)
    (himm : IsInfiniteMeanImmigrant ν_I α l) (hrate : IsAsymptoticPoissonRate r ρ)
    (hY : MBPNPIProcess P μ ν_ξ ν_I r Y) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | 0 < Y t ω} = 1 - Real.exp (-mbpnpiExponentI μ ν_ξ ν_I r t 0) := by
  rw [prob_pos_eq hμ hoff himm hrate hY ht, mbpnpiPgf_def]

/-! ### 2. Asymptotics of the Exponent Integral $I(t; 0)$ -/

/-- Strict positivity $q(t) > 0$ of the zero-argument survival tail for all $t \ge 0$. -/
theorem zeroSurvivalTailQ_pos {μ : ℝ} (hμ : 0 < μ)
    {ν_ξ ν_I : Measure ℕ} {γ α : ℝ} {L l : ℝ → ℝ}
    (hoff : IsCriticalInfiniteVarOffspring ν_ξ γ L)
    (himm : IsInfiniteMeanImmigrant ν_I α l) {t : ℝ} (ht : 0 ≤ t) :
    0 < zeroSurvivalTailQ μ ν_ξ ν_I t := by
  rw [zeroSurvivalTailQ_eq_inv_immigScalePsi hμ hoff himm ht, one_div_pos]
  exact immigScalePsi_pos himm (one_le_invScaleW hoff (mul_nonneg hμ.le ht))

private lemma intervalIntegrable_rate_of_nonneg {r : ℝ → ℝ}
    (hloc : LocallyIntegrableOn r (Ici 0) volume) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    IntervalIntegrable r volume a b := by
  have hint {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) : IntegrableOn r (Ioc x y) volume :=
    ((hloc.mono_set (fun z hz ↦ hx.trans hz.1 : Icc x y ⊆ Ici 0)).integrableOn_isCompact
      isCompact_Icc).mono_set Ioc_subset_Icc_self
  by_cases hab : a ≤ b
  · exact ⟨hint ha hab, by simp [Ioc_eq_empty_of_le hab]⟩
  · exact ⟨by simp [Ioc_eq_empty_of_le (le_of_not_ge hab)], hint hb (le_of_not_ge hab)⟩

private lemma intervalIntegrable_rate_mul_zeroSurvivalTailQ_sub {μ : ℝ} (hμ : 0 < μ)
    {ν_ξ ν_I : Measure ℕ} [IsProbabilityMeasure ν_I] {γ : ℝ} {L : ℝ → ℝ} {r : ℝ → ℝ}
    (hoff : IsCriticalInfiniteVarOffspring ν_ξ γ L)
    (hloc : LocallyIntegrableOn r (Ici 0) volume)
    {t a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hbt : b ≤ t) :
    IntervalIntegrable (fun u ↦ r u * zeroSurvivalTailQ μ ν_ξ ν_I (t - u)) volume a b := by
  have hcont : ContinuousOn (fun u ↦ zeroSurvivalTailQ μ ν_ξ ν_I (t - u)) (Icc a b) :=
    (continuousOn_survivalTailQ_left hμ hoff le_rfl zero_le_one).comp
      (continuousOn_const.sub continuousOn_id) fun _ hu ↦ sub_nonneg.mpr (hu.2.trans hbt)
  have hb : IntegrableOn (fun u ↦ zeroSurvivalTailQ μ ν_ξ ν_I (t - u) * r u)
      (Ioc a b) volume := by
    refine (intervalIntegrable_rate_of_nonneg hloc ha (ha.trans hab)).1.bdd_mul (c := 1)
      ((hcont.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)
      (ae_restrict_of_forall_mem measurableSet_Ioc fun u hu ↦ ?_)
    have htu : 0 ≤ t - u := sub_nonneg.mpr (hu.2.trans hbt)
    rw [Real.norm_eq_abs, zeroSurvivalTailQ_def,
      abs_of_nonneg (survivalTailQ_nonneg hμ hoff htu le_rfl zero_le_one)]
    exact survivalTailQ_le_one hμ hoff htu le_rfl zero_le_one
  exact IntervalIntegrable.congr_ae ⟨hb, by simp [Ioc_eq_empty_of_le hab]⟩
    (Filter.Eventually.of_forall fun _ ↦ mul_comm _ _)

private lemma mbpnpiExponentI_zero_bounds {μ : ℝ} (hμ : 0 < μ)
    {ν_ξ ν_I : Measure ℕ} {γ α : ℝ} {L l r : ℝ → ℝ}
    (hoff : IsCriticalInfiniteVarOffspring ν_ξ γ L)
    (himm : IsInfiniteMeanImmigrant ν_I α l)
    (hloc : LocallyIntegrableOn r (Ici 0) volume)
    (hr_nonneg : ∀ t ≥ (0 : ℝ), 0 ≤ r t)
    {T t c₁ c₂ : ℝ} (hT : 0 ≤ T) (hTt : T ≤ t)
    (hr_bounds : ∀ u ≥ T, c₁ ≤ r u ∧ r u ≤ c₂) :
    c₁ * cumSurvivalTailQ μ ν_ξ ν_I (t - T) ≤ mbpnpiExponentI μ ν_ξ ν_I r t 0 ∧
      mbpnpiExponentI μ ν_ξ ν_I r t 0 ≤
        zeroSurvivalTailQ μ ν_ξ ν_I (t - T) * (∫ u in (0 : ℝ)..T, r u) +
          c₂ * cumSurvivalTailQ μ ν_ξ ν_I (t - T) := by
  have : IsProbabilityMeasure ν_I := himm.1
  have hint1 :=
    intervalIntegrable_rate_mul_zeroSurvivalTailQ_sub (ν_I := ν_I) hμ hoff hloc le_rfl hT hTt
  have hint2 :=
    intervalIntegrable_rate_mul_zeroSurvivalTailQ_sub (ν_I := ν_I) hμ hoff hloc hT hTt le_rfl
  have hsplit : mbpnpiExponentI μ ν_ξ ν_I r t 0 =
      (∫ u in (0 : ℝ)..T, r u * zeroSurvivalTailQ μ ν_ξ ν_I (t - u)) +
        (∫ u in T..t, r u * zeroSurvivalTailQ μ ν_ξ ν_I (t - u)) := by
    rw [mbpnpiExponentI_eq_integral_sub]
    exact (intervalIntegral.integral_add_adjacent_intervals hint1 hint2).symm
  have hq_anti : AntitoneOn (zeroSurvivalTailQ μ ν_ξ ν_I) (Ici 0) :=
    antitoneOn_survivalTailQ_left hμ hoff le_rfl zero_le_one
  have hI1_nonneg : 0 ≤ ∫ u in (0 : ℝ)..T, r u * zeroSurvivalTailQ μ ν_ξ ν_I (t - u) :=
    intervalIntegral.integral_nonneg hT fun u hu ↦
      mul_nonneg (hr_nonneg u hu.1)
        (survivalTailQ_nonneg (ν_I := ν_I) hμ hoff (sub_nonneg.mpr (hu.2.trans hTt))
          le_rfl zero_le_one)
  have hI1_le : ∫ u in (0 : ℝ)..T, r u * zeroSurvivalTailQ μ ν_ξ ν_I (t - u) ≤
      zeroSurvivalTailQ μ ν_ξ ν_I (t - T) * (∫ u in (0 : ℝ)..T, r u) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hT hint1
      ((intervalIntegrable_rate_of_nonneg hloc le_rfl hT).const_mul _) fun u hu ↦ ?_
    have hq_le : zeroSurvivalTailQ μ ν_ξ ν_I (t - u) ≤ zeroSurvivalTailQ μ ν_ξ ν_I (t - T) :=
      hq_anti (sub_nonneg.mpr hTt) (sub_nonneg.mpr (hu.2.trans hTt)) (by linarith [hu.2])
    nlinarith [hr_nonneg u hu.1]
  have hint_q : IntervalIntegrable (fun u ↦ zeroSurvivalTailQ μ ν_ξ ν_I (t - u)) volume T t :=
    ((continuousOn_survivalTailQ_left hμ hoff le_rfl zero_le_one).comp
      (continuousOn_const.sub continuousOn_id)
      (fun u hu ↦ sub_nonneg.mpr hu.2 : MapsTo (fun u ↦ t - u) (Icc T t) (Ici 0))
    ).intervalIntegrable_of_Icc hTt
  have hq_sub_eq : ∫ u in T..t, zeroSurvivalTailQ μ ν_ξ ν_I (t - u) =
      cumSurvivalTailQ μ ν_ξ ν_I (t - T) := by
    have h := intervalIntegral.integral_comp_sub_left
      (fun v ↦ zeroSurvivalTailQ μ ν_ξ ν_I v) t (a := T) (b := t)
    rw [sub_self] at h
    rw [cumSurvivalTailQ_def]
    exact h
  have hI2_ge : c₁ * cumSurvivalTailQ μ ν_ξ ν_I (t - T) ≤
      ∫ u in T..t, r u * zeroSurvivalTailQ μ ν_ξ ν_I (t - u) := by
    rw [← hq_sub_eq, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hTt (hint_q.const_mul c₁) hint2 fun u hu ↦ ?_
    have hq0 := survivalTailQ_nonneg (ν_I := ν_I) hμ hoff (sub_nonneg.mpr hu.2) le_rfl zero_le_one
    exact mul_le_mul_of_nonneg_right (hr_bounds u hu.1).1 hq0
  have hI2_le : ∫ u in T..t, r u * zeroSurvivalTailQ μ ν_ξ ν_I (t - u) ≤
      c₂ * cumSurvivalTailQ μ ν_ξ ν_I (t - T) := by
    rw [← hq_sub_eq, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hTt hint2 (hint_q.const_mul c₂) fun u hu ↦ ?_
    have hq0 := survivalTailQ_nonneg (ν_I := ν_I) hμ hoff (sub_nonneg.mpr hu.2) le_rfl zero_le_one
    exact mul_le_mul_of_nonneg_right (hr_bounds u hu.1).2 hq0
  exact ⟨by linarith, by linarith⟩

private lemma cumSurvivalTailQ_sub_bounds {μ : ℝ} (hμ : 0 < μ)
    {ν_ξ ν_I : Measure ℕ} [IsProbabilityMeasure ν_I] {γ : ℝ} {L : ℝ → ℝ}
    (hoff : IsCriticalInfiniteVarOffspring ν_ξ γ L) {T t : ℝ} (hT : 0 ≤ T) (hTt : T ≤ t) :
    cumSurvivalTailQ μ ν_ξ ν_I t - T ≤ cumSurvivalTailQ μ ν_ξ ν_I (t - T) ∧
      cumSurvivalTailQ μ ν_ξ ν_I (t - T) ≤ cumSurvivalTailQ μ ν_ξ ν_I t := by
  have htT : 0 ≤ t - T := sub_nonneg.mpr hTt
  have ht : 0 ≤ t := hT.trans hTt
  have h1 := intervalIntegrable_zeroSurvivalTailQ (ν_I := ν_I) hμ hoff le_rfl htT
  have h2 := intervalIntegrable_zeroSurvivalTailQ (ν_I := ν_I) hμ hoff htT ht
  have hadd : cumSurvivalTailQ μ ν_ξ ν_I (t - T) +
      (∫ u in (t - T)..t, zeroSurvivalTailQ μ ν_ξ ν_I u) = cumSurvivalTailQ μ ν_ξ ν_I t :=
    intervalIntegral.integral_add_adjacent_intervals h1 h2
  have hge0 : 0 ≤ ∫ u in (t - T)..t, zeroSurvivalTailQ μ ν_ξ ν_I u :=
    intervalIntegral.integral_nonneg (by linarith) fun u hu ↦
      survivalTailQ_nonneg (ν_I := ν_I) hμ hoff (htT.trans hu.1) le_rfl zero_le_one
  have hleT : (∫ u in (t - T)..t, zeroSurvivalTailQ μ ν_ξ ν_I u) ≤ T := by
    have hmono := intervalIntegral.integral_mono_on (by linarith : t - T ≤ t) h2
      intervalIntegrable_const fun u hu ↦
      survivalTailQ_le_one hμ hoff (htT.trans hu.1) le_rfl zero_le_one
    simpa [sub_sub_cancel] using hmono
  exact ⟨by linarith, by linarith⟩

/-- Asymptotic equivalence $I(t; 0) \sim \rho Q(t)$ as $t \to \infty$ when $Q(t) \to \infty$. -/
theorem isEquivalent_mbpnpiExponentI_zero_cumSurvivalTailQ {μ γ α ρ : ℝ}
    {ν_ξ ν_I : Measure ℕ} {L l r : ℝ → ℝ}
    (hμ : 0 < μ) (hoff : IsCriticalInfiniteVarOffspring ν_ξ γ L)
    (himm : IsInfiniteMeanImmigrant ν_I α l) (hrate : IsAsymptoticPoissonRate r ρ)
    (hQ : Tendsto (cumSurvivalTailQ μ ν_ξ ν_I) atTop atTop) :
    (fun t ↦ mbpnpiExponentI μ ν_ξ ν_I r t 0) ~[atTop]
      (fun t ↦ ρ * cumSurvivalTailQ μ ν_ξ ν_I t) := by
  have : IsProbabilityMeasure ν_I := himm.1
  obtain ⟨hρ, hloc, hr_nonneg, hr_lim⟩ := hrate
  refine Asymptotics.isEquivalent_of_tendsto_one ?_
  rw [Metric.tendsto_atTop]
  intro ε hε
  let δ := min (ε / 4) (1 / 2)
  have hδ_pos : 0 < δ := lt_min (by positivity) (by norm_num)
  have hδ_eps : δ ≤ ε / 4 := min_le_left _ _
  have hδ_half : δ ≤ 1 / 2 := min_le_right _ _
  obtain ⟨T₀, hT₀⟩ := Metric.tendsto_atTop.mp hr_lim (ρ * δ) (mul_pos hρ hδ_pos)
  let T := max (0 : ℝ) T₀
  have hT_nonneg : 0 ≤ T := le_max_left 0 T₀
  have hr_bounds : ∀ u ≥ T, ρ * (1 - δ) ≤ r u ∧ r u ≤ ρ * (1 + δ) := fun u hu ↦ by
    have hd := hT₀ u ((le_max_right 0 T₀).trans hu)
    rw [Real.dist_eq, abs_lt] at hd
    exact ⟨by nlinarith, by nlinarith⟩
  let R₀ := ∫ u in (0 : ℝ)..T, r u
  have hR₀_nonneg : 0 ≤ R₀ :=
    intervalIntegral.integral_nonneg hT_nonneg fun u hu ↦ hr_nonneg u hu.1
  obtain ⟨N, hN⟩ := eventually_atTop.mp <|
    (eventually_ge_atTop T).and <|
    (hQ.eventually_gt_atTop 0).and <|
    (hQ.eventually_ge_atTop (T / δ)).and <|
    (hQ.eventually_gt_atTop (2 * R₀ / (ρ * δ)))
  refine ⟨N, fun t ht ↦ ?_⟩
  obtain ⟨hTt, hQt_pos, hQt_T, hQt_R⟩ := hN t ht
  have hρQ_pos : 0 < ρ * cumSurvivalTailQ μ ν_ξ ν_I t := mul_pos hρ hQt_pos
  obtain ⟨hI_lo, hI_hi⟩ := mbpnpiExponentI_zero_bounds hμ hoff himm hloc hr_nonneg
    hT_nonneg hTt hr_bounds
  obtain ⟨hQ_lo, hQ_hi⟩ := cumSurvivalTailQ_sub_bounds (ν_I := ν_I) hμ hoff hT_nonneg hTt
  have hq_le1 : zeroSurvivalTailQ μ ν_ξ ν_I (t - T) ≤ 1 :=
    survivalTailQ_le_one hμ hoff (sub_nonneg.mpr hTt) le_rfl zero_le_one
  have hT_le : T ≤ δ * cumSurvivalTailQ μ ν_ξ ν_I t := by
    rw [mul_comm]; exact (div_le_iff₀ hδ_pos).mp hQt_T
  have hR₀_lt : R₀ < (δ / 2) * (ρ * cumSurvivalTailQ μ ν_ξ ν_I t) := by
    have h1 := (div_lt_iff₀ (mul_pos hρ hδ_pos)).mp hQt_R
    linarith
  rw [Pi.div_apply, Real.dist_eq, abs_lt]
  refine ⟨?_, ?_⟩
  · rw [lt_sub_iff_add_lt, lt_div_iff₀ hρQ_pos]
    have h1 : (1 - δ) * cumSurvivalTailQ μ ν_ξ ν_I (t - T) ≥
        (1 - δ) * (cumSurvivalTailQ μ ν_ξ ν_I t - T) :=
      mul_le_mul_of_nonneg_left hQ_lo (by linarith)
    have h2 : (1 - δ) * (cumSurvivalTailQ μ ν_ξ ν_I t - T) ≥
        (1 - 2 * δ) * cumSurvivalTailQ μ ν_ξ ν_I t := by nlinarith
    have h3 : (1 - ε) * (ρ * cumSurvivalTailQ μ ν_ξ ν_I t) <
        (1 - 2 * δ) * (ρ * cumSurvivalTailQ μ ν_ξ ν_I t) := by nlinarith
    nlinarith
  · rw [sub_lt_iff_lt_add, div_lt_iff₀ hρQ_pos]
    have hq_mul_R₀ : zeroSurvivalTailQ μ ν_ξ ν_I (t - T) * R₀ ≤ R₀ :=
      mul_le_of_le_one_left hR₀_nonneg hq_le1
    have hQ_mul : ρ * (1 + δ) * cumSurvivalTailQ μ ν_ξ ν_I (t - T) ≤
        ρ * (1 + δ) * cumSurvivalTailQ μ ν_ξ ν_I t :=
      mul_le_mul_of_nonneg_left hQ_hi (mul_nonneg hρ.le (by linarith))
    nlinarith

/-- Divergence $I(t; 0) \to \infty$ as $t \to \infty$ when $Q(t) \to \infty$. -/
theorem tendsto_mbpnpiExponentI_zero_atTop_of_tendsto {μ γ α ρ : ℝ}
    {ν_ξ ν_I : Measure ℕ} {L l r : ℝ → ℝ}
    (hμ : 0 < μ) (hoff : IsCriticalInfiniteVarOffspring ν_ξ γ L)
    (himm : IsInfiniteMeanImmigrant ν_I α l) (hrate : IsAsymptoticPoissonRate r ρ)
    (hQ : Tendsto (cumSurvivalTailQ μ ν_ξ ν_I) atTop atTop) :
    Tendsto (fun t ↦ mbpnpiExponentI μ ν_ξ ν_I r t 0) atTop atTop := by
  have heq := isEquivalent_mbpnpiExponentI_zero_cumSurvivalTailQ hμ hoff himm hrate hQ
  have hρQ : Tendsto (fun t ↦ ρ * cumSurvivalTailQ μ ν_ξ ν_I t) atTop atTop :=
    hQ.const_mul_atTop hrate.1
  exact heq.symm.tendsto_atTop hρQ

/-- Strict positivity $\int_0^\infty q(u)\,\mathrm{d}u > 0$ when $q$ is integrable on
$(0, \infty)$. -/
theorem integral_zeroSurvivalTailQ_pos_of_integrableOn {μ γ α : ℝ}
    {ν_ξ ν_I : Measure ℕ} {L l : ℝ → ℝ}
    (hμ : 0 < μ) (hoff : IsCriticalInfiniteVarOffspring ν_ξ γ L)
    (himm : IsInfiniteMeanImmigrant ν_I α l)
    (hQint : IntegrableOn (zeroSurvivalTailQ μ ν_ξ ν_I) (Ioi 0) volume) :
    0 < ∫ u in Ioi (0 : ℝ), zeroSurvivalTailQ μ ν_ξ ν_I u := by
  have : IsProbabilityMeasure ν_I := himm.1
  have hq1_pos : 0 < zeroSurvivalTailQ μ ν_ξ ν_I 1 :=
    zeroSurvivalTailQ_pos hμ hoff himm zero_le_one
  have hq_anti : AntitoneOn (zeroSurvivalTailQ μ ν_ξ ν_I) (Ici 0) :=
    antitoneOn_survivalTailQ_left hμ hoff le_rfl zero_le_one
  have h_ioc_le : zeroSurvivalTailQ μ ν_ξ ν_I 1 ≤
      ∫ u in Ioc (0 : ℝ) 1, zeroSurvivalTailQ μ ν_ξ ν_I u := by
    have hconst : ∫ _ in Ioc (0 : ℝ) 1, zeroSurvivalTailQ μ ν_ξ ν_I 1 =
        zeroSurvivalTailQ μ ν_ξ ν_I 1 := by
      simp
    rw [← hconst]
    refine setIntegral_mono_on (integrableOn_const (hs := measure_Ioc_lt_top.ne))
      (hQint.mono_set Ioc_subset_Ioi_self) measurableSet_Ioc fun u hu ↦ ?_
    exact hq_anti hu.1.le zero_le_one hu.2
  have h_le_ioi : ∫ u in Ioc (0 : ℝ) 1, zeroSurvivalTailQ μ ν_ξ ν_I u ≤
      ∫ u in Ioi (0 : ℝ), zeroSurvivalTailQ μ ν_ξ ν_I u :=
    setIntegral_mono_set hQint (ae_restrict_of_forall_mem measurableSet_Ioi fun u hu ↦
      survivalTailQ_nonneg (ν_I := ν_I) hμ hoff hu.le le_rfl zero_le_one)
      Ioc_subset_Ioi_self.eventuallySubset
  exact hq1_pos.trans_le (h_ioc_le.trans h_le_ioi)

/-- Convergence $I(t; 0) \to \rho \int_0^\infty q(u)\,\mathrm{d}u$ as $t \to \infty$ when
$q$ is integrable on $(0, \infty)$. -/
theorem tendsto_mbpnpiExponentI_zero_atTop_of_integrableOn {μ γ α ρ : ℝ}
    {ν_ξ ν_I : Measure ℕ} {L l r : ℝ → ℝ}
    (hμ : 0 < μ) (hoff : IsCriticalInfiniteVarOffspring ν_ξ γ L)
    (himm : IsInfiniteMeanImmigrant ν_I α l) (hrate : IsAsymptoticPoissonRate r ρ)
    (hQint : IntegrableOn (zeroSurvivalTailQ μ ν_ξ ν_I) (Ioi 0) volume) :
    Tendsto (fun t ↦ mbpnpiExponentI μ ν_ξ ν_I r t 0) atTop
      (𝓝 (ρ * ∫ u in Ioi (0 : ℝ), zeroSurvivalTailQ μ ν_ξ ν_I u)) := by
  have : IsProbabilityMeasure ν_I := himm.1
  obtain ⟨hρ, hloc, hr_nonneg, hr_lim⟩ := hrate
  let Q_inf := ∫ u in Ioi (0 : ℝ), zeroSurvivalTailQ μ ν_ξ ν_I u
  have hQ_inf_pos : 0 < Q_inf := integral_zeroSurvivalTailQ_pos_of_integrableOn hμ hoff himm hQint
  have hQ_lim : Tendsto (cumSurvivalTailQ μ ν_ξ ν_I) atTop (𝓝 Q_inf) :=
    intervalIntegral_tendsto_integral_Ioi 0 hQint tendsto_id
  have hq_lim : Tendsto (zeroSurvivalTailQ μ ν_ξ ν_I) atTop (𝓝 0) :=
    tendsto_zeroSurvivalTailQ_atTop hμ hoff himm
  rw [Metric.tendsto_atTop]
  intro ε hε
  let δ := min (1 / 2) (ε / (2 * ρ * (Q_inf + 1)))
  have hδ_pos : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ_half : δ ≤ 1 / 2 := min_le_left _ _
  have hδ_eps : δ ≤ ε / (2 * ρ * (Q_inf + 1)) := min_le_right _ _
  obtain ⟨T₀, hT₀⟩ := Metric.tendsto_atTop.mp hr_lim (ρ * δ) (mul_pos hρ hδ_pos)
  let T := max (0 : ℝ) T₀
  have hT_nonneg : 0 ≤ T := le_max_left 0 T₀
  have hr_bounds : ∀ u ≥ T, ρ * (1 - δ) ≤ r u ∧ r u ≤ ρ * (1 + δ) := fun u hu ↦ by
    have hd := hT₀ u ((le_max_right 0 T₀).trans hu)
    rw [Real.dist_eq, abs_lt] at hd
    exact ⟨by nlinarith, by nlinarith⟩
  let R₀ := ∫ u in (0 : ℝ)..T, r u
  have hR₀_nonneg : 0 ≤ R₀ :=
    intervalIntegral.integral_nonneg hT_nonneg fun u hu ↦ hr_nonneg u hu.1
  let η := min 1 (ε / (4 * ρ))
  have hη_pos : 0 < η := lt_min zero_lt_one (by positivity)
  have h_sub_top : Tendsto (fun t : ℝ ↦ t - T) atTop atTop := by
    refine (tendsto_id.atTop_add (tendsto_const_nhds (x := -T))).congr fun t ↦ ?_
    simp [sub_eq_add_neg]
  have hQ_sub_lim : Tendsto (fun t ↦ cumSurvivalTailQ μ ν_ξ ν_I (t - T)) atTop (𝓝 Q_inf) :=
    hQ_lim.comp h_sub_top
  have hq_sub_lim : Tendsto (fun t ↦ zeroSurvivalTailQ μ ν_ξ ν_I (t - T) * R₀) atTop (𝓝 0) := by
    have h := (hq_lim.comp h_sub_top).mul_const R₀
    change Tendsto (fun t ↦ zeroSurvivalTailQ μ ν_ξ ν_I (t - T) * R₀) atTop (𝓝 (0 * R₀)) at h
    simpa only [zero_mul] using h
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hQ_sub_lim η hη_pos
  obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp hq_sub_lim (ε / 4) (by positivity)
  refine ⟨max T (max N₁ N₂), fun t ht ↦ ?_⟩
  have hTt : T ≤ t := (le_max_left _ _).trans ht
  have hQ_close := hN₁ t ((le_max_left _ _).trans ((le_max_right _ _).trans ht))
  have hq_small := hN₂ t ((le_max_right _ _).trans ((le_max_right _ _).trans ht))
  obtain ⟨hI_lo, hI_hi⟩ := mbpnpiExponentI_zero_bounds hμ hoff himm hloc hr_nonneg
    hT_nonneg hTt hr_bounds
  rw [Real.dist_eq, abs_lt] at hQ_close hq_small
  have hQ_sub_nonneg : 0 ≤ cumSurvivalTailQ μ ν_ξ ν_I (t - T) :=
    intervalIntegral.integral_nonneg (sub_nonneg.mpr hTt) fun u hu ↦
      survivalTailQ_nonneg (ν_I := ν_I) hμ hoff hu.1 le_rfl zero_le_one
  have hQ_sub_lt : cumSurvivalTailQ μ ν_ξ ν_I (t - T) < Q_inf + 1 := by
    linarith [min_le_left (1 : ℝ) (ε / (4 * ρ))]
  have hQ_sub_gt : Q_inf - ε / (4 * ρ) < cumSurvivalTailQ μ ν_ξ ν_I (t - T) := by
    linarith [min_le_right (1 : ℝ) (ε / (4 * ρ))]
  have hρδ_bound : ρ * δ * (Q_inf + 1) ≤ ε / 2 := by
    have h1 := (le_div_iff₀ (by positivity : 0 < 2 * ρ * (Q_inf + 1))).mp hδ_eps
    linarith
  have h1_sub_δ : 0 ≤ 1 - δ := by linarith
  have h_lo_1 : ρ * (1 - δ) * (Q_inf - ε / (4 * ρ)) ≤
      ρ * (1 - δ) * cumSurvivalTailQ μ ν_ξ ν_I (t - T) :=
    mul_le_mul_of_nonneg_left hQ_sub_gt.le (mul_nonneg hρ.le h1_sub_δ)
  have h_hi_1 : ρ * (1 + δ) * cumSurvivalTailQ μ ν_ξ ν_I (t - T) ≤
      ρ * (1 + δ) * (Q_inf + 1) :=
    mul_le_mul_of_nonneg_left hQ_sub_lt.le (mul_nonneg hρ.le (by linarith))
  have hQ_close_hi : cumSurvivalTailQ μ ν_ξ ν_I (t - T) < Q_inf + ε / (4 * ρ) := by
    linarith [min_le_right (1 : ℝ) (ε / (4 * ρ))]
  have h_hi_2 : ρ * cumSurvivalTailQ μ ν_ξ ν_I (t - T) < ρ * Q_inf + ε / 4 := by
    nlinarith [mul_lt_mul_of_pos_left hQ_close_hi hρ,
      show ρ * (Q_inf + ε / (4 * ρ)) = ρ * Q_inf + ε / 4 by field_simp [hρ.ne']]
  have h_hi_3 : ρ * δ * cumSurvivalTailQ μ ν_ξ ν_I (t - T) < ρ * δ * (Q_inf + 1) :=
    mul_lt_mul_of_pos_left hQ_sub_lt (mul_pos hρ hδ_pos)
  have h_lo_2 : ρ * (1 - δ) * Q_inf ≥ ρ * Q_inf - ρ * δ * (Q_inf + 1) := by
    nlinarith [mul_pos hρ hδ_pos]
  have h_lo_3 : ρ * (1 - δ) * (ε / (4 * ρ)) ≤ ε / 4 := by
    have h_eq : ρ * (ε / (4 * ρ)) = ε / 4 := by field_simp [hρ.ne']
    nlinarith [mul_le_of_le_one_left (by positivity : 0 ≤ ε / 4) (by linarith : 1 - δ ≤ 1)]
  rw [Real.dist_eq, abs_lt]
  refine ⟨?_, ?_⟩
  · have : ρ * (1 - δ) * (Q_inf - ε / (4 * ρ)) =
        ρ * (1 - δ) * Q_inf - ρ * (1 - δ) * (ε / (4 * ρ)) := by ring
    linarith
  · have : ρ * (1 + δ) * cumSurvivalTailQ μ ν_ξ ν_I (t - T) =
        ρ * cumSurvivalTailQ μ ν_ξ ν_I (t - T) +
          ρ * δ * cumSurvivalTailQ μ ν_ξ ν_I (t - T) := by ring
    linarith

/-! ### 3. Asymptotic Non-Extinction Limits -/

/-- Non-extinction limit (`\label{thm-2-5}`(i)): if $Q(t) = \int_0^t q(u)\,\mathrm{d}u \to \infty$
as $t \to \infty$, then $\mathbf{P}\{Y(t) > 0\} \to 1$. -/
theorem tendsto_prob_pos_one_of_tendsto_cumSurvivalTailQ {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {μ γ α ρ : ℝ} {ν_ξ ν_I : Measure ℕ}
    {L l r : ℝ → ℝ} {Y : ℝ → Ω → ℕ}
    (hμ : 0 < μ) (hoff : IsCriticalInfiniteVarOffspring ν_ξ γ L)
    (himm : IsInfiniteMeanImmigrant ν_I α l) (hrate : IsAsymptoticPoissonRate r ρ)
    (hY : MBPNPIProcess P μ ν_ξ ν_I r Y)
    (hQ : Tendsto (cumSurvivalTailQ μ ν_ξ ν_I) atTop atTop) :
    Tendsto (fun t ↦ P.real {ω | 0 < Y t ω}) atTop (𝓝 1) := by
  have hI := tendsto_mbpnpiExponentI_zero_atTop_of_tendsto hμ hoff himm hrate hQ
  have hneg : Tendsto (fun t ↦ -mbpnpiExponentI μ ν_ξ ν_I r t 0) atTop atBot :=
    tendsto_neg_atTop_atBot.comp hI
  have hexp : Tendsto (fun t ↦ 1 - Real.exp (-mbpnpiExponentI μ ν_ξ ν_I r t 0)) atTop (𝓝 1) := by
    have h := tendsto_const_nhds (x := (1 : ℝ)) |>.sub (Real.tendsto_exp_atBot.comp hneg)
    simpa only [Function.comp_apply, sub_zero] using h
  refine hexp.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  exact (prob_pos_eq_one_sub_exp hμ hoff himm hrate hY ht).symm

/-- Non-extinction limit (`\label{thm-2-5}`(ii)): if $Q = \int_0^\infty q(u)\,\mathrm{d}u < \infty$,
then $\mathbf{P}\{Y(t) > 0\} \to 1 - e^{-\rho Q}$ as $t \to \infty$. -/
theorem tendsto_prob_pos_of_integrableOn_zeroSurvivalTailQ {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {μ γ α ρ : ℝ} {ν_ξ ν_I : Measure ℕ}
    {L l r : ℝ → ℝ} {Y : ℝ → Ω → ℕ}
    (hμ : 0 < μ) (hoff : IsCriticalInfiniteVarOffspring ν_ξ γ L)
    (himm : IsInfiniteMeanImmigrant ν_I α l) (hrate : IsAsymptoticPoissonRate r ρ)
    (hY : MBPNPIProcess P μ ν_ξ ν_I r Y)
    (hQint : IntegrableOn (zeroSurvivalTailQ μ ν_ξ ν_I) (Ioi 0) volume) :
    Tendsto (fun t ↦ P.real {ω | 0 < Y t ω}) atTop
      (𝓝 (1 - Real.exp (-(ρ * ∫ u in Ioi (0 : ℝ), zeroSurvivalTailQ μ ν_ξ ν_I u)))) := by
  have hI := tendsto_mbpnpiExponentI_zero_atTop_of_integrableOn hμ hoff himm hrate hQint
  have hexp : Tendsto (fun t ↦ 1 - Real.exp (-mbpnpiExponentI μ ν_ξ ν_I r t 0)) atTop
      (𝓝 (1 - Real.exp (-(ρ * ∫ u in Ioi (0 : ℝ), zeroSurvivalTailQ μ ν_ξ ν_I u)))) :=
    tendsto_const_nhds.sub (Real.continuous_exp.continuousAt.tendsto.comp hI.neg)
  refine hexp.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  exact (prob_pos_eq_one_sub_exp hμ hoff himm hrate hY ht).symm

/-- In the integrable regime $Q = \int_0^\infty q(u)\,\mathrm{d}u < \infty$, the limiting
non-extinction probability $1 - e^{-\rho Q}$ is strictly positive, so $\mathbf{P}\{Y(t) > 0\} > 0$
eventually as $t \to \infty$. -/
theorem eventually_prob_pos_pos_of_integrableOn {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {μ γ α ρ : ℝ} {ν_ξ ν_I : Measure ℕ}
    {L l r : ℝ → ℝ} {Y : ℝ → Ω → ℕ}
    (hμ : 0 < μ) (hoff : IsCriticalInfiniteVarOffspring ν_ξ γ L)
    (himm : IsInfiniteMeanImmigrant ν_I α l) (hrate : IsAsymptoticPoissonRate r ρ)
    (hY : MBPNPIProcess P μ ν_ξ ν_I r Y)
    (hQint : IntegrableOn (zeroSurvivalTailQ μ ν_ξ ν_I) (Ioi 0) volume) :
    ∀ᶠ t in atTop, 0 < P.real {ω | 0 < Y t ω} := by
  have hQ_pos := integral_zeroSurvivalTailQ_pos_of_integrableOn hμ hoff himm hQint
  have hlim_pos : 0 < 1 - Real.exp (-(ρ * ∫ u in Ioi (0 : ℝ), zeroSurvivalTailQ μ ν_ξ ν_I u)) := by
    rw [sub_pos, Real.exp_lt_one_iff]
    exact neg_lt_zero.mpr (mul_pos hrate.1 hQ_pos)
  exact (tendsto_prob_pos_of_integrableOn_zeroSurvivalTailQ hμ hoff himm hrate hY hQint).eventually
    (eventually_gt_nhds hlim_pos)

end Papers.arxiv_2501_02277

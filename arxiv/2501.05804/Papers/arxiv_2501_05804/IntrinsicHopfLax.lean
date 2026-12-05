module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Daniela Di Donato,
"Hamilton-Jacobi equations involving a Caputo time-fractional derivative",
arXiv:2501.05804 (v1), https://arxiv.org/abs/2501.05804.
Original paper copyright (c) 2025 Daniela Di Donato, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See Papers/arxiv-2501.05804/README.md.
-/

public import Papers.arxiv_2501_05804.InverseSubordinatorPDE
public import Papers.arxiv_2501_05804.QuotientBenchmarks

import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

/-!
# Intrinsic Hopf–Lax Formula, Spatial Modulus, and Convergence (`Section 2.3`)

This module formalizes Section 2.3 (`Eq. (8)`, `(9)`–`(10)`, and `Proposition 2.6(1)`–`(2)`) of
`arXiv:2501.05804v1`: connecting the pathwise inverse `β`-stable subordinator expectation with its
density integral (`map_inverseStableSubordinator`), establishing uniform near-zero density bounds
and `E_t ^ (-1 / 2)` integrability, defining `shiftedInverseSubordinator` (`1 + E_t`), defining
`fiberHopfLax`, `sectionOsc`, and `intrinsicHopfLax`, verifying `(9)`–`(10)` for `quadraticLag`, and
proving `Proposition 2.6(1)`–`(2)` together with monotonicity `intrinsicHopfLax_antitoneOn`.
(Subquadratic `huberLag` and unshifted `Proposition 2.6(3)` regularity claims are formalized in
`IntrinsicRegularity.lean`; `shiftedIntrinsicHopfLax` is formalized in `ShiftedHopfLax.lean`.)

## Main declarations

* **Density transport, tail cutoff, and shifted subordinator**: `map_inverseStableSubordinator`,
  `integral_comp_inverseStableSubordinator`, `inverseStableDensity_le_const_mul_rpow_neg`,
  `prob_inverseStableSubordinator_le_const_mul`,
  `integrableOn_rpow_neg_half_mul_inverseStableDensity`,
  `integrable_rpow_neg_half_inverseStableSubordinator`, `shiftedInverseSubordinator`,
  `one_le_shiftedInverseSubordinator`, `integral_comp_shiftedInverseSubordinator`.
* **Intrinsic Hopf–Lax functionals (`\label{equationu21.24}`)**: `fiberHopfLax`, `sectionOsc`,
  `abs_fiberHopfLax_sub_le_sectionOsc`, `intrinsicHopfLax`, `intrinsicHopfLax_eq_integral_density`,
  `intrinsicHopfLax_eq_integral_stableSubDensity`.
* **Quadratic Lagrangian checks (`(9)`–`(10)`)**: `quadraticLag`, `quadraticLag_legendre_bound`,
  `quadraticLag_fiber_sub_le`, `quadraticLag_antitone_time`.
* **Proposition 2.6(1)–(2) and monotonicity (`\label{prop2.6}`)**:
  `abs_intrinsicHopfLax_quadraticLag_sub_le`, `abs_intrinsicHopfLax_sub_le_of_subquadratic`,
  `abs_intrinsicHopfLax_sub_sectionMaxCoord_le`, `tendsto_intrinsicHopfLax_nhdsWithin_zero`,
  `abs_intrinsicHopfLax_quadraticLag_sub_sectionMaxCoord_le`,
  `tendsto_intrinsicHopfLax_quadraticLag_nhdsWithin_zero`, `intrinsicHopfLax_antitoneOn`.

## Source correspondence

* `main.tex` (`arXiv:2501.05804v1`, Section 2.3):
  * Intrinsic Hopf–Lax formula Eq. (8) (`\label{equationu21.24}`, lines 271–277):
    `fiberHopfLax`, `intrinsicHopfLax`, `intrinsicHopfLax_eq_integral_density`.
  * Quadratic Lagrangian verification (lines 292–296): `quadraticLag`,
    `quadraticLag_fiber_sub_le`, `quadraticLag_antitone_time`.
  * Proposition 2.6(1)–(2) (`\label{prop2.6}`, lines 300–355):
    `abs_intrinsicHopfLax_quadraticLag_sub_le`, `abs_intrinsicHopfLax_sub_le_of_subquadratic`,
    `abs_intrinsicHopfLax_sub_sectionMaxCoord_le`, `tendsto_intrinsicHopfLax_nhdsWithin_zero`,
    `abs_intrinsicHopfLax_quadraticLag_sub_sectionMaxCoord_le`,
    `tendsto_intrinsicHopfLax_quadraticLag_nhdsWithin_zero`, `intrinsicHopfLax_antitoneOn`.

## Formalization notes

* In `Proposition 2.6(1)` (`main.tex` line 304), deterministic `t` appears on the right-hand side
  instead of `E_t`, and for `quadraticLag` the expectation `E[1 / E_t]` itself diverges because
  `ℰ_β(0⁺, t) = t ^ (-β) / Γ(1 - β) > 0` (`Errata.lean`, `ErrataRegularity.lean`).
  We prove the unconditional `1/2`-Hölder spatial modulus `abs_intrinsicHopfLax_quadraticLag_sub_le`
  for `quadraticLag` and the expectation bound `abs_intrinsicHopfLax_sub_le_of_subquadratic` for
  subquadratic Lagrangians (instantiated on `huberLag` in `IntrinsicRegularity.lean`, together with
  the `1 + E_t` expectation repair for arbitrary `(9)`-Lagrangians).
* In `Proposition 2.6(2)` (`main.tex` lines 305–310, 346, 353), convergence `u_β(x, t) → g(x)`
  requires Legendre coercivity `ℓ * ‖v‖ - L v ≤ H_bound` (satisfied unconditionally for
  `quadraticLag` via `quadraticLag_legendre_bound`, giving the coercivity-free theorems
  `abs_intrinsicHopfLax_quadraticLag_sub_sectionMaxCoord_le` and
  `tendsto_intrinsicHopfLax_quadraticLag_nhdsWithin_zero`), which fails under `(9)`–`(10)` alone
  for `huberLag` when `ℓ > 1` (`ErrataGeneral.lean`).
-/

public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2501_05804

/-! ### Part 1: Law of the inverse `β`-stable subordinator -/

section InverseSubordinatorLaw

/-- Law identity (`Proposition 2.1(ii)` measure form): for `0 < β < 1` and `t > 0`, the pushforward
of `stableSubPathLaw (2 * β)` under `inverseStableSubordinator t` equals the Lebesgue measure
weighted by `inverseStableDensity β · t`. -/
theorem map_inverseStableSubordinator {β t : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (ht : 0 < t) :
    (stableSubPathLaw (2 * β)).map (inverseStableSubordinator t) =
      volume.withDensity (fun r : ℝ ↦ ENNReal.ofReal (inverseStableDensity β r t)) := by
  let μ := (stableSubPathLaw (2 * β)).map (inverseStableSubordinator t)
  let ν := volume.withDensity (fun r : ℝ ↦ ENNReal.ofReal (inverseStableDensity β r t))
  have hmeas_E : Measurable (inverseStableSubordinator t) := measurable_inverseStableSubordinator t
  have hν_univ : ν univ = 1 := by
    rw [withDensity_apply _ MeasurableSet.univ]
    have hsplit : (∫⁻ r in univ, ENNReal.ofReal (inverseStableDensity β r t)) =
        ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (inverseStableDensity β r t) := by
      rw [← lintegral_indicator MeasurableSet.univ, ← lintegral_indicator measurableSet_Ioi]
      refine lintegral_congr fun r ↦ ?_
      by_cases hr : 0 < r
      · simp [hr]
      · simp [hr, inverseStableDensity_of_nonpos_left β (not_lt.mp hr) t]
    rw [setLIntegral_univ] at hsplit
    have htot := setIntegral_inverseStableDensity_Ioi hβ0 hβ1 ht
    have hint := integral_eq_lintegral_of_nonneg_ae
      (ae_of_all _ fun r ↦ inverseStableDensity_nonneg hβ0 r t)
      (measurable_inverseStableDensity β t).aestronglyMeasurable
      (μ := volume.restrict (Ioi (0 : ℝ)))
    rw [htot] at hint
    have hfin : (∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (inverseStableDensity β r t)) ≠ ⊤ := by
      by_contra htop
      rw [htop, ENNReal.toReal_top] at hint
      norm_num at hint
    rw [setLIntegral_univ, hsplit]
    exact (ENNReal.toReal_eq_toReal_iff' hfin ENNReal.one_ne_top).mp
      (hint.symm.trans ENNReal.toReal_one.symm)
  have hμ_fin : IsFiniteMeasure μ := inferInstance
  have hν_fin : IsFiniteMeasure ν := ⟨by rw [hν_univ]; exact ENNReal.one_lt_top⟩
  refine Measure.ext_of_Iic μ ν fun x ↦ ?_
  by_cases hx : 0 < x
  · have hμ_x : μ (Iic x) =
        ENNReal.ofReal ((stableSubPathLaw (2 * β)).real
          {ω | inverseStableSubordinator t ω ≤ x}) := by
      rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _),
        Measure.map_apply hmeas_E measurableSet_Iic]
      rfl
    have hν_x : ν (Iic x) = ENNReal.ofReal (∫ r in Ioc (0 : ℝ) x, inverseStableDensity β r t) := by
      rw [withDensity_apply _ measurableSet_Iic]
      have hsplit : (∫⁻ r in Iic x, ENNReal.ofReal (inverseStableDensity β r t)) =
          ∫⁻ r in Ioc (0 : ℝ) x, ENNReal.ofReal (inverseStableDensity β r t) := by
        rw [← lintegral_indicator measurableSet_Iic, ← lintegral_indicator measurableSet_Ioc]
        refine lintegral_congr fun r ↦ ?_
        by_cases hr0 : 0 < r
        · by_cases hrx : r ≤ x
          · simp [mem_Iic.mpr hrx, mem_Ioc.mpr ⟨hr0, hrx⟩]
          · simp [hrx]
        · have hr_le : r ≤ 0 := not_lt.mp hr0
          have hnot : r ∉ Ioc (0 : ℝ) x := fun h ↦ hr0 h.1
          simp [hnot, inverseStableDensity_of_nonpos_left β hr_le t]
      rw [hsplit, ← ofReal_integral_eq_lintegral_ofReal
        ((integrableOn_inverseStableDensity hβ0 hβ1 ht).mono_set Ioc_subset_Ioi_self)
        (ae_of_all _ fun r ↦ inverseStableDensity_nonneg hβ0 r t)]
    rw [hμ_x, hν_x, prob_inverseStableSubordinator_le_eq_integral hβ0 hβ1 ht hx]
  · have hx_le : x ≤ 0 := not_lt.mp hx
    have h0_eq : (stableSubPathLaw (2 * β)) {ω | inverseStableSubordinator t ω = 0} = 0 := by
      have hset : (stableSubPathLaw (2 * β)) {ω | inverseStableSubordinator t ω = 0} ≤
          ∫⁻ r in Ioc (0 : ℝ) 1, ENNReal.ofReal (inverseStableDensity β r t) := by
        calc
          (stableSubPathLaw (2 * β)) {ω | inverseStableSubordinator t ω = 0} ≤
              (stableSubPathLaw (2 * β)) {ω | inverseStableSubordinator t ω ≤ 1} :=
            measure_mono fun _ (hω : inverseStableSubordinator t _ = 0) ↦
              hω.le.trans zero_le_one
          _ = ENNReal.ofReal (∫ r in Ioc (0 : ℝ) 1, inverseStableDensity β r t) := by
            rw [← prob_inverseStableSubordinator_le_eq_integral hβ0 hβ1 ht one_pos, measureReal_def,
              ENNReal.ofReal_toReal (measure_ne_top _ _)]
          _ = ∫⁻ r in Ioc (0 : ℝ) 1, ENNReal.ofReal (inverseStableDensity β r t) := by
            rw [← ofReal_integral_eq_lintegral_ofReal
              ((integrableOn_inverseStableDensity hβ0 hβ1 ht).mono_set Ioc_subset_Ioi_self)
              (ae_of_all _ fun r ↦ inverseStableDensity_nonneg hβ0 r t)]
      refine le_antisymm ?_ bot_le
      refine ENNReal.le_of_forall_pos_le_add fun ε hε0 _ ↦ ?_
      rw [zero_add]
      have hIoc_tend : Tendsto (fun k : ℕ ↦
          ∫⁻ r in Ioc (0 : ℝ) (1 / ((k : ℝ) + 1)),
            ENNReal.ofReal (inverseStableDensity β r t)) atTop (𝓝 0) := by
        have hinter : (⋂ k : ℕ, Ioc (0 : ℝ) (1 / ((k : ℝ) + 1))) = ∅ := by
          ext r
          simp only [mem_iInter, mem_Ioc, mem_empty_iff_false, iff_false, not_forall, not_and,
            not_le]
          by_cases hr0 : 0 < r
          · obtain ⟨k, hk⟩ := exists_nat_one_div_lt hr0
            exact ⟨k, fun _ ↦ by linarith⟩
          · exact ⟨0, fun h ↦ absurd h hr0⟩
        have hzero_meas :
            (volume.withDensity (fun r : ℝ ↦ ENNReal.ofReal (inverseStableDensity β r t)))
              (⋂ k : ℕ, Ioc (0 : ℝ) (1 / ((k : ℝ) + 1))) = 0 := by
          rw [hinter, measure_empty]
        have htend := tendsto_measure_iInter_atTop (μ := ν)
          (s := fun k : ℕ ↦ Ioc (0 : ℝ) (1 / ((k : ℝ) + 1)))
          (fun _ ↦ measurableSet_Ioc.nullMeasurableSet)
          (fun i j hij ↦ Ioc_subset_Ioc_right (one_div_le_one_div_of_le (by positivity)
            (by have hcast : (i : ℝ) + 1 ≤ (j : ℝ) + 1 := by
                  exact_mod_cast Nat.add_le_add_right hij 1
                linarith)))
          ⟨0, measure_ne_top ν _⟩
        rw [hzero_meas] at htend
        simpa only [ν, Function.comp_def, withDensity_apply _ measurableSet_Ioc] using htend
      obtain ⟨k, hk⟩ :=
        eventually_atTop.mp (hIoc_tend.eventually_lt_const (ENNReal.coe_pos.mpr hε0))
      specialize hk k le_rfl
      have hsub : {ω | inverseStableSubordinator t ω = 0} ⊆
          {ω | inverseStableSubordinator t ω ≤ 1 / ((k : ℝ) + 1)} :=
        fun ω (hω : inverseStableSubordinator t ω = 0) ↦ hω.le.trans (by positivity)
      refine (measure_mono hsub).trans (le_of_lt (lt_of_le_of_lt ?_ hk))
      have hk_pos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
      rw [← ofReal_integral_eq_lintegral_ofReal
        ((integrableOn_inverseStableDensity hβ0 hβ1 ht).mono_set Ioc_subset_Ioi_self)
        (ae_of_all _ fun r ↦ inverseStableDensity_nonneg hβ0 r t),
        ← prob_inverseStableSubordinator_le_eq_integral hβ0 hβ1 ht hk_pos, measureReal_def,
        ENNReal.ofReal_toReal (measure_ne_top _ _)]
    have hμ_zero : μ (Iic x) = 0 := by
      rw [Measure.map_apply hmeas_E measurableSet_Iic]
      refine measure_mono_null (fun ω hω ↦ ?_) h0_eq
      exact le_antisymm (hω.trans hx_le) (inverseStableSubordinator_nonneg t ω)
    have hν_zero : ν (Iic x) = 0 := by
      rw [withDensity_apply _ measurableSet_Iic,
        setLIntegral_eq_zero_iff measurableSet_Iic
          (measurable_inverseStableDensity β t).ennreal_ofReal]
      filter_upwards with r hr
      simp [inverseStableDensity_of_nonpos_left β (hr.trans hx_le) t]
    rw [hμ_zero, hν_zero]

/-- Integration transport identity: for `0 < β < 1`, `t > 0`, and any `Φ : ℝ → ℝ`,
`∫ ω, Φ (inverseStableSubordinator t ω) ∂(stableSubPathLaw (2 * β)) =
  ∫ r in Ioi 0, Φ r * inverseStableDensity β r t`,
provided `Φ` is `AEStronglyMeasurable` with respect to the weighted density measure (in particular
for any Borel measurable `Φ`). -/
theorem integral_comp_inverseStableSubordinator {β t : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (ht : 0 < t) {Φ : ℝ → ℝ}
    (hΦ : AEStronglyMeasurable Φ
      ((stableSubPathLaw (2 * β)).map (inverseStableSubordinator t))) :
    (∫ ω, Φ (inverseStableSubordinator t ω) ∂(stableSubPathLaw (2 * β))) =
      ∫ r in Ioi (0 : ℝ), Φ r * inverseStableDensity β r t := by
  have hmeas_E : Measurable (inverseStableSubordinator t) := measurable_inverseStableSubordinator t
  rw [← integral_map hmeas_E.aemeasurable hΦ, map_inverseStableSubordinator hβ0 hβ1 ht,
    integral_withDensity_eq_integral_toReal_smul
      (measurable_inverseStableDensity β t).ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  rw [← integral_indicator measurableSet_Ioi]
  congr 1; ext r
  by_cases hr : 0 < r
  · simp [hr, ENNReal.toReal_ofReal (inverseStableDensity_nonneg hβ0 r t), smul_eq_mul, mul_comm]
  · simp [hr, inverseStableDensity_of_nonpos_left β (not_lt.mp hr) t]

/-- Uniform global upper bound for `inverseStableDensity`: for `0 < β < 1`, there exists `C > 0`
such that `inverseStableDensity β r t ≤ C * t ^ (-β)` for all `r > 0` and `t > 0`. -/
theorem inverseStableDensity_le_const_mul_rpow_neg {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) :
    ∃ C > 0, ∀ {r t : ℝ}, 0 < r → 0 < t →
      inverseStableDensity β r t ≤ C * t ^ (-β) := by
  obtain ⟨C₁, hC₁, hdec⟩ := stableSubDensity_one_decay hβ0 hβ1
  obtain ⟨M₁, hM₁, hbd⟩ := stableSubDensity_one_bounded hβ0 hβ1
  refine ⟨max C₁ M₁ / β, div_pos (lt_of_lt_of_le hC₁ (le_max_left _ _)) hβ0, fun {r t} hr ht ↦ ?_⟩
  rw [inverseStableDensity_of_pos hr ht]
  let u : ℝ := t * r ^ (-1 / β)
  have hu_pos : 0 < u := mul_pos ht (Real.rpow_pos_of_pos hr _)
  have hu_eq : t * r ^ (-1 - 1 / β) = t ^ (-β) * u ^ (1 + β) := by
    dsimp only [u]
    rw [Real.mul_rpow ht.le (Real.rpow_nonneg hr.le _), ← Real.rpow_mul hr.le]
    have hexp_r : (-1 / β) * (1 + β) = -1 - 1 / β := by field_simp [hβ0.ne']; ring
    have hexp_t : 1 = -β + (1 + β) := by ring
    rw [hexp_r]
    conv_lhs => arg 1; rw [← Real.rpow_one t, hexp_t, Real.rpow_add ht]
    ring
  have hpref_nn : 0 ≤ t ^ (-β) / β := div_nonneg (Real.rpow_nonneg ht.le _) hβ0.le
  have hmain : u ^ (1 + β) * stableSubDensity (2 * β) 1 u ≤ max C₁ M₁ := by
    rcases le_or_gt 1 u with hu1 | hu1
    · have h1 := mul_le_mul_of_nonneg_left (hdec u hu1) (Real.rpow_nonneg hu_pos.le (1 + β))
      have hpow : u ^ (1 + β) * u ^ (-1 - β) = 1 := by
        rw [← Real.rpow_add hu_pos, show (1 + β) + (-1 - β) = 0 by ring, Real.rpow_zero]
      calc
        u ^ (1 + β) * stableSubDensity (2 * β) 1 u ≤ u ^ (1 + β) * (C₁ * u ^ (-1 - β)) := h1
        _ = C₁ * (u ^ (1 + β) * u ^ (-1 - β)) := by ring
        _ = C₁ := by rw [hpow, mul_one]
        _ ≤ max C₁ M₁ := le_max_left _ _
    · have hpow_le : u ^ (1 + β) ≤ 1 := Real.rpow_le_one hu_pos.le hu1.le (by linarith)
      have hsd_nn : 0 ≤ stableSubDensity (2 * β) 1 u := stableSubDensity_nonneg (2 * β) 1 u
      calc
        u ^ (1 + β) * stableSubDensity (2 * β) 1 u ≤ 1 * stableSubDensity (2 * β) 1 u :=
          mul_le_mul_of_nonneg_right hpow_le hsd_nn
        _ = stableSubDensity (2 * β) 1 u := one_mul _
        _ ≤ M₁ := hbd u
        _ ≤ max C₁ M₁ := le_max_right _ _
  calc
    (t / β) * r ^ (-1 - 1 / β) * stableSubDensity (2 * β) 1 (t * r ^ (-1 / β)) =
        (t ^ (-β) / β) * (u ^ (1 + β) * stableSubDensity (2 * β) 1 u) := by
      have h1 : (t / β) * r ^ (-1 - 1 / β) = (t ^ (-β) / β) * u ^ (1 + β) := by
        calc
          (t / β) * r ^ (-1 - 1 / β) = (t * r ^ (-1 - 1 / β)) / β := by ring
          _ = (t ^ (-β) * u ^ (1 + β)) / β := by rw [hu_eq]
          _ = (t ^ (-β) / β) * u ^ (1 + β) := by ring
      rw [h1, mul_assoc]
    _ ≤ (t ^ (-β) / β) * max C₁ M₁ := mul_le_mul_of_nonneg_left hmain hpref_nn
    _ = (max C₁ M₁ / β) * t ^ (-β) := by ring

/-- Small-ball CDF estimate for the inverse `β`-stable subordinator: for `0 < β < 1`, there exists
`C > 0` such that `P(E_t ≤ δ) ≤ C * t ^ (-β) * δ` for all `t > 0` and `δ > 0`. -/
theorem prob_inverseStableSubordinator_le_const_mul {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) :
    ∃ C > 0, ∀ {t δ : ℝ}, 0 < t → 0 < δ →
      (stableSubPathLaw (2 * β)).real {ω | inverseStableSubordinator t ω ≤ δ} ≤
        C * t ^ (-β) * δ := by
  obtain ⟨C, hC0, hC⟩ := inverseStableDensity_le_const_mul_rpow_neg hβ0 hβ1
  refine ⟨C, hC0, fun {t δ} ht hδ ↦ ?_⟩
  rw [prob_inverseStableSubordinator_le_eq_integral hβ0 hβ1 ht hδ]
  have hint_ioc : IntegrableOn (fun r : ℝ ↦ inverseStableDensity β r t) (Ioc 0 δ) volume :=
    (integrableOn_inverseStableDensity hβ0 hβ1 ht).mono_set Ioc_subset_Ioi_self
  have hvol : (∫ _ in Ioc (0 : ℝ) δ, (C * t ^ (-β))) = C * t ^ (-β) * δ := by
    rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le hδ.le, sub_zero, mul_comm]
  calc
    ∫ r in Ioc (0 : ℝ) δ, inverseStableDensity β r t ≤
        ∫ _ in Ioc (0 : ℝ) δ, (C * t ^ (-β)) := by
      refine setIntegral_mono_on hint_ioc (integrableOn_const (hs := measure_Ioc_lt_top.ne))
        measurableSet_Ioc fun r hr ↦ hC hr.1 ht
    _ = C * t ^ (-β) * δ := hvol

/-- Integrability of `r ↦ r ^ (-(1 / 2 : ℝ)) * inverseStableDensity β r t` on `(0, ∞)` for any
`0 < β < 1` and `t > 0`. -/
theorem integrableOn_rpow_neg_half_mul_inverseStableDensity {β t : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (ht : 0 < t) :
    IntegrableOn (fun r : ℝ ↦ r ^ (-(1 / 2 : ℝ)) * inverseStableDensity β r t) (Ioi 0) volume := by
  obtain ⟨C, hC0, hC⟩ := inverseStableDensity_le_const_mul_rpow_neg hβ0 hβ1
  have hint_ioc :
      IntegrableOn (fun r : ℝ ↦ r ^ (-(1 / 2 : ℝ)) * inverseStableDensity β r t)
        (Ioc 0 1) volume := by
    have hrpow : IntegrableOn (fun r : ℝ ↦ r ^ (-(1 / 2 : ℝ))) (Ioc 0 1) volume :=
      (intervalIntegral.intervalIntegrable_rpow' (by norm_num : (-1 : ℝ) < -(1 / 2 : ℝ))).1
    refine (hrpow.const_mul (C * t ^ (-β))).mono' ?_ ?_
    · exact ((measurable_id.pow_const _).mul
        (measurable_inverseStableDensity β t)).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
      have hr0 : 0 ≤ r ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg hr.1.le _
      have hd0 : 0 ≤ inverseStableDensity β r t := inverseStableDensity_nonneg hβ0 r t
      rw [Real.norm_of_nonneg (mul_nonneg hr0 hd0), mul_comm (C * t ^ (-β))]
      exact mul_le_mul_of_nonneg_left (hC hr.1 ht) hr0
  have hint_ioi :
      IntegrableOn (fun r : ℝ ↦ r ^ (-(1 / 2 : ℝ)) * inverseStableDensity β r t)
        (Ioi 1) volume := by
    refine ((integrableOn_inverseStableDensity hβ0 hβ1 ht).mono_set
      (Ioi_subset_Ioi zero_le_one)).mono' ?_ ?_
    · exact ((measurable_id.pow_const _).mul
        (measurable_inverseStableDensity β t)).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
      have h1r : 1 ≤ r := (mem_Ioi.mp hr).le
      have hr0 : 0 ≤ r ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg (zero_le_one.trans h1r) _
      have hr1 : r ^ (-(1 / 2 : ℝ)) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos h1r (by norm_num)
      have hd0 : 0 ≤ inverseStableDensity β r t := inverseStableDensity_nonneg hβ0 r t
      rw [Real.norm_of_nonneg (mul_nonneg hr0 hd0)]
      exact (mul_le_mul_of_nonneg_right hr1 hd0).trans_eq (one_mul _)
  rw [← Ioc_union_Ioi_eq_Ioi zero_le_one]
  exact hint_ioc.union hint_ioi

/-- Integrability of `ω ↦ (inverseStableSubordinator t ω) ^ (-(1 / 2 : ℝ))` under
`stableSubPathLaw (2 * β)` for `0 < β < 1` and `t > 0`. -/
theorem integrable_rpow_neg_half_inverseStableSubordinator {β t : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (ht : 0 < t) :
    Integrable (fun ω : ℚ → ℝ ↦ (inverseStableSubordinator t ω) ^ (-(1 / 2 : ℝ)))
      (stableSubPathLaw (2 * β)) := by
  have hint_map : Integrable (fun r : ℝ ↦ r ^ (-(1 / 2 : ℝ)))
      ((stableSubPathLaw (2 * β)).map (inverseStableSubordinator t)) := by
    rw [map_inverseStableSubordinator hβ0 hβ1 ht,
      integrable_withDensity_iff_integrable_smul'
        (measurable_inverseStableDensity β t).ennreal_ofReal
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    have heq : ((Ioi (0 : ℝ)).indicator fun r : ℝ ↦
          r ^ (-(1 / 2 : ℝ)) * inverseStableDensity β r t) =
        fun r : ℝ ↦ (ENNReal.ofReal (inverseStableDensity β r t)).toReal • r ^ (-(1 / 2 : ℝ)) := by
      ext r
      by_cases hr : 0 < r
      · simp [hr, ENNReal.toReal_ofReal (inverseStableDensity_nonneg hβ0 r t), smul_eq_mul,
          mul_comm]
      · simp [hr, inverseStableDensity_of_nonpos_left β (not_lt.mp hr) t]
    rw [← heq, integrable_indicator_iff measurableSet_Ioi]
    exact integrableOn_rpow_neg_half_mul_inverseStableDensity hβ0 hβ1 ht
  exact hint_map.comp_measurable (measurable_inverseStableSubordinator t)

/-- Shifted inverse stable subordinator `1 + inverseStableSubordinator t ω`, providing a canonical
monotone time-change process everywhere satisfying `1 ≤ shiftedInverseSubordinator t ω`. -/
noncomputable def shiftedInverseSubordinator (t : ℝ) (ω : ℚ → ℝ) : ℝ :=
  1 + inverseStableSubordinator t ω

/-- Unfolding identity for `shiftedInverseSubordinator`. -/
theorem shiftedInverseSubordinator_def (t : ℝ) (ω : ℚ → ℝ) :
    shiftedInverseSubordinator t ω = 1 + inverseStableSubordinator t ω := by
  rw [shiftedInverseSubordinator]

/-- Measurability of `shiftedInverseSubordinator t`. -/
theorem measurable_shiftedInverseSubordinator (t : ℝ) :
    Measurable (shiftedInverseSubordinator t) :=
  measurable_const.add (measurable_inverseStableSubordinator t)

/-- `1 ≤ shiftedInverseSubordinator t ω` everywhere. -/
theorem one_le_shiftedInverseSubordinator (t : ℝ) (ω : ℚ → ℝ) :
    1 ≤ shiftedInverseSubordinator t ω := by
  rw [shiftedInverseSubordinator_def]
  linarith [inverseStableSubordinator_nonneg t ω]

/-- Integration transport identity for `shiftedInverseSubordinator`: for `0 < β < 1`, `t > 0`, and
any Borel measurable `Φ : ℝ → ℝ`,
`∫ ω, Φ (shiftedInverseSubordinator t ω) ∂(stableSubPathLaw (2 * β)) =
  ∫ r in Ioi 0, Φ (1 + r) * inverseStableDensity β r t`. -/
theorem integral_comp_shiftedInverseSubordinator {β t : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (ht : 0 < t) {Φ : ℝ → ℝ}
    (hΦ : AEStronglyMeasurable (fun r : ℝ ↦ Φ (1 + r))
      ((stableSubPathLaw (2 * β)).map (inverseStableSubordinator t))) :
    (∫ ω, Φ (shiftedInverseSubordinator t ω) ∂(stableSubPathLaw (2 * β))) =
      ∫ r in Ioi (0 : ℝ), Φ (1 + r) * inverseStableDensity β r t :=
  integral_comp_inverseStableSubordinator hβ0 hβ1 ht hΦ

end InverseSubordinatorLaw

/-! ### Part 2: Intrinsic Hopf–Lax functional and quadratic Lagrangian -/

section IntrinsicHopfLaxDefs

/-- Fiber-minimized Hopf–Lax kernel
`Φ(r, x) = inf_{z ∈ Y} (r * L ((f x - a_z) / r) + g z)`, where `a_z` is the canonical closest
point in `π ⁻¹' {z}` to `f x` and `g z = sectionMaxCoord f z`. -/
noncomputable def fiberHopfLax {κ : ℕ} [NeZero κ] {Y : Type*} [TopologicalSpace Y] [T1Space Y]
    {π : EuclideanSpace ℝ (Fin κ) → Y} {f : Y → EuclideanSpace ℝ (Fin κ)}
    (hsec : IsSectionOf π f) (hπ : Continuous π)
    (L : EuclideanSpace ℝ (Fin κ) → ℝ) (r : ℝ) (x : Y) : ℝ :=
  ⨅ z : Y, r * L (r⁻¹ • (f x - closestFiberPoint hsec hπ (f x) z)) + sectionMaxCoord f z

/-- Unfolding identity for `fiberHopfLax`. -/
theorem fiberHopfLax_def {κ : ℕ} [NeZero κ] {Y : Type*} [TopologicalSpace Y] [T1Space Y]
    {π : EuclideanSpace ℝ (Fin κ) → Y} {f : Y → EuclideanSpace ℝ (Fin κ)}
    (hsec : IsSectionOf π f) (hπ : Continuous π)
    (L : EuclideanSpace ℝ (Fin κ) → ℝ) (r : ℝ) (x : Y) :
    fiberHopfLax hsec hπ L r x =
      ⨅ z : Y, r * L (r⁻¹ • (f x - closestFiberPoint hsec hπ (f x) z)) + sectionMaxCoord f z := by
  rw [fiberHopfLax]

/-- Lower boundedness of the range of the `fiberHopfLax` objective over a compact base `Y`. -/
theorem bddBelow_range_fiberHopfLax {κ : ℕ} [NeZero κ] {Y : Type*} [TopologicalSpace Y]
    [T1Space Y] [CompactSpace Y] {π : EuclideanSpace ℝ (Fin κ) → Y}
    {f : Y → EuclideanSpace ℝ (Fin κ)} (hsec : IsSectionOf π f) (hπ : Continuous π)
    (hf : Continuous f) {L : EuclideanSpace ℝ (Fin κ) → ℝ} (hL : BddBelow (range L))
    {r : ℝ} (hr : 0 ≤ r) (x : Y) :
    BddBelow (range fun z : Y ↦
      r * L (r⁻¹ • (f x - closestFiberPoint hsec hπ (f x) z)) + sectionMaxCoord f z) := by
  obtain ⟨mL, hmL⟩ := hL
  obtain ⟨mg, hmg⟩ := (isCompact_range (Continuous.sectionMaxCoord hf)).bddBelow
  refine ⟨r * mL + mg, forall_mem_range.2 fun z ↦ add_le_add ?_ (hmg (mem_range_self z))⟩
  exact mul_le_mul_of_nonneg_left (hmL (mem_range_self _)) hr

/-- Upper bound on `fiberHopfLax` at any target `z : Y`. -/
theorem fiberHopfLax_le {κ : ℕ} [NeZero κ] {Y : Type*} [TopologicalSpace Y] [T1Space Y]
    [CompactSpace Y] {π : EuclideanSpace ℝ (Fin κ) → Y} {f : Y → EuclideanSpace ℝ (Fin κ)}
    (hsec : IsSectionOf π f) (hπ : Continuous π) (hf : Continuous f)
    {L : EuclideanSpace ℝ (Fin κ) → ℝ} (hL : BddBelow (range L)) {r : ℝ} (hr : 0 ≤ r) (x z : Y) :
    fiberHopfLax hsec hπ L r x ≤
      r * L (r⁻¹ • (f x - closestFiberPoint hsec hπ (f x) z)) + sectionMaxCoord f z :=
  ciInf_le (bddBelow_range_fiberHopfLax hsec hπ hf hL hr x) z

/-- Lower bound characterization for `fiberHopfLax`. -/
theorem le_fiberHopfLax {κ : ℕ} [NeZero κ] {Y : Type*} [TopologicalSpace Y] [T1Space Y]
    [Nonempty Y] {π : EuclideanSpace ℝ (Fin κ) → Y} {f : Y → EuclideanSpace ℝ (Fin κ)}
    (hsec : IsSectionOf π f) (hπ : Continuous π)
    {L : EuclideanSpace ℝ (Fin κ) → ℝ} {r c : ℝ} {x : Y}
    (h : ∀ z : Y, c ≤ r * L (r⁻¹ • (f x - closestFiberPoint hsec hπ (f x) z)) +
      sectionMaxCoord f z) :
    c ≤ fiberHopfLax hsec hπ L r x :=
  le_ciInf h

/-- Self-point bound `fiberHopfLax ... r x ≤ r * L 0 + sectionMaxCoord f x`. -/
theorem fiberHopfLax_le_self {κ : ℕ} [NeZero κ] {Y : Type*} [TopologicalSpace Y] [T1Space Y]
    [CompactSpace Y] {π : EuclideanSpace ℝ (Fin κ) → Y} {f : Y → EuclideanSpace ℝ (Fin κ)}
    (hsec : IsSectionOf π f) (hπ : Continuous π) (hf : Continuous f)
    {L : EuclideanSpace ℝ (Fin κ) → ℝ} (hL : BddBelow (range L)) {r : ℝ} (hr : 0 ≤ r) (x : Y) :
    fiberHopfLax hsec hπ L r x ≤ r * L 0 + sectionMaxCoord f x := by
  have hdist : f x - closestFiberPoint hsec hπ (f x) x = 0 := by
    rw [← norm_eq_zero, norm_sub_closestFiberPoint, hsec.infDist_self_eq_zero]
  have hle := fiberHopfLax_le hsec hπ hf hL hr x x
  simpa [hdist] using hle

/-- Uniform lower bound on `fiberHopfLax` from lower bounds on `L` and `sectionMaxCoord f`. -/
theorem le_fiberHopfLax_of_lowerBound {κ : ℕ} [NeZero κ] {Y : Type*} [TopologicalSpace Y]
    [T1Space Y] [Nonempty Y] {π : EuclideanSpace ℝ (Fin κ) → Y}
    {f : Y → EuclideanSpace ℝ (Fin κ)} (hsec : IsSectionOf π f) (hπ : Continuous π)
    {L : EuclideanSpace ℝ (Fin κ) → ℝ} {mL mg : ℝ}
    (hmL : ∀ v, mL ≤ L v) (hmg : ∀ z, mg ≤ sectionMaxCoord f z) {r : ℝ} (hr : 0 ≤ r) (x : Y) :
    r * mL + mg ≤ fiberHopfLax hsec hπ L r x :=
  le_fiberHopfLax hsec hπ fun z ↦ add_le_add (mul_le_mul_of_nonneg_left (hmL _) hr) (hmg z)

/-- Upper semicontinuity of `r ↦ fiberHopfLax ... r x` on `Ioi 0` (yielding Borel measurability
without separability assumptions on `Y`). -/
theorem upperSemicontinuousOn_fiberHopfLax {κ : ℕ} [NeZero κ] {Y : Type*} [TopologicalSpace Y]
    [T1Space Y] [CompactSpace Y] {π : EuclideanSpace ℝ (Fin κ) → Y}
    {f : Y → EuclideanSpace ℝ (Fin κ)} (hsec : IsSectionOf π f) (hπ : Continuous π)
    (hf : Continuous f) {L : EuclideanSpace ℝ (Fin κ) → ℝ} (hL_cont : Continuous L)
    (hL_bdd : BddBelow (range L)) (x : Y) :
    UpperSemicontinuousOn (fun r : ℝ ↦ fiberHopfLax hsec hπ L r x) (Ioi 0) := by
  refine upperSemicontinuousOn_ciInf
    (fun r hr ↦ bddBelow_range_fiberHopfLax hsec hπ hf hL_bdd hr.le x) fun z ↦ ?_
  have hc : ContinuousOn
      (fun r : ℝ ↦ r * L (r⁻¹ • (f x - closestFiberPoint hsec hπ (f x) z)) +
        sectionMaxCoord f z) (Ioi 0) := by
    refine ContinuousOn.add ?_ continuousOn_const
    refine continuousOn_id.mul (hL_cont.comp_continuousOn ?_)
    exact (continuousOn_id.inv₀ fun _ hr ↦ (Set.mem_Ioi.mp hr).ne').smul continuousOn_const
  exact hc.upperSemicontinuousOn

/-- Measurability of `(Ioi 0).indicator (fiberHopfLax ... · x)` on `ℝ` when `Y` is compact and
`L` is continuous and bounded below. -/
theorem measurable_indicator_Ioi_fiberHopfLax {κ : ℕ} [NeZero κ] {Y : Type*}
    [TopologicalSpace Y] [T1Space Y] [CompactSpace Y] {π : EuclideanSpace ℝ (Fin κ) → Y}
    {f : Y → EuclideanSpace ℝ (Fin κ)} (hsec : IsSectionOf π f) (hπ : Continuous π)
    (hf : Continuous f) {L : EuclideanSpace ℝ (Fin κ) → ℝ} (hL_cont : Continuous L)
    (hL_bdd : BddBelow (range L)) (x : Y) :
    Measurable ((Ioi (0 : ℝ)).indicator fun r : ℝ ↦ fiberHopfLax hsec hπ L r x) := by
  have husc : UpperSemicontinuousOn (fun r : ℝ ↦ fiberHopfLax hsec hπ L r x) (Ioi 0) :=
    upperSemicontinuousOn_fiberHopfLax hsec hπ hf hL_cont hL_bdd x
  refine measurable_of_Iio fun c ↦ ?_
  have hpre :
      (((Ioi (0 : ℝ)).indicator fun r : ℝ ↦ fiberHopfLax hsec hπ L r x) ⁻¹' Iio c) =
        ((Ioi (0 : ℝ) ∩ (fun r : ℝ ↦ fiberHopfLax hsec hπ L r x) ⁻¹' Iio c) ∪
          (if 0 < c then (Ioi (0 : ℝ))ᶜ else ∅)) := by
    ext r
    simp only [Set.mem_preimage, Set.mem_Iio, Set.mem_union, Set.mem_inter_iff]
    by_cases hr : (0 : ℝ) < r
    · rw [Set.indicator_of_mem hr]
      split_ifs <;> simp [hr]
    · rw [Set.indicator_of_notMem hr]
      split_ifs with hc
      · simp [hr, hc, not_lt.mp hr]
      · simp [hr, hc]
  rw [hpre]
  obtain ⟨U, hU_open, hU_eq⟩ := upperSemicontinuousOn_iff_preimage_Iio.mp husc c
  have hopen_inter :
      MeasurableSet (Ioi (0 : ℝ) ∩ (fun r : ℝ ↦ fiberHopfLax hsec hπ L r x) ⁻¹' Iio c) := by
    rw [hU_eq]
    exact measurableSet_Ioi.inter hU_open.measurableSet
  refine hopen_inter.union ?_
  split_ifs
  · exact measurableSet_Ioi.compl
  · exact MeasurableSet.empty

/-- `aestronglyMeasurable` of `r ↦ fiberHopfLax ... r x` under the pushforward law of
`inverseStableSubordinator t` for `0 < β < 1` and `t > 0`. -/
theorem aestronglyMeasurable_fiberHopfLax {κ : ℕ} [NeZero κ] {Y : Type*}
    [TopologicalSpace Y] [T1Space Y] [CompactSpace Y] {π : EuclideanSpace ℝ (Fin κ) → Y}
    {f : Y → EuclideanSpace ℝ (Fin κ)} (hsec : IsSectionOf π f) (hπ : Continuous π)
    (hf : Continuous f) {L : EuclideanSpace ℝ (Fin κ) → ℝ} (hL_cont : Continuous L)
    (hL_bdd : BddBelow (range L)) {β t : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (ht : 0 < t)
    (x : Y) :
    AEStronglyMeasurable (fun r : ℝ ↦ fiberHopfLax hsec hπ L r x)
      ((stableSubPathLaw (2 * β)).map (inverseStableSubordinator t)) := by
  have hmeas_ind := measurable_indicator_Ioi_fiberHopfLax hsec hπ hf hL_cont hL_bdd x
  have hnull : ((stableSubPathLaw (2 * β)).map (inverseStableSubordinator t)) (Iic 0) = 0 := by
    rw [map_inverseStableSubordinator hβ0 hβ1 ht, withDensity_apply _ measurableSet_Iic,
      setLIntegral_eq_zero_iff measurableSet_Iic
        (measurable_inverseStableDensity β t).ennreal_ofReal]
    filter_upwards with r hr
    simp [inverseStableDensity_of_nonpos_left β hr t]
  have hae : (Ioi (0 : ℝ)).indicator (fun r : ℝ ↦ fiberHopfLax hsec hπ L r x) =ᵐ[(stableSubPathLaw
      (2 * β)).map (inverseStableSubordinator t)]
      fun r : ℝ ↦ fiberHopfLax hsec hπ L r x := by
    rw [EventuallyEq, ae_iff]
    refine measure_mono_null (fun r hr ↦ ?_) hnull
    change ¬ (Ioi (0 : ℝ)).indicator (fun r : ℝ ↦ fiberHopfLax hsec hπ L r x) r =
      fiberHopfLax hsec hπ L r x at hr
    by_contra hnot
    exact hr (Set.indicator_of_mem (lt_of_not_ge hnot) _)
  exact hmeas_ind.aestronglyMeasurable.congr hae

end IntrinsicHopfLaxDefs

section IntrinsicHopfLaxFun

/-- Intrinsic time-fractional Hopf–Lax value function (`\label{equationu21.24}`):
`u_β(x, t) = E[ inf_{z ∈ Y} (E_t * L((f x - π⁻¹ z)/E_t) + g z) ]`,
where `g z = sectionMaxCoord f z` and `E_t = inverseStableSubordinator t` under
`stableSubPathLaw (2 * β)`. -/
noncomputable def intrinsicHopfLax {κ : ℕ} [NeZero κ] {Y : Type*} [TopologicalSpace Y] [T1Space Y]
    {π : EuclideanSpace ℝ (Fin κ) → Y} {f : Y → EuclideanSpace ℝ (Fin κ)}
    (hsec : IsSectionOf π f) (hπ : Continuous π)
    (L : EuclideanSpace ℝ (Fin κ) → ℝ) (β t : ℝ) (x : Y) : ℝ :=
  ∫ ω, fiberHopfLax hsec hπ L (inverseStableSubordinator t ω) x ∂(stableSubPathLaw (2 * β))

/-- Unfolding identity for `intrinsicHopfLax`. -/
theorem intrinsicHopfLax_def {κ : ℕ} [NeZero κ] {Y : Type*} [TopologicalSpace Y] [T1Space Y]
    {π : EuclideanSpace ℝ (Fin κ) → Y} {f : Y → EuclideanSpace ℝ (Fin κ)}
    (hsec : IsSectionOf π f) (hπ : Continuous π)
    (L : EuclideanSpace ℝ (Fin κ) → ℝ) (β t : ℝ) (x : Y) :
    intrinsicHopfLax hsec hπ L β t x =
      ∫ ω, fiberHopfLax hsec hπ L (inverseStableSubordinator t ω) x
        ∂(stableSubPathLaw (2 * β)) := by
  rw [intrinsicHopfLax]

/-- Integrability of `inverseStableSubordinator t` under `stableSubPathLaw (2 * β)` for
`0 < β < 1` and `t > 0`. -/
theorem integrable_inverseStableSubordinator {β t : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (ht : 0 < t) :
    Integrable (inverseStableSubordinator t) (stableSubPathLaw (2 * β)) := by
  have hE_meas := measurable_inverseStableSubordinator t
  have hcov : ∫⁻ ω, ‖inverseStableSubordinator t ω‖ₑ ∂(stableSubPathLaw (2 * β)) < ⊤ := by
    have h1 : (∫⁻ ω, ‖inverseStableSubordinator t ω‖ₑ ∂(stableSubPathLaw (2 * β))) =
        ∫⁻ ω, ENNReal.ofReal (inverseStableSubordinator t ω) ∂(stableSubPathLaw (2 * β)) :=
      lintegral_congr fun ω ↦ Real.eNorm_eq_ofReal (inverseStableSubordinator_nonneg t ω)
    rw [h1, ← lintegral_map ENNReal.continuous_ofReal.measurable hE_meas,
      map_inverseStableSubordinator hβ0 hβ1 ht,
      lintegral_withDensity_eq_lintegral_mul _
        (measurable_inverseStableDensity β t).ennreal_ofReal ENNReal.continuous_ofReal.measurable]
    change ∫⁻ r : ℝ, ENNReal.ofReal (inverseStableDensity β r t) * ENNReal.ofReal r < ⊤
    have hEq : (fun r : ℝ ↦ ENNReal.ofReal (inverseStableDensity β r t) * ENNReal.ofReal r) =
        (Ioi (0 : ℝ)).indicator
          (fun r : ℝ ↦ ENNReal.ofReal (r ^ (1 : ℝ) * inverseStableDensity β r t)) := by
      ext r
      by_cases hr : 0 < r
      · simp [hr, ← ENNReal.ofReal_mul (inverseStableDensity_nonneg hβ0 r t), mul_comm]
      · simp [hr, inverseStableDensity_of_nonpos_left β (not_lt.mp hr) t]
    rw [hEq, lintegral_indicator measurableSet_Ioi]
    have hint_r := (integrableOn_rpow_mul_inverseStableDensity hβ0 hβ1 ht one_pos).2
    rw [HasFiniteIntegral] at hint_r
    convert hint_r using 1
    refine lintegral_congr_ae (ae_restrict_of_forall_mem measurableSet_Ioi fun r hr ↦ ?_)
    exact (Real.eNorm_eq_ofReal (mul_nonneg (Real.rpow_nonneg hr.le _)
      (inverseStableDensity_nonneg hβ0 r t))).symm
  exact ⟨hE_meas.aestronglyMeasurable, hcov⟩

/-- Integrability of `ω ↦ fiberHopfLax hsec hπ L (inverseStableSubordinator t ω) x` under
`stableSubPathLaw (2 * β)` when `Y` is compact, `f` and `L` are continuous, and `L` is bounded
below. -/
theorem integrable_fiberHopfLax_comp_inverseStableSubordinator {κ : ℕ} [NeZero κ] {Y : Type*}
    [TopologicalSpace Y] [T1Space Y] [CompactSpace Y] {π : EuclideanSpace ℝ (Fin κ) → Y}
    {f : Y → EuclideanSpace ℝ (Fin κ)} (hsec : IsSectionOf π f) (hπ : Continuous π)
    (hf : Continuous f) {L : EuclideanSpace ℝ (Fin κ) → ℝ} (hL_cont : Continuous L)
    (hL_bdd : BddBelow (range L)) {β t : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (ht : 0 < t)
    (x : Y) :
    Integrable (fun ω : ℚ → ℝ ↦ fiberHopfLax hsec hπ L (inverseStableSubordinator t ω) x)
      (stableSubPathLaw (2 * β)) := by
  have : Nonempty Y := ⟨x⟩
  have ⟨mL, hmL⟩ := hL_bdd
  have ⟨mg, hmg⟩ := (isCompact_range (Continuous.sectionMaxCoord hf)).bddBelow
  have hmL' : ∀ v, mL ≤ L v := fun v ↦ hmL (mem_range_self v)
  have hmg' : ∀ z, mg ≤ sectionMaxCoord f z := fun z ↦ hmg (mem_range_self z)
  have hae_meas : AEStronglyMeasurable
      (fun ω : ℚ → ℝ ↦ fiberHopfLax hsec hπ L (inverseStableSubordinator t ω) x)
      (stableSubPathLaw (2 * β)) :=
    (aestronglyMeasurable_fiberHopfLax hsec hπ hf hL_cont hL_bdd hβ0 hβ1 ht x).comp_measurable
      (measurable_inverseStableSubordinator t)
  have hE_int : Integrable (inverseStableSubordinator t) (stableSubPathLaw (2 * β)) :=
    integrable_inverseStableSubordinator hβ0 hβ1 ht
  let C0 : ℝ := max |L 0| |mL| + |sectionMaxCoord f x| + |mg|
  have hdom : Integrable (fun ω : ℚ → ℝ ↦ C0 * (inverseStableSubordinator t ω + 1))
      (stableSubPathLaw (2 * β)) :=
    ((hE_int.add (integrable_const (1 : ℝ))).const_mul C0)
  refine hdom.mono' hae_meas (ae_of_all _ fun ω ↦ ?_)
  have hr : 0 ≤ inverseStableSubordinator t ω := inverseStableSubordinator_nonneg t ω
  have hup := fiberHopfLax_le_self hsec hπ hf hL_bdd hr x
  have hlo := le_fiberHopfLax_of_lowerBound hsec hπ hmL' hmg' hr x
  rw [Real.norm_eq_abs, abs_le]
  have h3 : |sectionMaxCoord f x| ≤ C0 := by
    have : 0 ≤ max |L 0| |mL| := le_max_of_le_left (abs_nonneg _)
    linarith [abs_nonneg mg]
  refine ⟨?_, ?_⟩
  · have : 0 ≤ max |L 0| |mL| := le_max_of_le_left (abs_nonneg _)
    calc
      -(C0 * (inverseStableSubordinator t ω + 1)) =
          (-C0) * inverseStableSubordinator t ω + (-C0) := by ring
      _ ≤ inverseStableSubordinator t ω * mL + mg := by
          refine add_le_add ?_ ?_
          · rw [mul_comm (inverseStableSubordinator t ω) mL]
            refine mul_le_mul_of_nonneg_right ?_ hr
            have hmL_C0 : |mL| ≤ C0 :=
              (le_max_right |L 0| |mL|).trans
                (by linarith [abs_nonneg (sectionMaxCoord f x), abs_nonneg mg])
            linarith [neg_abs_le mL]
          · have hmg_C0 : |mg| ≤ C0 := by linarith [abs_nonneg (sectionMaxCoord f x)]
            linarith [neg_abs_le mg]
      _ ≤ fiberHopfLax hsec hπ L (inverseStableSubordinator t ω) x := hlo
  · calc
      fiberHopfLax hsec hπ L (inverseStableSubordinator t ω) x ≤
          inverseStableSubordinator t ω * L 0 + sectionMaxCoord f x := hup
      _ ≤ C0 * inverseStableSubordinator t ω + C0 := by
          refine add_le_add ?_ ?_
          · rw [mul_comm _ (L 0)]
            refine mul_le_mul_of_nonneg_right ?_ hr
            have hL0_C0 : |L 0| ≤ C0 :=
              (le_max_left |L 0| |mL|).trans
                (by linarith [abs_nonneg (sectionMaxCoord f x), abs_nonneg mg])
            linarith [le_abs_self (L 0)]
          · linarith [le_abs_self (sectionMaxCoord f x)]
      _ = C0 * (inverseStableSubordinator t ω + 1) := by ring

/-- Density integral formula for `intrinsicHopfLax`:
`intrinsicHopfLax hsec hπ L β t x =
  ∫ r in Ioi 0, fiberHopfLax hsec hπ L r x * inverseStableDensity β r t`. -/
theorem intrinsicHopfLax_eq_integral_density {κ : ℕ} [NeZero κ] {Y : Type*} [TopologicalSpace Y]
    [T1Space Y] [CompactSpace Y] {π : EuclideanSpace ℝ (Fin κ) → Y}
    {f : Y → EuclideanSpace ℝ (Fin κ)} (hsec : IsSectionOf π f) (hπ : Continuous π)
    (hf : Continuous f) {L : EuclideanSpace ℝ (Fin κ) → ℝ} (hL_cont : Continuous L)
    (hL_bdd : BddBelow (range L)) {β t : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (ht : 0 < t) (x : Y) :
    intrinsicHopfLax hsec hπ L β t x =
      ∫ r in Ioi (0 : ℝ), fiberHopfLax hsec hπ L r x * inverseStableDensity β r t :=
  integral_comp_inverseStableSubordinator hβ0 hβ1 ht
    (aestronglyMeasurable_fiberHopfLax hsec hπ hf hL_cont hL_bdd hβ0 hβ1 ht x)

/-- Self-similar `stableSubDensity (2 * β) 1` representation of `intrinsicHopfLax`:
`intrinsicHopfLax hsec hπ L β t x =
  ∫ u in Ioi 0, fiberHopfLax hsec hπ L (t ^ β * u ^ (-β)) x * stableSubDensity (2 * β) 1 u`. -/
theorem intrinsicHopfLax_eq_integral_stableSubDensity {κ : ℕ} [NeZero κ] {Y : Type*}
    [TopologicalSpace Y] [T1Space Y] [CompactSpace Y] {π : EuclideanSpace ℝ (Fin κ) → Y}
    {f : Y → EuclideanSpace ℝ (Fin κ)} (hsec : IsSectionOf π f) (hπ : Continuous π)
    (hf : Continuous f) {L : EuclideanSpace ℝ (Fin κ) → ℝ} (hL_cont : Continuous L)
    (hL_bdd : BddBelow (range L)) {β t : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (ht : 0 < t) (x : Y) :
    intrinsicHopfLax hsec hπ L β t x =
      ∫ u in Ioi (0 : ℝ),
        fiberHopfLax hsec hπ L (t ^ β * u ^ (-β)) x * stableSubDensity (2 * β) 1 u := by
  rw [intrinsicHopfLax_eq_integral_density hsec hπ hf hL_cont hL_bdd hβ0 hβ1 ht x,
    setIntegral_mul_inverseStableDensity hβ0 ht]

/-- Integrability of `r ↦ fiberHopfLax ... r x * inverseStableDensity β r t` on `Ioi 0`. -/
theorem integrableOn_fiberHopfLax_mul_inverseStableDensity {κ : ℕ} [NeZero κ] {Y : Type*}
    [TopologicalSpace Y] [T1Space Y] [CompactSpace Y] {π : EuclideanSpace ℝ (Fin κ) → Y}
    {f : Y → EuclideanSpace ℝ (Fin κ)} (hsec : IsSectionOf π f) (hπ : Continuous π)
    (hf : Continuous f) {L : EuclideanSpace ℝ (Fin κ) → ℝ} (hL_cont : Continuous L)
    (hL_bdd : BddBelow (range L)) {β t : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (ht : 0 < t) (x : Y) :
    IntegrableOn (fun r : ℝ ↦ fiberHopfLax hsec hπ L r x * inverseStableDensity β r t)
      (Ioi 0) volume := by
  have hint_E := integrable_fiberHopfLax_comp_inverseStableSubordinator
    hsec hπ hf hL_cont hL_bdd hβ0 hβ1 ht x
  have hmeas_E := measurable_inverseStableSubordinator t
  have hint_map : Integrable (fun r : ℝ ↦ fiberHopfLax hsec hπ L r x)
      ((stableSubPathLaw (2 * β)).map (inverseStableSubordinator t)) :=
    (integrable_map_measure
      (aestronglyMeasurable_fiberHopfLax hsec hπ hf hL_cont hL_bdd hβ0 hβ1 ht x)
      hmeas_E.aemeasurable).mpr hint_E
  rw [map_inverseStableSubordinator hβ0 hβ1 ht,
    integrable_withDensity_iff_integrable_smul'
      (measurable_inverseStableDensity β t).ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)] at hint_map
  have heq : ((Ioi (0 : ℝ)).indicator
      fun r : ℝ ↦ fiberHopfLax hsec hπ L r x * inverseStableDensity β r t) =
      fun r : ℝ ↦
        (ENNReal.ofReal (inverseStableDensity β r t)).toReal • fiberHopfLax hsec hπ L r x := by
    ext r
    by_cases hr : 0 < r
    · simp [hr, ENNReal.toReal_ofReal (inverseStableDensity_nonneg hβ0 r t), smul_eq_mul,
        mul_comm]
    · simp [hr, inverseStableDensity_of_nonpos_left β (not_lt.mp hr) t]
  rw [← integrable_indicator_iff measurableSet_Ioi, heq]
  exact hint_map

section SectionOscillationAndShifted

/-- Coordinate-maximum oscillation `sup_{x, y} (g x - g y)` of `sectionMaxCoord f` over `Y`. -/
noncomputable def sectionOsc {κ : ℕ} [NeZero κ] {Y : Type*}
    (f : Y → EuclideanSpace ℝ (Fin κ)) : ℝ :=
  sSup (Set.range fun p : Y × Y ↦ sectionMaxCoord f p.1 - sectionMaxCoord f p.2)

/-- Unfolding identity for `sectionOsc`. -/
theorem sectionOsc_def {κ : ℕ} [NeZero κ] {Y : Type*} (f : Y → EuclideanSpace ℝ (Fin κ)) :
    sectionOsc f =
      sSup (Set.range fun p : Y × Y ↦ sectionMaxCoord f p.1 - sectionMaxCoord f p.2) := by
  rw [sectionOsc]

/-- Boundedness above of pairwise differences of `sectionMaxCoord f` on a compact space `Y`. -/
theorem bddAbove_range_sectionMaxCoord_sub {κ : ℕ} [NeZero κ] {Y : Type*} [TopologicalSpace Y]
    [CompactSpace Y] {f : Y → EuclideanSpace ℝ (Fin κ)} (hf : Continuous f) :
    BddAbove (Set.range fun p : Y × Y ↦ sectionMaxCoord f p.1 - sectionMaxCoord f p.2) := by
  have hcont : Continuous fun p : Y × Y ↦ sectionMaxCoord f p.1 - sectionMaxCoord f p.2 :=
    ((Continuous.sectionMaxCoord hf).comp continuous_fst).sub
      ((Continuous.sectionMaxCoord hf).comp continuous_snd)
  exact (isCompact_range hcont).bddAbove

/-- Nonnegativity of `sectionOsc f` on a compact space `Y`. -/
theorem sectionOsc_nonneg {κ : ℕ} [NeZero κ] {Y : Type*} [TopologicalSpace Y] [CompactSpace Y]
    {f : Y → EuclideanSpace ℝ (Fin κ)} (hf : Continuous f) : 0 ≤ sectionOsc f := by
  by_cases hne : Nonempty Y
  · obtain ⟨y⟩ := hne
    have h0 : (0 : ℝ) = sectionMaxCoord f y - sectionMaxCoord f y := (sub_self _).symm
    rw [h0]
    exact le_csSup (bddAbove_range_sectionMaxCoord_sub hf) ⟨(y, y), rfl⟩
  · have : IsEmpty (Y × Y) := ⟨fun p ↦ hne ⟨p.1⟩⟩
    rw [sectionOsc_def, Set.range_eq_empty, Real.sSup_empty]

/-- Upper bound `sectionMaxCoord f x - sectionMaxCoord f z ≤ sectionOsc f` on compact `Y`. -/
theorem sectionMaxCoord_sub_le_sectionOsc {κ : ℕ} [NeZero κ] {Y : Type*} [TopologicalSpace Y]
    [CompactSpace Y] {f : Y → EuclideanSpace ℝ (Fin κ)} (hf : Continuous f) (x z : Y) :
    sectionMaxCoord f x - sectionMaxCoord f z ≤ sectionOsc f :=
  le_csSup (bddAbove_range_sectionMaxCoord_sub hf) ⟨(x, z), rfl⟩

/-- Uniform oscillation bound `|fiberHopfLax ... r x - fiberHopfLax ... r y| ≤ sectionOsc f`
when `0 ≤ r`, `L 0 = 0`, and `0 ≤ L v` for all `v`. -/
theorem abs_fiberHopfLax_sub_le_sectionOsc {κ : ℕ} [NeZero κ] {Y : Type*} [TopologicalSpace Y]
    [T1Space Y] [CompactSpace Y] {π : EuclideanSpace ℝ (Fin κ) → Y}
    {f : Y → EuclideanSpace ℝ (Fin κ)} (hsec : IsSectionOf π f) (hπ : Continuous π)
    (hf : Continuous f) {L : EuclideanSpace ℝ (Fin κ) → ℝ} (hL0 : L 0 = 0)
    (hL_nn : ∀ v, 0 ≤ L v) {r : ℝ} (hr : 0 ≤ r) (x y : Y) :
    |fiberHopfLax hsec hπ L r x - fiberHopfLax hsec hπ L r y| ≤ sectionOsc f := by
  have hbdd : BddBelow (range L) := ⟨0, forall_mem_range.2 hL_nn⟩
  have hasym : ∀ a b : Y,
      fiberHopfLax hsec hπ L r a - fiberHopfLax hsec hπ L r b ≤ sectionOsc f := by
    intro a b
    have : Nonempty Y := ⟨b⟩
    rw [sub_le_comm]
    refine le_fiberHopfLax hsec hπ fun z ↦ ?_
    have h1 := fiberHopfLax_le_self hsec hπ hf hbdd hr a
    rw [hL0, mul_zero, zero_add] at h1
    have h2 := sectionMaxCoord_sub_le_sectionOsc hf a z
    have h3 : 0 ≤ r * L (r⁻¹ • (f b - closestFiberPoint hsec hπ (f b) z)) :=
      mul_nonneg hr (hL_nn _)
    linarith
  exact abs_sub_le_iff.mpr ⟨hasym x y, hasym y x⟩

end SectionOscillationAndShifted

end IntrinsicHopfLaxFun

/-! ### Part 3: Quadratic Lagrangian verification (`Eq. (9)` and `Eq. (10)`) -/

section Lagrangians

/-- Quadratic kinetic Lagrangian `L(v) = (1 / 2) * ‖v‖ ^ 2` on `EuclideanSpace ℝ (Fin κ)`. -/
noncomputable def quadraticLag {κ : ℕ} (v : EuclideanSpace ℝ (Fin κ)) : ℝ :=
  (1 / 2 : ℝ) * ‖v‖ ^ 2

/-- Unfolding identity for `quadraticLag`. -/
theorem quadraticLag_def {κ : ℕ} (v : EuclideanSpace ℝ (Fin κ)) :
    quadraticLag v = (1 / 2 : ℝ) * ‖v‖ ^ 2 := by
  rw [quadraticLag]

/-- Nonnegativity of `quadraticLag`. -/
theorem quadraticLag_nonneg {κ : ℕ} (v : EuclideanSpace ℝ (Fin κ)) : 0 ≤ quadraticLag v := by
  unfold quadraticLag; positivity

/-- Continuity of `quadraticLag`. -/
@[continuity, fun_prop]
theorem continuous_quadraticLag {κ : ℕ} : Continuous (quadraticLag (κ := κ)) := by
  unfold quadraticLag; fun_prop

/-- Lower bound for `quadraticLag`. -/
theorem bddBelow_range_quadraticLag {κ : ℕ} : BddBelow (range (quadraticLag (κ := κ))) :=
  ⟨0, forall_mem_range.2 quadraticLag_nonneg⟩

/-- Square root identity `√(quadraticLag v) = (1 / √2) * ‖v‖`. -/
@[simp]
theorem sqrt_quadraticLag {κ : ℕ} (v : EuclideanSpace ℝ (Fin κ)) :
    Real.sqrt (quadraticLag v) = (1 / Real.sqrt 2) * ‖v‖ := by
  unfold quadraticLag
  rw [one_div, Real.sqrt_mul (inv_nonneg.mpr zero_le_two), Real.sqrt_inv,
    Real.sqrt_sq (norm_nonneg v), one_div]

/-- Verification of hypothesis `(9)` (`\label{equationPorpL}`) for `L(v) = (1 / 2) ‖v‖ ^ 2`
using `half_sq_infDist_sub_half_sq_infDist_le`: for `r > 0` and any `x, y, z : Y`,
`r * L ((f x - a_{x,z}) / r) - r * L ((f y - a_{y,z}) / r) ≤
  (√2 * K) * √(L ((f x - f y) / r))`. -/
theorem quadraticLag_fiber_sub_le {κ : ℕ} {Y : Type*} [TopologicalSpace Y] [T1Space Y]
    [CompactSpace Y] {π : EuclideanSpace ℝ (Fin κ) → Y} {f : Y → EuclideanSpace ℝ (Fin κ)}
    (hsec : IsSectionOf π f) (hπ : Continuous π) (hf : Continuous f)
    {r : ℝ} (hr : 0 < r) (x y z : Y) :
    r * quadraticLag (r⁻¹ • (f x - closestFiberPoint hsec hπ (f x) z)) -
        r * quadraticLag (r⁻¹ • (f y - closestFiberPoint hsec hπ (f y) z)) ≤
      (Real.sqrt 2 * intrinsicSectionBound π f) *
        Real.sqrt (quadraticLag (r⁻¹ • (f x - f y))) := by
  have hnorm_smul : ∀ w : EuclideanSpace ℝ (Fin κ),
      r * quadraticLag (r⁻¹ • w) = ((1 / 2 : ℝ) * ‖w‖ ^ 2) / r := by
    intro w
    rw [quadraticLag_def, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr), mul_pow]
    have hinv : r * r⁻¹ ^ 2 = r⁻¹ := by field_simp [hr.ne']
    calc
      r * ((1 / 2 : ℝ) * (r⁻¹ ^ 2 * ‖w‖ ^ 2)) = (1 / 2 : ℝ) * ‖w‖ ^ 2 * (r * r⁻¹ ^ 2) := by ring
      _ = (1 / 2 : ℝ) * ‖w‖ ^ 2 * r⁻¹ := by rw [hinv]
      _ = ((1 / 2 : ℝ) * ‖w‖ ^ 2) / r := by ring
  rw [hnorm_smul, hnorm_smul, norm_sub_closestFiberPoint, norm_sub_closestFiberPoint,
    sqrt_quadraticLag, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr)]
  have hsq := half_sq_infDist_sub_half_sq_infDist_le hsec hf x y z
  have hhalf :
      ((1 / 2 : ℝ) * Metric.infDist (f x) (π ⁻¹' {z}) ^ 2) / r -
          ((1 / 2 : ℝ) * Metric.infDist (f y) (π ⁻¹' {z}) ^ 2) / r ≤
        (intrinsicSectionBound π f * dist (f x) (f y)) / r := by
    rw [← sub_div]
    exact div_le_div_of_nonneg_right hsq hr.le
  refine hhalf.trans_eq ?_
  rw [dist_eq_norm]
  have hsq2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
  field_simp [hsq2, hr.ne']

/-- Verification of hypothesis `(10)` (`\label{equationPorpL.6giugno}`) for
`L(v) = (1 / 2) ‖v‖ ^ 2`: `r ↦ r * L (r⁻¹ • (f x - closestFiberPoint ...))` is antitone on
`(0, ∞)`. -/
theorem quadraticLag_antitone_time {κ : ℕ} {Y : Type*} [TopologicalSpace Y] [T1Space Y]
    {π : EuclideanSpace ℝ (Fin κ) → Y} {f : Y → EuclideanSpace ℝ (Fin κ)}
    (hsec : IsSectionOf π f) (hπ : Continuous π) (x z : Y)
    {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₁₂ : r₁ ≤ r₂) :
    r₂ * quadraticLag (r₂⁻¹ • (f x - closestFiberPoint hsec hπ (f x) z)) ≤
      r₁ * quadraticLag (r₁⁻¹ • (f x - closestFiberPoint hsec hπ (f x) z)) := by
  have hr₂ : 0 < r₂ := lt_of_lt_of_le hr₁ hr₁₂
  rw [quadraticLag_def, quadraticLag_def, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hr₁), abs_of_pos (inv_pos.mpr hr₂)]
  have hmul : ∀ {r : ℝ}, 0 < r → ∀ a : ℝ,
      r * ((1 / 2 : ℝ) * (r⁻¹ * a) ^ 2) = ((1 / 2 : ℝ) * a ^ 2) * r⁻¹ := by
    intro r hr a
    have hinv : r * r⁻¹ ^ 2 = r⁻¹ := by field_simp [hr.ne']
    calc
      r * ((1 / 2 : ℝ) * (r⁻¹ * a) ^ 2) = (1 / 2 : ℝ) * a ^ 2 * (r * r⁻¹ ^ 2) := by ring
      _ = ((1 / 2 : ℝ) * a ^ 2) * r⁻¹ := by rw [hinv]
  rw [hmul hr₁, hmul hr₂]
  exact mul_le_mul_of_nonneg_left ((inv_le_inv₀ hr₂ hr₁).mpr hr₁₂) (by positivity)

/-- Unconditional Legendre/Fenchel bound for `quadraticLag`:
`ℓ * ‖v‖ - quadraticLag v ≤ ℓ ^ 2 / 2` for every `ℓ : ℝ` and `v : EuclideanSpace ℝ (Fin κ)`. -/
theorem quadraticLag_legendre_bound {κ : ℕ} (ℓ : ℝ) (v : EuclideanSpace ℝ (Fin κ)) :
    ℓ * ‖v‖ - quadraticLag v ≤ ℓ ^ 2 / 2 := by
  rw [quadraticLag_def]
  nlinarith [sq_nonneg (‖v‖ - ℓ)]
end Lagrangians

/-! ### Part 4: Proposition 2.6(1)–(2) (`\label{prop2.6}`) -/

section Proposition2_6

/-- Almost-sure strict positivity of `inverseStableSubordinator t` under `stableSubPathLaw (2 * β)`
for `0 < β < 1` and `t > 0`. -/
theorem ae_pos_inverseStableSubordinator {β t : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (ht : 0 < t) :
    ∀ᵐ ω ∂(stableSubPathLaw (2 * β)), 0 < inverseStableSubordinator t ω := by
  have hmap_0 : (stableSubPathLaw (2 * β)) {ω | inverseStableSubordinator t ω ≤ 0} = 0 := by
    have hmeas := measurable_inverseStableSubordinator t
    have heq : (stableSubPathLaw (2 * β)) {ω | inverseStableSubordinator t ω ≤ 0} =
        ((stableSubPathLaw (2 * β)).map (inverseStableSubordinator t)) (Iic 0) := by
      rw [Measure.map_apply hmeas measurableSet_Iic]; rfl
    rw [heq, map_inverseStableSubordinator hβ0 hβ1 ht, withDensity_apply _ measurableSet_Iic,
      setLIntegral_eq_zero_iff measurableSet_Iic
        (measurable_inverseStableDensity β t).ennreal_ofReal]
    filter_upwards with r hr
    simp [inverseStableDensity_of_nonpos_left β hr t]
  rw [ae_iff]
  convert hmap_0 using 2
  ext ω; simp [not_lt]

/-- **Proposition 2.6(1)** (unconditional quadratic spatial modulus): for `L = quadraticLag`,
compact `Y`, continuous quotient `π` and section `f`, and `0 < β < 1`, there exists `C₀ > 0`
such that for all `t > 0` and `x, y : Y`,
`|u_β(x, t) - u_β(y, t)| ≤`
`  (sectionOsc f * C₀ * t ^ (-β) + intrinsicSectionBound π f) * √‖f x - f y‖`. -/
theorem abs_intrinsicHopfLax_quadraticLag_sub_le {κ : ℕ} [NeZero κ] {Y : Type*}
    [TopologicalSpace Y] [T1Space Y] [CompactSpace Y] {π : EuclideanSpace ℝ (Fin κ) → Y}
    {f : Y → EuclideanSpace ℝ (Fin κ)} (hsec : IsSectionOf π f) (hπ : Continuous π)
    (hf : Continuous f) {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) :
    ∃ C₀ > 0, ∀ {t : ℝ}, 0 < t → ∀ x y : Y,
      |intrinsicHopfLax hsec hπ quadraticLag β t x -
          intrinsicHopfLax hsec hπ quadraticLag β t y| ≤
        (sectionOsc f * C₀ * t ^ (-β) + intrinsicSectionBound π f) *
          Real.sqrt ‖f x - f y‖ := by
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := prob_inverseStableSubordinator_le_const_mul hβ0 hβ1
  refine ⟨C₀, hC₀_pos, fun {t} ht x y ↦ ?_⟩
  by_cases hxy : ‖f x - f y‖ = 0
  · have hfeq : f x = f y := sub_eq_zero.mp (norm_eq_zero.mp hxy)
    have hΦ_eq : ∀ r : ℝ, fiberHopfLax hsec hπ quadraticLag r x =
        fiberHopfLax hsec hπ quadraticLag r y := fun r ↦ by
      simp [fiberHopfLax, hfeq]
    have hu_eq : intrinsicHopfLax hsec hπ quadraticLag β t x =
        intrinsicHopfLax hsec hπ quadraticLag β t y := by
      simp only [intrinsicHopfLax_def, hΦ_eq]
    rw [hu_eq, sub_self, abs_zero, hxy, Real.sqrt_zero, mul_zero]
  · have hnorm_pos : 0 < ‖f x - f y‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hxy)
    let δ : ℝ := Real.sqrt ‖f x - f y‖
    have hδ_pos : 0 < δ := Real.sqrt_pos.mpr hnorm_pos
    have hK_nn : 0 ≤ intrinsicSectionBound π f := intrinsicSectionBound_nonneg
    have hasym : ∀ a b : Y, ‖f a - f b‖ = ‖f x - f y‖ →
        intrinsicHopfLax hsec hπ quadraticLag β t a -
            intrinsicHopfLax hsec hπ quadraticLag β t b ≤
          (sectionOsc f * C₀ * t ^ (-β) + intrinsicSectionBound π f) * δ := by
      intro a b hab_norm
      have : Nonempty Y := ⟨a⟩
      have hint_a := integrableOn_fiberHopfLax_mul_inverseStableDensity hsec hπ hf
        continuous_quadraticLag bddBelow_range_quadraticLag hβ0 hβ1 ht a
      have hint_b := integrableOn_fiberHopfLax_mul_inverseStableDensity hsec hπ hf
        continuous_quadraticLag bddBelow_range_quadraticLag hβ0 hβ1 ht b
      have hint_sub : IntegrableOn (fun r : ℝ ↦
          (fiberHopfLax hsec hπ quadraticLag r a - fiberHopfLax hsec hπ quadraticLag r b) *
            inverseStableDensity β r t) (Ioi 0) volume :=
        (hint_a.sub hint_b).congr_fun (fun r _ ↦ by dsimp only [Pi.sub_apply]; ring)
          measurableSet_Ioi
      have hint_1 : IntegrableOn (fun r : ℝ ↦
          (fiberHopfLax hsec hπ quadraticLag r a - fiberHopfLax hsec hπ quadraticLag r b) *
            inverseStableDensity β r t) (Ioc 0 δ) volume :=
        hint_sub.mono_set Ioc_subset_Ioi_self
      have hint_2 : IntegrableOn (fun r : ℝ ↦
          (fiberHopfLax hsec hπ quadraticLag r a - fiberHopfLax hsec hπ quadraticLag r b) *
            inverseStableDensity β r t) (Ioi δ) volume :=
        hint_sub.mono_set (Ioi_subset_Ioi hδ_pos.le)
      rw [intrinsicHopfLax_eq_integral_density hsec hπ hf continuous_quadraticLag
          bddBelow_range_quadraticLag hβ0 hβ1 ht a,
        intrinsicHopfLax_eq_integral_density hsec hπ hf continuous_quadraticLag
          bddBelow_range_quadraticLag hβ0 hβ1 ht b,
        ← integral_sub hint_a hint_b]
      have hcongr : (∫ r in Ioi (0 : ℝ),
          (fiberHopfLax hsec hπ quadraticLag r a * inverseStableDensity β r t -
            fiberHopfLax hsec hπ quadraticLag r b * inverseStableDensity β r t)) =
          (∫ r in Ioc (0 : ℝ) δ,
            (fiberHopfLax hsec hπ quadraticLag r a - fiberHopfLax hsec hπ quadraticLag r b) *
              inverseStableDensity β r t) +
            (∫ r in Ioi δ,
              (fiberHopfLax hsec hπ quadraticLag r a - fiberHopfLax hsec hπ quadraticLag r b) *
                inverseStableDensity β r t) := by
        calc
          (∫ r in Ioi (0 : ℝ),
              (fiberHopfLax hsec hπ quadraticLag r a * inverseStableDensity β r t -
                fiberHopfLax hsec hπ quadraticLag r b * inverseStableDensity β r t)) =
              ∫ r in Ioi (0 : ℝ),
                (fiberHopfLax hsec hπ quadraticLag r a - fiberHopfLax hsec hπ quadraticLag r b) *
                  inverseStableDensity β r t :=
            setIntegral_congr_fun measurableSet_Ioi fun r _ ↦ by ring
          _ = _ := by
            rw [← Ioc_union_Ioi_eq_Ioi hδ_pos.le,
              setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi hint_1 hint_2]
      have hpt1 :
          (∫ r in Ioc (0 : ℝ) δ,
            (fiberHopfLax hsec hπ quadraticLag r a - fiberHopfLax hsec hπ quadraticLag r b) *
              inverseStableDensity β r t) ≤ sectionOsc f * C₀ * t ^ (-β) * δ := by
        have hint_rhs1 : IntegrableOn (fun r : ℝ ↦ sectionOsc f * inverseStableDensity β r t)
            (Ioc 0 δ) volume :=
          ((integrableOn_inverseStableDensity hβ0 hβ1 ht).mono_set Ioc_subset_Ioi_self).const_mul _
        calc
          ∫ r in Ioc (0 : ℝ) δ,
              (fiberHopfLax hsec hπ quadraticLag r a - fiberHopfLax hsec hπ quadraticLag r b) *
                inverseStableDensity β r t ≤
              ∫ r in Ioc (0 : ℝ) δ, sectionOsc f * inverseStableDensity β r t := by
            refine setIntegral_mono_on hint_1 hint_rhs1 measurableSet_Ioc fun r hr ↦ ?_
            have hosc := (abs_le.mp (abs_fiberHopfLax_sub_le_sectionOsc hsec hπ hf
              (by simp [quadraticLag]) quadraticLag_nonneg hr.1.le a b)).2
            exact mul_le_mul_of_nonneg_right hosc (inverseStableDensity_nonneg hβ0 r t)
          _ = sectionOsc f * ∫ r in Ioc (0 : ℝ) δ, inverseStableDensity β r t :=
            integral_const_mul _ _
          _ = sectionOsc f * (stableSubPathLaw (2 * β)).real
              {ω | inverseStableSubordinator t ω ≤ δ} := by
            rw [prob_inverseStableSubordinator_le_eq_integral hβ0 hβ1 ht hδ_pos]
          _ ≤ sectionOsc f * (C₀ * t ^ (-β) * δ) :=
            mul_le_mul_of_nonneg_left (hC₀ ht hδ_pos) (sectionOsc_nonneg hf)
          _ = sectionOsc f * C₀ * t ^ (-β) * δ := by ring
      have hpt2 :
          (∫ r in Ioi δ,
            (fiberHopfLax hsec hπ quadraticLag r a - fiberHopfLax hsec hπ quadraticLag r b) *
              inverseStableDensity β r t) ≤ intrinsicSectionBound π f * δ := by
        have hint_rhs2 : IntegrableOn
            (fun r : ℝ ↦ (intrinsicSectionBound π f * δ) * inverseStableDensity β r t)
            (Ioi δ) volume :=
          ((integrableOn_inverseStableDensity hβ0 hβ1 ht).mono_set
            (Ioi_subset_Ioi hδ_pos.le)).const_mul _
        calc
          ∫ r in Ioi δ,
              (fiberHopfLax hsec hπ quadraticLag r a - fiberHopfLax hsec hπ quadraticLag r b) *
                inverseStableDensity β r t ≤
              ∫ r in Ioi δ, (intrinsicSectionBound π f * δ) * inverseStableDensity β r t := by
            refine setIntegral_mono_on hint_2 hint_rhs2 measurableSet_Ioi fun r hr ↦ ?_
            have hr_gt : δ < r := mem_Ioi.mp hr
            have hr_pos : 0 < r := lt_trans hδ_pos hr_gt
            have hdiff_r : fiberHopfLax hsec hπ quadraticLag r a -
                fiberHopfLax hsec hπ quadraticLag r b ≤
                (intrinsicSectionBound π f / r) * ‖f a - f b‖ := by
              rw [sub_le_comm]
              refine le_fiberHopfLax hsec hπ fun z ↦ sub_le_comm.mp ?_
              have hle_a := fiberHopfLax_le hsec hπ hf bddBelow_range_quadraticLag hr_pos.le a z
              have hq := quadraticLag_fiber_sub_le hsec hπ hf hr_pos a b z
              rw [sqrt_quadraticLag, norm_smul, Real.norm_eq_abs,
                abs_of_pos (inv_pos.mpr hr_pos)] at hq
              have hsq2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
              have hcalc : (Real.sqrt 2 * intrinsicSectionBound π f) *
                  ((1 / Real.sqrt 2) * (r⁻¹ * ‖f a - f b‖)) =
                  (intrinsicSectionBound π f / r) * ‖f a - f b‖ := by
                field_simp [hsq2, hr_pos.ne']
              linarith
            have hdiv : intrinsicSectionBound π f / r ≤ intrinsicSectionBound π f / δ :=
              div_le_div_of_nonneg_left hK_nn hδ_pos hr_gt.le
            have hbd : (intrinsicSectionBound π f / r) * ‖f a - f b‖ ≤
                intrinsicSectionBound π f * δ := by
              have hsqδ : ‖f a - f b‖ = δ * δ := by
                rw [hab_norm]; dsimp only [δ]; exact (Real.mul_self_sqrt hnorm_pos.le).symm
              calc
                (intrinsicSectionBound π f / r) * ‖f a - f b‖ ≤
                    (intrinsicSectionBound π f / δ) * ‖f a - f b‖ :=
                  mul_le_mul_of_nonneg_right hdiv (norm_nonneg _)
                _ = intrinsicSectionBound π f * δ := by
                  rw [hsqδ]; field_simp [hδ_pos.ne']
            exact mul_le_mul_of_nonneg_right (hdiff_r.trans hbd)
              (inverseStableDensity_nonneg hβ0 r t)
          _ = (intrinsicSectionBound π f * δ) *
              ∫ r in Ioi δ, inverseStableDensity β r t := integral_const_mul _ _
          _ ≤ (intrinsicSectionBound π f * δ) *
              ∫ r in Ioi (0 : ℝ), inverseStableDensity β r t := by
            refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hK_nn hδ_pos.le)
            refine setIntegral_mono_set (integrableOn_inverseStableDensity hβ0 hβ1 ht) ?_
              (Ioi_subset_Ioi hδ_pos.le).eventuallySubset
            exact ae_of_all _ fun r ↦ inverseStableDensity_nonneg hβ0 r t
          _ = intrinsicSectionBound π f * δ := by
            rw [setIntegral_inverseStableDensity_Ioi hβ0 hβ1 ht, mul_one]
      rw [hcongr]
      linarith
    exact abs_sub_le_iff.mpr ⟨hasym x y rfl, hasym y x (norm_sub_rev (f y) (f x))⟩

/-- **Proposition 2.6(1)** (unconditional expectation version for subquadratic Lagrangians):
when `L ≥ 0` satisfies `(9)` and `√(L v) ≤ A * √‖v‖ + B`, integrability of the
stochastic right-hand side holds automatically from
`integrable_rpow_neg_half_inverseStableSubordinator` (no integrability hypothesis needed). -/
theorem abs_intrinsicHopfLax_sub_le_of_subquadratic {κ : ℕ} [NeZero κ] {Y : Type*}
    [TopologicalSpace Y] [T1Space Y] [CompactSpace Y] {π : EuclideanSpace ℝ (Fin κ) → Y}
    {f : Y → EuclideanSpace ℝ (Fin κ)} (hsec : IsSectionOf π f) (hπ : Continuous π)
    (hf : Continuous f) {L : EuclideanSpace ℝ (Fin κ) → ℝ} (hL_cont : Continuous L)
    (hL_nn : ∀ v, 0 ≤ L v) {C A B : ℝ} (hC : 0 ≤ C)
    (hL_subq : ∀ v : EuclideanSpace ℝ (Fin κ), Real.sqrt (L v) ≤ A * Real.sqrt ‖v‖ + B)
    (hL_diff : ∀ {r : ℝ}, 0 < r → ∀ x y z : Y,
      r * L (r⁻¹ • (f x - closestFiberPoint hsec hπ (f x) z)) -
          r * L (r⁻¹ • (f y - closestFiberPoint hsec hπ (f y) z)) ≤
        C * Real.sqrt (L (r⁻¹ • (f x - f y))))
    {β t : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (ht : 0 < t) (x y : Y) :
    |intrinsicHopfLax hsec hπ L β t x - intrinsicHopfLax hsec hπ L β t y| ≤
      ∫ ω, C * max (Real.sqrt (L ((inverseStableSubordinator t ω)⁻¹ • (f x - f y))))
        (Real.sqrt (L ((inverseStableSubordinator t ω)⁻¹ • (f y - f x))))
        ∂(stableSubPathLaw (2 * β)) := by
  have : Nonempty Y := ⟨x⟩
  have hL_bdd : BddBelow (range L) := ⟨0, forall_mem_range.2 hL_nn⟩
  have hint_rhs : ∀ a b : Y, Integrable (fun ω : ℚ → ℝ ↦
      C * max (Real.sqrt (L ((inverseStableSubordinator t ω)⁻¹ • (f a - f b))))
        (Real.sqrt (L ((inverseStableSubordinator t ω)⁻¹ • (f b - f a)))))
      (stableSubPathLaw (2 * β)) := by
    intro a b
    have hE_meas := measurable_inverseStableSubordinator t
    have hterm_meas : ∀ w : EuclideanSpace ℝ (Fin κ),
        Measurable (fun ω : ℚ → ℝ ↦ Real.sqrt (L ((inverseStableSubordinator t ω)⁻¹ • w))) :=
      fun w ↦ (Real.continuous_sqrt.comp
        (hL_cont.comp (continuous_id.smul continuous_const))).measurable.comp hE_meas.inv
    have hmeas : Measurable (fun ω : ℚ → ℝ ↦
        C * max (Real.sqrt (L ((inverseStableSubordinator t ω)⁻¹ • (f a - f b))))
          (Real.sqrt (L ((inverseStableSubordinator t ω)⁻¹ • (f b - f a))))) :=
      measurable_const.mul ((hterm_meas _).max (hterm_meas _))
    have hdom_int : Integrable (fun ω : ℚ → ℝ ↦
        C * (A * Real.sqrt ‖f a - f b‖ * (inverseStableSubordinator t ω) ^ (-(1 / 2 : ℝ)) + B))
        (stableSubPathLaw (2 * β)) :=
      (((integrable_rpow_neg_half_inverseStableSubordinator hβ0 hβ1 ht).const_mul _).add
        (integrable_const B)).const_mul C
    refine hdom_int.mono' hmeas.aestronglyMeasurable ?_
    filter_upwards [ae_pos_inverseStableSubordinator hβ0 hβ1 ht] with ω hω
    have hbd : ∀ w : EuclideanSpace ℝ (Fin κ), ‖w‖ = ‖f a - f b‖ →
        Real.sqrt (L ((inverseStableSubordinator t ω)⁻¹ • w)) ≤
          A * Real.sqrt ‖f a - f b‖ * (inverseStableSubordinator t ω) ^ (-(1 / 2 : ℝ)) + B := by
      intro w hw
      have h1 := hL_subq ((inverseStableSubordinator t ω)⁻¹ • w)
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hω), hw,
        Real.sqrt_mul (inv_nonneg.mpr hω.le), Real.sqrt_inv,
        Real.sqrt_eq_rpow (inverseStableSubordinator t ω), ← Real.rpow_neg hω.le] at h1
      linarith
    have hmax_bd : max (Real.sqrt (L ((inverseStableSubordinator t ω)⁻¹ • (f a - f b))))
        (Real.sqrt (L ((inverseStableSubordinator t ω)⁻¹ • (f b - f a)))) ≤
        A * Real.sqrt ‖f a - f b‖ * (inverseStableSubordinator t ω) ^ (-(1 / 2 : ℝ)) + B :=
      max_le (hbd _ rfl) (hbd _ (norm_sub_rev _ _))
    have hnn : 0 ≤ C * max (Real.sqrt (L ((inverseStableSubordinator t ω)⁻¹ • (f a - f b))))
        (Real.sqrt (L ((inverseStableSubordinator t ω)⁻¹ • (f b - f a)))) :=
      mul_nonneg hC (le_max_of_le_left (Real.sqrt_nonneg _))
    rw [Real.norm_of_nonneg hnn]
    exact mul_le_mul_of_nonneg_left hmax_bd hC
  have hasym : ∀ a b : Y,
      intrinsicHopfLax hsec hπ L β t a - intrinsicHopfLax hsec hπ L β t b ≤
        ∫ ω, C * max (Real.sqrt (L ((inverseStableSubordinator t ω)⁻¹ • (f a - f b))))
          (Real.sqrt (L ((inverseStableSubordinator t ω)⁻¹ • (f b - f a))))
          ∂(stableSubPathLaw (2 * β)) := by
    intro a b
    have hint_a := integrable_fiberHopfLax_comp_inverseStableSubordinator
      hsec hπ hf hL_cont hL_bdd hβ0 hβ1 ht a
    have hint_b := integrable_fiberHopfLax_comp_inverseStableSubordinator
      hsec hπ hf hL_cont hL_bdd hβ0 hβ1 ht b
    rw [intrinsicHopfLax_def, intrinsicHopfLax_def, ← integral_sub hint_a hint_b]
    refine integral_mono_ae (hint_a.sub hint_b) (hint_rhs a b) ?_
    filter_upwards [ae_pos_inverseStableSubordinator hβ0 hβ1 ht] with ω hω
    have hpt : fiberHopfLax hsec hπ L (inverseStableSubordinator t ω) a -
        fiberHopfLax hsec hπ L (inverseStableSubordinator t ω) b ≤
        C * Real.sqrt (L ((inverseStableSubordinator t ω)⁻¹ • (f a - f b))) := by
      rw [sub_le_comm]
      refine le_fiberHopfLax hsec hπ fun z ↦ sub_le_comm.mp ?_
      have h1 := fiberHopfLax_le hsec hπ hf hL_bdd hω.le a z
      have h2 := hL_diff hω a b z
      linarith
    exact hpt.trans (mul_le_mul_of_nonneg_left (le_max_left _ _) hC)
  rw [abs_sub_le_iff]
  refine ⟨hasym x y, ?_⟩
  simpa [max_comm] using hasym y x

/-- **Proposition 2.6(2)**: if `f` is intrinsically `ℓ`-Lipschitz, `L` satisfies the Legendre/convex
coercivity bound `ℓ * ‖v‖ - L v ≤ H_bound`, `L` is continuous and bounded below, `0 < β < 1`,
and `t > 0`, then
`|u_β(x, t) - g(x)| ≤ (max |L 0| H_bound) * inverseStableMomentConst 1 β * t ^ β`.
Consequently `u_β(x, t) → g(x)` as `t → 0⁺`. -/
theorem abs_intrinsicHopfLax_sub_sectionMaxCoord_le {κ : ℕ} [NeZero κ] {Y : Type*}
    [TopologicalSpace Y] [T1Space Y] [CompactSpace Y] {π : EuclideanSpace ℝ (Fin κ) → Y}
    {f : Y → EuclideanSpace ℝ (Fin κ)} {ℓ H_bound : ℝ}
    (hf_lip : IsIntrinsicallyLipschitzSection π ℓ f) (hπ : Continuous π) (hf : Continuous f)
    {L : EuclideanSpace ℝ (Fin κ) → ℝ} (hL_cont : Continuous L) (hL_bdd : BddBelow (range L))
    (hH_bound : ∀ v : EuclideanSpace ℝ (Fin κ), ℓ * ‖v‖ - L v ≤ H_bound)
    {β t : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (ht : 0 < t) (x : Y) :
    |intrinsicHopfLax hf_lip.isSectionOf hπ L β t x - sectionMaxCoord f x| ≤
      max |L 0| H_bound * inverseStableMomentConst 1 β * t ^ β := by
  have : Nonempty Y := ⟨x⟩
  have hsec := hf_lip.isSectionOf
  have hE_int := integrable_inverseStableSubordinator hβ0 hβ1 ht
  have hE_exp : ∫ ω, inverseStableSubordinator t ω ∂(stableSubPathLaw (2 * β)) =
      inverseStableMomentConst 1 β * t ^ β := by
    simpa using expectation_rpow_inverseStableSubordinator hβ0 hβ1 ht one_pos
  have hint_u := integrable_fiberHopfLax_comp_inverseStableSubordinator
    hsec hπ hf hL_cont hL_bdd hβ0 hβ1 ht x
  have hpt_hi : ∀ ω, fiberHopfLax hsec hπ L (inverseStableSubordinator t ω) x -
      sectionMaxCoord f x ≤ |L 0| * inverseStableSubordinator t ω := by
    intro ω
    have h1 := fiberHopfLax_le_self hsec hπ hf hL_bdd (inverseStableSubordinator_nonneg t ω) x
    have h2 : inverseStableSubordinator t ω * L 0 ≤
        |L 0| * inverseStableSubordinator t ω := by
      rw [mul_comm _ (L 0)]
      exact mul_le_mul_of_nonneg_right (le_abs_self _) (inverseStableSubordinator_nonneg t ω)
    linarith
  have hpt_lo : ∀ {r : ℝ}, 0 < r →
      -H_bound * r ≤ fiberHopfLax hsec hπ L r x - sectionMaxCoord f x := by
    intro r hr
    rw [le_sub_iff_add_le']
    refine le_fiberHopfLax hsec hπ fun z ↦ ?_
    have hdist : ‖f x - closestFiberPoint hsec hπ (f x) z‖ =
        Metric.infDist (f x) (π ⁻¹' {z}) := norm_sub_closestFiberPoint hsec hπ (f x) z
    have hgz := hf_lip.neg_mul_infDist_le_sectionMaxCoord_sub x z
    have hv := hH_bound (r⁻¹ • (f x - closestFiberPoint hsec hπ (f x) z))
    have hnorm_v : ‖r⁻¹ • (f x - closestFiberPoint hsec hπ (f x) z)‖ =
        r⁻¹ * Metric.infDist (f x) (π ⁻¹' {z}) := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr), hdist]
    rw [hnorm_v] at hv
    have hmul : ℓ * Metric.infDist (f x) (π ⁻¹' {z}) -
        r * L (r⁻¹ • (f x - closestFiberPoint hsec hπ (f x) z)) ≤ r * H_bound := by
      have h1 := mul_le_mul_of_nonneg_left hv hr.le
      have h2 : r * (ℓ * (r⁻¹ * Metric.infDist (f x) (π ⁻¹' {z})) -
          L (r⁻¹ • (f x - closestFiberPoint hsec hπ (f x) z))) =
          ℓ * Metric.infDist (f x) (π ⁻¹' {z}) -
            r * L (r⁻¹ • (f x - closestFiberPoint hsec hπ (f x) z)) := by
        field_simp [hr.ne']
      linarith
    linarith
  have hdiff_eq : intrinsicHopfLax hsec hπ L β t x - sectionMaxCoord f x =
      ∫ ω, (fiberHopfLax hsec hπ L (inverseStableSubordinator t ω) x - sectionMaxCoord f x)
        ∂(stableSubPathLaw (2 * β)) := by
    rw [intrinsicHopfLax_def, integral_sub hint_u (integrable_const _)]
    simp [integral_const]
  have h_hi : intrinsicHopfLax hsec hπ L β t x - sectionMaxCoord f x ≤
      max |L 0| H_bound * inverseStableMomentConst 1 β * t ^ β := by
    rw [hdiff_eq]
    calc
      ∫ ω, (fiberHopfLax hsec hπ L (inverseStableSubordinator t ω) x - sectionMaxCoord f x)
          ∂(stableSubPathLaw (2 * β)) ≤
          ∫ ω, max |L 0| H_bound * inverseStableSubordinator t ω
            ∂(stableSubPathLaw (2 * β)) := by
        refine integral_mono (hint_u.sub (integrable_const _)) (hE_int.const_mul _) fun ω ↦ ?_
        exact (hpt_hi ω).trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
          (inverseStableSubordinator_nonneg t ω))
      _ = max |L 0| H_bound * inverseStableMomentConst 1 β * t ^ β := by
        rw [integral_const_mul, hE_exp, mul_assoc]
  have h_lo : -(max |L 0| H_bound * inverseStableMomentConst 1 β * t ^ β) ≤
      intrinsicHopfLax hsec hπ L β t x - sectionMaxCoord f x := by
    rw [hdiff_eq]
    have h1 : ∫ ω, (-max |L 0| H_bound) * inverseStableSubordinator t ω
        ∂(stableSubPathLaw (2 * β)) ≤
        ∫ ω, (fiberHopfLax hsec hπ L (inverseStableSubordinator t ω) x - sectionMaxCoord f x)
          ∂(stableSubPathLaw (2 * β)) := by
      refine integral_mono_ae (hE_int.const_mul _) (hint_u.sub (integrable_const _)) ?_
      filter_upwards [ae_pos_inverseStableSubordinator hβ0 hβ1 ht] with ω hω
      calc
        (-max |L 0| H_bound) * inverseStableSubordinator t ω ≤
            (-H_bound) * inverseStableSubordinator t ω :=
          mul_le_mul_of_nonneg_right (neg_le_neg (le_max_right _ _)) hω.le
        _ ≤ fiberHopfLax hsec hπ L (inverseStableSubordinator t ω) x - sectionMaxCoord f x :=
          hpt_lo hω
    calc
      -(max |L 0| H_bound * inverseStableMomentConst 1 β * t ^ β) =
          ∫ ω, (-max |L 0| H_bound) * inverseStableSubordinator t ω
            ∂(stableSubPathLaw (2 * β)) := by
        rw [integral_const_mul, hE_exp]; ring
      _ ≤ _ := h1
  exact abs_le.mpr ⟨h_lo, h_hi⟩

/-- **Proposition 2.6(2) initial condition**: as `t → 0⁺`, `u_β(x, t) → sectionMaxCoord f x`. -/
theorem tendsto_intrinsicHopfLax_nhdsWithin_zero {κ : ℕ} [NeZero κ] {Y : Type*}
    [TopologicalSpace Y] [T1Space Y] [CompactSpace Y] {π : EuclideanSpace ℝ (Fin κ) → Y}
    {f : Y → EuclideanSpace ℝ (Fin κ)} {ℓ H_bound : ℝ}
    (hf_lip : IsIntrinsicallyLipschitzSection π ℓ f) (hπ : Continuous π) (hf : Continuous f)
    {L : EuclideanSpace ℝ (Fin κ) → ℝ} (hL_cont : Continuous L) (hL_bdd : BddBelow (range L))
    (hH_bound : ∀ v : EuclideanSpace ℝ (Fin κ), ℓ * ‖v‖ - L v ≤ H_bound)
    {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (x : Y) :
    Tendsto (fun t : ℝ ↦ intrinsicHopfLax hf_lip.isSectionOf hπ L β t x)
      (𝓝[>] (0 : ℝ)) (𝓝 (sectionMaxCoord f x)) := by
  have htend_rhs : Tendsto
      (fun t : ℝ ↦ max |L 0| H_bound * inverseStableMomentConst 1 β * t ^ β)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h0 : Tendsto (fun t : ℝ ↦ t ^ β) (𝓝[>] (0 : ℝ)) (𝓝 ((0 : ℝ) ^ β)) :=
      ((continuous_id.rpow_const fun _ ↦ Or.inr hβ0.le).tendsto 0).mono_left nhdsWithin_le_nhds
    rw [Real.zero_rpow hβ0.ne'] at h0
    simpa using (tendsto_const_nhds.mul h0)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ htend_rhs
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [Real.norm_eq_abs]
  exact abs_intrinsicHopfLax_sub_sectionMaxCoord_le hf_lip hπ hf hL_cont hL_bdd hH_bound
    hβ0 hβ1 ht x

/-- Coercivity-free **Proposition 2.6(2)** bound for `quadraticLag`: since
`ℓ * ‖v‖ - quadraticLag v ≤ ℓ ^ 2 / 2` unconditionally (`quadraticLag_legendre_bound`), any
intrinsically `ℓ`-Lipschitz section satisfies
`|u_β(x, t) - g(x)| ≤ (ℓ ^ 2 / 2) * inverseStableMomentConst 1 β * t ^ β`. -/
theorem abs_intrinsicHopfLax_quadraticLag_sub_sectionMaxCoord_le {κ : ℕ} [NeZero κ] {Y : Type*}
    [TopologicalSpace Y] [T1Space Y] [CompactSpace Y] {π : EuclideanSpace ℝ (Fin κ) → Y}
    {f : Y → EuclideanSpace ℝ (Fin κ)} {ℓ : ℝ}
    (hf_lip : IsIntrinsicallyLipschitzSection π ℓ f) (hπ : Continuous π) (hf : Continuous f)
    {β t : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (ht : 0 < t) (x : Y) :
    |intrinsicHopfLax hf_lip.isSectionOf hπ quadraticLag β t x - sectionMaxCoord f x| ≤
      (ℓ ^ 2 / 2) * inverseStableMomentConst 1 β * t ^ β := by
  have h := abs_intrinsicHopfLax_sub_sectionMaxCoord_le hf_lip hπ hf continuous_quadraticLag
    bddBelow_range_quadraticLag (quadraticLag_legendre_bound ℓ) hβ0 hβ1 ht x
  have hq0 : |quadraticLag (0 : EuclideanSpace ℝ (Fin κ))| = 0 := by simp [quadraticLag_def]
  have hmax : max |quadraticLag (0 : EuclideanSpace ℝ (Fin κ))| (ℓ ^ 2 / 2) = ℓ ^ 2 / 2 := by
    rw [hq0]; exact max_eq_right (by positivity)
  simpa only [hmax] using h

/-- Coercivity-free **Proposition 2.6(2)** initial convergence for `quadraticLag`:
`u_β(x, t) → sectionMaxCoord f x` as `t → 0⁺` for every intrinsically `ℓ`-Lipschitz section. -/
theorem tendsto_intrinsicHopfLax_quadraticLag_nhdsWithin_zero {κ : ℕ} [NeZero κ] {Y : Type*}
    [TopologicalSpace Y] [T1Space Y] [CompactSpace Y] {π : EuclideanSpace ℝ (Fin κ) → Y}
    {f : Y → EuclideanSpace ℝ (Fin κ)} {ℓ : ℝ}
    (hf_lip : IsIntrinsicallyLipschitzSection π ℓ f) (hπ : Continuous π) (hf : Continuous f)
    {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (x : Y) :
    Tendsto (fun t : ℝ ↦ intrinsicHopfLax hf_lip.isSectionOf hπ quadraticLag β t x)
      (𝓝[>] (0 : ℝ)) (𝓝 (sectionMaxCoord f x)) :=
  tendsto_intrinsicHopfLax_nhdsWithin_zero hf_lip hπ hf continuous_quadraticLag
    bddBelow_range_quadraticLag (quadraticLag_legendre_bound ℓ) hβ0 hβ1 x

/-- **Proposition 2.6(3) monotonicity step**: if `0 < s ≤ t` and `r ↦ r * L(r⁻¹ • ...)` is
antitone on `(0, ∞)` (e.g. `quadraticLag` or `huberLag`), then `u_β(x, t) ≤ u_β(x, s)`. -/
theorem intrinsicHopfLax_antitoneOn {κ : ℕ} [NeZero κ] {Y : Type*} [TopologicalSpace Y]
    [T1Space Y] [CompactSpace Y] {π : EuclideanSpace ℝ (Fin κ) → Y}
    {f : Y → EuclideanSpace ℝ (Fin κ)} (hsec : IsSectionOf π f) (hπ : Continuous π)
    (hf : Continuous f) {L : EuclideanSpace ℝ (Fin κ) → ℝ} (hL_cont : Continuous L)
    (hL_bdd : BddBelow (range L))
    (hL_anti : ∀ x z : Y, ∀ {r₁ r₂ : ℝ}, 0 < r₁ → r₁ ≤ r₂ →
      r₂ * L (r₂⁻¹ • (f x - closestFiberPoint hsec hπ (f x) z)) ≤
        r₁ * L (r₁⁻¹ • (f x - closestFiberPoint hsec hπ (f x) z)))
    {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (x : Y) :
    AntitoneOn (fun t : ℝ ↦ intrinsicHopfLax hsec hπ L β t x) (Ioi 0) := by
  intro s hs t ht hst
  have hint_t := integrable_fiberHopfLax_comp_inverseStableSubordinator
    hsec hπ hf hL_cont hL_bdd hβ0 hβ1 ht x
  have hint_s := integrable_fiberHopfLax_comp_inverseStableSubordinator
    hsec hπ hf hL_cont hL_bdd hβ0 hβ1 hs x
  dsimp only
  rw [intrinsicHopfLax_def, intrinsicHopfLax_def]
  refine integral_mono_ae hint_t hint_s ?_
  filter_upwards [tendsto_subordinatorEval_nat_atTop_ae hβ0 hβ1,
    ae_pos_inverseStableSubordinator hβ0 hβ1 hs] with ω hω_top hωs
  have hne : {τ : ℝ | 0 < τ ∧ t < (subordinatorEval (Real.toNNReal τ) ω : ℝ)}.Nonempty := by
    obtain ⟨M, hM⟩ := eventually_atTop.mp (hω_top.eventually_gt_atTop t)
    refine ⟨max M 1, by positivity, ?_⟩
    have hmono : (subordinatorEval (M : ℝ≥0) ω : ℝ) ≤
        (subordinatorEval (Real.toNNReal (max (M : ℝ) 1)) ω : ℝ) := by
      refine NNReal.coe_le_coe.mpr (subordinatorEval_monotone ω ?_)
      rw [Real.le_toNNReal_iff_coe_le (by positivity)]
      exact le_max_left _ _
    exact lt_of_lt_of_le (hM M le_rfl) hmono
  have hE_le : inverseStableSubordinator s ω ≤ inverseStableSubordinator t ω :=
    inverseStableSubordinator_mono_of_nonempty hst hne
  have : Nonempty Y := ⟨x⟩
  refine le_fiberHopfLax hsec hπ fun z ↦ ?_
  calc
    fiberHopfLax hsec hπ L (inverseStableSubordinator t ω) x ≤
        inverseStableSubordinator t ω *
          L ((inverseStableSubordinator t ω)⁻¹ • (f x - closestFiberPoint hsec hπ (f x) z)) +
          sectionMaxCoord f z :=
      fiberHopfLax_le hsec hπ hf hL_bdd (hωs.le.trans hE_le) x z
    _ ≤ inverseStableSubordinator s ω *
          L ((inverseStableSubordinator s ω)⁻¹ • (f x - closestFiberPoint hsec hπ (f x) z)) +
          sectionMaxCoord f z := by
      linarith [hL_anti x z hωs hE_le]
end Proposition2_6

end Papers.arxiv_2501_05804

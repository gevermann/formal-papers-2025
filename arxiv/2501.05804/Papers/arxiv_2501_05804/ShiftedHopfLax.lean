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

public import Papers.arxiv_2501_05804.IntrinsicRegularity

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Shifted Intrinsic Hopf–Lax Functional, Regularity, and Parametric Differentiation

This module develops the shifted-time intrinsic Hopf–Lax functional `shiftedIntrinsicHopfLax`
along the shifted process `shiftedInverseSubordinator t ω = 1 + inverseStableSubordinator t ω`
(`1 ≤ 1 + E_t ω` everywhere):

1. **Definition, integrability, and density formulas**: `shiftedIntrinsicHopfLax`,
   `shiftedIntrinsicHopfLax_def`, `aestronglyMeasurable_fiberHopfLax_one_add`,
   `integrable_fiberHopfLax_comp_shiftedInverseSubordinator`,
   `integrableOn_fiberHopfLax_one_add_mul_inverseStableDensity`,
   `shiftedIntrinsicHopfLax_eq_integral_density`,
   `shiftedIntrinsicHopfLax_eq_integral_stableSubDensity`, and `shiftedIntrinsicHopfLax_zero`.
2. **Spatial modulus (`Proposition 2.6(1)` on `1 + E_t`)**: `abs_shiftedIntrinsicHopfLax_sub_le`
   for every continuous, bounded-below `(9)`-Lagrangian with zero growth assumptions, together with
   the global Lipschitz spatial bound `abs_shiftedIntrinsicHopfLax_quadraticLag_sub_le` for
   `quadraticLag` and the instantiation `abs_shiftedIntrinsicHopfLax_huberLag_sub_le` for
   `huberLag`.
3. **Monotonicity and global time regularity (`Proposition 2.6(3)` on `1 + E_t`)**:
   `shiftedIntrinsicHopfLax_antitoneOn`, `shiftedIntrinsicHopfLax_antitoneOn_Ici`,
   `tendsto_shiftedIntrinsicHopfLax_nhdsWithin_zero`,
   `tendsto_shiftedIntrinsicHopfLax_quadraticLag_nhdsWithin_zero`,
   `shiftedIntrinsicHopfLax_quadraticLag_time_sub_le`,
   `shiftedIntrinsicHopfLax_quadraticLag_holderOnWith_Ioi` (unconditional global `β`-Hölder
   continuity on `(0, ∞)` without `IsIntrinsicallyLipschitzSection`),
   `shiftedIntrinsicHopfLax_quadraticLag_lipschitzOnWith_Ici`,
   `shiftedIntrinsicHopfLax_quadraticLag_absolutelyContinuousOnInterval`,
   `shiftedIntrinsicHopfLax_quadraticLag_ae_differentiableAt`,
   `abs_deriv_shiftedIntrinsicHopfLax_quadraticLag_le`,
   `riemannLiouvilleIntegrable_deriv_shiftedIntrinsicHopfLax_quadraticLag`,
   `shiftedIntrinsicHopfLax_holderOnWith_of_action_lipschitz`, and
   `shiftedIntrinsicHopfLax_huberLag_holderOnWith`.
4. **Parametric differentiation under the `inverseStableDensity` integral**:
   `hasDerivAt_integral_mul_inverseStableDensity_of_bound`.

All theorems are proved under standard Lean axioms.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2501_05804

/-! ### Part 1: Shifted intrinsic Hopf–Lax functional and density identities -/

section ShiftedHopfLaxDefs

/-- Shifted intrinsic time-fractional Hopf–Lax value function evaluated along
`shiftedInverseSubordinator t ω = 1 + inverseStableSubordinator t ω`. -/
noncomputable def shiftedIntrinsicHopfLax {κ : ℕ} [NeZero κ] {Y : Type*} [TopologicalSpace Y]
    [T1Space Y] {π : EuclideanSpace ℝ (Fin κ) → Y} {f : Y → EuclideanSpace ℝ (Fin κ)}
    (hsec : IsSectionOf π f) (hπ : Continuous π)
    (L : EuclideanSpace ℝ (Fin κ) → ℝ) (β t : ℝ) (x : Y) : ℝ :=
  ∫ ω, fiberHopfLax hsec hπ L (shiftedInverseSubordinator t ω) x ∂(stableSubPathLaw (2 * β))

/-- Unfolding identity for `shiftedIntrinsicHopfLax`. -/
theorem shiftedIntrinsicHopfLax_def {κ : ℕ} [NeZero κ] {Y : Type*} [TopologicalSpace Y]
    [T1Space Y] {π : EuclideanSpace ℝ (Fin κ) → Y} {f : Y → EuclideanSpace ℝ (Fin κ)}
    (hsec : IsSectionOf π f) (hπ : Continuous π)
    (L : EuclideanSpace ℝ (Fin κ) → ℝ) (β t : ℝ) (x : Y) :
    shiftedIntrinsicHopfLax hsec hπ L β t x =
      ∫ ω, fiberHopfLax hsec hπ L (shiftedInverseSubordinator t ω) x
        ∂(stableSubPathLaw (2 * β)) := by
  rw [shiftedIntrinsicHopfLax]

/-- `AEStronglyMeasurable` of `r ↦ fiberHopfLax hsec hπ L (1 + r) x` under the pushforward law
of `inverseStableSubordinator t`. -/
theorem aestronglyMeasurable_fiberHopfLax_one_add {κ : ℕ} [NeZero κ] {Y : Type*}
    [TopologicalSpace Y] [T1Space Y] [CompactSpace Y] {π : EuclideanSpace ℝ (Fin κ) → Y}
    {f : Y → EuclideanSpace ℝ (Fin κ)} (hsec : IsSectionOf π f) (hπ : Continuous π)
    (hf : Continuous f) {L : EuclideanSpace ℝ (Fin κ) → ℝ} (hL_cont : Continuous L)
    (hL_bdd : BddBelow (range L)) (β t : ℝ) (x : Y) :
    AEStronglyMeasurable (fun r : ℝ ↦ fiberHopfLax hsec hπ L (1 + r) x)
      ((stableSubPathLaw (2 * β)).map (inverseStableSubordinator t)) := by
  have hmeas_ind : Measurable (fun r : ℝ ↦
      (Ioi (0 : ℝ)).indicator (fun s : ℝ ↦ fiberHopfLax hsec hπ L s x) (1 + r)) :=
    (measurable_indicator_Ioi_fiberHopfLax hsec hπ hf hL_cont hL_bdd x).comp
      (measurable_const.add measurable_id)
  have hnull : ((stableSubPathLaw (2 * β)).map (inverseStableSubordinator t)) (Iio 0) = 0 := by
    rw [Measure.map_apply (measurable_inverseStableSubordinator t) measurableSet_Iio]
    have hempty : inverseStableSubordinator t ⁻¹' Iio (0 : ℝ) = ∅ := by
      ext ω
      simp only [mem_preimage, mem_Iio, mem_empty_iff_false, iff_false, not_lt]
      exact inverseStableSubordinator_nonneg t ω
    rw [hempty, measure_empty]
  have hae : (fun r : ℝ ↦
      (Ioi (0 : ℝ)).indicator (fun s : ℝ ↦ fiberHopfLax hsec hπ L s x) (1 + r))
      =ᵐ[(stableSubPathLaw (2 * β)).map (inverseStableSubordinator t)]
      fun r : ℝ ↦ fiberHopfLax hsec hπ L (1 + r) x := by
    rw [EventuallyEq, ae_iff]
    refine measure_mono_null (fun r hr ↦ ?_) hnull
    change ¬ (Ioi (0 : ℝ)).indicator (fun s : ℝ ↦ fiberHopfLax hsec hπ L s x) (1 + r) =
      fiberHopfLax hsec hπ L (1 + r) x at hr
    by_contra hnot
    have hr0 : 0 ≤ r := not_lt.mp (mem_Iio.not.mp hnot)
    exact hr (Set.indicator_of_mem (mem_Ioi.mpr (by linarith)) _)
  exact hmeas_ind.aestronglyMeasurable.congr hae

private theorem abs_fiberHopfLax_le_of_le {κ : ℕ} [NeZero κ] {Y : Type*}
    [TopologicalSpace Y] [T1Space Y] [CompactSpace Y] {π : EuclideanSpace ℝ (Fin κ) → Y}
    {f : Y → EuclideanSpace ℝ (Fin κ)} (hsec : IsSectionOf π f) (hπ : Continuous π)
    (hf : Continuous f) {L : EuclideanSpace ℝ (Fin κ) → ℝ} (hL_bdd : BddBelow (range L))
    {mL mg : ℝ} (hmL : ∀ v, mL ≤ L v) (hmg : ∀ z, mg ≤ sectionMaxCoord f z)
    {r R : ℝ} (hr : 0 ≤ r) (hrR : r ≤ R) (x : Y) :
    |fiberHopfLax hsec hπ L r x| ≤
      (max |L 0| |mL| + |sectionMaxCoord f x| + |mg|) * (R + 1) := by
  have : Nonempty Y := ⟨x⟩
  let C0 : ℝ := max |L 0| |mL| + |sectionMaxCoord f x| + |mg|
  have hmax_nn : 0 ≤ max |L 0| |mL| := le_max_of_le_left (abs_nonneg _)
  have hC0_nn : 0 ≤ C0 := by positivity
  have hup := fiberHopfLax_le_self hsec hπ hf hL_bdd hr x
  have hlo := le_fiberHopfLax_of_lowerBound hsec hπ hmL hmg hr x
  have hmL_C0 : |mL| ≤ C0 :=
    (le_max_right |L 0| |mL|).trans (by linarith [abs_nonneg (sectionMaxCoord f x), abs_nonneg mg])
  have hL0_C0 : |L 0| ≤ C0 :=
    (le_max_left |L 0| |mL|).trans (by linarith [abs_nonneg (sectionMaxCoord f x), abs_nonneg mg])
  have hgx_C0 : |sectionMaxCoord f x| ≤ C0 := by linarith [abs_nonneg mg]
  have hmg_C0 : |mg| ≤ C0 := by linarith [abs_nonneg (sectionMaxCoord f x)]
  rw [abs_le]
  refine ⟨?_, ?_⟩
  · have h1 : -C0 * R ≤ r * mL := by
      calc
        -C0 * R ≤ -C0 * r := mul_le_mul_of_nonpos_left hrR (neg_nonpos.mpr hC0_nn)
        _ = r * (-C0) := by ring
        _ ≤ r * mL := mul_le_mul_of_nonneg_left (by linarith [neg_abs_le mL]) hr
    have h2 : -C0 ≤ mg := by linarith [neg_abs_le mg]
    linarith
  · have h1 : r * L 0 ≤ C0 * R := by
      calc
        r * L 0 ≤ r * C0 := mul_le_mul_of_nonneg_left (by linarith [le_abs_self (L 0)]) hr
        _ = C0 * r := by ring
        _ ≤ C0 * R := mul_le_mul_of_nonneg_left hrR hC0_nn
    have h2 : sectionMaxCoord f x ≤ C0 := by linarith [le_abs_self (sectionMaxCoord f x)]
    linarith

/-- Integrability of `ω ↦ fiberHopfLax hsec hπ L (shiftedInverseSubordinator t ω) x` under
`stableSubPathLaw (2 * β)` when `Y` is compact, `f` and `L` are continuous, and `L` is bounded
below. -/
theorem integrable_fiberHopfLax_comp_shiftedInverseSubordinator {κ : ℕ} [NeZero κ] {Y : Type*}
    [TopologicalSpace Y] [T1Space Y] [CompactSpace Y] {π : EuclideanSpace ℝ (Fin κ) → Y}
    {f : Y → EuclideanSpace ℝ (Fin κ)} (hsec : IsSectionOf π f) (hπ : Continuous π)
    (hf : Continuous f) {L : EuclideanSpace ℝ (Fin κ) → ℝ} (hL_cont : Continuous L)
    (hL_bdd : BddBelow (range L)) {β t : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (ht : 0 < t)
    (x : Y) :
    Integrable
      (fun ω : ℚ → ℝ ↦ fiberHopfLax hsec hπ L (shiftedInverseSubordinator t ω) x)
      (stableSubPathLaw (2 * β)) := by
  have : Nonempty Y := ⟨x⟩
  have ⟨mL, hmL⟩ := hL_bdd
  have ⟨mg, hmg⟩ := (isCompact_range (Continuous.sectionMaxCoord hf)).bddBelow
  have hmL' : ∀ v, mL ≤ L v := fun v ↦ hmL (mem_range_self v)
  have hmg' : ∀ z, mg ≤ sectionMaxCoord f z := fun z ↦ hmg (mem_range_self z)
  have hae_meas : AEStronglyMeasurable
      (fun ω : ℚ → ℝ ↦ fiberHopfLax hsec hπ L (shiftedInverseSubordinator t ω) x)
      (stableSubPathLaw (2 * β)) := by
    have hae1 := (aestronglyMeasurable_fiberHopfLax_one_add hsec hπ hf hL_cont hL_bdd β t x)
      |>.comp_measurable (measurable_inverseStableSubordinator t)
    refine hae1.congr (ae_of_all _ fun ω ↦ ?_)
    dsimp only [Function.comp_apply]
    rw [shiftedInverseSubordinator_def]
  have hE_int : Integrable (inverseStableSubordinator t) (stableSubPathLaw (2 * β)) :=
    integrable_inverseStableSubordinator hβ0 hβ1 ht
  let C0 : ℝ := max |L 0| |mL| + |sectionMaxCoord f x| + |mg|
  have hdom : Integrable (fun ω : ℚ → ℝ ↦ C0 * (inverseStableSubordinator t ω + 2))
      (stableSubPathLaw (2 * β)) :=
    (hE_int.add (integrable_const (2 : ℝ))).const_mul C0
  refine hdom.mono' hae_meas (ae_of_all _ fun ω ↦ ?_)
  have hr : 0 ≤ shiftedInverseSubordinator t ω :=
    zero_le_one.trans (one_le_shiftedInverseSubordinator t ω)
  have hbd := abs_fiberHopfLax_le_of_le hsec hπ hf hL_bdd hmL' hmg' hr le_rfl x
  rw [Real.norm_eq_abs]
  refine hbd.trans_eq ?_
  rw [shiftedInverseSubordinator_def]
  dsimp only [C0]
  ring

/-- Integrability of `r ↦ fiberHopfLax hsec hπ L (1 + r) x * inverseStableDensity β r t` on
`(0, ∞)` for `0 < β < 1` and `0 < t`. -/
theorem integrableOn_fiberHopfLax_one_add_mul_inverseStableDensity {κ : ℕ} [NeZero κ]
    {Y : Type*} [TopologicalSpace Y] [T1Space Y] [CompactSpace Y]
    {π : EuclideanSpace ℝ (Fin κ) → Y} {f : Y → EuclideanSpace ℝ (Fin κ)}
    (hsec : IsSectionOf π f) (hπ : Continuous π) (hf : Continuous f)
    {L : EuclideanSpace ℝ (Fin κ) → ℝ} (hL_cont : Continuous L) (hL_bdd : BddBelow (range L))
    {β t : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (ht : 0 < t) (x : Y) :
    IntegrableOn
      (fun r : ℝ ↦ fiberHopfLax hsec hπ L (1 + r) x * inverseStableDensity β r t)
      (Ioi 0) volume := by
  have hint_E := integrable_fiberHopfLax_comp_shiftedInverseSubordinator
    hsec hπ hf hL_cont hL_bdd hβ0 hβ1 ht x
  have hint_1E : Integrable
      (fun ω : ℚ → ℝ ↦ fiberHopfLax hsec hπ L (1 + inverseStableSubordinator t ω) x)
      (stableSubPathLaw (2 * β)) := by
    refine hint_E.congr (ae_of_all _ fun ω ↦ ?_)
    dsimp only
    rw [shiftedInverseSubordinator_def]
  have hmeas_E := measurable_inverseStableSubordinator t
  have hint_map : Integrable (fun r : ℝ ↦ fiberHopfLax hsec hπ L (1 + r) x)
      ((stableSubPathLaw (2 * β)).map (inverseStableSubordinator t)) :=
    (integrable_map_measure
      (aestronglyMeasurable_fiberHopfLax_one_add hsec hπ hf hL_cont hL_bdd β t x)
      hmeas_E.aemeasurable).mpr hint_1E
  rw [map_inverseStableSubordinator hβ0 hβ1 ht,
    integrable_withDensity_iff_integrable_smul'
      (measurable_inverseStableDensity β t).ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)] at hint_map
  have heq : ((Ioi (0 : ℝ)).indicator
      fun r : ℝ ↦ fiberHopfLax hsec hπ L (1 + r) x * inverseStableDensity β r t) =
      fun r : ℝ ↦ (ENNReal.ofReal (inverseStableDensity β r t)).toReal •
        fiberHopfLax hsec hπ L (1 + r) x := by
    ext r
    by_cases hr : 0 < r
    · simp [hr, ENNReal.toReal_ofReal (inverseStableDensity_nonneg hβ0 r t), smul_eq_mul,
        mul_comm]
    · simp [hr, inverseStableDensity_of_nonpos_left β (not_lt.mp hr) t]
  rw [← integrable_indicator_iff measurableSet_Ioi, heq]
  exact hint_map

/-- Density integral formula for `shiftedIntrinsicHopfLax`:
`shiftedIntrinsicHopfLax hsec hπ L β t x =
  ∫ r in Ioi 0, fiberHopfLax hsec hπ L (1 + r) x * inverseStableDensity β r t`. -/
theorem shiftedIntrinsicHopfLax_eq_integral_density {κ : ℕ} [NeZero κ] {Y : Type*}
    [TopologicalSpace Y] [T1Space Y] [CompactSpace Y] {π : EuclideanSpace ℝ (Fin κ) → Y}
    {f : Y → EuclideanSpace ℝ (Fin κ)} (hsec : IsSectionOf π f) (hπ : Continuous π)
    (hf : Continuous f) {L : EuclideanSpace ℝ (Fin κ) → ℝ} (hL_cont : Continuous L)
    (hL_bdd : BddBelow (range L)) {β t : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (ht : 0 < t) (x : Y) :
    shiftedIntrinsicHopfLax hsec hπ L β t x =
      ∫ r in Ioi (0 : ℝ), fiberHopfLax hsec hπ L (1 + r) x * inverseStableDensity β r t := by
  rw [shiftedIntrinsicHopfLax_def]
  exact integral_comp_shiftedInverseSubordinator (Φ := fun r : ℝ ↦ fiberHopfLax hsec hπ L r x)
    hβ0 hβ1 ht (aestronglyMeasurable_fiberHopfLax_one_add hsec hπ hf hL_cont hL_bdd β t x)

/-- Self-similar `stableSubDensity (2 * β) 1` representation of `shiftedIntrinsicHopfLax`:
`shiftedIntrinsicHopfLax hsec hπ L β t x =
  ∫ u in Ioi 0, fiberHopfLax hsec hπ L (1 + t ^ β * u ^ (-β)) x * stableSubDensity (2 * β) 1 u`. -/
theorem shiftedIntrinsicHopfLax_eq_integral_stableSubDensity {κ : ℕ} [NeZero κ] {Y : Type*}
    [TopologicalSpace Y] [T1Space Y] [CompactSpace Y] {π : EuclideanSpace ℝ (Fin κ) → Y}
    {f : Y → EuclideanSpace ℝ (Fin κ)} (hsec : IsSectionOf π f) (hπ : Continuous π)
    (hf : Continuous f) {L : EuclideanSpace ℝ (Fin κ) → ℝ} (hL_cont : Continuous L)
    (hL_bdd : BddBelow (range L)) {β t : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (ht : 0 < t) (x : Y) :
    shiftedIntrinsicHopfLax hsec hπ L β t x =
      ∫ u in Ioi (0 : ℝ),
        fiberHopfLax hsec hπ L (1 + t ^ β * u ^ (-β)) x * stableSubDensity (2 * β) 1 u := by
  rw [shiftedIntrinsicHopfLax_eq_integral_density hsec hπ hf hL_cont hL_bdd hβ0 hβ1 ht x,
    setIntegral_mul_inverseStableDensity hβ0 ht]

/-- Initial value of `shiftedIntrinsicHopfLax` at `t = 0`: for `0 < β < 1`,
`shiftedIntrinsicHopfLax hsec hπ L β 0 x = fiberHopfLax hsec hπ L 1 x`. -/
theorem shiftedIntrinsicHopfLax_zero {κ : ℕ} [NeZero κ] {Y : Type*} [TopologicalSpace Y]
    [T1Space Y] {π : EuclideanSpace ℝ (Fin κ) → Y} {f : Y → EuclideanSpace ℝ (Fin κ)}
    (hsec : IsSectionOf π f) (hπ : Continuous π) (L : EuclideanSpace ℝ (Fin κ) → ℝ)
    {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (x : Y) :
    shiftedIntrinsicHopfLax hsec hπ L β 0 x = fiberHopfLax hsec hπ L 1 x := by
  rw [shiftedIntrinsicHopfLax_def]
  have hae : (fun ω : ℚ → ℝ ↦ fiberHopfLax hsec hπ L (shiftedInverseSubordinator 0 ω) x)
      =ᵐ[stableSubPathLaw (2 * β)] fun _ ↦ fiberHopfLax hsec hπ L 1 x := by
    filter_upwards [inverseStableSubordinator_zero_ae hβ0 hβ1] with ω hω
    rw [shiftedInverseSubordinator_def, hω, add_zero]
  rw [integral_congr_ae hae, integral_const]
  simp

end ShiftedHopfLaxDefs

/-! ### Part 2: Spatial modulus (`Proposition 2.6(1)` on `1 + E_t`) -/

section ShiftedSpatialModulus

private theorem integrable_max_sqrt_shiftedInverseSubordinator {κ : ℕ}
    {L : EuclideanSpace ℝ (Fin κ) → ℝ} (hL_cont : Continuous L) (w₁ w₂ : EuclideanSpace ℝ (Fin κ))
    {C β t : ℝ} (hC : 0 ≤ C) :
    Integrable (fun ω : ℚ → ℝ ↦
      C * max (Real.sqrt (L ((shiftedInverseSubordinator t ω)⁻¹ • w₁)))
        (Real.sqrt (L ((shiftedInverseSubordinator t ω)⁻¹ • w₂))))
      (stableSubPathLaw (2 * β)) := by
  have hterm_meas : ∀ w : EuclideanSpace ℝ (Fin κ),
      Measurable (fun ω : ℚ → ℝ ↦ Real.sqrt (L ((shiftedInverseSubordinator t ω)⁻¹ • w))) :=
    fun w ↦ (Real.continuous_sqrt.comp
      (hL_cont.comp (continuous_id.smul continuous_const))).measurable.comp
      (measurable_shiftedInverseSubordinator t).inv
  have hmeas : Measurable (fun ω : ℚ → ℝ ↦
      C * max (Real.sqrt (L ((shiftedInverseSubordinator t ω)⁻¹ • w₁)))
        (Real.sqrt (L ((shiftedInverseSubordinator t ω)⁻¹ • w₂)))) :=
    measurable_const.mul ((hterm_meas w₁).max (hterm_meas w₂))
  have hbdd_w : ∀ w : EuclideanSpace ℝ (Fin κ), ∃ M : ℝ, 0 ≤ M ∧ ∀ s ∈ Icc (0 : ℝ) 1,
      Real.sqrt (L (s • w)) ≤ M := by
    intro w
    have hcont_s : Continuous (fun s : ℝ ↦ Real.sqrt (L (s • w))) :=
      Real.continuous_sqrt.comp (hL_cont.comp (continuous_id.smul continuous_const))
    obtain ⟨M₀, hM₀⟩ := (isCompact_Icc.image hcont_s).bddAbove
    refine ⟨max M₀ 0, le_max_right _ _, fun s hs ↦ ?_⟩
    exact (hM₀ ⟨s, hs, rfl⟩).trans (le_max_left _ _)
  obtain ⟨M₁, _, hle₁⟩ := hbdd_w w₁
  obtain ⟨M₂, _, hle₂⟩ := hbdd_w w₂
  let M : ℝ := C * max M₁ M₂
  refine (integrable_const M).mono' hmeas.aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
  have hr1 : 1 ≤ shiftedInverseSubordinator t ω := one_le_shiftedInverseSubordinator t ω
  have hs_mem : (shiftedInverseSubordinator t ω)⁻¹ ∈ Icc (0 : ℝ) 1 :=
    ⟨inv_nonneg.mpr (zero_le_one.trans hr1), inv_le_one_of_one_le₀ hr1⟩
  have hmax_le : max (Real.sqrt (L ((shiftedInverseSubordinator t ω)⁻¹ • w₁)))
      (Real.sqrt (L ((shiftedInverseSubordinator t ω)⁻¹ • w₂))) ≤ max M₁ M₂ :=
    max_le_max (hle₁ _ hs_mem) (hle₂ _ hs_mem)
  have hnn : 0 ≤ C * max (Real.sqrt (L ((shiftedInverseSubordinator t ω)⁻¹ • w₁)))
      (Real.sqrt (L ((shiftedInverseSubordinator t ω)⁻¹ • w₂))) :=
    mul_nonneg hC (le_max_of_le_left (Real.sqrt_nonneg _))
  rw [Real.norm_of_nonneg hnn]
  exact mul_le_mul_of_nonneg_left hmax_le hC

/-- **Proposition 2.6(1)** on `shiftedInverseSubordinator`: for **every** continuous,
bounded-below Lagrangian `L` satisfying `(9)` (with zero growth assumption on `L`),
`0 < β < 1`, and `t > 0`,
`|u_β^shift(x, t) - u_β^shift(y, t)| ≤ E[C * max(√L((f x - f y)/E), √L((f y - f x)/E))]`,
where `E = 1 + E_t`. -/
theorem abs_shiftedIntrinsicHopfLax_sub_le {κ : ℕ} [NeZero κ] {Y : Type*} [TopologicalSpace Y]
    [T1Space Y] [CompactSpace Y] {π : EuclideanSpace ℝ (Fin κ) → Y}
    {f : Y → EuclideanSpace ℝ (Fin κ)} (hsec : IsSectionOf π f) (hπ : Continuous π)
    (hf : Continuous f) {L : EuclideanSpace ℝ (Fin κ) → ℝ} (hL_cont : Continuous L)
    (hL_bdd : BddBelow (range L)) {C : ℝ} (hC : 0 ≤ C)
    (hL_diff : ∀ {r : ℝ}, 0 < r → ∀ x y z : Y,
      r * L (r⁻¹ • (f x - closestFiberPoint hsec hπ (f x) z)) -
          r * L (r⁻¹ • (f y - closestFiberPoint hsec hπ (f y) z)) ≤
        C * Real.sqrt (L (r⁻¹ • (f x - f y))))
    {β t : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (ht : 0 < t) (x y : Y) :
    |shiftedIntrinsicHopfLax hsec hπ L β t x - shiftedIntrinsicHopfLax hsec hπ L β t y| ≤
      ∫ ω, C * max (Real.sqrt (L ((shiftedInverseSubordinator t ω)⁻¹ • (f x - f y))))
        (Real.sqrt (L ((shiftedInverseSubordinator t ω)⁻¹ • (f y - f x))))
        ∂(stableSubPathLaw (2 * β)) := by
  have : Nonempty Y := ⟨x⟩
  have hasym : ∀ a b : Y,
      shiftedIntrinsicHopfLax hsec hπ L β t a - shiftedIntrinsicHopfLax hsec hπ L β t b ≤
        ∫ ω, C * max (Real.sqrt (L ((shiftedInverseSubordinator t ω)⁻¹ • (f a - f b))))
          (Real.sqrt (L ((shiftedInverseSubordinator t ω)⁻¹ • (f b - f a))))
          ∂(stableSubPathLaw (2 * β)) := by
    intro a b
    have hint_a := integrable_fiberHopfLax_comp_shiftedInverseSubordinator
      hsec hπ hf hL_cont hL_bdd hβ0 hβ1 ht a
    have hint_b := integrable_fiberHopfLax_comp_shiftedInverseSubordinator
      hsec hπ hf hL_cont hL_bdd hβ0 hβ1 ht b
    have hint_rhs := integrable_max_sqrt_shiftedInverseSubordinator
      hL_cont (f a - f b) (f b - f a) (β := β) (t := t) hC
    rw [shiftedIntrinsicHopfLax_def, shiftedIntrinsicHopfLax_def, ← integral_sub hint_a hint_b]
    refine integral_mono (hint_a.sub hint_b) hint_rhs fun ω ↦ ?_
    have hr_pos : 0 < shiftedInverseSubordinator t ω :=
      lt_of_lt_of_le zero_lt_one (one_le_shiftedInverseSubordinator t ω)
    have hpt : fiberHopfLax hsec hπ L (shiftedInverseSubordinator t ω) a -
        fiberHopfLax hsec hπ L (shiftedInverseSubordinator t ω) b ≤
        C * Real.sqrt (L ((shiftedInverseSubordinator t ω)⁻¹ • (f a - f b))) := by
      rw [sub_le_comm]
      refine le_fiberHopfLax hsec hπ fun z ↦ sub_le_comm.mp ?_
      have h1 := fiberHopfLax_le hsec hπ hf hL_bdd hr_pos.le a z
      have h2 := hL_diff hr_pos a b z
      linarith
    exact hpt.trans (mul_le_mul_of_nonneg_left (le_max_left _ _) hC)
  rw [abs_sub_le_iff]
  refine ⟨hasym x y, ?_⟩
  simpa [max_comm] using hasym y x

/-- Expectation instantiation of `abs_shiftedIntrinsicHopfLax_sub_le` for `quadraticLag`. -/
theorem abs_shiftedIntrinsicHopfLax_quadraticLag_sub_le_expectation {κ : ℕ} [NeZero κ]
    {Y : Type*} [TopologicalSpace Y] [T1Space Y] [CompactSpace Y]
    {π : EuclideanSpace ℝ (Fin κ) → Y} {f : Y → EuclideanSpace ℝ (Fin κ)}
    (hsec : IsSectionOf π f) (hπ : Continuous π) (hf : Continuous f)
    {β t : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (ht : 0 < t) (x y : Y) :
    |shiftedIntrinsicHopfLax hsec hπ quadraticLag β t x -
        shiftedIntrinsicHopfLax hsec hπ quadraticLag β t y| ≤
      ∫ ω, (Real.sqrt 2 * intrinsicSectionBound π f) *
        max (Real.sqrt (quadraticLag ((shiftedInverseSubordinator t ω)⁻¹ • (f x - f y))))
          (Real.sqrt (quadraticLag ((shiftedInverseSubordinator t ω)⁻¹ • (f y - f x))))
        ∂(stableSubPathLaw (2 * β)) :=
  abs_shiftedIntrinsicHopfLax_sub_le hsec hπ hf continuous_quadraticLag
    bddBelow_range_quadraticLag (mul_nonneg (Real.sqrt_nonneg _) intrinsicSectionBound_nonneg)
    (fun {_} hr ↦ quadraticLag_fiber_sub_le hsec hπ hf hr) hβ0 hβ1 ht x y

/-- **Proposition 2.6(1)** global Lipschitz spatial bound for `shiftedIntrinsicHopfLax` with
`quadraticLag`: since `1 ≤ shiftedInverseSubordinator t ω` everywhere,
`|u_β^shift(x, t) - u_β^shift(y, t)| ≤ intrinsicSectionBound π f * ‖f x - f y‖`. -/
theorem abs_shiftedIntrinsicHopfLax_quadraticLag_sub_le {κ : ℕ} [NeZero κ] {Y : Type*}
    [TopologicalSpace Y] [T1Space Y] [CompactSpace Y] {π : EuclideanSpace ℝ (Fin κ) → Y}
    {f : Y → EuclideanSpace ℝ (Fin κ)} (hsec : IsSectionOf π f) (hπ : Continuous π)
    (hf : Continuous f) {β t : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (ht : 0 < t) (x y : Y) :
    |shiftedIntrinsicHopfLax hsec hπ quadraticLag β t x -
        shiftedIntrinsicHopfLax hsec hπ quadraticLag β t y| ≤
      intrinsicSectionBound π f * ‖f x - f y‖ := by
  have hexp := abs_shiftedIntrinsicHopfLax_quadraticLag_sub_le_expectation
    hsec hπ hf hβ0 hβ1 ht x y
  have hC : 0 ≤ Real.sqrt 2 * intrinsicSectionBound π f :=
    mul_nonneg (Real.sqrt_nonneg _) intrinsicSectionBound_nonneg
  have hint := integrable_max_sqrt_shiftedInverseSubordinator continuous_quadraticLag
    (f x - f y) (f y - f x) (β := β) (t := t) hC
  have hconst_int : Integrable (fun _ : ℚ → ℝ ↦ intrinsicSectionBound π f * ‖f x - f y‖)
      (stableSubPathLaw (2 * β)) := integrable_const _
  have hmono : (∫ ω, (Real.sqrt 2 * intrinsicSectionBound π f) *
        max (Real.sqrt (quadraticLag ((shiftedInverseSubordinator t ω)⁻¹ • (f x - f y))))
          (Real.sqrt (quadraticLag ((shiftedInverseSubordinator t ω)⁻¹ • (f y - f x))))
        ∂(stableSubPathLaw (2 * β))) ≤
      ∫ _ : ℚ → ℝ, intrinsicSectionBound π f * ‖f x - f y‖ ∂(stableSubPathLaw (2 * β)) := by
    refine integral_mono hint hconst_int fun ω ↦ ?_
    have hr1 : 1 ≤ shiftedInverseSubordinator t ω := one_le_shiftedInverseSubordinator t ω
    have hr_pos : 0 < shiftedInverseSubordinator t ω := lt_of_lt_of_le zero_lt_one hr1
    have hinv_le : (shiftedInverseSubordinator t ω)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hr1
    have hsq2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
    have hterm : ∀ w : EuclideanSpace ℝ (Fin κ), ‖w‖ = ‖f x - f y‖ →
        Real.sqrt (quadraticLag ((shiftedInverseSubordinator t ω)⁻¹ • w)) ≤
          (1 / Real.sqrt 2) * ‖f x - f y‖ := by
      intro w hw
      rw [sqrt_quadraticLag, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr_pos), hw]
      exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (norm_nonneg _) hinv_le)
        (by positivity)
    have hmax := max_le (hterm _ rfl) (hterm _ (norm_sub_rev _ _))
    calc
      (Real.sqrt 2 * intrinsicSectionBound π f) *
          max (Real.sqrt (quadraticLag ((shiftedInverseSubordinator t ω)⁻¹ • (f x - f y))))
            (Real.sqrt (quadraticLag ((shiftedInverseSubordinator t ω)⁻¹ • (f y - f x)))) ≤
          (Real.sqrt 2 * intrinsicSectionBound π f) * ((1 / Real.sqrt 2) * ‖f x - f y‖) :=
        mul_le_mul_of_nonneg_left hmax hC
      _ = intrinsicSectionBound π f * ‖f x - f y‖ := by field_simp [hsq2]
  have hconst_val : (∫ _ : ℚ → ℝ, intrinsicSectionBound π f * ‖f x - f y‖
      ∂(stableSubPathLaw (2 * β))) = intrinsicSectionBound π f * ‖f x - f y‖ := by
    simp [integral_const]
  exact hexp.trans (hmono.trans_eq hconst_val)

/-- Equivalent `√(quadraticLag (f x - f y))` form of
`abs_shiftedIntrinsicHopfLax_quadraticLag_sub_le`. -/
theorem abs_shiftedIntrinsicHopfLax_quadraticLag_sub_le_sqrt {κ : ℕ} [NeZero κ] {Y : Type*}
    [TopologicalSpace Y] [T1Space Y] [CompactSpace Y] {π : EuclideanSpace ℝ (Fin κ) → Y}
    {f : Y → EuclideanSpace ℝ (Fin κ)} (hsec : IsSectionOf π f) (hπ : Continuous π)
    (hf : Continuous f) {β t : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (ht : 0 < t) (x y : Y) :
    |shiftedIntrinsicHopfLax hsec hπ quadraticLag β t x -
        shiftedIntrinsicHopfLax hsec hπ quadraticLag β t y| ≤
      (Real.sqrt 2 * intrinsicSectionBound π f) * Real.sqrt (quadraticLag (f x - f y)) := by
  have hsq2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
  rw [sqrt_quadraticLag]
  have heq : (Real.sqrt 2 * intrinsicSectionBound π f) * ((1 / Real.sqrt 2) * ‖f x - f y‖) =
      intrinsicSectionBound π f * ‖f x - f y‖ := by
    field_simp [hsq2]
  rw [heq]
  exact abs_shiftedIntrinsicHopfLax_quadraticLag_sub_le hsec hπ hf hβ0 hβ1 ht x y

/-- Instantiation of `abs_shiftedIntrinsicHopfLax_sub_le` for the subquadratic `huberLag`. -/
theorem abs_shiftedIntrinsicHopfLax_huberLag_sub_le {κ : ℕ} [NeZero κ] {Y : Type*}
    [TopologicalSpace Y] [T1Space Y] [CompactSpace Y] {π : EuclideanSpace ℝ (Fin κ) → Y}
    {f : Y → EuclideanSpace ℝ (Fin κ)} (hsec : IsSectionOf π f) (hπ : Continuous π)
    (hf : Continuous f) {β t : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (ht : 0 < t) (x y : Y) :
    |shiftedIntrinsicHopfLax hsec hπ huberLag β t x -
        shiftedIntrinsicHopfLax hsec hπ huberLag β t y| ≤
      ∫ ω, (Real.sqrt 2 * intrinsicSectionBound π f) *
        max (Real.sqrt (huberLag ((shiftedInverseSubordinator t ω)⁻¹ • (f x - f y))))
          (Real.sqrt (huberLag ((shiftedInverseSubordinator t ω)⁻¹ • (f y - f x))))
        ∂(stableSubPathLaw (2 * β)) :=
  abs_shiftedIntrinsicHopfLax_sub_le hsec hπ hf continuous_huberLag bddBelow_range_huberLag
    (mul_nonneg (Real.sqrt_nonneg _) intrinsicSectionBound_nonneg)
    (fun {_} hr ↦ huberLag_fiber_sub_le hsec hπ hf hr) hβ0 hβ1 ht x y

end ShiftedSpatialModulus

/-! ### Part 3: Monotonicity, initial limit, and global time regularity -/

section ShiftedTimeRegularity

private theorem inverseStableSubordinator_mono_ae {β s t : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (hst : s ≤ t) :
    ∀ᵐ ω ∂(stableSubPathLaw (2 * β)),
      inverseStableSubordinator s ω ≤ inverseStableSubordinator t ω := by
  filter_upwards [tendsto_subordinatorEval_nat_atTop_ae hβ0 hβ1] with ω hω_top
  have hne : {τ : ℝ | 0 < τ ∧ t < (subordinatorEval (Real.toNNReal τ) ω : ℝ)}.Nonempty := by
    obtain ⟨M, hM⟩ := eventually_atTop.mp (hω_top.eventually_gt_atTop t)
    refine ⟨max M 1, by positivity, ?_⟩
    have hmono : (subordinatorEval (M : ℝ≥0) ω : ℝ) ≤
        (subordinatorEval (Real.toNNReal (max (M : ℝ) 1)) ω : ℝ) := by
      refine NNReal.coe_le_coe.mpr (subordinatorEval_monotone ω ?_)
      rw [Real.le_toNNReal_iff_coe_le (by positivity)]
      exact le_max_left _ _
    exact lt_of_lt_of_le (hM M le_rfl) hmono
  exact inverseStableSubordinator_mono_of_nonempty hst hne

/-- Monotonicity of `t ↦ shiftedIntrinsicHopfLax hsec hπ L β t x` on `(0, ∞)` when `L` satisfies
`(10)`. -/
theorem shiftedIntrinsicHopfLax_antitoneOn {κ : ℕ} [NeZero κ] {Y : Type*} [TopologicalSpace Y]
    [T1Space Y] [CompactSpace Y] {π : EuclideanSpace ℝ (Fin κ) → Y}
    {f : Y → EuclideanSpace ℝ (Fin κ)} (hsec : IsSectionOf π f) (hπ : Continuous π)
    (hf : Continuous f) {L : EuclideanSpace ℝ (Fin κ) → ℝ} (hL_cont : Continuous L)
    (hL_bdd : BddBelow (range L))
    (hL_anti : ∀ x z : Y, ∀ {r₁ r₂ : ℝ}, 0 < r₁ → r₁ ≤ r₂ →
      r₂ * L (r₂⁻¹ • (f x - closestFiberPoint hsec hπ (f x) z)) ≤
        r₁ * L (r₁⁻¹ • (f x - closestFiberPoint hsec hπ (f x) z)))
    {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (x : Y) :
    AntitoneOn (fun t : ℝ ↦ shiftedIntrinsicHopfLax hsec hπ L β t x) (Ioi 0) := by
  intro s hs t ht hst
  have hint_t := integrable_fiberHopfLax_comp_shiftedInverseSubordinator
    hsec hπ hf hL_cont hL_bdd hβ0 hβ1 ht x
  have hint_s := integrable_fiberHopfLax_comp_shiftedInverseSubordinator
    hsec hπ hf hL_cont hL_bdd hβ0 hβ1 hs x
  dsimp only
  rw [shiftedIntrinsicHopfLax_def, shiftedIntrinsicHopfLax_def]
  refine integral_mono_ae hint_t hint_s ?_
  filter_upwards [inverseStableSubordinator_mono_ae hβ0 hβ1 hst] with ω hE_le
  have hs1 : 1 ≤ shiftedInverseSubordinator s ω := one_le_shiftedInverseSubordinator s ω
  have hS_le : shiftedInverseSubordinator s ω ≤ shiftedInverseSubordinator t ω := by
    rw [shiftedInverseSubordinator_def, shiftedInverseSubordinator_def]; linarith
  have hs_pos : 0 < shiftedInverseSubordinator s ω := lt_of_lt_of_le zero_lt_one hs1
  have ht_pos : 0 < shiftedInverseSubordinator t ω := lt_of_lt_of_le hs_pos hS_le
  have : Nonempty Y := ⟨x⟩
  refine le_fiberHopfLax hsec hπ fun z ↦ ?_
  calc
    fiberHopfLax hsec hπ L (shiftedInverseSubordinator t ω) x ≤
        shiftedInverseSubordinator t ω *
          L ((shiftedInverseSubordinator t ω)⁻¹ • (f x - closestFiberPoint hsec hπ (f x) z)) +
          sectionMaxCoord f z :=
      fiberHopfLax_le hsec hπ hf hL_bdd ht_pos.le x z
    _ ≤ shiftedInverseSubordinator s ω *
          L ((shiftedInverseSubordinator s ω)⁻¹ • (f x - closestFiberPoint hsec hπ (f x) z)) +
          sectionMaxCoord f z := by
      linarith [hL_anti x z hs_pos hS_le]

/-- Monotonicity of `t ↦ shiftedIntrinsicHopfLax hsec hπ L β t x` on `[0, ∞)` when `L` satisfies
`(10)`. -/
theorem shiftedIntrinsicHopfLax_antitoneOn_Ici {κ : ℕ} [NeZero κ] {Y : Type*} [TopologicalSpace Y]
    [T1Space Y] [CompactSpace Y] {π : EuclideanSpace ℝ (Fin κ) → Y}
    {f : Y → EuclideanSpace ℝ (Fin κ)} (hsec : IsSectionOf π f) (hπ : Continuous π)
    (hf : Continuous f) {L : EuclideanSpace ℝ (Fin κ) → ℝ} (hL_cont : Continuous L)
    (hL_bdd : BddBelow (range L))
    (hL_anti : ∀ x z : Y, ∀ {r₁ r₂ : ℝ}, 0 < r₁ → r₁ ≤ r₂ →
      r₂ * L (r₂⁻¹ • (f x - closestFiberPoint hsec hπ (f x) z)) ≤
        r₁ * L (r₁⁻¹ • (f x - closestFiberPoint hsec hπ (f x) z)))
    {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (x : Y) :
    AntitoneOn (fun t : ℝ ↦ shiftedIntrinsicHopfLax hsec hπ L β t x) (Ici 0) := by
  intro s hs t _ hst
  rcases eq_or_lt_of_le (mem_Ici.mp hs) with rfl | hs_pos
  · rcases eq_or_lt_of_le hst with rfl | ht_pos
    · exact le_rfl
    · dsimp only
      rw [shiftedIntrinsicHopfLax_zero hsec hπ L hβ0 hβ1 x, shiftedIntrinsicHopfLax_def]
      have hint_t := integrable_fiberHopfLax_comp_shiftedInverseSubordinator
        hsec hπ hf hL_cont hL_bdd hβ0 hβ1 ht_pos x
      have hconst_int : Integrable (fun _ : ℚ → ℝ ↦ fiberHopfLax hsec hπ L 1 x)
          (stableSubPathLaw (2 * β)) := integrable_const _
      have hmono := integral_mono hint_t hconst_int fun ω ↦ by
        have ht1 : 1 ≤ shiftedInverseSubordinator t ω := one_le_shiftedInverseSubordinator t ω
        have ht_pos' : 0 < shiftedInverseSubordinator t ω := lt_of_lt_of_le zero_lt_one ht1
        have : Nonempty Y := ⟨x⟩
        refine le_fiberHopfLax hsec hπ fun z ↦ ?_
        calc
          fiberHopfLax hsec hπ L (shiftedInverseSubordinator t ω) x ≤
              shiftedInverseSubordinator t ω *
                L ((shiftedInverseSubordinator t ω)⁻¹ •
                  (f x - closestFiberPoint hsec hπ (f x) z)) + sectionMaxCoord f z :=
            fiberHopfLax_le hsec hπ hf hL_bdd ht_pos'.le x z
          _ ≤ 1 * L ((1 : ℝ)⁻¹ • (f x - closestFiberPoint hsec hπ (f x) z)) +
                sectionMaxCoord f z := by
            linarith [hL_anti x z one_pos ht1]
      simpa [integral_const] using hmono
  · exact shiftedIntrinsicHopfLax_antitoneOn hsec hπ hf hL_cont hL_bdd hL_anti hβ0 hβ1 x
      hs_pos (lt_of_lt_of_le hs_pos hst) hst

/-- Unconditional time increment bound for `shiftedIntrinsicHopfLax` with `quadraticLag`:
for compact `Y`, continuous `π, f`, `0 < β < 1`, and `0 < s ≤ t`,
`0 ≤ u_β^shift(x, s) - u_β^shift(x, t) ≤ sectionOsc f * C(1, β) * (t ^ β - s ^ β)`. -/
theorem shiftedIntrinsicHopfLax_quadraticLag_time_sub_le {κ : ℕ} [NeZero κ] {Y : Type*}
    [TopologicalSpace Y] [T1Space Y] [CompactSpace Y] {π : EuclideanSpace ℝ (Fin κ) → Y}
    {f : Y → EuclideanSpace ℝ (Fin κ)} (hsec : IsSectionOf π f) (hπ : Continuous π)
    (hf : Continuous f) {β s t : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hs : 0 < s) (hst : s ≤ t)
    (x : Y) :
    0 ≤ shiftedIntrinsicHopfLax hsec hπ quadraticLag β s x -
        shiftedIntrinsicHopfLax hsec hπ quadraticLag β t x ∧
      shiftedIntrinsicHopfLax hsec hπ quadraticLag β s x -
          shiftedIntrinsicHopfLax hsec hπ quadraticLag β t x ≤
        sectionOsc f * inverseStableMomentConst 1 β * (t ^ β - s ^ β) := by
  have ht : 0 < t := lt_of_lt_of_le hs hst
  have hanti : shiftedIntrinsicHopfLax hsec hπ quadraticLag β t x ≤
      shiftedIntrinsicHopfLax hsec hπ quadraticLag β s x :=
    shiftedIntrinsicHopfLax_antitoneOn hsec hπ hf continuous_quadraticLag
      bddBelow_range_quadraticLag (quadraticLag_antitone_time hsec hπ) hβ0 hβ1 x hs ht hst
  refine ⟨sub_nonneg.mpr hanti, ?_⟩
  have hint_s := integrable_fiberHopfLax_comp_shiftedInverseSubordinator hsec hπ hf
    continuous_quadraticLag bddBelow_range_quadraticLag hβ0 hβ1 hs x
  have hint_t := integrable_fiberHopfLax_comp_shiftedInverseSubordinator hsec hπ hf
    continuous_quadraticLag bddBelow_range_quadraticLag hβ0 hβ1 ht x
  have hE_s := integrable_inverseStableSubordinator hβ0 hβ1 hs
  have hE_t := integrable_inverseStableSubordinator hβ0 hβ1 ht
  have hs_exp : ∫ ω, inverseStableSubordinator s ω ∂(stableSubPathLaw (2 * β)) =
      inverseStableMomentConst 1 β * s ^ β := by
    simpa using expectation_rpow_inverseStableSubordinator hβ0 hβ1 hs one_pos
  have ht_exp : ∫ ω, inverseStableSubordinator t ω ∂(stableSubPathLaw (2 * β)) =
      inverseStableMomentConst 1 β * t ^ β := by
    simpa using expectation_rpow_inverseStableSubordinator hβ0 hβ1 ht one_pos
  rw [shiftedIntrinsicHopfLax_def, shiftedIntrinsicHopfLax_def, ← integral_sub hint_s hint_t]
  calc
    ∫ ω, (fiberHopfLax hsec hπ quadraticLag (shiftedInverseSubordinator s ω) x -
          fiberHopfLax hsec hπ quadraticLag (shiftedInverseSubordinator t ω) x)
        ∂(stableSubPathLaw (2 * β)) ≤
        ∫ ω, sectionOsc f * (inverseStableSubordinator t ω - inverseStableSubordinator s ω)
          ∂(stableSubPathLaw (2 * β)) := by
      refine integral_mono_ae (hint_s.sub hint_t) ((hE_t.sub hE_s).const_mul (sectionOsc f)) ?_
      filter_upwards [inverseStableSubordinator_mono_ae hβ0 hβ1 hst] with ω hE_le
      have hs1 : 1 ≤ shiftedInverseSubordinator s ω := one_le_shiftedInverseSubordinator s ω
      have hs_pos : 0 < shiftedInverseSubordinator s ω := lt_of_lt_of_le zero_lt_one hs1
      have hS_le : shiftedInverseSubordinator s ω ≤ shiftedInverseSubordinator t ω := by
        rw [shiftedInverseSubordinator_def, shiftedInverseSubordinator_def]; linarith
      have hfib := (fiberHopfLax_quadraticLag_time_sub_le hsec hπ hf hs_pos hS_le x).2
      have hdiff_eq : shiftedInverseSubordinator t ω - shiftedInverseSubordinator s ω =
          inverseStableSubordinator t ω - inverseStableSubordinator s ω := by
        rw [shiftedInverseSubordinator_def, shiftedInverseSubordinator_def]; ring
      rw [hdiff_eq] at hfib
      have hdiv : (inverseStableSubordinator t ω - inverseStableSubordinator s ω) /
          shiftedInverseSubordinator s ω ≤
          inverseStableSubordinator t ω - inverseStableSubordinator s ω :=
        div_le_self (sub_nonneg.mpr hE_le) hs1
      exact hfib.trans (mul_le_mul_of_nonneg_left hdiv (sectionOsc_nonneg hf))
    _ = sectionOsc f * ∫ ω, (inverseStableSubordinator t ω - inverseStableSubordinator s ω)
          ∂(stableSubPathLaw (2 * β)) := integral_const_mul _ _
    _ = sectionOsc f * inverseStableMomentConst 1 β * (t ^ β - s ^ β) := by
      rw [integral_sub hE_t hE_s, ht_exp, hs_exp]; ring

/-- Time increment bound from `t = 0` for `shiftedIntrinsicHopfLax` with `quadraticLag`:
for `0 < β < 1` and `0 < t`,
`0 ≤ u_β^shift(x, 0) - u_β^shift(x, t) ≤ sectionOsc f * C(1, β) * t ^ β`. -/
theorem shiftedIntrinsicHopfLax_quadraticLag_zero_sub_le {κ : ℕ} [NeZero κ] {Y : Type*}
    [TopologicalSpace Y] [T1Space Y] [CompactSpace Y] {π : EuclideanSpace ℝ (Fin κ) → Y}
    {f : Y → EuclideanSpace ℝ (Fin κ)} (hsec : IsSectionOf π f) (hπ : Continuous π)
    (hf : Continuous f) {β t : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (ht : 0 < t) (x : Y) :
    0 ≤ shiftedIntrinsicHopfLax hsec hπ quadraticLag β 0 x -
        shiftedIntrinsicHopfLax hsec hπ quadraticLag β t x ∧
      shiftedIntrinsicHopfLax hsec hπ quadraticLag β 0 x -
          shiftedIntrinsicHopfLax hsec hπ quadraticLag β t x ≤
        sectionOsc f * inverseStableMomentConst 1 β * t ^ β := by
  have hanti : shiftedIntrinsicHopfLax hsec hπ quadraticLag β t x ≤
      shiftedIntrinsicHopfLax hsec hπ quadraticLag β 0 x :=
    shiftedIntrinsicHopfLax_antitoneOn_Ici hsec hπ hf continuous_quadraticLag
      bddBelow_range_quadraticLag (quadraticLag_antitone_time hsec hπ) hβ0 hβ1 x
      le_rfl ht.le ht.le
  refine ⟨sub_nonneg.mpr hanti, ?_⟩
  rw [shiftedIntrinsicHopfLax_zero hsec hπ quadraticLag hβ0 hβ1 x, shiftedIntrinsicHopfLax_def]
  have hint_t := integrable_fiberHopfLax_comp_shiftedInverseSubordinator hsec hπ hf
    continuous_quadraticLag bddBelow_range_quadraticLag hβ0 hβ1 ht x
  have hE_t := integrable_inverseStableSubordinator hβ0 hβ1 ht
  have ht_exp : ∫ ω, inverseStableSubordinator t ω ∂(stableSubPathLaw (2 * β)) =
      inverseStableMomentConst 1 β * t ^ β := by
    simpa using expectation_rpow_inverseStableSubordinator hβ0 hβ1 ht one_pos
  have hconst_int : Integrable (fun _ : ℚ → ℝ ↦ fiberHopfLax hsec hπ quadraticLag 1 x)
      (stableSubPathLaw (2 * β)) := integrable_const _
  have hsub_eq : fiberHopfLax hsec hπ quadraticLag 1 x -
      ∫ ω, fiberHopfLax hsec hπ quadraticLag (shiftedInverseSubordinator t ω) x
        ∂(stableSubPathLaw (2 * β)) =
      ∫ ω, (fiberHopfLax hsec hπ quadraticLag 1 x -
        fiberHopfLax hsec hπ quadraticLag (shiftedInverseSubordinator t ω) x)
        ∂(stableSubPathLaw (2 * β)) := by
    rw [integral_sub hconst_int hint_t]
    simp [integral_const]
  rw [hsub_eq]
  calc
    ∫ ω, (fiberHopfLax hsec hπ quadraticLag 1 x -
          fiberHopfLax hsec hπ quadraticLag (shiftedInverseSubordinator t ω) x)
        ∂(stableSubPathLaw (2 * β)) ≤
        ∫ ω, sectionOsc f * inverseStableSubordinator t ω ∂(stableSubPathLaw (2 * β)) := by
      refine integral_mono (hconst_int.sub hint_t) (hE_t.const_mul (sectionOsc f)) fun ω ↦ ?_
      have ht1 : 1 ≤ shiftedInverseSubordinator t ω := one_le_shiftedInverseSubordinator t ω
      have hfib := (fiberHopfLax_quadraticLag_time_sub_le hsec hπ hf one_pos ht1 x).2
      have hdiff_eq : (shiftedInverseSubordinator t ω - 1) / 1 = inverseStableSubordinator t ω := by
        rw [shiftedInverseSubordinator_def]; ring
      rwa [hdiff_eq] at hfib
    _ = sectionOsc f * inverseStableMomentConst 1 β * t ^ β := by
      rw [integral_const_mul, ht_exp, mul_assoc]

/-- Initial convergence `shiftedIntrinsicHopfLax ... quadraticLag β t x → fiberHopfLax ... 1 x` as
`t → 0⁺`. -/
theorem tendsto_shiftedIntrinsicHopfLax_quadraticLag_nhdsWithin_zero {κ : ℕ} [NeZero κ]
    {Y : Type*} [TopologicalSpace Y] [T1Space Y] [CompactSpace Y]
    {π : EuclideanSpace ℝ (Fin κ) → Y} {f : Y → EuclideanSpace ℝ (Fin κ)}
    (hsec : IsSectionOf π f) (hπ : Continuous π) (hf : Continuous f)
    {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (x : Y) :
    Tendsto (fun t : ℝ ↦ shiftedIntrinsicHopfLax hsec hπ quadraticLag β t x)
      (𝓝[>] (0 : ℝ)) (𝓝 (fiberHopfLax hsec hπ quadraticLag 1 x)) := by
  have htend_rhs : Tendsto
      (fun t : ℝ ↦ sectionOsc f * inverseStableMomentConst 1 β * t ^ β)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h0 : Tendsto (fun t : ℝ ↦ t ^ β) (𝓝[>] (0 : ℝ)) (𝓝 ((0 : ℝ) ^ β)) :=
      ((continuous_id.rpow_const fun _ ↦ Or.inr hβ0.le).tendsto 0).mono_left nhdsWithin_le_nhds
    rw [Real.zero_rpow hβ0.ne'] at h0
    simpa using tendsto_const_nhds.mul h0
  rw [← shiftedIntrinsicHopfLax_zero hsec hπ quadraticLag hβ0 hβ1 x,
    tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ htend_rhs
  filter_upwards [self_mem_nhdsWithin] with t ht
  obtain ⟨hnn, hle⟩ := shiftedIntrinsicHopfLax_quadraticLag_zero_sub_le hsec hπ hf hβ0 hβ1 ht x
  rw [Real.norm_eq_abs, abs_sub_comm, abs_of_nonneg hnn]
  exact hle

private theorem continuousAt_fiberHopfLax_one {κ : ℕ} [NeZero κ] {Y : Type*}
    [TopologicalSpace Y] [T1Space Y] [CompactSpace Y] {π : EuclideanSpace ℝ (Fin κ) → Y}
    {f : Y → EuclideanSpace ℝ (Fin κ)} (hsec : IsSectionOf π f) (hπ : Continuous π)
    (hf : Continuous f) {L : EuclideanSpace ℝ (Fin κ) → ℝ} (hL_cont : Continuous L)
    (hL_bdd : BddBelow (range L)) (x : Y) :
    ContinuousAt (fun r : ℝ ↦ fiberHopfLax hsec hπ L r x) 1 := by
  have : Nonempty Y := ⟨x⟩
  let K : ℝ := intrinsicSectionBound π f
  have hK_nn : 0 ≤ K := intrinsicSectionBound_nonneg
  let B : Set (EuclideanSpace ℝ (Fin κ)) := Metric.closedBall 0 (2 * K)
  have hB_compact : IsCompact B := isCompact_closedBall 0 (2 * K)
  obtain ⟨M_L, hM_L⟩ := (hB_compact.image hL_cont.abs).bddAbove
  let M : ℝ := max M_L 0
  have hL_bd : ∀ w ∈ B, |L w| ≤ M := fun w hw ↦ (hM_L ⟨w, hw, rfl⟩).trans (le_max_left _ _)
  have huc := Metric.uniformContinuousOn_iff.mp
    (hB_compact.uniformContinuousOn_of_continuous hL_cont.continuousOn)
  rw [Metric.continuousAt_iff]
  intro ε hε
  obtain ⟨δ₁, hδ₁, huc_bd⟩ := huc (ε / 4) (by positivity)
  let δ : ℝ := min (1 / 2 : ℝ) (min (ε / (4 * (M + 1))) (δ₁ / (4 * (K + 1))))
  have hδ : 0 < δ := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  refine ⟨δ, hδ, fun {r} hr ↦ ?_⟩
  rw [Real.dist_eq] at hr
  have hr_half : |r - 1| < 1 / 2 := hr.trans_le (min_le_left _ _)
  have hr_lo : 1 / 2 ≤ r := by linarith [(abs_lt.mp hr_half).1]
  have hr_pos : 0 < r := by linarith
  have hinv_le : r⁻¹ ≤ 2 := by rw [inv_le_iff_one_le_mul₀ hr_pos]; linarith
  have hr_M : |r - 1| < ε / (4 * (M + 1)) :=
    hr.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hr_δ₁ : |r - 1| < δ₁ / (4 * (K + 1)) :=
    hr.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hpt : ∀ z : Y,
      |(r * L (r⁻¹ • (f x - closestFiberPoint hsec hπ (f x) z)) + sectionMaxCoord f z) -
        ((1 : ℝ) * L ((1 : ℝ)⁻¹ • (f x - closestFiberPoint hsec hπ (f x) z)) +
          sectionMaxCoord f z)| ≤ ε / 2 := by
    intro z
    let v : EuclideanSpace ℝ (Fin κ) := f x - closestFiberPoint hsec hπ (f x) z
    have hv_le : ‖v‖ ≤ K := by
      dsimp only [v]; rw [norm_sub_closestFiberPoint]
      exact infDist_le_intrinsicSectionBound hsec hf x z
    have hvr_mem : r⁻¹ • v ∈ B := by
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hr_pos)]
      exact mul_le_mul hinv_le hv_le (norm_nonneg _) zero_le_two
    have hv1_mem : (1 : ℝ)⁻¹ • v ∈ B := by
      rw [Metric.mem_closedBall, dist_zero_right, inv_one, one_smul]; linarith
    have hdist_v : dist (r⁻¹ • v) ((1 : ℝ)⁻¹ • v) < δ₁ := by
      rw [dist_eq_norm, ← sub_smul, norm_smul, Real.norm_eq_abs, inv_one]
      have hinv_diff : |r⁻¹ - 1| = |r - 1| / r := by
        rw [show r⁻¹ - 1 = -(r - 1) / r by field_simp [hr_pos.ne']; ring, abs_div, abs_neg,
          abs_of_pos hr_pos]
      have hinv_le2 : |r - 1| / r ≤ 2 * |r - 1| := by
        rw [div_le_iff₀ hr_pos]; nlinarith [abs_nonneg (r - 1)]
      calc
        |r⁻¹ - 1| * ‖v‖ = (|r - 1| / r) * ‖v‖ := by rw [hinv_diff]
        _ ≤ (2 * |r - 1|) * K := mul_le_mul hinv_le2 hv_le (norm_nonneg _) (by positivity)
        _ ≤ (2 * (δ₁ / (4 * (K + 1)))) * (K + 1) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hr_δ₁.le zero_le_two) (by linarith) hK_nn
            (by positivity)
        _ = δ₁ / 2 := by field_simp [(by linarith : K + 1 ≠ 0)]; ring
        _ < δ₁ := half_lt_self hδ₁
    have hL_close : |L (r⁻¹ • v) - L ((1 : ℝ)⁻¹ • v)| < ε / 4 := by
      simpa [Real.dist_eq] using huc_bd (r⁻¹ • v) hvr_mem ((1 : ℝ)⁻¹ • v) hv1_mem hdist_v
    have hL_term1 : |r - 1| * |L (r⁻¹ • v)| ≤ ε / 4 := by
      have hM_nn : 0 ≤ M := le_max_right _ _
      calc
        |r - 1| * |L (r⁻¹ • v)| ≤ (ε / (4 * (M + 1))) * M :=
          mul_le_mul hr_M.le (hL_bd _ hvr_mem) (abs_nonneg _) (by positivity)
        _ ≤ (ε / (4 * (M + 1))) * (M + 1) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = ε / 4 := by field_simp [(by linarith : M + 1 ≠ 0)]
    have hid : (r * L (r⁻¹ • v) + sectionMaxCoord f z) -
        ((1 : ℝ) * L ((1 : ℝ)⁻¹ • v) + sectionMaxCoord f z) =
        (r - 1) * L (r⁻¹ • v) + (L (r⁻¹ • v) - L ((1 : ℝ)⁻¹ • v)) := by ring
    dsimp only [v] at hid hL_term1 hL_close
    rw [hid]
    calc
      |(r - 1) * L (r⁻¹ • (f x - closestFiberPoint hsec hπ (f x) z)) +
          (L (r⁻¹ • (f x - closestFiberPoint hsec hπ (f x) z)) -
            L ((1 : ℝ)⁻¹ • (f x - closestFiberPoint hsec hπ (f x) z)))| ≤
          |(r - 1) * L (r⁻¹ • (f x - closestFiberPoint hsec hπ (f x) z))| +
            |L (r⁻¹ • (f x - closestFiberPoint hsec hπ (f x) z)) -
              L ((1 : ℝ)⁻¹ • (f x - closestFiberPoint hsec hπ (f x) z))| := abs_add_le _ _
      _ = |r - 1| * |L (r⁻¹ • (f x - closestFiberPoint hsec hπ (f x) z))| +
            |L (r⁻¹ • (f x - closestFiberPoint hsec hπ (f x) z)) -
              L ((1 : ℝ)⁻¹ • (f x - closestFiberPoint hsec hπ (f x) z))| := by rw [abs_mul]
      _ ≤ ε / 4 + ε / 4 := add_le_add hL_term1 hL_close.le
      _ = ε / 2 := by ring
  have hup1 : fiberHopfLax hsec hπ L r x ≤ fiberHopfLax hsec hπ L 1 x + ε / 2 := by
    rw [← sub_le_iff_le_add]
    refine le_fiberHopfLax hsec hπ fun z ↦ sub_le_iff_le_add.mp ?_
    have hle := fiberHopfLax_le hsec hπ hf hL_bdd hr_pos.le x z
    have hp := (abs_le.mp (hpt z)).2
    linarith
  have hup2 : fiberHopfLax hsec hπ L 1 x ≤ fiberHopfLax hsec hπ L r x + ε / 2 := by
    rw [← sub_le_iff_le_add]
    refine le_fiberHopfLax hsec hπ fun z ↦ sub_le_iff_le_add.mp ?_
    have hle := fiberHopfLax_le hsec hπ hf hL_bdd zero_le_one x z
    have hp := (abs_le.mp (hpt z)).1
    linarith
  rw [Real.dist_eq]
  exact (abs_le.mpr ⟨by linarith, by linarith⟩).trans_lt (half_lt_self hε)

private theorem tendsto_inverseStableSubordinator_nhdsWithin_zero_ae {β : ℝ} (hβ0 : 0 < β)
    (hβ1 : β < 1) :
    ∀ᵐ ω ∂(stableSubPathLaw (2 * β)),
      Tendsto (fun t : ℝ ↦ inverseStableSubordinator t ω) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hα0 : 0 < 2 * β := by linarith
  have hα2 : 2 * β < 2 := by linarith
  have hall : ∀ᵐ ω ∂(stableSubPathLaw (2 * β)), ∀ n : ℕ,
      0 < (subordinatorEval ⟨(1 : ℝ) / (n + 1 : ℕ), by positivity⟩ ω : ℝ) := by
    rw [ae_all_iff]
    intro n
    have hqn_pos : (0 : ℝ≥0) < ⟨(1 : ℝ) / (n + 1 : ℕ), by positivity⟩ :=
      Subtype.mk_lt_mk.mpr (by positivity)
    filter_upwards [subordinatorEval_pos_ae hα0 hα2 hqn_pos] with ω hω
    exact NNReal.coe_pos.mpr hω
  filter_upwards [hall] with ω hω
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  let δ : ℝ := (subordinatorEval ⟨(1 : ℝ) / (n + 1 : ℕ), by positivity⟩ ω : ℝ)
  refine ⟨δ, hω n, fun {t} ht htd ↦ ?_⟩
  have ht_pos : 0 < t := mem_Ioi.mp ht
  rw [Real.dist_eq, sub_zero, abs_of_pos ht_pos] at htd
  have hr : (0 : ℝ) < (1 : ℝ) / ((n : ℝ) + 1) := by positivity
  have hnn_eq : Real.toNNReal ((1 : ℝ) / ((n : ℝ) + 1)) =
      ⟨(1 : ℝ) / (n + 1 : ℕ), by positivity⟩ := by
    ext; rw [Real.coe_toNNReal _ hr.le]; push_cast; rfl
  have hE_le : inverseStableSubordinator t ω ≤ 1 / ((n : ℝ) + 1) := by
    refine inverseStableSubordinator_le_of_lt_subordinatorEval hr ?_
    rw [hnn_eq]; exact htd
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (inverseStableSubordinator_nonneg t ω)]
  exact hE_le.trans_lt (by simpa [one_div] using hn)

/-- Initial convergence `shiftedIntrinsicHopfLax hsec hπ L β t x → fiberHopfLax hsec hπ L 1 x` as
`t → 0⁺` for **every** continuous, bounded-below Lagrangian `L` on compact `Y`. -/
theorem tendsto_shiftedIntrinsicHopfLax_nhdsWithin_zero {κ : ℕ} [NeZero κ] {Y : Type*}
    [TopologicalSpace Y] [T1Space Y] [CompactSpace Y] {π : EuclideanSpace ℝ (Fin κ) → Y}
    {f : Y → EuclideanSpace ℝ (Fin κ)} (hsec : IsSectionOf π f) (hπ : Continuous π)
    (hf : Continuous f) {L : EuclideanSpace ℝ (Fin κ) → ℝ} (hL_cont : Continuous L)
    (hL_bdd : BddBelow (range L)) {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (x : Y) :
    Tendsto (fun t : ℝ ↦ shiftedIntrinsicHopfLax hsec hπ L β t x)
      (𝓝[>] (0 : ℝ)) (𝓝 (fiberHopfLax hsec hπ L 1 x)) := by
  have : Nonempty Y := ⟨x⟩
  have ⟨mL, hmL⟩ := hL_bdd
  have ⟨mg, hmg⟩ := (isCompact_range (Continuous.sectionMaxCoord hf)).bddBelow
  have hmL' : ∀ v, mL ≤ L v := fun v ↦ hmL (mem_range_self v)
  have hmg' : ∀ z, mg ≤ sectionMaxCoord f z := fun z ↦ hmg (mem_range_self z)
  let C0 : ℝ := max |L 0| |mL| + |sectionMaxCoord f x| + |mg|
  let bound : (ℚ → ℝ) → ℝ := fun ω ↦ C0 * (inverseStableSubordinator 1 ω + 2)
  have hbound_int : Integrable bound (stableSubPathLaw (2 * β)) :=
    ((integrable_inverseStableSubordinator hβ0 hβ1 one_pos).add (integrable_const (2 : ℝ)))
      |>.const_mul C0
  have hF_meas : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), AEStronglyMeasurable
      (fun ω : ℚ → ℝ ↦ fiberHopfLax hsec hπ L (shiftedInverseSubordinator t ω) x)
      (stableSubPathLaw (2 * β)) := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact (integrable_fiberHopfLax_comp_shiftedInverseSubordinator hsec hπ hf hL_cont hL_bdd
      hβ0 hβ1 ht x).1
  have h_bound : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), ∀ᵐ ω ∂(stableSubPathLaw (2 * β)),
      ‖fiberHopfLax hsec hπ L (shiftedInverseSubordinator t ω) x‖ ≤ bound ω := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    filter_upwards [inverseStableSubordinator_mono_ae hβ0 hβ1 ht.2.le] with ω hE_le
    have hr : 0 ≤ shiftedInverseSubordinator t ω :=
      zero_le_one.trans (one_le_shiftedInverseSubordinator t ω)
    have hR : shiftedInverseSubordinator t ω ≤ shiftedInverseSubordinator 1 ω := by
      rw [shiftedInverseSubordinator_def, shiftedInverseSubordinator_def]; linarith
    have hbd := abs_fiberHopfLax_le_of_le hsec hπ hf hL_bdd hmL' hmg' hr hR x
    rw [Real.norm_eq_abs]
    refine hbd.trans_eq ?_
    rw [shiftedInverseSubordinator_def]
    dsimp only [C0, bound]
    ring
  have hcont1 := continuousAt_fiberHopfLax_one hsec hπ hf hL_cont hL_bdd x
  have h_lim : ∀ᵐ ω ∂(stableSubPathLaw (2 * β)),
      Tendsto (fun t : ℝ ↦ fiberHopfLax hsec hπ L (shiftedInverseSubordinator t ω) x)
        (𝓝[>] (0 : ℝ)) (𝓝 (fiberHopfLax hsec hπ L 1 x)) := by
    filter_upwards [tendsto_inverseStableSubordinator_nhdsWithin_zero_ae hβ0 hβ1] with ω hω
    have hshift : Tendsto (fun t : ℝ ↦ shiftedInverseSubordinator t ω)
        (𝓝[>] (0 : ℝ)) (𝓝 1) := by
      have h1 : Tendsto (fun t : ℝ ↦ 1 + inverseStableSubordinator t ω)
          (𝓝[>] (0 : ℝ)) (𝓝 (1 + 0)) := tendsto_const_nhds.add hω
      simpa only [add_zero, shiftedInverseSubordinator_def] using h1
    exact hcont1.tendsto.comp hshift
  have htend := tendsto_integral_filter_of_dominated_convergence bound hF_meas h_bound
    hbound_int h_lim
  have hlim_eq : (∫ _ : ℚ → ℝ, fiberHopfLax hsec hπ L 1 x ∂(stableSubPathLaw (2 * β))) =
      fiberHopfLax hsec hπ L 1 x := by
    simp [integral_const]
  rw [hlim_eq] at htend
  refine htend.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t _
  rw [shiftedIntrinsicHopfLax_def]

/-- **Proposition 2.6(3)** (global `β`-Hölder continuity on `[0, ∞)` for `shiftedIntrinsicHopfLax`
with `quadraticLag`, requiring **no** `IsIntrinsicallyLipschitzSection` hypothesis). -/
theorem shiftedIntrinsicHopfLax_quadraticLag_holderOnWith_Ici {κ : ℕ} [NeZero κ] {Y : Type*}
    [TopologicalSpace Y] [T1Space Y] [CompactSpace Y] {π : EuclideanSpace ℝ (Fin κ) → Y}
    {f : Y → EuclideanSpace ℝ (Fin κ)} (hsec : IsSectionOf π f) (hπ : Continuous π)
    (hf : Continuous f) {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (x : Y) :
    HolderOnWith (Real.toNNReal (sectionOsc f * inverseStableMomentConst 1 β)) (Real.toNNReal β)
      (fun t : ℝ ↦ shiftedIntrinsicHopfLax hsec hπ quadraticLag β t x) (Ici 0) := by
  have hC : 0 ≤ sectionOsc f * inverseStableMomentConst 1 β :=
    mul_nonneg (sectionOsc_nonneg hf) (inverseStableMomentConst_nonneg zero_le_one hβ0.le)
  refine holderOnWith_of_abs_sub_le hC hβ0.le fun {s t} hs _ hst ↦ ?_
  rcases eq_or_lt_of_le (mem_Ici.mp hs) with rfl | hs_pos
  · rcases eq_or_lt_of_le hst with rfl | ht_pos
    · simp [Real.zero_rpow hβ0.ne']
    · obtain ⟨hnn, hle⟩ :=
        shiftedIntrinsicHopfLax_quadraticLag_zero_sub_le hsec hπ hf hβ0 hβ1 ht_pos x
      rw [abs_sub_comm, abs_of_nonneg hnn]
      simpa [sub_zero] using hle
  · obtain ⟨hnn, hle⟩ :=
      shiftedIntrinsicHopfLax_quadraticLag_time_sub_le hsec hπ hf hβ0 hβ1 hs_pos hst x
    rw [abs_sub_comm, abs_of_nonneg hnn]
    exact hle.trans (mul_le_mul_of_nonneg_left
      (rpow_sub_rpow_le hβ0.le hβ1.le hs_pos.le hst) hC)

/-- **Proposition 2.6(3)** (global `β`-Hölder continuity on `(0, ∞)` for `shiftedIntrinsicHopfLax`
with `quadraticLag`, requiring **no** `IsIntrinsicallyLipschitzSection` hypothesis). -/
theorem shiftedIntrinsicHopfLax_quadraticLag_holderOnWith_Ioi {κ : ℕ} [NeZero κ] {Y : Type*}
    [TopologicalSpace Y] [T1Space Y] [CompactSpace Y] {π : EuclideanSpace ℝ (Fin κ) → Y}
    {f : Y → EuclideanSpace ℝ (Fin κ)} (hsec : IsSectionOf π f) (hπ : Continuous π)
    (hf : Continuous f) {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (x : Y) :
    HolderOnWith (Real.toNNReal (sectionOsc f * inverseStableMomentConst 1 β)) (Real.toNNReal β)
      (fun t : ℝ ↦ shiftedIntrinsicHopfLax hsec hπ quadraticLag β t x) (Ioi 0) :=
  (shiftedIntrinsicHopfLax_quadraticLag_holderOnWith_Ici hsec hπ hf hβ0 hβ1 x).mono
    Ioi_subset_Ici_self

/-- **Regularity Remark** (local Lipschitz continuity on `[h', ∞)` for `shiftedIntrinsicHopfLax`
with `quadraticLag`, requiring **no** `IsIntrinsicallyLipschitzSection` hypothesis): for every
`h' > 0`, `t ↦ u_β^shift(x, t)` is Lipschitz on `Ici h'` with constant
`sectionOsc f * C(1, β) * β * h' ^ (β - 1)`. -/
theorem shiftedIntrinsicHopfLax_quadraticLag_lipschitzOnWith_Ici {κ : ℕ} [NeZero κ] {Y : Type*}
    [TopologicalSpace Y] [T1Space Y] [CompactSpace Y] {π : EuclideanSpace ℝ (Fin κ) → Y}
    {f : Y → EuclideanSpace ℝ (Fin κ)} (hsec : IsSectionOf π f) (hπ : Continuous π)
    (hf : Continuous f) {β h' : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hh' : 0 < h') (x : Y) :
    LipschitzOnWith
      (Real.toNNReal (sectionOsc f * inverseStableMomentConst 1 β * β * h' ^ (β - 1)))
      (fun t : ℝ ↦ shiftedIntrinsicHopfLax hsec hπ quadraticLag β t x) (Ici h') := by
  have hC_nn : 0 ≤ sectionOsc f * inverseStableMomentConst 1 β :=
    mul_nonneg (sectionOsc_nonneg hf) (inverseStableMomentConst_nonneg zero_le_one hβ0.le)
  have hK : 0 ≤ sectionOsc f * inverseStableMomentConst 1 β * β * h' ^ (β - 1) :=
    mul_nonneg (mul_nonneg hC_nn hβ0.le) (Real.rpow_nonneg hh'.le _)
  refine LipschitzOnWith.of_dist_le_mul fun s hs t ht ↦ ?_
  rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ hK]
  have hle_order : ∀ {a b : ℝ}, a ∈ Ici h' → b ∈ Ici h' → a ≤ b →
      |shiftedIntrinsicHopfLax hsec hπ quadraticLag β b x -
          shiftedIntrinsicHopfLax hsec hπ quadraticLag β a x| ≤
        (sectionOsc f * inverseStableMomentConst 1 β * β * h' ^ (β - 1)) * (b - a) := by
    intro a b ha _ hab
    have ha_pos : 0 < a := lt_of_lt_of_le hh' ha
    obtain ⟨hnn, hle⟩ :=
      shiftedIntrinsicHopfLax_quadraticLag_time_sub_le hsec hπ hf hβ0 hβ1 ha_pos hab x
    rw [abs_sub_comm, abs_of_nonneg hnn]
    have hmvt := rpow_sub_rpow_le_mul_sub hβ0 hβ1.le ha_pos hab
    have hpow_le : a ^ (β - 1) ≤ h' ^ (β - 1) :=
      Real.rpow_le_rpow_of_nonpos hh' ha (sub_nonpos.mpr hβ1.le)
    calc
      shiftedIntrinsicHopfLax hsec hπ quadraticLag β a x -
          shiftedIntrinsicHopfLax hsec hπ quadraticLag β b x ≤
          sectionOsc f * inverseStableMomentConst 1 β * (b ^ β - a ^ β) := hle
      _ ≤ sectionOsc f * inverseStableMomentConst 1 β * (β * a ^ (β - 1) * (b - a)) :=
        mul_le_mul_of_nonneg_left hmvt hC_nn
      _ ≤ sectionOsc f * inverseStableMomentConst 1 β * (β * h' ^ (β - 1) * (b - a)) := by
        refine mul_le_mul_of_nonneg_left ?_ hC_nn
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_le hβ0.le)
          (sub_nonneg.mpr hab)
      _ = (sectionOsc f * inverseStableMomentConst 1 β * β * h' ^ (β - 1)) * (b - a) := by ring
  rcases le_total s t with hst | hts
  · have h := hle_order hs ht hst
    rwa [abs_sub_comm (shiftedIntrinsicHopfLax hsec hπ quadraticLag β s x) _,
      abs_sub_comm s t, abs_of_nonneg (sub_nonneg.mpr hst)]
  · have h := hle_order ht hs hts
    rwa [abs_of_nonneg (sub_nonneg.mpr hts)]

/-- **Regularity Remark** (`AC_loc(0, ∞)` for `shiftedIntrinsicHopfLax` with `quadraticLag`,
requiring **no** `IsIntrinsicallyLipschitzSection` hypothesis): for `0 < a ≤ b`,
`t ↦ u_β^shift(x, t)` is absolutely continuous and of bounded variation on `[a, b]`. -/
theorem shiftedIntrinsicHopfLax_quadraticLag_absolutelyContinuousOnInterval {κ : ℕ} [NeZero κ]
    {Y : Type*} [TopologicalSpace Y] [T1Space Y] [CompactSpace Y]
    {π : EuclideanSpace ℝ (Fin κ) → Y} {f : Y → EuclideanSpace ℝ (Fin κ)}
    (hsec : IsSectionOf π f) (hπ : Continuous π) (hf : Continuous f) {β a b : ℝ}
    (hβ0 : 0 < β) (hβ1 : β < 1) (ha : 0 < a) (hab : a ≤ b) (x : Y) :
    AbsolutelyContinuousOnInterval
        (fun t : ℝ ↦ shiftedIntrinsicHopfLax hsec hπ quadraticLag β t x) a b ∧
      BoundedVariationOn
        (fun t : ℝ ↦ shiftedIntrinsicHopfLax hsec hπ quadraticLag β t x) (Icc a b) := by
  have hlip := shiftedIntrinsicHopfLax_quadraticLag_lipschitzOnWith_Ici hsec hπ hf hβ0 hβ1 ha x
  have hsub : uIcc a b ⊆ Ici a := by
    rw [uIcc_of_le hab]
    exact Icc_subset_Ici_self
  have hac : AbsolutelyContinuousOnInterval
      (fun t : ℝ ↦ shiftedIntrinsicHopfLax hsec hπ quadraticLag β t x) a b :=
    (hlip.mono hsub).absolutelyContinuousOnInterval
  refine ⟨hac, ?_⟩
  simpa [uIcc_of_le hab] using hac.boundedVariationOn

/-- **Regularity Remark** (`a.e.` time differentiability on `(0, ∞)` for
`shiftedIntrinsicHopfLax` with `quadraticLag`): for `0 < β < 1` and `0 < a ≤ b`,
`t ↦ u_β^shift(x, t)` is differentiable almost everywhere on `[a, b]`. -/
theorem shiftedIntrinsicHopfLax_quadraticLag_ae_differentiableAt {κ : ℕ} [NeZero κ] {Y : Type*}
    [TopologicalSpace Y] [T1Space Y] [CompactSpace Y] {π : EuclideanSpace ℝ (Fin κ) → Y}
    {f : Y → EuclideanSpace ℝ (Fin κ)} (hsec : IsSectionOf π f) (hπ : Continuous π)
    (hf : Continuous f) {β a b : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (ha : 0 < a) (hab : a ≤ b)
    (x : Y) :
    ∀ᵐ τ : ℝ, τ ∈ Icc a b →
      DifferentiableAt ℝ (fun s : ℝ ↦ shiftedIntrinsicHopfLax hsec hπ quadraticLag β s x) τ := by
  have hac := (shiftedIntrinsicHopfLax_quadraticLag_absolutelyContinuousOnInterval
    hsec hπ hf hβ0 hβ1 ha hab x).1
  simpa [uIcc_of_le hab] using hac.ae_differentiableAt

/-- Pointwise time-derivative bound (`O(τ ^ (β - 1))`) for `shiftedIntrinsicHopfLax` with
`quadraticLag` (requiring **no** `IsIntrinsicallyLipschitzSection` hypothesis): for every `τ > 0`,
`|deriv (u_β^shift x) τ| ≤ (sectionOsc f * C(1, β) * β) * τ ^ (β - 1)`. -/
theorem abs_deriv_shiftedIntrinsicHopfLax_quadraticLag_le {κ : ℕ} [NeZero κ] {Y : Type*}
    [TopologicalSpace Y] [T1Space Y] [CompactSpace Y] {π : EuclideanSpace ℝ (Fin κ) → Y}
    {f : Y → EuclideanSpace ℝ (Fin κ)} (hsec : IsSectionOf π f) (hπ : Continuous π)
    (hf : Continuous f) {β τ : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hτ : 0 < τ) (x : Y) :
    |deriv (fun s : ℝ ↦ shiftedIntrinsicHopfLax hsec hπ quadraticLag β s x) τ| ≤
      (sectionOsc f * inverseStableMomentConst 1 β * β) * τ ^ (β - 1) := by
  let F : ℝ → ℝ := fun s ↦ shiftedIntrinsicHopfLax hsec hπ quadraticLag β s x
  have hC_nn : 0 ≤ sectionOsc f * inverseStableMomentConst 1 β :=
    mul_nonneg (sectionOsc_nonneg hf) (inverseStableMomentConst_nonneg zero_le_one hβ0.le)
  have hrhs_nn : 0 ≤ (sectionOsc f * inverseStableMomentConst 1 β * β) * τ ^ (β - 1) :=
    mul_nonneg (mul_nonneg hC_nn hβ0.le) (Real.rpow_nonneg hτ.le _)
  by_cases hd : DifferentiableAt ℝ F τ
  · have htend_slope : Tendsto (fun h : ℝ ↦ h⁻¹ * (F (τ + h) - F τ)) (𝓝[>] (0 : ℝ))
        (𝓝 (deriv F τ)) := by
      simpa [smul_eq_mul] using hd.hasDerivAt.tendsto_slope_zero_right
    have hnonpos : ∀ h ∈ Ioi (0 : ℝ), h⁻¹ * (F (τ + h) - F τ) ≤ 0 := by
      intro h hh
      have hh_pos : 0 < h := mem_Ioi.mp hh
      have hnn := (shiftedIntrinsicHopfLax_quadraticLag_time_sub_le hsec hπ hf hβ0 hβ1
        hτ (by linarith : τ ≤ τ + h) x).1
      exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hh_pos.le) (by linarith)
    have hderiv_nonpos : deriv F τ ≤ 0 :=
      le_of_tendsto htend_slope (eventually_nhdsWithin_of_forall hnonpos)
    have hlo_slope : ∀ h ∈ Ioi (0 : ℝ),
        -((sectionOsc f * inverseStableMomentConst 1 β * β) * τ ^ (β - 1)) ≤
          h⁻¹ * (F (τ + h) - F τ) := by
      intro h hh
      have hh_pos : 0 < h := mem_Ioi.mp hh
      have hstep := (shiftedIntrinsicHopfLax_quadraticLag_time_sub_le hsec hπ hf
        hβ0 hβ1 hτ (by linarith : τ ≤ τ + h) x).2
      have hmvt := rpow_sub_rpow_le_mul_sub hβ0 hβ1.le hτ (by linarith : τ ≤ τ + h)
      have hsub : (τ + h) ^ β - τ ^ β ≤ β * τ ^ (β - 1) * h := by
        simpa [add_sub_cancel_left] using hmvt
      have hdiff : F τ - F (τ + h) ≤
          ((sectionOsc f * inverseStableMomentConst 1 β * β) * τ ^ (β - 1)) * h := by
        calc
          F τ - F (τ + h) ≤
              sectionOsc f * inverseStableMomentConst 1 β * ((τ + h) ^ β - τ ^ β) := hstep
          _ ≤ sectionOsc f * inverseStableMomentConst 1 β * (β * τ ^ (β - 1) * h) :=
            mul_le_mul_of_nonneg_left hsub hC_nn
          _ = ((sectionOsc f * inverseStableMomentConst 1 β * β) * τ ^ (β - 1)) * h := by ring
      have hmul := mul_le_mul_of_nonneg_left (neg_le_neg hdiff) (inv_nonneg.mpr hh_pos.le)
      rw [← div_eq_inv_mul, neg_div, mul_div_cancel_right₀ _ hh_pos.ne'] at hmul
      linarith
    have hderiv_lo : -((sectionOsc f * inverseStableMomentConst 1 β * β) * τ ^ (β - 1)) ≤
        deriv F τ :=
      ge_of_tendsto htend_slope (eventually_nhdsWithin_of_forall hlo_slope)
    exact abs_le.mpr ⟨hderiv_lo, hderiv_nonpos.trans hrhs_nn⟩
  · rw [deriv_zero_of_not_differentiableAt hd, abs_zero]
    exact hrhs_nn

/-- **Regularity Remark** (unconditional `RiemannLiouvilleIntegrable` for `Caputo` derivative of
`shiftedIntrinsicHopfLax` with `quadraticLag`): requiring **no** `IsIntrinsicallyLipschitzSection`
hypothesis, `deriv (u_β^shift x)` is unconditionally `RiemannLiouvilleIntegrable (1 - β) 0` at
every `t > 0`. -/
theorem riemannLiouvilleIntegrable_deriv_shiftedIntrinsicHopfLax_quadraticLag {κ : ℕ} [NeZero κ]
    {Y : Type*} [TopologicalSpace Y] [T1Space Y] [CompactSpace Y]
    {π : EuclideanSpace ℝ (Fin κ) → Y} {f : Y → EuclideanSpace ℝ (Fin κ)}
    (hsec : IsSectionOf π f) (hπ : Continuous π) (hf : Continuous f)
    {β t : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (ht : 0 < t) (x : Y) :
    RiemannLiouvilleIntegrable (1 - β) 0
      (deriv fun τ : ℝ ↦ shiftedIntrinsicHopfLax hsec hπ quadraticLag β τ x) t := by
  have h1β : 0 < 1 - β := sub_pos.mpr hβ1
  have hG1β : 0 < Real.Gamma (1 - β) := Real.Gamma_pos_of_pos h1β
  have hGβ : 0 < Real.Gamma β := Real.Gamma_pos_of_pos hβ0
  let F : ℝ → ℝ := fun τ ↦ shiftedIntrinsicHopfLax hsec hπ quadraticLag β τ x
  have hm_deriv : AEStronglyMeasurable
      (fun τ : ℝ ↦ ((t - τ) ^ ((1 - β) - 1) / Real.Gamma (1 - β)) • deriv F τ)
      (volume.restrict (Ioo 0 t)) := by
    have hm1 : Measurable (fun τ : ℝ ↦ (t - τ) ^ ((1 - β) - 1) / Real.Gamma (1 - β)) :=
      ((measurable_const.sub measurable_id).pow_const _).div_const _
    exact (hm1.mul (measurable_deriv F)).aestronglyMeasurable
  have hint_rpow : RiemannLiouvilleIntegrable (1 - β) 0 (fun τ : ℝ ↦ τ ^ (β - 1)) t := by
    rw [riemannLiouvilleIntegrable_iff]
    have hval :
        (∫ τ in Ioo (0 : ℝ) t, ((t - τ) ^ ((1 - β) - 1) / Real.Gamma (1 - β)) • τ ^ (β - 1)) =
          Real.Gamma β := by
      have hrl := riemannLiouvilleIntegral_sub_rpow (a := (0 : ℝ)) h1β (by linarith : -1 < β - 1) ht
      rw [riemannLiouvilleIntegral_def] at hrl
      simpa [show 1 - β + (β - 1) + 1 = 1 by ring, show 1 - β + (β - 1) = 0 by ring] using hrl
    have hne : (∫ τ in Ioo (0 : ℝ) t,
        ((t - τ) ^ ((1 - β) - 1) / Real.Gamma (1 - β)) • τ ^ (β - 1)) ≠ 0 := by
      rw [hval]; exact hGβ.ne'
    by_contra hnot
    exact hne (integral_undef hnot)
  have hint_dom := hint_rpow.smul (sectionOsc f * inverseStableMomentConst 1 β * β)
  rw [riemannLiouvilleIntegrable_iff] at hint_dom ⊢
  refine hint_dom.mono' hm_deriv ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ
  have hle := abs_deriv_shiftedIntrinsicHopfLax_quadraticLag_le hsec hπ hf hβ0 hβ1 hτ.1 x
  have hker_nn : 0 ≤ (t - τ) ^ ((1 - β) - 1) / Real.Gamma (1 - β) :=
    div_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hτ.2.le) _) hG1β.le
  rw [smul_eq_mul, smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_of_nonneg hker_nn]
  calc
    ((t - τ) ^ ((1 - β) - 1) / Real.Gamma (1 - β)) * |deriv F τ| ≤
        ((t - τ) ^ ((1 - β) - 1) / Real.Gamma (1 - β)) *
          ((sectionOsc f * inverseStableMomentConst 1 β * β) * τ ^ (β - 1)) :=
      mul_le_mul_of_nonneg_left hle hker_nn
    _ = ((t - τ) ^ ((1 - β) - 1) / Real.Gamma (1 - β)) *
          ((sectionOsc f * inverseStableMomentConst 1 β * β) • τ ^ (β - 1)) := by
      rw [smul_eq_mul]

/-- General `HolderOnWith` time regularity (**Proposition 2.6(3)**) on `(0, ∞)` for
`shiftedIntrinsicHopfLax` when `r ↦ r * L(r⁻¹ • v)` is both antitone along closest fiber rays and
globally `c`-Lipschitz from below. -/
theorem shiftedIntrinsicHopfLax_holderOnWith_of_action_lipschitz {κ : ℕ} [NeZero κ] {Y : Type*}
    [TopologicalSpace Y] [T1Space Y] [CompactSpace Y] {π : EuclideanSpace ℝ (Fin κ) → Y}
    {f : Y → EuclideanSpace ℝ (Fin κ)} (hsec : IsSectionOf π f) (hπ : Continuous π)
    (hf : Continuous f) {L : EuclideanSpace ℝ (Fin κ) → ℝ} (hL_cont : Continuous L)
    (hL_bdd : BddBelow (range L))
    (hL_anti : ∀ x z : Y, ∀ {r₁ r₂ : ℝ}, 0 < r₁ → r₁ ≤ r₂ →
      r₂ * L (r₂⁻¹ • (f x - closestFiberPoint hsec hπ (f x) z)) ≤
        r₁ * L (r₁⁻¹ • (f x - closestFiberPoint hsec hπ (f x) z)))
    {c : ℝ} (hc_nn : 0 ≤ c)
    (hc_bound : ∀ v : EuclideanSpace ℝ (Fin κ), ∀ {r₁ r₂ : ℝ}, 0 < r₁ → r₁ ≤ r₂ →
      -c * (r₂ - r₁) ≤ r₂ * L (r₂⁻¹ • v) - r₁ * L (r₁⁻¹ • v))
    {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (x : Y) :
    HolderOnWith (Real.toNNReal (c * inverseStableMomentConst 1 β)) (Real.toNNReal β)
      (fun t : ℝ ↦ shiftedIntrinsicHopfLax hsec hπ L β t x) (Ioi 0) := by
  have : Nonempty Y := ⟨x⟩
  have hconst_nn : 0 ≤ c * inverseStableMomentConst 1 β :=
    mul_nonneg hc_nn (inverseStableMomentConst_nonneg zero_le_one hβ0.le)
  refine holderOnWith_of_abs_sub_le hconst_nn hβ0.le fun {s t} hs ht hst ↦ ?_
  have hs_pos : 0 < s := mem_Ioi.mp hs
  have ht_pos : 0 < t := mem_Ioi.mp ht
  have hanti : shiftedIntrinsicHopfLax hsec hπ L β t x ≤
      shiftedIntrinsicHopfLax hsec hπ L β s x :=
    shiftedIntrinsicHopfLax_antitoneOn hsec hπ hf hL_cont hL_bdd hL_anti hβ0 hβ1 x hs ht hst
  have hint_t := integrable_fiberHopfLax_comp_shiftedInverseSubordinator
    hsec hπ hf hL_cont hL_bdd hβ0 hβ1 ht_pos x
  have hint_s := integrable_fiberHopfLax_comp_shiftedInverseSubordinator
    hsec hπ hf hL_cont hL_bdd hβ0 hβ1 hs_pos x
  have hlo : -c * (inverseStableMomentConst 1 β * (t - s) ^ β) ≤
      shiftedIntrinsicHopfLax hsec hπ L β t x - shiftedIntrinsicHopfLax hsec hπ L β s x := by
    have ht_exp : ∫ ω, inverseStableSubordinator t ω ∂(stableSubPathLaw (2 * β)) =
        inverseStableMomentConst 1 β * t ^ β := by
      simpa using expectation_rpow_inverseStableSubordinator hβ0 hβ1 ht_pos one_pos
    have hs_exp : ∫ ω, inverseStableSubordinator s ω ∂(stableSubPathLaw (2 * β)) =
        inverseStableMomentConst 1 β * s ^ β := by
      simpa using expectation_rpow_inverseStableSubordinator hβ0 hβ1 hs_pos one_pos
    have hE_diff_exp :
        (∫ ω, (inverseStableSubordinator t ω - inverseStableSubordinator s ω)
          ∂(stableSubPathLaw (2 * β))) ≤ inverseStableMomentConst 1 β * (t - s) ^ β := by
      rw [integral_sub (integrable_inverseStableSubordinator hβ0 hβ1 ht_pos)
        (integrable_inverseStableSubordinator hβ0 hβ1 hs_pos), ht_exp, hs_exp, ← mul_sub]
      exact mul_le_mul_of_nonneg_left (rpow_sub_rpow_le hβ0.le hβ1.le hs_pos.le hst)
        (inverseStableMomentConst_nonneg zero_le_one hβ0.le)
    have hpt_diff : ∀ᵐ ω ∂(stableSubPathLaw (2 * β)),
        -c * (inverseStableSubordinator t ω - inverseStableSubordinator s ω) ≤
          fiberHopfLax hsec hπ L (shiftedInverseSubordinator t ω) x -
            fiberHopfLax hsec hπ L (shiftedInverseSubordinator s ω) x := by
      filter_upwards [inverseStableSubordinator_mono_ae hβ0 hβ1 hst] with ω _
      have hs1 : 1 ≤ shiftedInverseSubordinator s ω := one_le_shiftedInverseSubordinator s ω
      have hs_pos' : 0 < shiftedInverseSubordinator s ω := lt_of_lt_of_le zero_lt_one hs1
      have hS_le : shiftedInverseSubordinator s ω ≤ shiftedInverseSubordinator t ω := by
        rw [shiftedInverseSubordinator_def, shiftedInverseSubordinator_def]; linarith
      have hdiff_eq : shiftedInverseSubordinator t ω - shiftedInverseSubordinator s ω =
          inverseStableSubordinator t ω - inverseStableSubordinator s ω := by
        rw [shiftedInverseSubordinator_def, shiftedInverseSubordinator_def]; ring
      rw [le_sub_iff_add_le']
      refine le_fiberHopfLax hsec hπ fun z ↦ ?_
      have h1 := fiberHopfLax_le hsec hπ hf hL_bdd hs_pos'.le x z
      have h2 := hc_bound (f x - closestFiberPoint hsec hπ (f x) z) hs_pos' hS_le
      rw [hdiff_eq] at h2
      linarith
    have hint_ts := (integrable_inverseStableSubordinator hβ0 hβ1 ht_pos).sub
      (integrable_inverseStableSubordinator hβ0 hβ1 hs_pos)
    have hmono_int := integral_mono_ae (hint_ts.const_mul (-c)) (hint_t.sub hint_s) hpt_diff
    simp only [Pi.sub_apply] at hmono_int
    rw [integral_const_mul, integral_sub hint_t hint_s, ← shiftedIntrinsicHopfLax_def,
      ← shiftedIntrinsicHopfLax_def] at hmono_int
    have h_c_mul : -c * (inverseStableMomentConst 1 β * (t - s) ^ β) ≤
        -c * ∫ ω, (inverseStableSubordinator t ω - inverseStableSubordinator s ω)
          ∂(stableSubPathLaw (2 * β)) :=
      mul_le_mul_of_nonpos_left hE_diff_exp (neg_nonpos.mpr hc_nn)
    exact h_c_mul.trans hmono_int
  rw [abs_le]
  refine ⟨by linarith, ?_⟩
  have hrhs_nn : 0 ≤ c * inverseStableMomentConst 1 β * (t - s) ^ β :=
    mul_nonneg hconst_nn (Real.rpow_nonneg (sub_nonneg.mpr hst) _)
  linarith

/-- Non-vacuous instantiation of `shiftedIntrinsicHopfLax_holderOnWith_of_action_lipschitz` on
`huberLag` (`c = 1 / 2`). -/
theorem shiftedIntrinsicHopfLax_huberLag_holderOnWith {κ : ℕ} [NeZero κ] {Y : Type*}
    [TopologicalSpace Y] [T1Space Y] [CompactSpace Y] {π : EuclideanSpace ℝ (Fin κ) → Y}
    {f : Y → EuclideanSpace ℝ (Fin κ)} (hsec : IsSectionOf π f) (hπ : Continuous π)
    (hf : Continuous f) {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (x : Y) :
    HolderOnWith (Real.toNNReal ((1 / 2 : ℝ) * inverseStableMomentConst 1 β)) (Real.toNNReal β)
      (fun t : ℝ ↦ shiftedIntrinsicHopfLax hsec hπ huberLag β t x) (Ioi 0) :=
  shiftedIntrinsicHopfLax_holderOnWith_of_action_lipschitz hsec hπ hf continuous_huberLag
    bddBelow_range_huberLag (huberLag_antitone_time hsec hπ) (by norm_num)
    (fun v {r₁ r₂} hr₁ hr₁₂ ↦ huberLag_action_lipschitz v hr₁ hr₁₂) hβ0 hβ1 x

end ShiftedTimeRegularity

/-! ### Part 4: Parametric differentiation under `inverseStableDensity` -/

section ParametricDifferentiation

/-- Parametric differentiation under the `inverseStableDensity` integral on `Ioi 0`: if `y ↦ Φ y r`
is differentiable with derivative `Φ' y r` bounded by `M` on `S × Ioi 0` (`S ∈ 𝓝 y₀`),
`Φ y` is a.e. strongly measurable on `Ioi 0` for `y ∈ S`, `r ↦ Φ y₀ r * ℰ_β(r, t)` is
integrable on `Ioi 0`, and `Φ' y₀` is a.e. strongly measurable on `Ioi 0`, then
`y ↦ ∫ r in Ioi 0, Φ y r * ℰ_β(r, t)` has derivative `∫ r in Ioi 0, Φ' y₀ r * ℰ_β(r, t)` at `y₀`.
-/
theorem hasDerivAt_integral_mul_inverseStableDensity_of_bound {β t : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (ht : 0 < t) {Φ Φ' : ℝ → ℝ → ℝ} {y₀ : ℝ} {S : Set ℝ} (hS : S ∈ 𝓝 y₀)
    (hΦ_meas : ∀ y ∈ S, AEStronglyMeasurable (Φ y) (volume.restrict (Ioi 0)))
    (hΦ_int : IntegrableOn (fun r : ℝ ↦ Φ y₀ r * inverseStableDensity β r t) (Ioi 0) volume)
    (hΦ'_meas : AEStronglyMeasurable (Φ' y₀) (volume.restrict (Ioi 0)))
    {M : ℝ} (hM : ∀ y ∈ S, ∀ r ∈ Ioi (0 : ℝ), |Φ' y r| ≤ M)
    (hderiv : ∀ y ∈ S, ∀ r ∈ Ioi (0 : ℝ), HasDerivAt (fun s : ℝ ↦ Φ s r) (Φ' y r) y) :
    HasDerivAt (fun y : ℝ ↦ ∫ r in Ioi (0 : ℝ), Φ y r * inverseStableDensity β r t)
      (∫ r in Ioi (0 : ℝ), Φ' y₀ r * inverseStableDensity β r t) y₀ := by
  let μ : Measure ℝ := volume.restrict (Ioi 0)
  let F : ℝ → ℝ → ℝ := fun y r ↦ Φ y r * inverseStableDensity β r t
  let F' : ℝ → ℝ → ℝ := fun y r ↦ Φ' y r * inverseStableDensity β r t
  let B : ℝ → ℝ := fun r ↦ M * inverseStableDensity β r t
  have hℰ_meas : AEStronglyMeasurable (fun r : ℝ ↦ inverseStableDensity β r t) μ :=
    (measurable_inverseStableDensity β t).aestronglyMeasurable
  have hF_meas : ∀ᶠ y in 𝓝 y₀, AEStronglyMeasurable (F y) μ :=
    eventually_of_mem hS fun y hy ↦ (hΦ_meas y hy).mul hℰ_meas
  have hF'_meas : AEStronglyMeasurable (F' y₀) μ := hΦ'_meas.mul hℰ_meas
  have hB_int : Integrable B μ := (integrableOn_inverseStableDensity hβ0 hβ1 ht).const_mul M
  have hbound : ∀ᵐ r ∂μ, ∀ y ∈ S, ‖F' y r‖ ≤ B r := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr y hy
    have hℰ : 0 ≤ inverseStableDensity β r t := inverseStableDensity_nonneg hβ0 r t
    dsimp only [F', B]
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hℰ]
    exact mul_le_mul_of_nonneg_right (hM y hy r hr) hℰ
  have hdiff : ∀ᵐ r ∂μ, ∀ y ∈ S, HasDerivAt (fun s : ℝ ↦ F s r) (F' y r) y := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr y hy
    exact (hderiv y hy r hr).mul_const (inverseStableDensity β r t)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le hS hF_meas hΦ_int hF'_meas
    hbound hB_int hdiff).2

end ParametricDifferentiation

end Papers.arxiv_2501_05804

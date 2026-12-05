module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikky Avila, Hank He, Reza Rastegar, Jamie
   Tolan, Tobias Tiecke, and Brian White, "Catalyzing System-level Decarbonization: An Analysis
   of Carbon Matching As An Accounting Framework", arXiv:2511.19666 (v1),
   https://arxiv.org/abs/2511.19666v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.ElectricalNetwork.SusceptancePTDF

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Definitions for Carbon Matching and GHGP Electricity Emissions Accounting

Core definitions, algebraic identities, sensitivity derivatives, and statement-discrepancy
analysis for Greenhouse Gas Protocol (GHGP) Scope 2 accounting and marginal-emissions carbon
matching on finite electric power grids, formalizing `arXiv:2511.19666v1` under standard Lean
axioms.

## Main declarations

- `Papers.arxiv_2511_19666.totalPower`, `Papers.arxiv_2511_19666.systemEmissions`: aggregate
  grid power and physical Scope 1 generation emissions with linearity, nonnegativity, and
  positivity characterizations.
- `Papers.arxiv_2511_19666.averageEmissionsRate`,
  `Papers.arxiv_2511_19666.residualEmissionsRate`,
  `Papers.arxiv_2511_19666.residualEmissionsRateFinset`: GHGP Average Emissions Rate (`AER`) and
  Residual Emissions Rate (`RER`, both general-index and subset formulations), together with exact
  order comparisons between `RER` and `AER`
  (`Papers.arxiv_2511_19666.averageEmissionsRate_lt_residualEmissionsRate_iff`,
  `Papers.arxiv_2511_19666.residualEmissionsRate_lt_averageEmissionsRate_iff`,
  `Papers.arxiv_2511_19666.residualEmissionsRate_le_averageEmissionsRate_iff`,
  `Papers.arxiv_2511_19666.averageEmissionsRate_lt_residualEmissionsRate_of_zero_contracted`,
  `Papers.arxiv_2511_19666.averageEmissionsRate_lt_residualEmissionsRateFinset_iff`).
- `Papers.arxiv_2511_19666.locationFootprint`,
  `Papers.arxiv_2511_19666.ghgpLocationFootprint`,
  `Papers.arxiv_2511_19666.marketFootprint`,
  `Papers.arxiv_2511_19666.ghgpMarketFootprint`: GHGP location-based and market-based nodal load
  carbon footprints.
- `Papers.arxiv_2511_19666.marginalEmissionsDiffQuot`,
  `Papers.arxiv_2511_19666.marginalEmissionsRate`,
  `Papers.arxiv_2511_19666.hasDerivAt_affine_emissions`,
  `Papers.arxiv_2511_19666.marginalEmissionsRate_affine`: finite-difference incremental
  emissions ratio and partial-derivative Marginal Emissions Rate (`MER`) with limit consistency
  and closed-form evaluation on affine dispatch emissions.
- `Papers.arxiv_2511_19666.quotientEmissionsDeriv`,
  `Papers.arxiv_2511_19666.quotientEmissionsDeriv_eq_of_hasDerivAt`,
  `Papers.arxiv_2511_19666.erratum1_quotientEmissionsDeriv_linear_ne`,
  `Papers.arxiv_2511_19666.erratum1_singleBus_counterexample`: literal quotient-derivative
  operator for the second line of `\label{eqn:mer}` and proof that it differs from
  `marginalEmissionsRate`.
- `Papers.arxiv_2511_19666.merLoadFootprint`, `Papers.arxiv_2511_19666.totalLoadFootprint`,
  `Papers.arxiv_2511_19666.merGenFootprint`, `Papers.arxiv_2511_19666.totalGenFootprint`,
  `Papers.arxiv_2511_19666.merLineFootprint`, `Papers.arxiv_2511_19666.totalTransFootprint`,
  `Papers.arxiv_2511_19666.totalMerFootprint`, `Papers.arxiv_2511_19666.netTransmissionIn`,
  `Papers.arxiv_2511_19666.IsNodalPowerBalanced`: nodal and system-wide load, generation, and
  directed transmission carbon footprints under `MER` accounting, orientation-reversal invariance,
  and incidence-matrix nodal power conservation.

## Source correspondence

Compiled `main.tex` (`arXiv:2511.19666v1`):
- `\label{eqn:aer}` (Section 2.1.1): `Papers.arxiv_2511_19666.averageEmissionsRate`.
- `\label{eqn:res_mix}` and subset comparison prose (Section 2.1.1):
  `Papers.arxiv_2511_19666.residualEmissionsRate`,
  `Papers.arxiv_2511_19666.residualEmissionsRateFinset`,
  `Papers.arxiv_2511_19666.averageEmissionsRate_lt_residualEmissionsRate_iff`,
  `Papers.arxiv_2511_19666.residualEmissionsRate_lt_averageEmissionsRate_iff`,
  `Papers.arxiv_2511_19666.residualEmissionsRate_le_averageEmissionsRate_iff`,
  `Papers.arxiv_2511_19666.averageEmissionsRate_lt_residualEmissionsRate_of_zero_contracted`,
  `Papers.arxiv_2511_19666.averageEmissionsRate_lt_residualEmissionsRateFinset_iff`.
- `\label{eqn:AER_cf_node}`, `\label{eqn:aer_cf_market_node}` (Section 2.1.2):
  `Papers.arxiv_2511_19666.locationFootprint`,
  `Papers.arxiv_2511_19666.ghgpLocationFootprint`,
  `Papers.arxiv_2511_19666.marketFootprint`, `Papers.arxiv_2511_19666.ghgpMarketFootprint`.
- `\label{eqn:mer}` (Section 2.2.1): `Papers.arxiv_2511_19666.marginalEmissionsDiffQuot`,
  `Papers.arxiv_2511_19666.marginalEmissionsRate`,
  `Papers.arxiv_2511_19666.quotientEmissionsDeriv`.
- `\label{eqn:mer_carbon_footprint_load_node}` (Section 2.2.2), `\label{eqn:footprint_balance}`
  (Section 4.1), and nodal Kirchhoff balance (Section 4.1.2):
  `Papers.arxiv_2511_19666.merLoadFootprint`, `Papers.arxiv_2511_19666.systemEmissions`,
  `Papers.arxiv_2511_19666.totalLoadFootprint`, `Papers.arxiv_2511_19666.merGenFootprint`,
  `Papers.arxiv_2511_19666.totalGenFootprint`, `Papers.arxiv_2511_19666.merLineFootprint`,
  `Papers.arxiv_2511_19666.totalTransFootprint`, `Papers.arxiv_2511_19666.totalMerFootprint`,
  `Papers.arxiv_2511_19666.netTransmissionIn`, `Papers.arxiv_2511_19666.IsNodalPowerBalanced`.

## Formalization Notes

- Statement discrepancy in the second line of `\label{eqn:mer}` (Section 2.2.1): the first line
  defines `MER_i` as the incremental system-wide emissions per unit demand perturbation
  `Δ(System-wide emissions) / Δ(Demand)` (with units `tons CO2e / MWh`, whose infinitesimal limit
  is `∂(Emissions) / ∂l_i`, formalized as `Papers.arxiv_2511_19666.marginalEmissionsRate`),
  whereas the second line writes `∂/∂i (Emissions / Demand)` (the derivative of the average
  emissions rate, formalized as `Papers.arxiv_2511_19666.quotientEmissionsDeriv`). By the
  quotient rule (`Papers.arxiv_2511_19666.quotientEmissionsDeriv_eq_of_hasDerivAt`), the latter
  equals `(MER_i * Demand - Emissions) / Demand ^ 2`; in particular, for proportional emissions
  `Emissions(d) = E₀ * totalPower d` with `E₀ ≠ 0` and `totalPower l ≠ 0`, `MER_i = E₀` while the
  quotient derivative vanishes
  (`Papers.arxiv_2511_19666.erratum1_quotientEmissionsDeriv_linear_ne`,
  `Papers.arxiv_2511_19666.erratum1_singleBus_counterexample`).
-/

public section

namespace Papers.arxiv_2511_19666

/-! ### 1. Grid Aggregates and Physical Scope 1 Emissions -/

section Aggregates

variable {J : Type*} [Fintype J]

/-- Total power summed across a finite index type `J` of generators or buses. -/
@[expose] def totalPower (p : J → ℝ) : ℝ :=
  ∑ j : J, p j

theorem totalPower_def (p : J → ℝ) : totalPower p = ∑ j : J, p j := rfl

@[simp, grind =]
theorem totalPower_zero : totalPower (0 : J → ℝ) = 0 := by
  simp [totalPower_def]

/-- Total power is additive across nodal or generator power profiles. -/
theorem totalPower_add (p q : J → ℝ) : totalPower (p + q) = totalPower p + totalPower q := by
  simp [totalPower_def, Finset.sum_add_distrib]

/-- Total power commutes with pointwise subtraction of power profiles. -/
theorem totalPower_sub (p q : J → ℝ) : totalPower (p - q) = totalPower p - totalPower q := by
  simp [totalPower_def, Finset.sum_sub_distrib]

/-- Scaling every entry of a power profile by `c` scales `totalPower` by `c`. -/
theorem totalPower_const_mul (c : ℝ) (p : J → ℝ) :
    totalPower (fun j ↦ c * p j) = c * totalPower p := by
  rw [totalPower_def, totalPower_def, Finset.mul_sum]

/-- Nonnegative componentwise power yields nonnegative `totalPower`. -/
theorem totalPower_nonneg {p : J → ℝ} (hp : ∀ j, 0 ≤ p j) : 0 ≤ totalPower p :=
  Finset.sum_nonneg fun j _ ↦ hp j

/-- Under componentwise nonnegativity, `totalPower p` vanishes if and only if `p` vanishes
identically. -/
theorem totalPower_eq_zero_iff_of_nonneg {p : J → ℝ} (hp : ∀ j, 0 ≤ p j) :
    totalPower p = 0 ↔ ∀ j, p j = 0 := by
  rw [totalPower_def, Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hp j]
  simp

/-- Under componentwise nonnegativity, `totalPower p` is strictly positive if and only if at least
one entry `p j` is strictly positive. -/
theorem totalPower_pos_iff_of_nonneg {p : J → ℝ} (hp : ∀ j, 0 ≤ p j) :
    0 < totalPower p ↔ ∃ j, 0 < p j := by
  have hnn : 0 ≤ totalPower p := totalPower_nonneg hp
  rw [lt_iff_le_and_ne, and_iff_right hnn, ne_comm, Ne, totalPower_eq_zero_iff_of_nonneg hp]
  push Not
  exact exists_congr fun j ↦ ⟨fun hne ↦ lt_of_le_of_ne (hp j) hne.symm, ne_of_gt⟩

/-- Total physical Scope 1 emissions `∑ j, E j * g j` produced by generation profile `g` at
emissions intensity rates `E`. -/
@[expose] def systemEmissions (E g : J → ℝ) : ℝ :=
  ∑ j : J, E j * g j

theorem systemEmissions_def (E g : J → ℝ) : systemEmissions E g = ∑ j : J, E j * g j := rfl

@[simp, grind =]
theorem systemEmissions_zero_left (g : J → ℝ) : systemEmissions 0 g = 0 := by
  simp [systemEmissions_def]

@[simp, grind =]
theorem systemEmissions_zero_right (E : J → ℝ) : systemEmissions E 0 = 0 := by
  simp [systemEmissions_def]

/-- System emissions are additive in the generation profile `g`. -/
theorem systemEmissions_add_right (E g₁ g₂ : J → ℝ) :
    systemEmissions E (g₁ + g₂) = systemEmissions E g₁ + systemEmissions E g₂ := by
  simp only [systemEmissions_def, Pi.add_apply, mul_add, Finset.sum_add_distrib]

/-- When all units share a uniform emissions rate `c`, `systemEmissions` equals `c * totalPower g`.
-/
theorem systemEmissions_const_left (c : ℝ) (g : J → ℝ) :
    systemEmissions (fun _ ↦ c) g = c * totalPower g := by
  rw [systemEmissions_def, totalPower_def, Finset.mul_sum]

/-- Nonnegative unit emissions rates and nonnegative generation yield nonnegative system emissions.
-/
theorem systemEmissions_nonneg {E g : J → ℝ} (hE : ∀ j, 0 ≤ E j) (hg : ∀ j, 0 ≤ g j) :
    0 ≤ systemEmissions E g :=
  Finset.sum_nonneg fun j _ ↦ mul_nonneg (hE j) (hg j)

end Aggregates

/-! ### 2. GHGP Average and Residual Emissions Rates -/

section AverageRate

variable {J : Type*} [Fintype J]

/-- The GHGP Average Emissions Rate (`AER`), defined as generation-weighted system emissions
divided by total generation `systemEmissions E g / totalPower g`. -/
@[expose] noncomputable def averageEmissionsRate (E g : J → ℝ) : ℝ :=
  systemEmissions E g / totalPower g

theorem averageEmissionsRate_def (E g : J → ℝ) :
    averageEmissionsRate E g = systemEmissions E g / totalPower g := rfl

/-- When total generation is nonzero, multiplying `averageEmissionsRate E g` by `totalPower g`
recovers `systemEmissions E g`. -/
theorem averageEmissionsRate_mul_totalPower (E : J → ℝ) {g : J → ℝ} (hg : totalPower g ≠ 0) :
    averageEmissionsRate E g * totalPower g = systemEmissions E g :=
  div_mul_cancel₀ (systemEmissions E g) hg

/-- For any nonnegative generation profile `g`, `averageEmissionsRate E g * totalPower g` equals
`systemEmissions E g` unconditionally (including when `totalPower g = 0`). -/
theorem averageEmissionsRate_mul_totalPower_of_nonneg (E : J → ℝ) {g : J → ℝ}
    (hg : ∀ j, 0 ≤ g j) :
    averageEmissionsRate E g * totalPower g = systemEmissions E g := by
  by_cases h0 : totalPower g = 0
  · have hg0 : g = 0 := funext ((totalPower_eq_zero_iff_of_nonneg hg).mp h0)
    subst hg0
    simp
  · exact averageEmissionsRate_mul_totalPower E h0

@[simp, grind =]
theorem averageEmissionsRate_zero_left (g : J → ℝ) : averageEmissionsRate 0 g = 0 := by
  simp [averageEmissionsRate_def]

/-- A grid whose generators all have uniform emissions rate `c` and nonzero total generation has
`averageEmissionsRate` equal to `c`. -/
theorem averageEmissionsRate_const (c : ℝ) {g : J → ℝ} (hg : totalPower g ≠ 0) :
    averageEmissionsRate (fun _ ↦ c) g = c := by
  rw [averageEmissionsRate_def, systemEmissions_const_left, mul_div_cancel_right₀ c hg]

/-- Nonnegative generator emissions rates and nonnegative generation yield a nonnegative
`averageEmissionsRate`. -/
theorem averageEmissionsRate_nonneg {E g : J → ℝ} (hE : ∀ j, 0 ≤ E j) (hg : ∀ j, 0 ≤ g j) :
    0 ≤ averageEmissionsRate E g :=
  div_nonneg (systemEmissions_nonneg hE hg) (totalPower_nonneg hg)

end AverageRate

section ResidualRate

variable {J C : Type*} [Fintype J] [Fintype C]

/-- The GHGP Residual Emissions Rate (`RER`), removing contracted emissions `systemEmissions Ec gc`
and contracted power `totalPower gc` from system-wide totals. -/
@[expose] noncomputable def residualEmissionsRate (E g : J → ℝ) (Ec gc : C → ℝ) : ℝ :=
  (systemEmissions E g - systemEmissions Ec gc) / (totalPower g - totalPower gc)

theorem residualEmissionsRate_def (E g : J → ℝ) (Ec gc : C → ℝ) :
    residualEmissionsRate E g Ec gc =
      (systemEmissions E g - systemEmissions Ec gc) / (totalPower g - totalPower gc) := rfl

/-- When uncontracted generation `totalPower g - totalPower gc` is nonzero, multiplying
`residualEmissionsRate` by uncontracted generation recovers uncontracted emissions. -/
theorem residualEmissionsRate_mul_sub (E : J → ℝ) (Ec : C → ℝ) {g : J → ℝ} {gc : C → ℝ}
    (h : totalPower g ≠ totalPower gc) :
    residualEmissionsRate E g Ec gc * (totalPower g - totalPower gc) =
      systemEmissions E g - systemEmissions Ec gc :=
  div_mul_cancel₀ _ (sub_ne_zero.mpr h)

/-- When contracted generation is strictly positive and strictly less than total grid generation,
the residual mix emissions rate strictly exceeds the average emissions rate if and only if the
contracted portfolio's average emissions rate is strictly below the grid average emissions rate. -/
theorem averageEmissionsRate_lt_residualEmissionsRate_iff (E : J → ℝ) (Ec : C → ℝ)
    {g : J → ℝ} {gc : C → ℝ} (hgc : 0 < totalPower gc) (hlt : totalPower gc < totalPower g) :
    averageEmissionsRate E g < residualEmissionsRate E g Ec gc ↔
      averageEmissionsRate Ec gc < averageEmissionsRate E g := by
  have hg : 0 < totalPower g := lt_trans hgc hlt
  have hsub : 0 < totalPower g - totalPower gc := sub_pos.mpr hlt
  rw [averageEmissionsRate_def, residualEmissionsRate_def, averageEmissionsRate_def,
    div_lt_div_iff₀ hg hsub, div_lt_div_iff₀ hgc hg]
  constructor <;> intro h <;> linarith

/-- When contracted generation is strictly positive and strictly less than total grid generation,
the residual mix emissions rate is strictly below the average emissions rate if and only if the
contracted portfolio's average emissions rate strictly exceeds the grid average emissions rate. -/
theorem residualEmissionsRate_lt_averageEmissionsRate_iff (E : J → ℝ) (Ec : C → ℝ)
    {g : J → ℝ} {gc : C → ℝ} (hgc : 0 < totalPower gc) (hlt : totalPower gc < totalPower g) :
    residualEmissionsRate E g Ec gc < averageEmissionsRate E g ↔
      averageEmissionsRate E g < averageEmissionsRate Ec gc := by
  have hg : 0 < totalPower g := lt_trans hgc hlt
  have hsub : 0 < totalPower g - totalPower gc := sub_pos.mpr hlt
  rw [averageEmissionsRate_def, residualEmissionsRate_def, averageEmissionsRate_def,
    div_lt_div_iff₀ hsub hg, div_lt_div_iff₀ hg hgc]
  constructor <;> intro h <;> linarith

/-- When contracted generation is strictly positive and strictly less than total grid generation,
the residual mix emissions rate is at most the average emissions rate if and only if the
contracted portfolio's average emissions rate is at least the grid average emissions rate. -/
theorem residualEmissionsRate_le_averageEmissionsRate_iff (E : J → ℝ) (Ec : C → ℝ)
    {g : J → ℝ} {gc : C → ℝ} (hgc : 0 < totalPower gc) (hlt : totalPower gc < totalPower g) :
    residualEmissionsRate E g Ec gc ≤ averageEmissionsRate E g ↔
      averageEmissionsRate E g ≤ averageEmissionsRate Ec gc := by
  rw [← not_lt, averageEmissionsRate_lt_residualEmissionsRate_iff E Ec hgc hlt, not_lt]

/-- Removing zero-emissions contracted generation (`Ec = 0`) with `0 < totalPower gc < totalPower g`
from a grid with strictly positive total emissions strictly increases the residual mix rate above
the average emissions rate. -/
theorem averageEmissionsRate_lt_residualEmissionsRate_of_zero_contracted {E g : J → ℝ}
    {gc : C → ℝ} (hgc : 0 < totalPower gc) (hlt : totalPower gc < totalPower g)
    (hE : 0 < systemEmissions E g) :
    averageEmissionsRate E g < residualEmissionsRate E g 0 gc := by
  rw [averageEmissionsRate_lt_residualEmissionsRate_iff E 0 hgc hlt, averageEmissionsRate_zero_left,
    averageEmissionsRate_def]
  exact div_pos hE (lt_trans hgc hlt)

end ResidualRate

section ResidualFinset

variable {J : Type*} [Fintype J]

/-- Subset formulation of the GHGP Residual Emissions Rate for a subset `contracted : Finset J`
of grid generators. -/
@[expose] noncomputable def residualEmissionsRateFinset (E g : J → ℝ)
    (contracted : Finset J) : ℝ :=
  (systemEmissions E g - ∑ c ∈ contracted, E c * g c) /
    (totalPower g - ∑ c ∈ contracted, g c)

theorem residualEmissionsRateFinset_def (E g : J → ℝ) (contracted : Finset J) :
    residualEmissionsRateFinset E g contracted =
      (systemEmissions E g - ∑ c ∈ contracted, E c * g c) /
        (totalPower g - ∑ c ∈ contracted, g c) := rfl

/-- `residualEmissionsRateFinset` agrees with `residualEmissionsRate` indexed by the subtype
`{c : J // c ∈ contracted}`. -/
theorem residualEmissionsRateFinset_eq_residualEmissionsRate (E g : J → ℝ)
    (contracted : Finset J) :
    residualEmissionsRateFinset E g contracted =
      residualEmissionsRate E g (fun c : {c : J // c ∈ contracted} ↦ E c.1)
        (fun c : {c : J // c ∈ contracted} ↦ g c.1) := by
  have h1 : ∑ c : {c : J // c ∈ contracted}, E c.1 * g c.1 = ∑ c ∈ contracted, E c * g c := by
    rw [Finset.univ_eq_attach]
    exact Finset.sum_attach contracted fun c ↦ E c * g c
  have h2 : ∑ c : {c : J // c ∈ contracted}, g c.1 = ∑ c ∈ contracted, g c := by
    rw [Finset.univ_eq_attach]
    exact Finset.sum_attach contracted g
  simp only [residualEmissionsRateFinset_def, residualEmissionsRate_def, systemEmissions_def,
    totalPower_def, h1, h2]

/-- `residualEmissionsRateFinset` equals the average emissions rate over the uncontracted
complement `Finset.univ \ contracted`. -/
theorem residualEmissionsRateFinset_eq_compl_div [DecidableEq J] (E g : J → ℝ)
    (contracted : Finset J) :
    residualEmissionsRateFinset E g contracted =
      (∑ j ∈ Finset.univ \ contracted, E j * g j) /
        (∑ j ∈ Finset.univ \ contracted, g j) := by
  rw [residualEmissionsRateFinset_def, systemEmissions_def, totalPower_def,
    ← Finset.sum_sdiff (Finset.subset_univ contracted),
    ← Finset.sum_sdiff (s₁ := contracted) (f := g) (Finset.subset_univ contracted),
    add_sub_cancel_right, add_sub_cancel_right]

/-- Subset-of-generators order comparison between `averageEmissionsRate` and
`residualEmissionsRateFinset` when `0 < ∑ c ∈ contracted, g c < totalPower g`. -/
theorem averageEmissionsRate_lt_residualEmissionsRateFinset_iff (E : J → ℝ) {g : J → ℝ}
    {contracted : Finset J} (hgc : 0 < ∑ c ∈ contracted, g c)
    (hlt : ∑ c ∈ contracted, g c < totalPower g) :
    averageEmissionsRate E g < residualEmissionsRateFinset E g contracted ↔
      (∑ c ∈ contracted, E c * g c) / (∑ c ∈ contracted, g c) < averageEmissionsRate E g := by
  have h1 : ∑ c : {c : J // c ∈ contracted}, E c.1 * g c.1 = ∑ c ∈ contracted, E c * g c := by
    rw [Finset.univ_eq_attach]
    exact Finset.sum_attach contracted fun c ↦ E c * g c
  have h2 : ∑ c : {c : J // c ∈ contracted}, g c.1 = ∑ c ∈ contracted, g c := by
    rw [Finset.univ_eq_attach]
    exact Finset.sum_attach contracted g
  rw [residualEmissionsRateFinset_eq_residualEmissionsRate,
    averageEmissionsRate_lt_residualEmissionsRate_iff E
      (fun c : {c : J // c ∈ contracted} ↦ E c.1)
      (by simpa only [totalPower_def, h2] using hgc)
      (by simpa only [totalPower_def, h2] using hlt),
    averageEmissionsRate_def, systemEmissions_def, totalPower_def, h1, h2]

end ResidualFinset

/-! ### 3. GHGP Node Carbon Footprints -/

section GHGPFootprints

/-- Location-based carbon footprint `aer * l i` at node `i` under an average emissions rate `aer`
and nodal load profile `l`. -/
@[expose] def locationFootprint {V : Type*} (aer : ℝ) (l : V → ℝ) (i : V) : ℝ :=
  aer * l i

theorem locationFootprint_def {V : Type*} (aer : ℝ) (l : V → ℝ) (i : V) :
    locationFootprint aer l i = aer * l i := rfl

@[simp, grind =]
theorem locationFootprint_zero_left {V : Type*} (l : V → ℝ) (i : V) :
    locationFootprint 0 l i = 0 := by
  simp [locationFootprint_def]

/-- GHGP location-based Scope 2 carbon footprint at node `i`, multiplying `l i` by the grid's
`averageEmissionsRate E g`. -/
@[expose] noncomputable def ghgpLocationFootprint {J V : Type*} [Fintype J] (E g : J → ℝ)
    (l : V → ℝ) (i : V) : ℝ :=
  locationFootprint (averageEmissionsRate E g) l i

theorem ghgpLocationFootprint_def {J V : Type*} [Fintype J] (E g : J → ℝ) (l : V → ℝ) (i : V) :
    ghgpLocationFootprint E g l i = locationFootprint (averageEmissionsRate E g) l i := rfl

/-- Market-based carbon footprint `Ec i * lc i + rer * (l i - lc i)` at node `i` given residual
emissions rate `rer`, contracted emissions rate `Ec`, contracted energy `lc`, and load `l`. -/
@[expose] def marketFootprint {V : Type*} (rer : ℝ) (Ec lc l : V → ℝ) (i : V) : ℝ :=
  Ec i * lc i + rer * (l i - lc i)

theorem marketFootprint_def {V : Type*} (rer : ℝ) (Ec lc l : V → ℝ) (i : V) :
    marketFootprint rer Ec lc l i = Ec i * lc i + rer * (l i - lc i) := rfl

/-- When contracted energy matches total load (`lc = l`), `marketFootprint` reduces to the
contracted footprint `Ec i * l i`. -/
@[simp, grind =]
theorem marketFootprint_full_contract {V : Type*} (rer : ℝ) (Ec l : V → ℝ) (i : V) :
    marketFootprint rer Ec l l i = Ec i * l i := by
  simp [marketFootprint_def]

/-- With zero contracted energy (`lc = 0`), `marketFootprint` applies the residual emissions rate
`rer` to the full load `l i`. -/
@[simp, grind =]
theorem marketFootprint_zero_contract {V : Type*} (rer : ℝ) (Ec l : V → ℝ) (i : V) :
    marketFootprint rer Ec 0 l i = rer * l i := by
  simp [marketFootprint_def]

/-- GHGP market-based Scope 2 carbon footprint at node `i`, evaluating `marketFootprint` at the
grid's `residualEmissionsRate E g EcGen gcGen`. -/
@[expose] noncomputable def ghgpMarketFootprint {J C V : Type*} [Fintype J] [Fintype C]
    (E g : J → ℝ) (EcGen gcGen : C → ℝ) (Ec lc l : V → ℝ) (i : V) : ℝ :=
  marketFootprint (residualEmissionsRate E g EcGen gcGen) Ec lc l i

theorem ghgpMarketFootprint_def {J C V : Type*} [Fintype J] [Fintype C] (E g : J → ℝ)
    (EcGen gcGen : C → ℝ) (Ec lc l : V → ℝ) (i : V) :
    ghgpMarketFootprint E g EcGen gcGen Ec lc l i =
      marketFootprint (residualEmissionsRate E g EcGen gcGen) Ec lc l i := rfl

end GHGPFootprints

/-! ### 4. Carbon Matching: Marginal Emissions Rates and Statement-Discrepancy Analysis -/

section MarginalEmissions

variable {V : Type*} [DecidableEq V]

/-- Finite-difference incremental emissions ratio
`(emissions (update l i (l i + Δ)) - emissions l) / Δ` for a demand perturbation `Δ` at bus `i`. -/
@[expose] noncomputable def marginalEmissionsDiffQuot (emissions : (V → ℝ) → ℝ) (l : V → ℝ)
    (i : V) (Δ : ℝ) : ℝ :=
  (emissions (Function.update l i (l i + Δ)) - emissions l) / Δ

theorem marginalEmissionsDiffQuot_def (emissions : (V → ℝ) → ℝ) (l : V → ℝ) (i : V) (Δ : ℝ) :
    marginalEmissionsDiffQuot emissions l i Δ =
      (emissions (Function.update l i (l i + Δ)) - emissions l) / Δ := rfl

/-- Marginal Emissions Rate (`MER`) at bus `i`, defined as the partial derivative at `δ = 0` of
system-wide emissions with respect to demand at bus `i`. -/
@[expose] noncomputable def marginalEmissionsRate (emissions : (V → ℝ) → ℝ) (l : V → ℝ)
    (i : V) : ℝ :=
  deriv (fun δ : ℝ ↦ emissions (Function.update l i (l i + δ))) 0

theorem marginalEmissionsRate_def (emissions : (V → ℝ) → ℝ) (l : V → ℝ) (i : V) :
    marginalEmissionsRate emissions l i =
      deriv (fun δ : ℝ ↦ emissions (Function.update l i (l i + δ))) 0 := rfl

/-- If system-wide emissions have derivative `m` at `δ = 0` along demand perturbations at bus `i`,
then `marginalEmissionsRate emissions l i = m`. -/
theorem marginalEmissionsRate_eq_of_hasDerivAt {emissions : (V → ℝ) → ℝ} {l : V → ℝ} {i : V}
    {m : ℝ} (h : HasDerivAt (fun δ : ℝ ↦ emissions (Function.update l i (l i + δ))) m 0) :
    marginalEmissionsRate emissions l i = m :=
  h.deriv

/-- As the nonzero demand step `Δ` tends to `0`, `marginalEmissionsDiffQuot emissions l i Δ`
converges to the partial derivative `m` of system-wide emissions at bus `i`. -/
theorem tendsto_marginalEmissionsDiffQuot_of_hasDerivAt {emissions : (V → ℝ) → ℝ} {l : V → ℝ}
    {i : V} {m : ℝ}
    (h : HasDerivAt (fun δ : ℝ ↦ emissions (Function.update l i (l i + δ))) m 0) :
    Filter.Tendsto (marginalEmissionsDiffQuot emissions l i) (nhdsWithin 0 {0}ᶜ) (nhds m) := by
  change Filter.Tendsto (fun t ↦ marginalEmissionsDiffQuot emissions l i t)
    (nhdsWithin 0 {0}ᶜ) (nhds m)
  simpa only [marginalEmissionsDiffQuot_def, zero_add, add_zero, Function.update_eq_self,
    smul_eq_mul, inv_mul_eq_div] using hasDerivAt_iff_tendsto_slope_zero.mp h

end MarginalEmissions

section MarginalEmissionsFinite

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma sum_mul_update_add (α l : V → ℝ) (i : V) (δ : ℝ) :
    ∑ j : V, α j * Function.update l i (l i + δ) j = (∑ j : V, α j * l j) + α i * δ := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase _ (fun j ↦ α j * l j) (Finset.mem_univ i), Function.update_self]
  have hrest : ∑ j ∈ Finset.univ.erase i, α j * Function.update l i (l i + δ) j =
      ∑ j ∈ Finset.univ.erase i, α j * l j :=
    Finset.sum_congr rfl fun j hj ↦ by
      rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
  rw [hrest]
  ring

private lemma totalPower_update_add (l : V → ℝ) (i : V) (δ : ℝ) :
    totalPower (Function.update l i (l i + δ)) = totalPower l + δ := by
  simpa [totalPower_def] using sum_mul_update_add (fun _ ↦ 1) l i δ

/-- For an affine dispatch emissions functional `d ↦ c₀ + ∑ j, α j * d j`, perturbing demand at
bus `i` has exact derivative `α i` at `0`. -/
theorem hasDerivAt_affine_emissions (c₀ : ℝ) (α l : V → ℝ) (i : V) :
    HasDerivAt
      (fun δ : ℝ ↦
        (fun d : V → ℝ ↦ c₀ + ∑ j : V, α j * d j) (Function.update l i (l i + δ)))
      (α i) 0 := by
  have heq : (fun δ : ℝ ↦ c₀ + ∑ j : V, α j * Function.update l i (l i + δ) j) =
      fun δ : ℝ ↦ (c₀ + ∑ j : V, α j * l j) + α i * δ := by
    ext δ
    rw [sum_mul_update_add, add_assoc]
  rw [heq]
  simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (α i)).const_add (c₀ + ∑ j : V, α j * l j)

/-- The `marginalEmissionsRate` of an affine emissions functional `d ↦ c₀ + ∑ j, α j * d j` at
bus `i` equals the nodal sensitivity coefficient `α i`. -/
theorem marginalEmissionsRate_affine (c₀ : ℝ) (α l : V → ℝ) (i : V) :
    marginalEmissionsRate (fun d : V → ℝ ↦ c₀ + ∑ j : V, α j * d j) l i = α i :=
  marginalEmissionsRate_eq_of_hasDerivAt (hasDerivAt_affine_emissions c₀ α l i)

/-- Literal partial derivative `∂/∂l_i (Emissions / Demand)` of the ratio of system-wide emissions
to total demand with respect to demand at bus `i`. -/
@[expose] noncomputable def quotientEmissionsDeriv (emissions : (V → ℝ) → ℝ) (l : V → ℝ)
    (i : V) : ℝ :=
  deriv
    (fun δ : ℝ ↦
      emissions (Function.update l i (l i + δ)) /
        totalPower (Function.update l i (l i + δ)))
    0

theorem quotientEmissionsDeriv_def (emissions : (V → ℝ) → ℝ) (l : V → ℝ) (i : V) :
    quotientEmissionsDeriv emissions l i =
      deriv
        (fun δ : ℝ ↦
          emissions (Function.update l i (l i + δ)) /
            totalPower (Function.update l i (l i + δ)))
        0 := rfl

/-- Quotient-rule evaluation of `quotientEmissionsDeriv`: when `emissions` has nodal partial
derivative `m` at `l` and `totalPower l ≠ 0`, `quotientEmissionsDeriv emissions l i` equals
`(m * totalPower l - emissions l) / totalPower l ^ 2`. -/
theorem quotientEmissionsDeriv_eq_of_hasDerivAt {emissions : (V → ℝ) → ℝ} {l : V → ℝ} {i : V}
    {m : ℝ} (h : HasDerivAt (fun δ : ℝ ↦ emissions (Function.update l i (l i + δ))) m 0)
    (hl : totalPower l ≠ 0) :
    quotientEmissionsDeriv emissions l i = (m * totalPower l - emissions l) / totalPower l ^ 2 := by
  have hden : HasDerivAt (fun δ : ℝ ↦ totalPower (Function.update l i (l i + δ))) 1 0 := by
    rw [show (fun δ : ℝ ↦ totalPower (Function.update l i (l i + δ))) =
        fun δ : ℝ ↦ totalPower l + δ from funext (totalPower_update_add l i)]
    simpa using (hasDerivAt_id (0 : ℝ)).const_add (totalPower l)
  have hl0 : totalPower (Function.update l i (l i + 0)) ≠ 0 := by
    simpa [add_zero, Function.update_eq_self] using hl
  have hdiv := h.div hden hl0
  simp only [add_zero, Function.update_eq_self, mul_one] at hdiv
  exact hdiv.deriv

/-- For proportional system emissions `d ↦ E₀ * totalPower d` with nonzero intensity `E₀ ≠ 0` and
nonzero total demand `totalPower l ≠ 0`, `marginalEmissionsRate` equals `E₀` whereas
`quotientEmissionsDeriv` vanishes, witnessing their inequality at every bus `i`. -/
theorem erratum1_quotientEmissionsDeriv_linear_ne {E₀ : ℝ} (hE₀ : E₀ ≠ 0) {l : V → ℝ}
    (hL : totalPower l ≠ 0) (i : V) :
    let emissions : (V → ℝ) → ℝ := fun d ↦ E₀ * totalPower d
    marginalEmissionsRate emissions l i = E₀ ∧
      quotientEmissionsDeriv emissions l i = 0 ∧
      quotientEmissionsDeriv emissions l i ≠ marginalEmissionsRate emissions l i := by
  intro emissions
  have hem : emissions = fun d : V → ℝ ↦ 0 + ∑ j : V, E₀ * d j := by
    ext d
    simp [emissions, totalPower_def, Finset.mul_sum]
  have hderiv : HasDerivAt (fun δ : ℝ ↦ emissions (Function.update l i (l i + δ))) E₀ 0 := by
    rw [hem]
    exact hasDerivAt_affine_emissions 0 (fun _ ↦ E₀) l i
  have hmer : marginalEmissionsRate emissions l i = E₀ :=
    marginalEmissionsRate_eq_of_hasDerivAt hderiv
  have hquot : quotientEmissionsDeriv emissions l i = 0 := by
    rw [quotientEmissionsDeriv_eq_of_hasDerivAt hderiv hL]
    simp [emissions]
  exact ⟨hmer, hquot, by rw [hquot, hmer]; exact hE₀.symm⟩

end MarginalEmissionsFinite

/-- Concrete single-bus counterexample (`Fin 1`) with strictly positive unit emissions rate
`E₀ = 1` and strictly positive demand `l = ![10]`: `marginalEmissionsRate` is `1` while
`quotientEmissionsDeriv` is `0`. -/
theorem erratum1_singleBus_counterexample :
    let E₀ : ℝ := 1
    let l : Fin 1 → ℝ := ![10]
    let emissions : (Fin 1 → ℝ) → ℝ := fun d ↦ E₀ * totalPower d
    0 < E₀ ∧ (∀ i : Fin 1, 0 < l i) ∧ 0 < totalPower l ∧
      marginalEmissionsRate emissions l 0 = 1 ∧
      quotientEmissionsDeriv emissions l 0 = 0 ∧
      quotientEmissionsDeriv emissions l 0 ≠ marginalEmissionsRate emissions l 0 := by
  intro E₀ l emissions
  have hl_pos : ∀ i : Fin 1, 0 < l i := fun i ↦ by fin_cases i; norm_num [l]
  have htot : totalPower l = 10 := by simp [totalPower_def, l]
  have htot_pos : 0 < totalPower l := by linarith
  have herr := erratum1_quotientEmissionsDeriv_linear_ne (E₀ := E₀) (by norm_num [E₀])
    (ne_of_gt htot_pos) (0 : Fin 1)
  exact ⟨by norm_num [E₀], hl_pos, htot_pos, herr.1, herr.2.1, herr.2.2⟩

/-! ### 5. Component and System-Wide MER Footprints and Nodal Power Conservation -/

section MerFootprints

/-- Nodal load carbon footprint `mer i * l i` at bus `i` under marginal emissions rates `mer` and
load profile `l`. -/
@[expose] def merLoadFootprint {V : Type*} (mer l : V → ℝ) (i : V) : ℝ :=
  mer i * l i

theorem merLoadFootprint_def {V : Type*} (mer l : V → ℝ) (i : V) :
    merLoadFootprint mer l i = mer i * l i := rfl

/-- System-wide load carbon footprint `∑ i, merLoadFootprint mer l i` under `MER` accounting. -/
@[expose] def totalLoadFootprint {V : Type*} [Fintype V] (mer l : V → ℝ) : ℝ :=
  ∑ i : V, merLoadFootprint mer l i

theorem totalLoadFootprint_def {V : Type*} [Fintype V] (mer l : V → ℝ) :
    totalLoadFootprint mer l = ∑ i : V, merLoadFootprint mer l i := rfl

/-- Nodal generation carbon footprint `(E i - mer i) * g i` at bus `i` for generator emissions rate
`E i`, marginal emissions rate `mer i`, and generation `g i`. -/
@[expose] def merGenFootprint {V : Type*} (E mer g : V → ℝ) (i : V) : ℝ :=
  (E i - mer i) * g i

theorem merGenFootprint_def {V : Type*} (E mer g : V → ℝ) (i : V) :
    merGenFootprint E mer g i = (E i - mer i) * g i := rfl

/-- System-wide generation carbon footprint `∑ i, merGenFootprint E mer g i` under `MER`
accounting. -/
@[expose] def totalGenFootprint {V : Type*} [Fintype V] (E mer g : V → ℝ) : ℝ :=
  ∑ i : V, merGenFootprint E mer g i

theorem totalGenFootprint_def {V : Type*} [Fintype V] (E mer g : V → ℝ) :
    totalGenFootprint E mer g = ∑ i : V, merGenFootprint E mer g i := rfl

/-- Carbon footprint `(mer (fromNode e) - mer (toNode e)) * t e` of directed transmission line `e`
carrying power `t e` from source bus `fromNode e` to sink bus `toNode e`. -/
@[expose] def merLineFootprint {V E_line : Type*} (fromNode toNode : E_line → V) (mer : V → ℝ)
    (t : E_line → ℝ) (e : E_line) : ℝ :=
  (mer (fromNode e) - mer (toNode e)) * t e

theorem merLineFootprint_def {V E_line : Type*} (fromNode toNode : E_line → V) (mer : V → ℝ)
    (t : E_line → ℝ) (e : E_line) :
    merLineFootprint fromNode toNode mer t e = (mer (fromNode e) - mer (toNode e)) * t e := rfl

/-- Reversing the orientation of line `e` while negating its directed flow `t` leaves
`merLineFootprint` unchanged. -/
theorem merLineFootprint_swap {V E_line : Type*} (fromNode toNode : E_line → V) (mer : V → ℝ)
    (t : E_line → ℝ) (e : E_line) :
    merLineFootprint toNode fromNode mer (-t) e = merLineFootprint fromNode toNode mer t e := by
  simp only [merLineFootprint_def, Pi.neg_apply]
  ring

/-- System-wide transmission carbon footprint `∑ e, merLineFootprint fromNode toNode mer t e`. -/
@[expose] def totalTransFootprint {V E_line : Type*} [Fintype E_line]
    (fromNode toNode : E_line → V) (mer : V → ℝ) (t : E_line → ℝ) : ℝ :=
  ∑ e : E_line, merLineFootprint fromNode toNode mer t e

theorem totalTransFootprint_def {V E_line : Type*} [Fintype E_line] (fromNode toNode : E_line → V)
    (mer : V → ℝ) (t : E_line → ℝ) :
    totalTransFootprint fromNode toNode mer t =
      ∑ e : E_line, merLineFootprint fromNode toNode mer t e := rfl

/-- Reversing all edge orientations while negating the directed flow vector leaves
`totalTransFootprint` unchanged. -/
theorem totalTransFootprint_swap {V E_line : Type*} [Fintype E_line]
    (fromNode toNode : E_line → V) (mer : V → ℝ) (t : E_line → ℝ) :
    totalTransFootprint toNode fromNode mer (-t) = totalTransFootprint fromNode toNode mer t := by
  simp only [totalTransFootprint_def, merLineFootprint_swap]

/-- Combined system-wide `MER` carbon footprint across loads, generators, and transmission lines.
-/
@[expose] def totalMerFootprint {V E_line : Type*} [Fintype V] [Fintype E_line]
    (fromNode toNode : E_line → V) (E mer g l : V → ℝ) (t : E_line → ℝ) : ℝ :=
  totalLoadFootprint mer l + totalGenFootprint E mer g + totalTransFootprint fromNode toNode mer t

theorem totalMerFootprint_def {V E_line : Type*} [Fintype V] [Fintype E_line]
    (fromNode toNode : E_line → V) (E mer g l : V → ℝ) (t : E_line → ℝ) :
    totalMerFootprint fromNode toNode E mer g l t =
      totalLoadFootprint mer l + totalGenFootprint E mer g +
        totalTransFootprint fromNode toNode mer t := rfl

/-- Net transmitted power arriving at bus `i` along directed edges `(fromNode, toNode)`, defined
via the directed vertex--edge incidence matrix `(A *ᵥ t) i` (positive when bus `i` is a net
receiver of transmitted power). -/
@[expose] def netTransmissionIn {V E_line : Type*} [DecidableEq V] [Fintype E_line]
    (fromNode toNode : E_line → V) (t : E_line → ℝ) (i : V) : ℝ :=
  (Matrix.mulVec (ElectricalNetwork.directedIncidenceMatrix fromNode toNode) t) i

theorem netTransmissionIn_def {V E_line : Type*} [DecidableEq V] [Fintype E_line]
    (fromNode toNode : E_line → V) (t : E_line → ℝ) (i : V) :
    netTransmissionIn fromNode toNode t i =
      (Matrix.mulVec (ElectricalNetwork.directedIncidenceMatrix fromNode toNode) t) i := rfl

/-- Nodal Kirchhoff power conservation: at every bus `i`, net incoming transmission plus local
generation minus local load vanishes (`netTransmissionIn fromNode toNode t i + g i - l i = 0`). -/
@[expose] def IsNodalPowerBalanced {V E_line : Type*} [DecidableEq V] [Fintype E_line]
    (fromNode toNode : E_line → V) (t : E_line → ℝ) (g l : V → ℝ) : Prop :=
  ∀ i : V, netTransmissionIn fromNode toNode t i + g i - l i = 0

theorem isNodalPowerBalanced_def {V E_line : Type*} [DecidableEq V] [Fintype E_line]
    (fromNode toNode : E_line → V) (t : E_line → ℝ) (g l : V → ℝ) :
    IsNodalPowerBalanced fromNode toNode t g l =
      ∀ i : V, netTransmissionIn fromNode toNode t i + g i - l i = 0 := rfl

@[simp, grind =]
theorem isNodalPowerBalanced_iff {V E_line : Type*} [DecidableEq V] [Fintype E_line]
    (fromNode toNode : E_line → V) (t : E_line → ℝ) (g l : V → ℝ) :
    IsNodalPowerBalanced fromNode toNode t g l ↔
      ∀ i : V, netTransmissionIn fromNode toNode t i + g i - l i = 0 := Iff.rfl

end MerFootprints

end Papers.arxiv_2511_19666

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

public import Papers.arxiv_2511_19666.Defs

/-!
# System-Wide Carbon Balance Under GHGP and Marginal-Emissions Accounting

System-level carbon balance theorems and naive-`AER` double-counting characterizations for
Greenhouse Gas Protocol (GHGP) Scope 2 location-based and market-based accounting as well as
marginal-emissions (`MER`) carbon matching across loads, generators, and transmission lines on
finite electric power grids, formalizing Section 4.1 of `arXiv:2511.19666v1` under standard Lean
axioms.

## Main declarations

- `Papers.arxiv_2511_19666.sum_locationFootprint`,
  `Papers.arxiv_2511_19666.sum_ghgpLocationFootprint_eq_aer_mul_totalLoad`,
  `Papers.arxiv_2511_19666.ghgp_location_system_balance`,
  `Papers.arxiv_2511_19666.ghgp_location_system_balance_of_nonneg`: GHGP location-based footprint
  summation and exact system-wide Scope 1 emissions balance under total power balance.
- `Papers.arxiv_2511_19666.sum_marketFootprint`,
  `Papers.arxiv_2511_19666.ghgp_market_system_balance`,
  `Papers.arxiv_2511_19666.ghgp_market_system_balance_finset`: GHGP market-based footprint
  summation and system-wide emissions balance under residual-mix accounting (both general-index and
  generator subset formulations).
- `Papers.arxiv_2511_19666.ghgp_market_naive_aer_diff`,
  `Papers.arxiv_2511_19666.ghgp_market_naive_aer_eq_iff`,
  `Papers.arxiv_2511_19666.ghgp_market_naive_aer_lt_systemEmissions`,
  `Papers.arxiv_2511_19666.ghgp_market_naive_aer_lt_systemEmissions_finset`,
  `Papers.arxiv_2511_19666.ghgp_market_naive_aer_lt_of_zero_contracted`: exact discrepancy
  formula, balance characterization, and strict under-allocation (double counting) when `AER` is
  substituted in place of `RER` in GHGP market-based accounting.
- `Papers.arxiv_2511_19666.totalLoadFootprint_const`,
  `Papers.arxiv_2511_19666.totalGenFootprint_const`,
  `Papers.arxiv_2511_19666.totalTransFootprint_const`,
  `Papers.arxiv_2511_19666.mer_constant_decomp`,
  `Papers.arxiv_2511_19666.mer_constant_system_balance`,
  `Papers.arxiv_2511_19666.mer_constant_system_balance_sum`,
  `Papers.arxiv_2511_19666.totalGenFootprint_const_eq_aer_sub`,
  `Papers.arxiv_2511_19666.mer_constant_eq_aer_form`,
  `Papers.arxiv_2511_19666.mer_gt_aer_load_exceeds_systemEmissions`,
  `Papers.arxiv_2511_19666.mer_gt_aer_gen_footprint_neg`,
  `Papers.arxiv_2511_19666.mer_eq_aer_footprints`: spatially uniform `MER` component
  decompositions, system balance, `AER` reformulation, credit/debt sign implications when
  `AER < MER`, and coincidence when `MER = AER`.
- `Papers.arxiv_2511_19666.sum_netTransmissionIn_eq_zero`,
  `Papers.arxiv_2511_19666.IsNodalPowerBalanced.load_eq`,
  `Papers.arxiv_2511_19666.IsNodalPowerBalanced.totalPower_load_eq_gen`,
  `Papers.arxiv_2511_19666.IsNodalPowerBalanced.totalLoadFootprint_eq`,
  `Papers.arxiv_2511_19666.sum_netTransmissionIn_mul_mer_eq`,
  `Papers.arxiv_2511_19666.sum_netTransmissionIn_mul_mer_add_totalTransFootprint`,
  `Papers.arxiv_2511_19666.mer_varying_system_balance`,
  `Papers.arxiv_2511_19666.mer_varying_system_balance_sum`,
  `Papers.arxiv_2511_19666.mer_gt_aer_of_marginalEmissionsRate_const`: incidence-matrix flow
  conservation, discrete divergence pairing across directed lines, cancellation between nodal
  net-import footprints and line footprints, unconditional bus-varying `MER` system carbon
  balance under nodal Kirchhoff power conservation, and spatially uniform `marginalEmissionsRate`
  bridge when `AER < MER`.
- `Papers.arxiv_2511_19666.ghgp_market_naive_aer_witness`,
  `Papers.arxiv_2511_19666.mer_gt_aer_uniform_witness`: concrete non-degenerate two-bus grid
  witnesses for GHGP market-based balance / naive-`AER` double counting and spatially uniform
  `MER > AER` carbon-credit / load-debt implications.

## Source correspondence

Compiled `main.tex` (`arXiv:2511.19666v1`):
- `\label{sec:sysbalance}`, `\label{eqn:carbon_footprint_aer_proof}` (Section 4.1.1):
  `Papers.arxiv_2511_19666.sum_locationFootprint`,
  `Papers.arxiv_2511_19666.sum_ghgpLocationFootprint_eq_aer_mul_totalLoad`,
  `Papers.arxiv_2511_19666.ghgp_location_system_balance`,
  `Papers.arxiv_2511_19666.ghgp_location_system_balance_of_nonneg`.
- `\label{eqn:aer_cf_market}` and naive-`AER` double-counting analysis (Section 4.1.1):
  `Papers.arxiv_2511_19666.sum_marketFootprint`,
  `Papers.arxiv_2511_19666.ghgp_market_system_balance`,
  `Papers.arxiv_2511_19666.ghgp_market_system_balance_finset`,
  `Papers.arxiv_2511_19666.ghgp_market_naive_aer_diff`,
  `Papers.arxiv_2511_19666.ghgp_market_naive_aer_eq_iff`,
  `Papers.arxiv_2511_19666.ghgp_market_naive_aer_lt_systemEmissions`,
  `Papers.arxiv_2511_19666.ghgp_market_naive_aer_lt_systemEmissions_finset`,
  `Papers.arxiv_2511_19666.ghgp_market_naive_aer_lt_of_zero_contracted`.
- `\label{sec:mer_cf}`, and spatially uniform `MER` vs. `AER`
  comparison (Section 4.1.2):
  `Papers.arxiv_2511_19666.totalLoadFootprint_const`,
  `Papers.arxiv_2511_19666.totalGenFootprint_const`,
  `Papers.arxiv_2511_19666.totalTransFootprint_const`,
  `Papers.arxiv_2511_19666.mer_constant_decomp`,
  `Papers.arxiv_2511_19666.mer_constant_system_balance`,
  `Papers.arxiv_2511_19666.mer_constant_system_balance_sum`,
  `Papers.arxiv_2511_19666.totalGenFootprint_const_eq_aer_sub`,
  `Papers.arxiv_2511_19666.mer_constant_eq_aer_form`,
  `Papers.arxiv_2511_19666.mer_gt_aer_load_exceeds_systemEmissions`,
  `Papers.arxiv_2511_19666.mer_gt_aer_gen_footprint_neg`,
  `Papers.arxiv_2511_19666.mer_eq_aer_footprints`.
- `\label{eqn:summed_footprints}`,
  `\label{eqn:mer_proof_node_level}` (Section 4.1.2):
  `Papers.arxiv_2511_19666.sum_netTransmissionIn_eq_zero`,
  `Papers.arxiv_2511_19666.IsNodalPowerBalanced.load_eq`,
  `Papers.arxiv_2511_19666.IsNodalPowerBalanced.totalPower_load_eq_gen`,
  `Papers.arxiv_2511_19666.IsNodalPowerBalanced.totalLoadFootprint_eq`,
  `Papers.arxiv_2511_19666.sum_netTransmissionIn_mul_mer_eq`,
  `Papers.arxiv_2511_19666.sum_netTransmissionIn_mul_mer_add_totalTransFootprint`,
  `Papers.arxiv_2511_19666.mer_varying_system_balance`,
  `Papers.arxiv_2511_19666.mer_varying_system_balance_sum`,
  `Papers.arxiv_2511_19666.mer_gt_aer_of_marginalEmissionsRate_const`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2511_19666

/-! ### 1. GHGP Location-Based System Balance -/

section GHGPLocation

/-- Summing `locationFootprint aer l` across all buses multiplies `aer` by `totalPower l`. -/
theorem sum_locationFootprint {V : Type*} [Fintype V] (aer : ℝ) (l : V → ℝ) :
    ∑ i : V, locationFootprint aer l i = aer * totalPower l := by
  simp only [locationFootprint_def, totalPower_def, Finset.mul_sum]

variable {J V : Type*} [Fintype J] [Fintype V]

/-- Total GHGP location-based load footprint equals `averageEmissionsRate E g * totalPower l`. -/
theorem sum_ghgpLocationFootprint_eq_aer_mul_totalLoad (E g : J → ℝ) (l : V → ℝ) :
    ∑ i : V, ghgpLocationFootprint E g l i = averageEmissionsRate E g * totalPower l := by
  simp only [ghgpLocationFootprint_def, sum_locationFootprint]

/-- GHGP location-based system balance: when total load equals total generation and total
generation is nonzero, nodal GHGP location-based footprints sum to `systemEmissions E g`. -/
theorem ghgp_location_system_balance (E : J → ℝ) {g : J → ℝ} {l : V → ℝ}
    (hbal : totalPower l = totalPower g) (hG : totalPower g ≠ 0) :
    ∑ i : V, ghgpLocationFootprint E g l i = systemEmissions E g := by
  rw [sum_ghgpLocationFootprint_eq_aer_mul_totalLoad, hbal,
    averageEmissionsRate_mul_totalPower E hG]

/-- For componentwise nonnegative generation `g`, GHGP location-based nodal footprints sum to
`systemEmissions E g` whenever `totalPower l = totalPower g`, including when `totalPower g = 0`. -/
theorem ghgp_location_system_balance_of_nonneg (E : J → ℝ) {g : J → ℝ} {l : V → ℝ}
    (hbal : totalPower l = totalPower g) (hg : ∀ j, 0 ≤ g j) :
    ∑ i : V, ghgpLocationFootprint E g l i = systemEmissions E g := by
  rw [sum_ghgpLocationFootprint_eq_aer_mul_totalLoad, hbal,
    averageEmissionsRate_mul_totalPower_of_nonneg E hg]

end GHGPLocation

/-! ### 2. GHGP Market-Based System Balance and Naive-AER Double Counting -/

section GHGPMarket

/-- Summing `marketFootprint rer Ec lc l` across all buses yields contracted load emissions plus
`rer` applied to aggregate uncontracted load `totalPower l - totalPower lc`. -/
theorem sum_marketFootprint {V : Type*} [Fintype V] (rer : ℝ) (Ec lc l : V → ℝ) :
    ∑ i : V, marketFootprint rer Ec lc l i =
      systemEmissions Ec lc + rer * (totalPower l - totalPower lc) := by
  simp only [marketFootprint_def, Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_sub_distrib, systemEmissions_def, totalPower_def]

/-- Subset-of-generators GHGP market-based system balance: when total load matches total generation,
contracted load power and emissions match a subset `contracted : Finset J` of generators, and
uncontracted generation is nonzero, market-based footprints evaluated at
`residualEmissionsRateFinset E g contracted` sum to `systemEmissions E g`. -/
theorem ghgp_market_system_balance_finset {J V : Type*} [Fintype J] [Fintype V]
    (E : J → ℝ) {g : J → ℝ} {contracted : Finset J} {Ec lc l : V → ℝ}
    (hbal : totalPower l = totalPower g)
    (hcap : totalPower lc = ∑ c ∈ contracted, g c)
    (hem : systemEmissions Ec lc = ∑ c ∈ contracted, E c * g c)
    (hres : totalPower g ≠ ∑ c ∈ contracted, g c) :
    ∑ i : V, marketFootprint (residualEmissionsRateFinset E g contracted) Ec lc l i =
      systemEmissions E g := by
  rw [sum_marketFootprint, residualEmissionsRateFinset_def, hbal, hcap, hem,
    div_mul_cancel₀ _ (sub_ne_zero.mpr hres)]
  ring

variable {J C V : Type*} [Fintype J] [Fintype C] [Fintype V]

/-- GHGP market-based system balance: when total load equals total generation, contracted load
power and emissions match contracted generation `(EcGen, gcGen)`, and uncontracted generation is
nonzero (`totalPower g ≠ totalPower gcGen`), nodal GHGP market-based footprints sum to
`systemEmissions E g`. -/
theorem ghgp_market_system_balance (E : J → ℝ) {g : J → ℝ} {EcGen gcGen : C → ℝ}
    {Ec lc l : V → ℝ} (hbal : totalPower l = totalPower g)
    (hcap : totalPower lc = totalPower gcGen)
    (hem : systemEmissions Ec lc = systemEmissions EcGen gcGen)
    (hres : totalPower g ≠ totalPower gcGen) :
    ∑ i : V, ghgpMarketFootprint E g EcGen gcGen Ec lc l i = systemEmissions E g := by
  simp only [ghgpMarketFootprint_def]
  rw [sum_marketFootprint, hbal, hcap, hem, residualEmissionsRate_mul_sub E EcGen hres]
  ring

/-- Replacing `RER` by `averageEmissionsRate E g` in GHGP market-based accounting shifts total
allocated load emissions from `systemEmissions E g` by
`-(averageEmissionsRate E g * totalPower gcGen - systemEmissions EcGen gcGen)`. -/
theorem ghgp_market_naive_aer_diff (E : J → ℝ) {g : J → ℝ} {EcGen gcGen : C → ℝ}
    {Ec lc l : V → ℝ} (hbal : totalPower l = totalPower g)
    (hcap : totalPower lc = totalPower gcGen)
    (hem : systemEmissions Ec lc = systemEmissions EcGen gcGen)
    (hG : totalPower g ≠ 0) :
    (∑ i : V, marketFootprint (averageEmissionsRate E g) Ec lc l i) =
      systemEmissions E g -
        (averageEmissionsRate E g * totalPower gcGen - systemEmissions EcGen gcGen) := by
  rw [sum_marketFootprint, hbal, hcap, hem, mul_sub, averageEmissionsRate_mul_totalPower E hG]
  ring

/-- Under power and contract balance with `totalPower g ≠ 0`, substituting
`averageEmissionsRate E g` in place of `RER` balances system emissions if and only if contracted
generation emissions equal `averageEmissionsRate E g * totalPower gcGen`. -/
theorem ghgp_market_naive_aer_eq_iff (E : J → ℝ) {g : J → ℝ} {EcGen gcGen : C → ℝ}
    {Ec lc l : V → ℝ} (hbal : totalPower l = totalPower g)
    (hcap : totalPower lc = totalPower gcGen)
    (hem : systemEmissions Ec lc = systemEmissions EcGen gcGen)
    (hG : totalPower g ≠ 0) :
    (∑ i : V, marketFootprint (averageEmissionsRate E g) Ec lc l i) = systemEmissions E g ↔
      systemEmissions EcGen gcGen = averageEmissionsRate E g * totalPower gcGen := by
  rw [ghgp_market_naive_aer_diff E hbal hcap hem hG]
  constructor <;> intro h <;> linarith

/-- Naive-`AER` double counting: when `0 < totalPower g`, `0 < totalPower gcGen`, and contracted
generation has a strictly lower average emissions rate than the grid (`AER`), using `AER` in place
of `RER` strictly under-allocates system-wide emissions. -/
theorem ghgp_market_naive_aer_lt_systemEmissions {E g : J → ℝ} {EcGen gcGen : C → ℝ}
    {Ec lc l : V → ℝ} (hbal : totalPower l = totalPower g)
    (hcap : totalPower lc = totalPower gcGen)
    (hem : systemEmissions Ec lc = systemEmissions EcGen gcGen)
    (hG : 0 < totalPower g) (hgc : 0 < totalPower gcGen)
    (hclean : averageEmissionsRate EcGen gcGen < averageEmissionsRate E g) :
    (∑ i : V, marketFootprint (averageEmissionsRate E g) Ec lc l i) < systemEmissions E g := by
  have hlt : systemEmissions EcGen gcGen < averageEmissionsRate E g * totalPower gcGen := by
    rwa [averageEmissionsRate_def, div_lt_iff₀ hgc] at hclean
  rw [ghgp_market_naive_aer_diff E hbal hcap hem (ne_of_gt hG)]
  linarith

/-- Subset-of-generators naive-`AER` double counting: when `0 < totalPower g`,
`0 < ∑ c ∈ contracted, g c`, and the contracted generator subset `contracted : Finset J` has a
strictly lower average emissions rate than the grid (`AER`), substituting `AER` in place of `RER`
strictly under-allocates system-wide emissions. -/
theorem ghgp_market_naive_aer_lt_systemEmissions_finset {E g : J → ℝ}
    {contracted : Finset J} {Ec lc l : V → ℝ}
    (hbal : totalPower l = totalPower g)
    (hcap : totalPower lc = ∑ c ∈ contracted, g c)
    (hem : systemEmissions Ec lc = ∑ c ∈ contracted, E c * g c)
    (hG : 0 < totalPower g)
    (hgc : 0 < ∑ c ∈ contracted, g c)
    (hclean : (∑ c ∈ contracted, E c * g c) / (∑ c ∈ contracted, g c) <
      averageEmissionsRate E g) :
    (∑ i : V, marketFootprint (averageEmissionsRate E g) Ec lc l i) < systemEmissions E g := by
  have h1 : systemEmissions (fun c : {c : J // c ∈ contracted} ↦ E c.1)
      (fun c : {c : J // c ∈ contracted} ↦ g c.1) = ∑ c ∈ contracted, E c * g c := by
    rw [systemEmissions_def, Finset.univ_eq_attach]
    exact Finset.sum_attach contracted fun c ↦ E c * g c
  have h2 : totalPower (fun c : {c : J // c ∈ contracted} ↦ g c.1) =
      ∑ c ∈ contracted, g c := by
    rw [totalPower_def, Finset.univ_eq_attach]
    exact Finset.sum_attach contracted g
  refine ghgp_market_naive_aer_lt_systemEmissions
    (EcGen := fun c : {c : J // c ∈ contracted} ↦ E c.1)
    (gcGen := fun c : {c : J // c ∈ contracted} ↦ g c.1)
    hbal (hcap.trans h2.symm) (hem.trans h1.symm) hG (by rwa [h2]) ?_
  rwa [averageEmissionsRate_def, h1, h2]

/-- When zero-emissions generation (`EcGen = 0`) is contracted in strictly positive quantity on a
grid with strictly positive total generation and strictly positive total emissions, substituting
`AER` in place of `RER` yields a total market footprint strictly smaller than `systemEmissions E g`.
-/
theorem ghgp_market_naive_aer_lt_of_zero_contracted {E g : J → ℝ} {gcGen : C → ℝ}
    {Ec lc l : V → ℝ} (hbal : totalPower l = totalPower g)
    (hcap : totalPower lc = totalPower gcGen)
    (hem : systemEmissions Ec lc = 0)
    (hG : 0 < totalPower g) (hgc : 0 < totalPower gcGen) (hE : 0 < systemEmissions E g) :
    (∑ i : V, marketFootprint (averageEmissionsRate E g) Ec lc l i) < systemEmissions E g := by
  refine ghgp_market_naive_aer_lt_systemEmissions (EcGen := 0) hbal hcap ?_ hG hgc ?_
  · simp [hem]
  · rw [averageEmissionsRate_zero_left, averageEmissionsRate_def]
    exact div_pos hE hG

end GHGPMarket

/-! ### 3. Carbon Matching System Balance: Spatially Uniform MER -/

section MerUniform

/-- Under a spatially uniform marginal emissions rate `mer`, `totalLoadFootprint` simplifies to
`mer * totalPower l`. -/
@[simp]
theorem totalLoadFootprint_const {V : Type*} [Fintype V] (mer : ℝ) (l : V → ℝ) :
    totalLoadFootprint (fun _ : V ↦ mer) l = mer * totalPower l := by
  simp only [totalLoadFootprint_def, merLoadFootprint_def, totalPower_def, Finset.mul_sum]

/-- Under a spatially uniform marginal emissions rate `mer`, `totalGenFootprint` simplifies to
`-mer * totalPower g + systemEmissions E g`. -/
theorem totalGenFootprint_const {V : Type*} [Fintype V] (E : V → ℝ) (mer : ℝ) (g : V → ℝ) :
    totalGenFootprint E (fun _ : V ↦ mer) g = -mer * totalPower g + systemEmissions E g := by
  simp only [totalGenFootprint_def, merGenFootprint_def, sub_mul, Finset.sum_sub_distrib,
    ← Finset.mul_sum, systemEmissions_def, totalPower_def]
  ring

/-- Under a spatially uniform marginal emissions rate `mer`, every line has zero `MER` difference
between endpoints and `totalTransFootprint` vanishes. -/
@[simp]
theorem totalTransFootprint_const {V E_line : Type*} [Fintype E_line]
    (fromNode toNode : E_line → V) (mer : ℝ) (t : E_line → ℝ) :
    totalTransFootprint fromNode toNode (fun _ : V ↦ mer) t = 0 := by
  simp [totalTransFootprint_def, merLineFootprint_def]

/-- Spatially uniform `MER` decomposition of `totalMerFootprint` into
`mer * totalPower l - mer * totalPower g + systemEmissions E g`. -/
theorem mer_constant_decomp {V E_line : Type*} [Fintype V] [Fintype E_line]
    (fromNode toNode : E_line → V) (E : V → ℝ) (mer : ℝ) (g l : V → ℝ) (t : E_line → ℝ) :
    totalMerFootprint fromNode toNode E (fun _ : V ↦ mer) g l t =
      mer * totalPower l - mer * totalPower g + systemEmissions E g := by
  rw [totalMerFootprint_def, totalLoadFootprint_const, totalGenFootprint_const,
    totalTransFootprint_const]
  ring

/-- Under a spatially uniform `MER` and aggregate power balance `totalPower l = totalPower g`,
`totalMerFootprint` equals `systemEmissions E g`. -/
theorem mer_constant_system_balance {V E_line : Type*} [Fintype V] [Fintype E_line]
    (fromNode toNode : E_line → V) (E : V → ℝ) (mer : ℝ) {g l : V → ℝ} (t : E_line → ℝ)
    (hbal : totalPower l = totalPower g) :
    totalMerFootprint fromNode toNode E (fun _ : V ↦ mer) g l t = systemEmissions E g := by
  rw [mer_constant_decomp, hbal]
  ring

/-- Under a spatially uniform `MER` and aggregate power balance `totalPower l = totalPower g`,
load and generation `MER` footprints alone sum to `systemEmissions E g`. -/
theorem mer_constant_system_balance_sum {V : Type*} [Fintype V] (E : V → ℝ) (mer : ℝ)
    {g l : V → ℝ} (hbal : totalPower l = totalPower g) :
    totalLoadFootprint (fun _ : V ↦ mer) l + totalGenFootprint E (fun _ : V ↦ mer) g =
      systemEmissions E g := by
  rw [totalLoadFootprint_const, totalGenFootprint_const, hbal]
  ring

/-- When total generation is nonzero, the spatially uniform `MER` generation footprint equals
`(averageEmissionsRate E g - mer) * totalPower g`. -/
theorem totalGenFootprint_const_eq_aer_sub {V : Type*} [Fintype V] (E : V → ℝ) (mer : ℝ)
    {g : V → ℝ} (hG : totalPower g ≠ 0) :
    totalGenFootprint E (fun _ : V ↦ mer) g =
      (averageEmissionsRate E g - mer) * totalPower g := by
  rw [totalGenFootprint_const, ← averageEmissionsRate_mul_totalPower E hG]
  ring

/-- Rewriting `totalMerFootprint` under a spatially uniform `MER` in terms of
`averageEmissionsRate E g` when `totalPower g ≠ 0`. -/
theorem mer_constant_eq_aer_form {V E_line : Type*} [Fintype V] [Fintype E_line]
    (fromNode toNode : E_line → V) (E : V → ℝ) (mer : ℝ) {g : V → ℝ} (l : V → ℝ)
    (t : E_line → ℝ) (hG : totalPower g ≠ 0) :
    totalMerFootprint fromNode toNode E (fun _ : V ↦ mer) g l t =
      mer * totalPower l + (averageEmissionsRate E g - mer) * totalPower g := by
  rw [totalMerFootprint_def, totalLoadFootprint_const, totalGenFootprint_const_eq_aer_sub E mer hG,
    totalTransFootprint_const, add_zero]

/-- When total load equals total generation, `0 < totalPower g`, and
`averageEmissionsRate E g < mer`, the aggregate `MER` load footprint strictly exceeds
`systemEmissions E g`. -/
theorem mer_gt_aer_load_exceeds_systemEmissions {V : Type*} [Fintype V] {E g l : V → ℝ}
    {mer : ℝ} (hbal : totalPower l = totalPower g) (hG : 0 < totalPower g)
    (hmer : averageEmissionsRate E g < mer) :
    systemEmissions E g < totalLoadFootprint (fun _ : V ↦ mer) l := by
  rw [totalLoadFootprint_const, hbal, ← averageEmissionsRate_mul_totalPower E (ne_of_gt hG)]
  exact mul_lt_mul_of_pos_right hmer hG

/-- When `0 < totalPower g` and `averageEmissionsRate E g < mer`, generators have a strictly
negative aggregate `MER` carbon footprint. -/
theorem mer_gt_aer_gen_footprint_neg {V : Type*} [Fintype V] {E g : V → ℝ} {mer : ℝ}
    (hG : 0 < totalPower g) (hmer : averageEmissionsRate E g < mer) :
    totalGenFootprint E (fun _ : V ↦ mer) g < 0 := by
  rw [totalGenFootprint_const_eq_aer_sub E mer (ne_of_gt hG)]
  exact mul_neg_of_neg_of_pos (sub_neg.mpr hmer) hG

/-- When a spatially uniform `MER` equals `averageEmissionsRate E g` on a balanced grid with
nonzero total generation, load footprints equal `systemEmissions E g` and aggregate generator
footprint vanishes. -/
theorem mer_eq_aer_footprints {V : Type*} [Fintype V] (E : V → ℝ) {g l : V → ℝ}
    (hbal : totalPower l = totalPower g) (hG : totalPower g ≠ 0) :
    totalLoadFootprint (fun _ : V ↦ averageEmissionsRate E g) l = systemEmissions E g ∧
      totalGenFootprint E (fun _ : V ↦ averageEmissionsRate E g) g = 0 := by
  refine ⟨?_, ?_⟩
  · rw [totalLoadFootprint_const, hbal, averageEmissionsRate_mul_totalPower E hG]
  · rw [totalGenFootprint_const_eq_aer_sub E (averageEmissionsRate E g) hG, sub_self, zero_mul]

end MerUniform

/-! ### 4. Carbon Matching System Balance: Spatially Varying Bus-Level MER -/

section MerVarying

/-- Under nodal Kirchhoff power conservation `IsNodalPowerBalanced`, load at bus `i` equals net
incoming transmission plus local generation. -/
theorem IsNodalPowerBalanced.load_eq {V E_line : Type*} [DecidableEq V] [Fintype E_line]
    {fromNode toNode : E_line → V} {t : E_line → ℝ} {g l : V → ℝ}
    (hbal : IsNodalPowerBalanced fromNode toNode t g l) (i : V) :
    l i = netTransmissionIn fromNode toNode t i + g i := by
  have hi := (isNodalPowerBalanced_iff fromNode toNode t g l).mp hbal i
  linarith

variable {V E_line : Type*} [Fintype V] [DecidableEq V] [Fintype E_line]

/-- Net incoming transmission `netTransmissionIn` sums to zero across all buses in the network. -/
theorem sum_netTransmissionIn_eq_zero (fromNode toNode : E_line → V) (t : E_line → ℝ) :
    ∑ i : V, netTransmissionIn fromNode toNode t i = 0 := by
  simp only [netTransmissionIn_def]
  exact ElectricalNetwork.sum_directedIncidenceMatrix_mulVec fromNode toNode t

/-- Nodal Kirchhoff power conservation implies aggregate power balance
`totalPower l = totalPower g`. -/
theorem IsNodalPowerBalanced.totalPower_load_eq_gen {fromNode toNode : E_line → V}
    {t : E_line → ℝ} {g l : V → ℝ}
    (hbal : IsNodalPowerBalanced fromNode toNode t g l) :
    totalPower l = totalPower g := by
  simp only [totalPower_def, hbal.load_eq, Finset.sum_add_distrib,
    sum_netTransmissionIn_eq_zero, zero_add]

/-- Under nodal power balance, `totalLoadFootprint mer l` expands as
`∑ i, (netTransmissionIn fromNode toNode t i + g i) * mer i`. -/
theorem IsNodalPowerBalanced.totalLoadFootprint_eq {fromNode toNode : E_line → V}
    {t : E_line → ℝ} {g l : V → ℝ}
    (hbal : IsNodalPowerBalanced fromNode toNode t g l) (mer : V → ℝ) :
    totalLoadFootprint mer l =
      ∑ i : V, (netTransmissionIn fromNode toNode t i + g i) * mer i := by
  rw [totalLoadFootprint_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [merLoadFootprint_def, hbal.load_eq i, mul_comm]

/-- Node-to-line reindexing identity: weighting net incoming nodal transmission by `mer i` and
summing over all buses equals summing sink-minus-source `MER` differences weighted by line flow
across all transmission lines. -/
theorem sum_netTransmissionIn_mul_mer_eq (fromNode toNode : E_line → V) (mer : V → ℝ)
    (t : E_line → ℝ) :
    ∑ i : V, netTransmissionIn fromNode toNode t i * mer i =
      ∑ e : E_line, (mer (toNode e) - mer (fromNode e)) * t e := by
  have hcomm : ∑ i : V, netTransmissionIn fromNode toNode t i * mer i =
      dotProduct mer
        (Matrix.mulVec (ElectricalNetwork.directedIncidenceMatrix fromNode toNode) t) := by
    simp only [dotProduct, netTransmissionIn_def, mul_comm]
  rw [hcomm, ElectricalNetwork.dotProduct_directedIncidenceMatrix_mulVec]

/-- Nodal `MER`-weighted net incoming transmission cancels `totalTransFootprint` identically across
the network. -/
theorem sum_netTransmissionIn_mul_mer_add_totalTransFootprint (fromNode toNode : E_line → V)
    (mer : V → ℝ) (t : E_line → ℝ) :
    (∑ i : V, netTransmissionIn fromNode toNode t i * mer i) +
      totalTransFootprint fromNode toNode mer t = 0 := by
  rw [sum_netTransmissionIn_mul_mer_eq, totalTransFootprint_def, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun e _ ↦ ?_
  rw [merLineFootprint_def]
  ring

/-- Spatially varying bus-level `MER` system balance (component sum form): for any bus-varying
rates `mer : V → ℝ` and any nodal power-balanced dispatch `IsNodalPowerBalanced`, the sum of load,
generation, and transmission `MER` footprints equals `systemEmissions E g`. -/
theorem mer_varying_system_balance_sum {fromNode toNode : E_line → V} (E mer : V → ℝ)
    {g l : V → ℝ} {t : E_line → ℝ}
    (hbal : IsNodalPowerBalanced fromNode toNode t g l) :
    totalLoadFootprint mer l + totalGenFootprint E mer g +
      totalTransFootprint fromNode toNode mer t = systemEmissions E g := by
  have hlg : totalLoadFootprint mer l + totalGenFootprint E mer g =
      (∑ i : V, netTransmissionIn fromNode toNode t i * mer i) + systemEmissions E g := by
    rw [hbal.totalLoadFootprint_eq mer, totalGenFootprint_def, ← Finset.sum_add_distrib,
      systemEmissions_def, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [merGenFootprint_def]
    ring
  rw [hlg, add_right_comm, sum_netTransmissionIn_mul_mer_add_totalTransFootprint, zero_add]

/-- Spatially varying bus-level `MER` system balance: under nodal Kirchhoff power conservation
`IsNodalPowerBalanced`, `totalMerFootprint` equals `systemEmissions E g`. -/
theorem mer_varying_system_balance {fromNode toNode : E_line → V} (E mer : V → ℝ)
    {g l : V → ℝ} {t : E_line → ℝ}
    (hbal : IsNodalPowerBalanced fromNode toNode t g l) :
    totalMerFootprint fromNode toNode E mer g l t = systemEmissions E g := by
  rw [totalMerFootprint_def, mer_varying_system_balance_sum E mer hbal]

/-- Bridge from nodal derivative-defined `marginalEmissionsRate` to spatially uniform `MER`
accounting: when `marginalEmissionsRate emissions l` takes a constant value `mer` at every bus
under nodal Kirchhoff power balance `IsNodalPowerBalanced` with `0 < totalPower g` and
`averageEmissionsRate E g < mer`, system-wide `MER` footprints balance `systemEmissions E g`,
aggregate load footprint strictly exceeds `systemEmissions E g`, and aggregate generation
footprint is strictly negative. -/
theorem mer_gt_aer_of_marginalEmissionsRate_const {fromNode toNode : E_line → V}
    (emissions : (V → ℝ) → ℝ) {E g l : V → ℝ} {t : E_line → ℝ} {mer : ℝ}
    (hconst : ∀ i : V, marginalEmissionsRate emissions l i = mer)
    (hbal : IsNodalPowerBalanced fromNode toNode t g l)
    (hG : 0 < totalPower g)
    (hmer : averageEmissionsRate E g < mer) :
    totalMerFootprint fromNode toNode E (marginalEmissionsRate emissions l) g l t =
        systemEmissions E g ∧
      systemEmissions E g < totalLoadFootprint (marginalEmissionsRate emissions l) l ∧
      totalGenFootprint E (marginalEmissionsRate emissions l) g < 0 := by
  have hfun : marginalEmissionsRate emissions l = fun _ : V ↦ mer := funext hconst
  refine ⟨mer_varying_system_balance E (marginalEmissionsRate emissions l) hbal, ?_, ?_⟩
  · rw [hfun]
    exact mer_gt_aer_load_exceeds_systemEmissions hbal.totalPower_load_eq_gen hG hmer
  · rw [hfun]
    exact mer_gt_aer_gen_footprint_neg hG hmer

end MerVarying

section NonVacuityWitnesses

/-- Concrete two-generator, two-bus witness for GHGP market-based balance
(`ghgp_market_system_balance`), strict `AER < RER` separation
(`averageEmissionsRate_lt_residualEmissionsRate_of_zero_contracted`), and naive-`AER` double
counting (`ghgp_market_naive_aer_lt_systemEmissions`,
`ghgp_market_naive_aer_lt_of_zero_contracted`): a grid with a zero-emissions generator (`90` MW,
`70` MW contracted) and a gas generator (`1` ton/MWh, `10` MW) serving `[80, 20]` MW load. -/
theorem ghgp_market_naive_aer_witness :
    let E : Fin 2 → ℝ := ![0, 1]
    let g : Fin 2 → ℝ := ![90, 10]
    let gcGen : Fin 1 → ℝ := ![70]
    let Ec : Fin 2 → ℝ := ![0, 0]
    let lc : Fin 2 → ℝ := ![70, 0]
    let l : Fin 2 → ℝ := ![80, 20]
    totalPower l = totalPower g ∧
      totalPower lc = totalPower gcGen ∧
      systemEmissions Ec lc = 0 ∧
      0 < totalPower g ∧
      0 < totalPower gcGen ∧
      0 < systemEmissions E g ∧
      averageEmissionsRate E g < residualEmissionsRate E g 0 gcGen ∧
      (∑ i : Fin 2, ghgpMarketFootprint E g 0 gcGen Ec lc l i) = systemEmissions E g ∧
      (∑ i : Fin 2, marketFootprint (averageEmissionsRate E g) Ec lc l i) <
        systemEmissions E g := by
  intro E g gcGen Ec lc l
  have hbal : totalPower l = totalPower g := by
    simp only [totalPower_def, Fin.sum_univ_two, l, g]
    norm_num
  have hcap : totalPower lc = totalPower gcGen := by
    simp only [totalPower_def, Fin.sum_univ_two, Fin.sum_univ_one, lc, gcGen]
    norm_num
  have hem : systemEmissions Ec lc = 0 := by
    simp only [systemEmissions_def, Fin.sum_univ_two, Ec, lc]
    norm_num
  have hG : 0 < totalPower g := by
    simp only [totalPower_def, Fin.sum_univ_two, g]
    norm_num
  have hgc : 0 < totalPower gcGen := by
    simp only [totalPower_def, Fin.sum_univ_one, gcGen]
    norm_num
  have hE : 0 < systemEmissions E g := by
    simp only [systemEmissions_def, Fin.sum_univ_two, E, g]
    norm_num
  have hres : totalPower g ≠ totalPower gcGen := by
    simp only [totalPower_def, Fin.sum_univ_two, Fin.sum_univ_one, g, gcGen]
    norm_num
  refine ⟨hbal, hcap, hem, hG, hgc, hE,
    averageEmissionsRate_lt_residualEmissionsRate_of_zero_contracted hgc
      (by simp only [totalPower_def, Fin.sum_univ_two, Fin.sum_univ_one, g, gcGen]; norm_num) hE,
    ghgp_market_system_balance E hbal hcap (by simp [hem]) hres,
    ghgp_market_naive_aer_lt_of_zero_contracted hbal hcap hem hG hgc hE⟩

/-- Concrete two-bus witness for spatially uniform `MER > AER` carbon accounting
(`mer_constant_system_balance`, `mer_gt_aer_load_exceeds_systemEmissions`,
`mer_gt_aer_gen_footprint_neg`): a clean generator at bus `0` (`E 0 = 0`, `g 0 = 90` MW), a
marginal gas generator at bus `1` (`E 1 = 1` ton/MWh, `g 1 = 10` MW), a directed line from bus `0`
to bus `1` carrying `t 0 = 10` MW, loads `l = ![80, 20]` MW, and uniform `mer = E 1 = 1 > AER`. -/
theorem mer_gt_aer_uniform_witness :
    let fromNode : Fin 1 → Fin 2 := ![0]
    let toNode : Fin 1 → Fin 2 := ![1]
    let E : Fin 2 → ℝ := ![0, 1]
    let g : Fin 2 → ℝ := ![90, 10]
    let l : Fin 2 → ℝ := ![80, 20]
    let t : Fin 1 → ℝ := ![10]
    let mer : ℝ := E 1
    IsNodalPowerBalanced fromNode toNode t g l ∧
      totalPower l = totalPower g ∧
      0 < totalPower g ∧
      averageEmissionsRate E g < mer ∧
      totalMerFootprint fromNode toNode E (fun _ : Fin 2 ↦ mer) g l t =
        systemEmissions E g ∧
      systemEmissions E g < totalLoadFootprint (fun _ : Fin 2 ↦ mer) l ∧
      totalGenFootprint E (fun _ : Fin 2 ↦ mer) g < 0 := by
  intro fromNode toNode E g l t mer
  have hnodal : IsNodalPowerBalanced fromNode toNode t g l := by
    rw [isNodalPowerBalanced_iff]
    intro i
    fin_cases i <;>
      simp [netTransmissionIn_def, ElectricalNetwork.directedIncidenceMatrix_apply,
        Matrix.mulVec, dotProduct, fromNode, toNode, t, g, l] <;>
      norm_num
  have hbal : totalPower l = totalPower g := hnodal.totalPower_load_eq_gen
  have hG : 0 < totalPower g := by
    simp only [totalPower_def, Fin.sum_univ_two, g]
    norm_num
  have hmer : averageEmissionsRate E g < mer := by
    simp only [averageEmissionsRate_def, systemEmissions_def, totalPower_def,
      Fin.sum_univ_two, E, g, mer]
    norm_num
  exact ⟨hnodal, hbal, hG, hmer, mer_constant_system_balance fromNode toNode E mer t hbal,
    mer_gt_aer_load_exceeds_systemEmissions hbal hG hmer,
    mer_gt_aer_gen_footprint_neg hG hmer⟩

end NonVacuityWitnesses

end Papers.arxiv_2511_19666

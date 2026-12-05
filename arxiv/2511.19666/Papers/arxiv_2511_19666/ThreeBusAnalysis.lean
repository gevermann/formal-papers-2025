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

public import Papers.arxiv_2511_19666.ThreeBus

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Base-State Three-Bus DC OPF Analysis, Sensitivities, Footprints, and Expansions

Quantitative carbon-matching and GHGP Scope 2 accounting analysis of the Ruiz--Rudkevich
three-bus DC Optimal Power Flow (DC OPF) network (`baseThreeBusNet` at `baseThreeBusLoad`),
covering closed-form base-state dispatch optimality, nodal and transmission-capacity Marginal
Emissions Rates (`MER`), Locational Marginal Prices (`LMP`), Bus 3 demand-perturbation dispatch
sensitivity, component and system-wide `MER` carbon footprints, statement and table discrepancy
witnesses for `\label{eqn:mer}` and `\label{table:3bus_cf}`, the `1` ton $\mathrm{CO_2e}$ energy
budget comparison, the Section 3.6 `+5` MW load and clean-capacity expansion, and the Section 4.3
deliverability comparison (`arXiv:2511.19666v1`, Sections 3.4--3.6 and 4.3) under standard Lean
axioms.

## Main declarations

- `Papers.arxiv_2511_19666.baseThreeBusMER`, `Papers.arxiv_2511_19666.baseThreeBusMER_def`,
  `Papers.arxiv_2511_19666.hasDerivAt_baseThreeBus_emissions`,
  `Papers.arxiv_2511_19666.threeBus_base_optimal_solution`,
  `Papers.arxiv_2511_19666.threeBus_base_marginalEmissionsRate`,
  `Papers.arxiv_2511_19666.threeBus_base_locationalMarginalPrice`,
  `Papers.arxiv_2511_19666.threeBus_congested_bus3_dispatch_sensitivity`: base-state DC OPF
  solution, nodal `MER` vector `![9 / 10, 0, 9 / 5]`, `LMP` vector `![30, 20, 40]`, and Bus 3
  dispatch sensitivity (`+2 * δ` at Bus 1 and `-δ` at Bus 2).
- `Papers.arxiv_2511_19666.threeBus_line23_mer`,
  `Papers.arxiv_2511_19666.threeBus_uncongested_lines_mer`: transmission-capacity marginal
  emissions rates (`-(27 / 10)` on congested line 2--3 and `0` on uncongested lines 1--2 and 1--3).
- `Papers.arxiv_2511_19666.erratum1_threeBus_quotientEmissionsDeriv_ne`,
  `Papers.arxiv_2511_19666.threeBus_base_footprints`,
  `Papers.arxiv_2511_19666.erratum2_table2_transmission_discrepancy`: three-bus discrepancy
  witness for `\label{eqn:mer}`, exact per-node and per-line `MER` footprints summing to `27`
  ton/h, and discrepancy witness for the transmission row of `\label{table:3bus_cf}`.
- `Papers.arxiv_2511_19666.threeBus_one_ton_energy_comparison`,
  `Papers.arxiv_2511_19666.threeBus_proposed_expansion`,
  `Papers.arxiv_2511_19666.threeBus_deliverability_comparison`: `1` ton $\mathrm{CO_2e}$ energy
  budget comparison (`5 / 3` MWh vs. `5 / 9` MWh), Section 3.6 `+5` MW expansion analysis, and
  Section 4.3 congested vs. uncongested deliverability comparison.

## Source correspondence

Compiled `main.tex` (`arXiv:2511.19666v1`):
- `\label{eqn:mer}` (Section 2.2.1):
  `Papers.arxiv_2511_19666.erratum1_threeBus_quotientEmissionsDeriv_ne`.
- `\label{sec:result_3bus}`, `\label{table:3bus_cf}` (Section 3.4):
  `Papers.arxiv_2511_19666.baseThreeBusMER`,
  `Papers.arxiv_2511_19666.hasDerivAt_baseThreeBus_emissions`,
  `Papers.arxiv_2511_19666.threeBus_base_optimal_solution`,
  `Papers.arxiv_2511_19666.threeBus_base_marginalEmissionsRate`,
  `Papers.arxiv_2511_19666.threeBus_base_locationalMarginalPrice`,
  `Papers.arxiv_2511_19666.threeBus_congested_bus3_dispatch_sensitivity`,
  `Papers.arxiv_2511_19666.threeBus_line23_mer`,
  `Papers.arxiv_2511_19666.threeBus_uncongested_lines_mer`,
  `Papers.arxiv_2511_19666.threeBus_base_footprints`,
  `Papers.arxiv_2511_19666.erratum2_table2_transmission_discrepancy`.
- Section 3.5 and `\label{sec:proposed_3bus}` (Section 3.6):
  `Papers.arxiv_2511_19666.threeBus_one_ton_energy_comparison`,
  `Papers.arxiv_2511_19666.threeBus_proposed_expansion`.
- Section 4.3 (Deliverability):
  `Papers.arxiv_2511_19666.threeBus_deliverability_comparison`.

## Formalization Notes

- Statement discrepancy in `\label{eqn:mer}` (Section 2.2.1): at Bus 3 of `baseThreeBusNet`,
  `quotientEmissionsDeriv` evaluates to `2 / 75` whereas `marginalEmissionsRate` evaluates to
  `9 / 5` (`Papers.arxiv_2511_19666.erratum1_threeBus_quotientEmissionsDeriv_ne`).
- Table discrepancy in `\label{table:3bus_cf}` (Section 3.4): the three listed individual line
  entries `-27`, `-37`, and `9` sum to `-55 ≠ -54`, whereas exact evaluation of
  `\label{eqn:carbon_footprint_transmission}` yields `![9 / 2, -36, -(45 / 2)]` summing to `-54`
  (`Papers.arxiv_2511_19666.erratum2_table2_transmission_discrepancy`,
  `Papers.arxiv_2511_19666.threeBus_base_footprints`).
-/

public section

namespace Papers.arxiv_2511_19666

/-! ### 1. Base-State OPF Solution, Nodal & Line MERs, LMPs, and Sensitivities -/

section BaseThreeBus

private lemma forall_fin_three {P : Fin 3 → Prop} : (∀ i : Fin 3, P i) ↔ P 0 ∧ P 1 ∧ P 2 :=
  ⟨fun h ↦ ⟨h 0, h 1, h 2⟩, fun ⟨h0, h1, h2⟩ i ↦
    match i with
    | ⟨0, _⟩ => h0
    | ⟨1, _⟩ => h1
    | ⟨2, _⟩ => h2⟩

private lemma ext_fin_three {α : Type*} {f g : Fin 3 → α} (h0 : f 0 = g 0) (h1 : f 1 = g 1)
    (h2 : f 2 = g 2) : f = g :=
  funext (forall_fin_three.mpr ⟨h0, h1, h2⟩)

/-- Nodal Marginal Emissions Rates `![9 / 10, 0, 9 / 5]` (tons $\mathrm{CO_2e}$/MWh) of the base
three-bus network at Buses 1, 2, and 3. -/
@[expose] noncomputable def baseThreeBusMER : Fin 3 → ℝ :=
  ![9 / 10, 0, 9 / 5]

theorem baseThreeBusMER_def : baseThreeBusMER = ![9 / 10, 0, 9 / 5] := rfl

private lemma baseThreeBus_perturbed_congested (i : Fin 3) {δ : ℝ} (hδ : δ ∈ Set.Ioo (-5 : ℝ) 5) :
    let l := Function.update baseThreeBusLoad i (baseThreeBusLoad i + δ)
    0 ≤ 3 * (20 : ℝ) + l 1 - l 2 ∧
      3 * (20 : ℝ) + l 1 - l 2 ≤ 100 ∧
      0 ≤ l 0 + 2 * l 2 - 3 * (20 : ℝ) ∧
      l 0 + 2 * l 2 - 3 * (20 : ℝ) ≤ 100 ∧
      (0 : ℝ) ≤ 20 ∧
      |l 2 - 2 * (20 : ℝ)| ≤ 100 ∧
      |l 2 - (20 : ℝ)| ≤ 100 := by
  obtain ⟨h1, h2⟩ := hδ
  revert i
  refine forall_fin_three.mpr ⟨?_, ?_, ?_⟩ <;>
    simp only [baseThreeBusLoad_def, Function.update_self,
      Function.update_of_ne (by decide : (0 : Fin 3) ≠ 1),
      Function.update_of_ne (by decide : (0 : Fin 3) ≠ 2),
      Function.update_of_ne (by decide : (1 : Fin 3) ≠ 0),
      Function.update_of_ne (by decide : (1 : Fin 3) ≠ 2),
      Function.update_of_ne (by decide : (2 : Fin 3) ≠ 0),
      Function.update_of_ne (by decide : (2 : Fin 3) ≠ 1),
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;>
    exact ⟨by linarith, by linarith, by linarith, by linarith, by norm_num,
      abs_le.mpr ⟨by linarith, by linarith⟩, abs_le.mpr ⟨by linarith, by linarith⟩⟩

/-- Exact differentiability of `dcopfOptimalEmissions baseThreeBusNet` around `baseThreeBusLoad`
along demand perturbations at bus `i`, with derivative `baseThreeBusMER i`. -/
theorem hasDerivAt_baseThreeBus_emissions (i : Fin 3) :
    HasDerivAt
      (fun δ : ℝ ↦
        dcopfOptimalEmissions baseThreeBusNet
          (Function.update baseThreeBusLoad i (baseThreeBusLoad i + δ)))
      (baseThreeBusMER i) 0 := by
  have hev :
      (fun δ : ℝ ↦
        dcopfOptimalEmissions baseThreeBusNet
          (Function.update baseThreeBusLoad i (baseThreeBusLoad i + δ))) =ᶠ[nhds 0]
      fun δ : ℝ ↦
        (-54 : ℝ) + ∑ j : Fin 3,
          baseThreeBusMER j * Function.update baseThreeBusLoad i (baseThreeBusLoad i + δ) j := by
    refine Filter.eventuallyEq_of_mem
      (Ioo_mem_nhds (by norm_num : (-5 : ℝ) < 0) (by norm_num : (0 : ℝ) < 5)) fun δ hδ ↦ ?_
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := baseThreeBus_perturbed_congested i hδ
    rw [baseThreeBusNet_def, threeBus_congested_dcopfOptimalEmissions h1 h2 h3 h4 h5 h6 h7,
      Fin.sum_univ_three]
    simp only [baseThreeBusMER_def, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  exact (hasDerivAt_affine_emissions (-54) baseThreeBusMER baseThreeBusLoad i).congr_of_eventuallyEq
    hev

/-- Exact base-state DC OPF solution on `baseThreeBusNet` at `baseThreeBusLoad`: optimal generation
is `![30, 15, 0]` (`30 = 2 * 15`), branch flows are `![5, 20, 25]`, optimal system emissions are
`27` ton/h, and the GHGP average emissions rate is `3 / 5` (`0.6` ton/MWh). -/
theorem threeBus_base_optimal_solution :
    let d₀ := threeBusCongestedDispatch 20 baseThreeBusLoad
    baseThreeBusNet.IsDCOPFOptimal baseThreeBusLoad d₀ ∧
      d₀.gen = ![30, 15, 0] ∧
      d₀.gen 0 = 2 * d₀.gen 1 ∧
      baseThreeBusNet.branchFlow d₀ = ![5, 20, 25] ∧
      dcopfOptimalEmissions baseThreeBusNet baseThreeBusLoad = 27 ∧
      averageEmissionsRate baseThreeBusNet.emissionRate (![30, 15, 0]) = 3 / 5 := by
  intro d₀
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ :=
    baseThreeBus_perturbed_congested 0 (δ := 0) ⟨by norm_num, by norm_num⟩
  simp only [add_zero, Function.update_eq_self] at h1 h2 h3 h4 h5 h6 h7
  have hopt : baseThreeBusNet.IsDCOPFOptimal baseThreeBusLoad d₀ := by
    rw [baseThreeBusNet_def]
    exact threeBus_congested_isDCOPFOptimal h1 h2 h3 h4 h5 h6 h7
  have hgen : d₀.gen = ![30, 15, 0] := by
    refine ext_fin_three ?_ ?_ ?_ <;>
      simp only [d₀, threeBusCongestedDispatch_def, baseThreeBusLoad_def, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val] <;>
      norm_num
  have hflow : baseThreeBusNet.branchFlow d₀ = ![5, 20, 25] := by
    refine ext_fin_three ?_ ?_ ?_ <;>
      simp only [DCOPFNetwork.branchFlow_apply, baseThreeBusNet_def, threeBusNet_def, d₀,
        threeBusCongestedDispatch_def, baseThreeBusLoad_def, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val] <;>
      norm_num
  have hem : dcopfOptimalEmissions baseThreeBusNet baseThreeBusLoad = 27 := by
    rw [baseThreeBusNet_def, threeBus_congested_dcopfOptimalEmissions h1 h2 h3 h4 h5 h6 h7]
    simp only [baseThreeBusLoad_def, Matrix.cons_val_zero, Matrix.cons_val]
    norm_num
  have haer : averageEmissionsRate baseThreeBusNet.emissionRate (![30, 15, 0]) = 3 / 5 := by
    rw [averageEmissionsRate_def, systemEmissions_def, totalPower_def, Fin.sum_univ_three,
      Fin.sum_univ_three]
    simp only [baseThreeBusNet_def, threeBusNet_def, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    norm_num
  refine ⟨hopt, hgen, ?_, hflow, hem, haer⟩
  rw [hgen]
  norm_num

/-- Exact nodal Marginal Emissions Rates of the base three-bus network derived directly from
differentiating `dcopfOptimalEmissions baseThreeBusNet` around `baseThreeBusLoad`:
`![9 / 10, 0, 9 / 5]` (`0.9`, `0`, and `1.8` ton/MWh at Buses 1, 2, and 3). -/
theorem threeBus_base_marginalEmissionsRate (i : Fin 3) :
    marginalEmissionsRate (dcopfOptimalEmissions baseThreeBusNet) baseThreeBusLoad i =
      baseThreeBusMER i :=
  marginalEmissionsRate_eq_of_hasDerivAt (hasDerivAt_baseThreeBus_emissions i)

/-- Exact Locational Marginal Prices (`LMP`) of the base three-bus network derived by
differentiating `dcopfOptimalCost baseThreeBusNet` around `baseThreeBusLoad`:
`![30, 20, 40]` (\$/MWh at Buses 1, 2, and 3). -/
theorem threeBus_base_locationalMarginalPrice (i : Fin 3) :
    deriv
      (fun δ : ℝ ↦
        dcopfOptimalCost baseThreeBusNet
          (Function.update baseThreeBusLoad i (baseThreeBusLoad i + δ)))
      0 = (![30, 20, 40] : Fin 3 → ℝ) i := by
  have hev :
      (fun δ : ℝ ↦
        dcopfOptimalCost baseThreeBusNet
          (Function.update baseThreeBusLoad i (baseThreeBusLoad i + δ))) =ᶠ[nhds 0]
      fun δ : ℝ ↦
        (-600 : ℝ) + ∑ j : Fin 3,
          (![30, 20, 40] : Fin 3 → ℝ) j *
            Function.update baseThreeBusLoad i (baseThreeBusLoad i + δ) j := by
    refine Filter.eventuallyEq_of_mem
      (Ioo_mem_nhds (by norm_num : (-5 : ℝ) < 0) (by norm_num : (0 : ℝ) < 5)) fun δ hδ ↦ ?_
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := baseThreeBus_perturbed_congested i hδ
    rw [baseThreeBusNet_def, threeBus_congested_dcopfOptimalCost h1 h2 h3 h4 h5 h6 h7,
      Fin.sum_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  exact ((hasDerivAt_affine_emissions (-600) ![30, 20, 40] baseThreeBusLoad i).congr_of_eventuallyEq
    hev).deriv

/-- Congested Bus 3 demand-perturbation dispatch sensitivity (`main.tex:246`): for any `|δ| < 5`,
perturbing Bus 3 demand from `45` MW to `45 + δ` MW preserves congested DC OPF optimality while
shifting gas generation at Bus 1 by `+2 * δ` and clean generation at Bus 2 by `-δ`. -/
theorem threeBus_congested_bus3_dispatch_sensitivity {δ : ℝ} (hδ : |δ| < 5) :
    let l' := Function.update baseThreeBusLoad 2 (baseThreeBusLoad 2 + δ)
    let d₀ := threeBusCongestedDispatch 20 baseThreeBusLoad
    let d' := threeBusCongestedDispatch 20 l'
    baseThreeBusNet.IsDCOPFOptimal l' d' ∧
      d'.gen 0 - d₀.gen 0 = 2 * δ ∧
      d'.gen 1 - d₀.gen 1 = -δ := by
  intro l' d₀ d'
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := baseThreeBus_perturbed_congested 2 (abs_lt.mp hδ)
  have hopt : baseThreeBusNet.IsDCOPFOptimal l' d' := by
    rw [baseThreeBusNet_def]
    exact threeBus_congested_isDCOPFOptimal h1 h2 h3 h4 h5 h6 h7
  have hg0 : d'.gen 0 - d₀.gen 0 = 2 * δ := by
    simp only [d', d₀, l', threeBusCongestedDispatch_def, baseThreeBusLoad_def,
      Function.update_self, Function.update_of_ne (by decide : (0 : Fin 3) ≠ 2),
      Matrix.cons_val_zero, Matrix.cons_val]
    ring
  have hg1 : d'.gen 1 - d₀.gen 1 = -δ := by
    simp only [d', d₀, l', threeBusCongestedDispatch_def, baseThreeBusLoad_def,
      Function.update_self, Function.update_of_ne (by decide : (1 : Fin 3) ≠ 2),
      Matrix.cons_val_one, Matrix.cons_val]
    ring
  exact ⟨hopt, hg0, hg1⟩

/-- Exact transmission-capacity Marginal Emissions Rate on the congested line 2--3:
`-(27 / 10)` (`-2.7` ton/(MW$\cdot$h)), strictly negative and rewarding capacity expansion. -/
theorem threeBus_line23_mer :
    deriv
      (fun δ : ℝ ↦
        dcopfOptimalEmissions (threeBusNet 100 100 100 (20 + δ) 100) baseThreeBusLoad)
      0 = -(27 / 10) := by
  have hev :
      (fun δ : ℝ ↦
        dcopfOptimalEmissions (threeBusNet 100 100 100 (20 + δ) 100) baseThreeBusLoad) =ᶠ[nhds 0]
      fun δ : ℝ ↦ 27 + -(27 / 10) * δ := by
    refine Filter.eventuallyEq_of_mem
      (Ioo_mem_nhds (by norm_num : (-5 : ℝ) < 0) (by norm_num : (0 : ℝ) < 5)) fun δ hδ ↦ ?_
    obtain ⟨h1, h2⟩ := hδ
    rw [baseThreeBusLoad_def,
      (threeBus_bus3_congested (by linarith) (by linarith) (by linarith) (by linarith)
        (by linarith) (abs_le.mpr ⟨by linarith, by linarith⟩)
        (abs_le.mpr ⟨by linarith, by linarith⟩)).2]
    ring
  have hlin : HasDerivAt (fun δ : ℝ ↦ (27 : ℝ) + -(27 / 10) * δ) (-(27 / 10)) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (-(27 / 10 : ℝ))).const_add 27
  exact (hlin.congr_of_eventuallyEq hev).deriv

/-- Exact transmission-capacity Marginal Emissions Rates on the uncongested lines 1--2 and 1--3:
both vanish (`0` ton/(MW$\cdot$h)). -/
theorem threeBus_uncongested_lines_mer :
    deriv
      (fun δ : ℝ ↦
        dcopfOptimalEmissions (threeBusNet 100 100 (100 + δ) 20 100) baseThreeBusLoad)
      0 = 0 ∧
    deriv
      (fun δ : ℝ ↦
        dcopfOptimalEmissions (threeBusNet 100 100 100 20 (100 + δ)) baseThreeBusLoad)
      0 = 0 := by
  constructor
  · have hev :
        (fun δ : ℝ ↦
          dcopfOptimalEmissions (threeBusNet 100 100 (100 + δ) 20 100) baseThreeBusLoad) =ᶠ[nhds 0]
        fun _ : ℝ ↦ (27 : ℝ) := by
      refine Filter.eventuallyEq_of_mem
        (Ioo_mem_nhds (by norm_num : (-5 : ℝ) < 0) (by norm_num : (0 : ℝ) < 5)) fun δ hδ ↦ ?_
      obtain ⟨h1, _⟩ := hδ
      rw [baseThreeBusLoad_def,
        (threeBus_bus3_congested (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (abs_le.mpr ⟨by linarith, by linarith⟩) (by norm_num)).2]
      norm_num
    exact ((hasDerivAt_const (0 : ℝ) (27 : ℝ)).congr_of_eventuallyEq hev).deriv
  · have hev :
        (fun δ : ℝ ↦
          dcopfOptimalEmissions (threeBusNet 100 100 100 20 (100 + δ)) baseThreeBusLoad) =ᶠ[nhds 0]
        fun _ : ℝ ↦ (27 : ℝ) := by
      refine Filter.eventuallyEq_of_mem
        (Ioo_mem_nhds (by norm_num : (-5 : ℝ) < 0) (by norm_num : (0 : ℝ) < 5)) fun δ hδ ↦ ?_
      obtain ⟨h1, _⟩ := hδ
      rw [baseThreeBusLoad_def,
        (threeBus_bus3_congested (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (abs_le.mpr ⟨by linarith, by linarith⟩)).2]
      norm_num
    exact ((hasDerivAt_const (0 : ℝ) (27 : ℝ)).congr_of_eventuallyEq hev).deriv

/-! ### 2. Base-State Footprints and Statement / Table Discrepancy Witnesses -/

/-- Statement-discrepancy witness on the base three-bus network for the second line of
`\label{eqn:mer}`: at Bus 3, `quotientEmissionsDeriv` evaluates to `2 / 75`, whereas
`marginalEmissionsRate` evaluates to `9 / 5`. -/
theorem erratum1_threeBus_quotientEmissionsDeriv_ne :
    quotientEmissionsDeriv (dcopfOptimalEmissions baseThreeBusNet) baseThreeBusLoad 2 = 2 / 75 ∧
      marginalEmissionsRate (dcopfOptimalEmissions baseThreeBusNet) baseThreeBusLoad 2 = 9 / 5 ∧
      quotientEmissionsDeriv (dcopfOptimalEmissions baseThreeBusNet) baseThreeBusLoad 2 ≠
        marginalEmissionsRate (dcopfOptimalEmissions baseThreeBusNet) baseThreeBusLoad 2 := by
  have htot : totalPower baseThreeBusLoad = 45 := by
    rw [totalPower_def, Fin.sum_univ_three]
    simp only [baseThreeBusLoad_def, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    norm_num
  have hquot :
      quotientEmissionsDeriv (dcopfOptimalEmissions baseThreeBusNet) baseThreeBusLoad 2 =
        2 / 75 := by
    rw [quotientEmissionsDeriv_eq_of_hasDerivAt (hasDerivAt_baseThreeBus_emissions 2)
      (by linarith), htot, threeBus_base_optimal_solution.2.2.2.2.1]
    simp only [baseThreeBusMER_def, Matrix.cons_val]
    norm_num
  have hmer :
      marginalEmissionsRate (dcopfOptimalEmissions baseThreeBusNet) baseThreeBusLoad 2 = 9 / 5 := by
    rw [threeBus_base_marginalEmissionsRate]
    simp [baseThreeBusMER_def]
  exact ⟨hquot, hmer, by rw [hquot, hmer]; norm_num⟩

/-- Component and system-wide `MER` carbon footprints on the base three-bus network: generation
footprints vanish (`0` ton/h), Bus 3 load footprint is `81` ton/h, per-line transmission footprints
are `![9 / 2, -36, -(45 / 2)]` summing to `-54` ton/h, and total `MER` carbon footprint equals
physical Scope 1 emissions `27` ton/h. -/
theorem threeBus_base_footprints :
    let d₀ := threeBusCongestedDispatch 20 baseThreeBusLoad
    let mer := baseThreeBusMER
    merGenFootprint baseThreeBusNet.emissionRate mer d₀.gen 0 = 0 ∧
      merGenFootprint baseThreeBusNet.emissionRate mer d₀.gen 1 = 0 ∧
      totalGenFootprint baseThreeBusNet.emissionRate mer d₀.gen = 0 ∧
      merLoadFootprint mer baseThreeBusLoad 2 = 81 ∧
      totalLoadFootprint mer baseThreeBusLoad = 81 ∧
      (fun e : Fin 3 ↦
        merLineFootprint baseThreeBusNet.fromNode baseThreeBusNet.toNode mer
          (baseThreeBusNet.branchFlow d₀) e) = ![9 / 2, -36, -(45 / 2)] ∧
      totalTransFootprint baseThreeBusNet.fromNode baseThreeBusNet.toNode mer
        (baseThreeBusNet.branchFlow d₀) = -54 ∧
      totalMerFootprint baseThreeBusNet.fromNode baseThreeBusNet.toNode
        baseThreeBusNet.emissionRate mer d₀.gen baseThreeBusLoad
        (baseThreeBusNet.branchFlow d₀) = 27 := by
  intro d₀ mer
  have hsol := threeBus_base_optimal_solution
  have hg0 : merGenFootprint baseThreeBusNet.emissionRate mer d₀.gen 0 = 0 := by
    rw [merGenFootprint_def, hsol.2.1]
    simp only [baseThreeBusNet_def, threeBusNet_def, mer, baseThreeBusMER_def, Matrix.cons_val_zero]
    norm_num
  have hg1 : merGenFootprint baseThreeBusNet.emissionRate mer d₀.gen 1 = 0 := by
    rw [merGenFootprint_def, hsol.2.1]
    simp only [baseThreeBusNet_def, threeBusNet_def, mer, baseThreeBusMER_def, Matrix.cons_val_one]
    norm_num
  have hgtot : totalGenFootprint baseThreeBusNet.emissionRate mer d₀.gen = 0 := by
    rw [totalGenFootprint_def, Fin.sum_univ_three, hg0, hg1, merGenFootprint_def, hsol.2.1]
    simp only [Matrix.cons_val]
    norm_num
  have hl2 : merLoadFootprint mer baseThreeBusLoad 2 = 81 := by
    rw [merLoadFootprint_def]
    simp only [mer, baseThreeBusMER_def, baseThreeBusLoad_def, Matrix.cons_val]
    norm_num
  have hltot : totalLoadFootprint mer baseThreeBusLoad = 81 := by
    rw [totalLoadFootprint_def, Fin.sum_univ_three, hl2, merLoadFootprint_def, merLoadFootprint_def]
    simp only [mer, baseThreeBusMER_def, baseThreeBusLoad_def, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    norm_num
  have hlines :
      (fun e : Fin 3 ↦
        merLineFootprint baseThreeBusNet.fromNode baseThreeBusNet.toNode mer
          (baseThreeBusNet.branchFlow d₀) e) = ![9 / 2, -36, -(45 / 2)] := by
    refine ext_fin_three ?_ ?_ ?_ <;>
      simp only [merLineFootprint_def, DCOPFNetwork.branchFlow_apply, baseThreeBusNet_def,
        threeBusNet_def, mer, baseThreeBusMER_def, d₀, threeBusCongestedDispatch_def,
        baseThreeBusLoad_def, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;>
      norm_num
  have httot :
      totalTransFootprint baseThreeBusNet.fromNode baseThreeBusNet.toNode mer
        (baseThreeBusNet.branchFlow d₀) = -54 := by
    rw [totalTransFootprint_def, show (fun e : Fin 3 ↦
      merLineFootprint baseThreeBusNet.fromNode baseThreeBusNet.toNode mer
        (baseThreeBusNet.branchFlow d₀) e) = ![9 / 2, -36, -(45 / 2)] from hlines,
      Fin.sum_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    norm_num
  have hmertot :
      totalMerFootprint baseThreeBusNet.fromNode baseThreeBusNet.toNode
        baseThreeBusNet.emissionRate mer d₀.gen baseThreeBusLoad
        (baseThreeBusNet.branchFlow d₀) = 27 := by
    rw [totalMerFootprint_def, hltot, hgtot, httot]
    norm_num
  exact ⟨hg0, hg1, hgtot, hl2, hltot, hlines, httot, hmertot⟩

/-- Numerical discrepancy witness for the transmission row of `\label{table:3bus_cf}`:
(1) the listed individual entries `-27`, `-37`, and `9` sum to `-55 ≠ -54`; and
(2) for every optimal DC OPF dispatch `d` of `baseThreeBusNet` at `baseThreeBusLoad`, the per-line
transmission footprints equal `![9 / 2, -36, -(45 / 2)] ≠ ![-27, -37, 9]` while their sum
`totalTransFootprint` equals `-54`. -/
theorem erratum2_table2_transmission_discrepancy :
    ((-27 : ℝ) + (-37) + 9 = -55 ∧ (-27 : ℝ) + (-37) + 9 ≠ -54) ∧
      ∀ d : DCOPFDispatch (Fin 3),
        baseThreeBusNet.IsDCOPFOptimal baseThreeBusLoad d →
          (fun e : Fin 3 ↦
            merLineFootprint baseThreeBusNet.fromNode baseThreeBusNet.toNode baseThreeBusMER
              (baseThreeBusNet.branchFlow d) e) = ![9 / 2, -36, -(45 / 2)] ∧
          (fun e : Fin 3 ↦
            merLineFootprint baseThreeBusNet.fromNode baseThreeBusNet.toNode baseThreeBusMER
              (baseThreeBusNet.branchFlow d) e) ≠ ![-27, -37, 9] ∧
          totalTransFootprint baseThreeBusNet.fromNode baseThreeBusNet.toNode baseThreeBusMER
            (baseThreeBusNet.branchFlow d) = -54 := by
  refine ⟨⟨by norm_num, by norm_num⟩, fun d hd ↦ ?_⟩
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ :=
    baseThreeBus_perturbed_congested 0 (δ := 0) ⟨by norm_num, by norm_num⟩
  simp only [add_zero, Function.update_eq_self] at h1 h2 h3 h4 h5 h6 h7
  rw [baseThreeBusNet_def] at hd
  have hflow_d : baseThreeBusNet.branchFlow d = ![5, 20, 25] := by
    rw [baseThreeBusNet_def,
      (threeBus_congested_unique_gen_and_flow h1 h2 h3 h4 h5 h6 h7 hd).2]
    refine ext_fin_three ?_ ?_ ?_ <;>
      simp only [baseThreeBusLoad_def, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val] <;>
      norm_num
  have hflow_eq :
      baseThreeBusNet.branchFlow d =
        baseThreeBusNet.branchFlow (threeBusCongestedDispatch 20 baseThreeBusLoad) := by
    rw [hflow_d, threeBus_base_optimal_solution.2.2.2.1]
  have hfp := threeBus_base_footprints
  rw [hflow_eq]
  refine ⟨hfp.2.2.2.2.2.1, ?_, hfp.2.2.2.2.2.2.1⟩
  rw [hfp.2.2.2.2.2.1]
  intro hcontra
  have h0 := congrFun hcontra 0
  simp only [Matrix.cons_val_zero] at h0
  norm_num at h0

end BaseThreeBus

/-! ### 3. 1-Ton $\mathrm{CO_2e}$ Comparison, Proposed Expansion, and Deliverability -/

section ExpansionAndDeliverability

/-- Electrical energy budget corresponding to `1` ton of $\mathrm{CO_2e}$ at Bus 3 on the base
three-bus grid: GHGP `AER` (`3 / 5` ton/MWh) permits `5 / 3` MWh whereas Bus 3 `MER`
(`9 / 5` ton/MWh) permits only `5 / 9` MWh, exactly one-third as much energy. -/
theorem threeBus_one_ton_energy_comparison :
    let aer := averageEmissionsRate baseThreeBusNet.emissionRate (![30, 15, 0])
    let mer3 := baseThreeBusMER 2
    1 / aer = 5 / 3 ∧ 1 / mer3 = 5 / 9 ∧ 1 / mer3 < 1 / aer ∧ 1 / aer = 3 * (1 / mer3) := by
  intro aer mer3
  have haer : aer = 3 / 5 := threeBus_base_optimal_solution.2.2.2.2.2
  have hmer3 : mer3 = 9 / 5 := by simp [mer3, baseThreeBusMER_def]
  rw [haer, hmer3]
  exact ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- Proposed `+5` MW expansion at Bus 3 paired with `+5` MW of clean capacity at Bus 2
(`15 ≤ capGen2`): because line 2--3 remains congested at `20` MW, optimal generation shifts from
`![30, 15, 0]` to `![40, 10, 0]` (clean Bus 2 output strictly drops from `15` MW to `10` MW),
system Scope 1 emissions increase by `5 * baseThreeBusMER 2 = 9` ton/h from `27` to `36` ton/h,
`AER` rises to `18 / 25` (`0.72` ton/MWh), and both GHGP location-based footprints and system-wide
`MER` footprints balance at `36` ton/h. -/
theorem threeBus_proposed_expansion {capGen2 : ℝ} (hcap : 15 ≤ capGen2) :
    let netInit := threeBusNet 100 capGen2 100 20 100
    let netExp := threeBusNet 100 (capGen2 + 5) 100 20 100
    let loadExp : Fin 3 → ℝ := ![0, 0, 50]
    let dExp := threeBusCongestedDispatch 20 loadExp
    netExp.IsDCOPFOptimal loadExp dExp ∧
      dExp.gen = ![40, 10, 0] ∧
      dExp.gen 1 < (threeBusCongestedDispatch 20 baseThreeBusLoad).gen 1 ∧
      dcopfOptimalEmissions netExp loadExp = 36 ∧
      dcopfOptimalEmissions netExp loadExp - dcopfOptimalEmissions netInit baseThreeBusLoad =
        5 * baseThreeBusMER 2 ∧
      averageEmissionsRate netExp.emissionRate dExp.gen = 18 / 25 ∧
      (∑ i : Fin 3, ghgpLocationFootprint netExp.emissionRate dExp.gen loadExp i) = 36 ∧
      totalMerFootprint netExp.fromNode netExp.toNode netExp.emissionRate baseThreeBusMER
        dExp.gen loadExp (netExp.branchFlow dExp) = 36 := by
  intro netInit netExp loadExp dExp
  have hExp := threeBus_bus3_congested (capGen1 := 100) (capGen2 := capGen2 + 5) (cap12 := 100)
    (cap23 := 20) (cap13 := 100) (L := 50) (by norm_num) (by linarith) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have hInit := threeBus_bus3_congested (capGen1 := 100) (capGen2 := capGen2) (cap12 := 100)
    (cap23 := 20) (cap13 := 100) (L := 45) (by norm_num) (by linarith) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have hoptExp : netExp.IsDCOPFOptimal loadExp dExp := hExp.1
  have hgenExp : dExp.gen = ![40, 10, 0] := by
    refine ext_fin_three ?_ ?_ ?_ <;>
      simp only [dExp, threeBusCongestedDispatch_def, loadExp, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val] <;>
      norm_num
  have hdrop : dExp.gen 1 < (threeBusCongestedDispatch 20 baseThreeBusLoad).gen 1 := by
    rw [hgenExp, threeBus_base_optimal_solution.2.1]
    norm_num
  have hemInit : dcopfOptimalEmissions netInit baseThreeBusLoad = 27 := by
    rw [baseThreeBusLoad_def, show netInit = threeBusNet 100 capGen2 100 20 100 from rfl, hInit.2]
    norm_num
  have hemExp : dcopfOptimalEmissions netExp loadExp = 36 := by
    rw [show netExp = threeBusNet 100 (capGen2 + 5) 100 20 100 from rfl,
      show loadExp = ![0, 0, 50] from rfl, hExp.2]
    norm_num
  have hdiff :
      dcopfOptimalEmissions netExp loadExp - dcopfOptimalEmissions netInit baseThreeBusLoad =
        5 * baseThreeBusMER 2 := by
    rw [hemExp, hemInit]
    simp only [baseThreeBusMER_def, Matrix.cons_val]
    norm_num
  have haerExp : averageEmissionsRate netExp.emissionRate dExp.gen = 18 / 25 := by
    rw [averageEmissionsRate_def, systemEmissions_def, totalPower_def, hgenExp,
      Fin.sum_univ_three, Fin.sum_univ_three]
    simp only [netExp, threeBusNet_def, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    norm_num
  have hghgp :
      (∑ i : Fin 3, ghgpLocationFootprint netExp.emissionRate dExp.gen loadExp i) = 36 := by
    simp only [ghgpLocationFootprint_def, locationFootprint_def, haerExp]
    rw [Fin.sum_univ_three]
    simp only [loadExp, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    norm_num
  have hmerBal :
      totalMerFootprint netExp.fromNode netExp.toNode netExp.emissionRate baseThreeBusMER
        dExp.gen loadExp (netExp.branchFlow dExp) = 36 := by
    rw [totalMerFootprint_def, totalLoadFootprint_def, totalGenFootprint_def,
      totalTransFootprint_def, hgenExp, Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three]
    simp only [merLoadFootprint_def, merGenFootprint_def, merLineFootprint_def,
      DCOPFNetwork.branchFlow_apply, netExp, threeBusNet_def, dExp, threeBusCongestedDispatch_def,
      loadExp, baseThreeBusMER_def, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    norm_num
  exact ⟨hoptExp, hgenExp, hdrop, hemExp, hdiff, haerExp, hghgp, hmerBal⟩

/-- Section 4.3 deliverability comparison at `baseThreeBusLoad = ![0, 0, 45]`:
(1) under congested line 2--3 (`cap23 = 20`, `baseThreeBusNet`), optimal emissions are `27` ton/h,
Bus 3 `MER` is `9 / 5` ton/MWh, and Bus 3 `MER` load footprint is `81` ton/h;
(2) under uncongested line 2--3 (`cap23 = 40`, `netUnc := threeBusNet 100 100 100 40 100`), clean
Bus 2 generation is deliverable to Bus 3 so optimal emissions, Bus 3 `MER`, and Bus 3 `MER` load
footprint all drop to `0`; and
(3) for any two line capacities `capA` and `capB` with the same generation profile `![30, 15, 0]`,
both `ghgpLocationFootprint` and `ghgpMarketFootprint` are invariant to `lineCap`. -/
theorem threeBus_deliverability_comparison :
    let netUnc := threeBusNet 100 100 100 40 100
    dcopfOptimalEmissions baseThreeBusNet baseThreeBusLoad = 27 ∧
      marginalEmissionsRate (dcopfOptimalEmissions baseThreeBusNet) baseThreeBusLoad 2 = 9 / 5 ∧
      merLoadFootprint baseThreeBusMER baseThreeBusLoad 2 = 81 ∧
      netUnc.IsDCOPFOptimal baseThreeBusLoad (threeBusUncongestedDispatch baseThreeBusLoad) ∧
      dcopfOptimalEmissions netUnc baseThreeBusLoad = 0 ∧
      marginalEmissionsRate (dcopfOptimalEmissions netUnc) baseThreeBusLoad 2 = 0 ∧
      merLoadFootprint
        (marginalEmissionsRate (dcopfOptimalEmissions netUnc) baseThreeBusLoad)
        baseThreeBusLoad 2 = 0 ∧
      ∀ (capA capB : ℝ) (EcGen gcGen Ec lc : Fin 3 → ℝ),
        ghgpLocationFootprint (threeBusNet 100 100 100 capA 100).emissionRate
            ![30, 15, 0] baseThreeBusLoad 2 =
          ghgpLocationFootprint (threeBusNet 100 100 100 capB 100).emissionRate
            ![30, 15, 0] baseThreeBusLoad 2 ∧
        ghgpMarketFootprint (threeBusNet 100 100 100 capA 100).emissionRate
            ![30, 15, 0] EcGen gcGen Ec lc baseThreeBusLoad 2 =
          ghgpMarketFootprint (threeBusNet 100 100 100 capB 100).emissionRate
            ![30, 15, 0] EcGen gcGen Ec lc baseThreeBusLoad 2 := by
  intro netUnc
  have hmerCong :
      marginalEmissionsRate (dcopfOptimalEmissions baseThreeBusNet) baseThreeBusLoad 2 = 9 / 5 := by
    rw [threeBus_base_marginalEmissionsRate]
    simp [baseThreeBusMER_def]
  have huncLow :=
    threeBus_uncongested_lowLoad_optimal (capGen1 := 100) (capGen2 := 100) (cap12 := 100)
      (cap23 := 40) (cap13 := 100) (L := 45) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
  have hoptUnc :
      netUnc.IsDCOPFOptimal baseThreeBusLoad (threeBusUncongestedDispatch baseThreeBusLoad) := by
    simpa only [netUnc, baseThreeBusLoad_def] using huncLow.1
  have hemUnc : dcopfOptimalEmissions netUnc baseThreeBusLoad = 0 := by
    simpa only [netUnc, baseThreeBusLoad_def] using huncLow.2.2.2.2
  have hmerUnc : marginalEmissionsRate (dcopfOptimalEmissions netUnc) baseThreeBusLoad 2 = 0 := by
    rw [show netUnc = threeBusNet 100 100 100 40 100 from rfl, baseThreeBusLoad_def]
    exact threeBus_uncongested_marginalEmissionsRate (capGen1 := 100) (capGen2 := 100)
      (cap12 := 100) (cap23 := 40) (cap13 := 100) (load := ![0, 0, 45]) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) 2
  have hfpUnc :
      merLoadFootprint
        (marginalEmissionsRate (dcopfOptimalEmissions netUnc) baseThreeBusLoad)
        baseThreeBusLoad 2 = 0 := by
    rw [merLoadFootprint_def, hmerUnc, zero_mul]
  exact ⟨threeBus_base_optimal_solution.2.2.2.2.1, hmerCong, threeBus_base_footprints.2.2.2.1,
    hoptUnc, hemUnc, hmerUnc, hfpUnc, fun _ _ _ _ _ _ ↦ ⟨rfl, rfl⟩⟩

end ExpansionAndDeliverability

end Papers.arxiv_2511_19666

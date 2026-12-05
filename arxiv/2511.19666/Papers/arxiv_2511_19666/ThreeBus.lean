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

public import Papers.arxiv_2511_19666.DCOPF

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Ruiz--Rudkevich Three-Bus DC Optimal Power Flow Network and Regime Optimality

Parametric Ruiz--Rudkevich three-bus transmission-constrained DC Optimal Power Flow (DC OPF)
network (`threeBusNet`), base-case network and demand definitions (`baseThreeBusNet`,
`baseThreeBusLoad`), closed-form congested and uncongested dispatch profiles, global cost
optimality, uniqueness of optimal generation, branch flows, and slack-referenced voltage phase
angles, optimal Scope 1 emissions and generation cost value formulas, and interior uncongested
nodal Marginal Emissions Rates (`MER`) from Sections 3.2--3.4 of `arXiv:2511.19666v1` under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2511_19666.threeBusNet`, `Papers.arxiv_2511_19666.baseThreeBusNet`,
  `Papers.arxiv_2511_19666.baseThreeBusLoad`,
  `Papers.arxiv_2511_19666.threeBusCongestedDispatch`,
  `Papers.arxiv_2511_19666.threeBusUncongestedDispatch`: parametric three-bus DC OPF network,
  base network and demand parameters, and closed-form congested and uncongested dispatches.
- `Papers.arxiv_2511_19666.threeBus_congested_isDCOPFOptimal`,
  `Papers.arxiv_2511_19666.threeBus_congested_unique_gen_and_flow`,
  `Papers.arxiv_2511_19666.threeBus_congested_unique_dispatch_of_slack`,
  `Papers.arxiv_2511_19666.threeBus_congested_dcopfOptimalEmissions`,
  `Papers.arxiv_2511_19666.threeBus_congested_dcopfOptimalCost`,
  `Papers.arxiv_2511_19666.threeBus_bus3_congested`: global optimality, uniqueness of generation,
  flows, and slack-referenced dispatch, and closed-form optimal emissions and cost in the
  congested regime where line 2--3 saturates at `cap23`.
- `Papers.arxiv_2511_19666.threeBus_uncongested_isDCOPFOptimal`,
  `Papers.arxiv_2511_19666.threeBus_uncongested_lowLoad_optimal`,
  `Papers.arxiv_2511_19666.threeBus_uncongested_marginalEmissionsRate`: global optimality,
  low-load specialization, and vanishing interior nodal `MER` in the uncongested regime.

## Source correspondence

Compiled `main.tex` (`arXiv:2511.19666v1`):
- `\label{sec:three_bus}`, `\label{fig:3bus}` (Sections 3.2--3.3):
  `Papers.arxiv_2511_19666.threeBusNet`, `Papers.arxiv_2511_19666.baseThreeBusNet`,
  `Papers.arxiv_2511_19666.baseThreeBusLoad`,
  `Papers.arxiv_2511_19666.threeBusCongestedDispatch`,
  `Papers.arxiv_2511_19666.threeBusUncongestedDispatch`,
  `Papers.arxiv_2511_19666.threeBus_congested_isDCOPFOptimal`,
  `Papers.arxiv_2511_19666.threeBus_congested_unique_gen_and_flow`,
  `Papers.arxiv_2511_19666.threeBus_congested_unique_dispatch_of_slack`,
  `Papers.arxiv_2511_19666.threeBus_congested_dcopfOptimalEmissions`,
  `Papers.arxiv_2511_19666.threeBus_congested_dcopfOptimalCost`,
  `Papers.arxiv_2511_19666.threeBus_uncongested_isDCOPFOptimal`,
  `Papers.arxiv_2511_19666.threeBus_uncongested_lowLoad_optimal`.
- `\label{sec:result_3bus}` (Section 3.4):
  `Papers.arxiv_2511_19666.threeBus_bus3_congested`,
  `Papers.arxiv_2511_19666.threeBus_uncongested_marginalEmissionsRate`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2511_19666

/-! ### Ruiz--Rudkevich Three-Bus Network and Closed-Form Global Optimality -/

section ThreeBusParametric

/-- Parametric Ruiz--Rudkevich three-bus DC OPF network (`Fin 3` buses `0, 1, 2` for Buses 1, 2, 3
and `Fin 3` directed lines `0 : 0 → 1`, `1 : 1 → 2`, `2 : 0 → 2` of unit susceptance), with gas
generator at Bus 1 (`$30`/MWh, `0.9` ton/MWh) and zero-carbon generator at Bus 2 (`$20`/MWh). -/
@[expose] noncomputable def threeBusNet (capGen1 capGen2 cap12 cap23 cap13 : ℝ) :
    DCOPFNetwork (Fin 3) (Fin 3) where
  fromNode := ![0, 1, 0]
  toNode := ![1, 2, 2]
  susceptance := fun _ ↦ 1
  lineCap := ![cap12, cap23, cap13]
  genCap := ![capGen1, capGen2, 0]
  genCost := ![30, 20, 0]
  emissionRate := ![9 / 10, 0, 0]

theorem threeBusNet_def (capGen1 capGen2 cap12 cap23 cap13 : ℝ) :
    threeBusNet capGen1 capGen2 cap12 cap23 cap13 =
      { fromNode := ![0, 1, 0]
        toNode := ![1, 2, 2]
        susceptance := fun _ ↦ 1
        lineCap := ![cap12, cap23, cap13]
        genCap := ![capGen1, capGen2, 0]
        genCost := ![30, 20, 0]
        emissionRate := ![9 / 10, 0, 0] } := rfl

/-- Base Ruiz--Rudkevich three-bus network with `100` MW capacities on Generators 1 and 2 and on
lines 1--2 and 1--3, and a `20` MW thermal limit on line 2--3. -/
@[expose] noncomputable def baseThreeBusNet : DCOPFNetwork (Fin 3) (Fin 3) :=
  threeBusNet 100 100 100 20 100

theorem baseThreeBusNet_def : baseThreeBusNet = threeBusNet 100 100 100 20 100 := rfl

/-- Base nodal load profile `![0, 0, 45]` (`45` MW data-center load at Bus 3). -/
@[expose] def baseThreeBusLoad : Fin 3 → ℝ :=
  ![0, 0, 45]

theorem baseThreeBusLoad_def : baseThreeBusLoad = ![0, 0, 45] := rfl

/-- Parametric DC OPF dispatch saturating line 2--3 at flow `cap23` for nodal demand `load`. -/
@[expose] def threeBusCongestedDispatch (cap23 : ℝ) (load : Fin 3 → ℝ) : DCOPFDispatch (Fin 3) where
  gen := ![load 0 + 2 * load 2 - 3 * cap23, 3 * cap23 + load 1 - load 2, 0]
  angle := ![load 2 - cap23, cap23, 0]

theorem threeBusCongestedDispatch_def (cap23 : ℝ) (load : Fin 3 → ℝ) :
    threeBusCongestedDispatch cap23 load =
      { gen := ![load 0 + 2 * load 2 - 3 * cap23, 3 * cap23 + load 1 - load 2, 0]
        angle := ![load 2 - cap23, cap23, 0] } := rfl

/-- Parametric uncongested DC OPF dispatch serving total demand `load 0 + load 1 + load 2` entirely
from the clean generator at Bus 2. -/
@[expose] noncomputable def threeBusUncongestedDispatch (load : Fin 3 →
  ℝ) : DCOPFDispatch (Fin 3) where
  gen := ![0, load 0 + load 1 + load 2, 0]
  angle := ![(load 2 - load 0) / 3, (load 0 + 2 * load 2) / 3, 0]

theorem threeBusUncongestedDispatch_def (load : Fin 3 → ℝ) :
    threeBusUncongestedDispatch load =
      { gen := ![0, load 0 + load 1 + load 2, 0]
        angle := ![(load 2 - load 0) / 3, (load 0 + 2 * load 2) / 3, 0] } := rfl

private lemma forall_fin_three {P : Fin 3 → Prop} : (∀ i : Fin 3, P i) ↔ P 0 ∧ P 1 ∧ P 2 :=
  ⟨fun h ↦ ⟨h 0, h 1, h 2⟩, fun ⟨h0, h1, h2⟩ i ↦
    match i with
    | ⟨0, _⟩ => h0
    | ⟨1, _⟩ => h1
    | ⟨2, _⟩ => h2⟩

private lemma ext_fin_three {α : Type*} {f g : Fin 3 → α} (h0 : f 0 = g 0) (h1 : f 1 = g 1)
    (h2 : f 2 = g 2) : f = g :=
  funext (forall_fin_three.mpr ⟨h0, h1, h2⟩)

private lemma threeBus_busSusceptance_mulVec (capGen1 capGen2 cap12 cap23 cap13 : ℝ)
    (d : DCOPFDispatch (Fin 3)) :
    let net := threeBusNet capGen1 capGen2 cap12 cap23 cap13
    Matrix.mulVec (ElectricalNetwork.busSusceptanceMatrix net.fromNode net.toNode net.susceptance)
        d.angle =
      ![net.branchFlow d 0 + net.branchFlow d 2,
        net.branchFlow d 1 - net.branchFlow d 0,
        -net.branchFlow d 1 - net.branchFlow d 2] := by
  intro net
  rw [ElectricalNetwork.busSusceptanceMatrix_def, ← Matrix.mulVec_mulVec, ← net.branchFlow_def,
    Matrix.neg_mulVec]
  refine ext_fin_three ?_ ?_ ?_ <;>
    simp only [Pi.neg_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      ElectricalNetwork.directedIncidenceMatrix_apply, net, threeBusNet_def,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;>
    (norm_num; ring)

private lemma threeBus_feasible_relations {capGen1 capGen2 cap12 cap23 cap13 : ℝ}
    {load : Fin 3 → ℝ} {d : DCOPFDispatch (Fin 3)}
    (hfeas : (threeBusNet capGen1 capGen2 cap12 cap23 cap13).IsDCOPFFeasible load d) :
    let net := threeBusNet capGen1 capGen2 cap12 cap23 cap13
    let f1 := net.branchFlow d 1
    d.gen 2 = 0 ∧
      d.gen 0 = load 0 + 2 * load 2 - 3 * f1 ∧
      d.gen 1 = 3 * f1 + load 1 - load 2 ∧
      net.branchFlow d 0 = load 2 - 2 * f1 ∧
      net.branchFlow d 2 = load 2 - f1 ∧
      net.dispatchCost d = 30 * load 0 + 20 * load 1 + 40 * load 2 - 30 * f1 ∧
      net.dispatchCost d = 20 * (load 0 + load 1 + load 2) + 10 * d.gen 0 ∧
      0 ≤ d.gen 0 ∧
      f1 ≤ cap23 := by
  intro net f1
  obtain ⟨hgen, hcap, hbal⟩ := (net.isDCOPFFeasible_iff load d).mp hfeas
  have hg0_nn : 0 ≤ d.gen 0 := (hgen 0).1
  have hg2 : d.gen 2 = 0 :=
    le_antisymm (by simpa only [net, threeBusNet_def, Matrix.cons_val] using (hgen 2).2) (hgen 2).1
  have hf1_le : f1 ≤ cap23 :=
    le_trans (le_abs_self f1)
      (by
        simpa only [f1, net, threeBusNet_def, Matrix.cons_val_one, Matrix.cons_val_zero]
          using hcap 1)
  have hf0 : net.branchFlow d 0 = d.angle 0 - d.angle 1 := by
    simp [net, threeBusNet_def]
  have hf1 : f1 = d.angle 1 - d.angle 2 := by
    simp [f1, net, threeBusNet_def]
  have hf2 : net.branchFlow d 2 = d.angle 0 - d.angle 2 := by
    simp [net, threeBusNet_def]
  rw [threeBus_busSusceptance_mulVec] at hbal
  have hb0 := congrFun hbal 0
  have hb1 := congrFun hbal 1
  have hb2 := congrFun hbal 2
  simp only [Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val] at hb0 hb1 hb2
  have hcost : net.dispatchCost d = 30 * d.gen 0 + 20 * d.gen 1 := by
    rw [DCOPFNetwork.dispatchCost_def, Fin.sum_univ_three]
    simp only [net, threeBusNet_def, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      hg2]
    ring
  refine ⟨hg2, ?_, ?_, ?_, ?_, ?_, ?_, hg0_nn, hf1_le⟩ <;> linarith

private lemma threeBus_congested_isDCOPFFeasible {capGen1 capGen2 cap12 cap23 cap13 : ℝ}
    {load : Fin 3 → ℝ} (hg1_nn : 0 ≤ 3 * cap23 + load 1 - load 2)
    (hg1_le : 3 * cap23 + load 1 - load 2 ≤ capGen2)
    (hg0_nn : 0 ≤ load 0 + 2 * load 2 - 3 * cap23)
    (hg0_le : load 0 + 2 * load 2 - 3 * cap23 ≤ capGen1) (hcap23 : 0 ≤ cap23)
    (hcap12 : |load 2 - 2 * cap23| ≤ cap12) (hcap13 : |load 2 - cap23| ≤ cap13) :
    (threeBusNet capGen1 capGen2 cap12 cap23 cap13).IsDCOPFFeasible load
      (threeBusCongestedDispatch cap23 load) := by
  set net := threeBusNet capGen1 capGen2 cap12 cap23 cap13
  set d₀ := threeBusCongestedDispatch cap23 load
  have hflow : net.branchFlow d₀ = ![load 2 - 2 * cap23, cap23, load 2 - cap23] := by
    refine ext_fin_three ?_ ?_ ?_ <;>
      simp only [DCOPFNetwork.branchFlow_apply, net, threeBusNet_def, d₀,
        threeBusCongestedDispatch_def, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val] <;>
      ring
  rw [net.isDCOPFFeasible_iff]
  refine ⟨?_, ?_, ?_⟩
  · refine forall_fin_three.mpr ⟨?_, ?_, ?_⟩ <;>
      simp only [net, threeBusNet_def, d₀, threeBusCongestedDispatch_def, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val]
    · exact ⟨hg0_nn, hg0_le⟩
    · exact ⟨hg1_nn, hg1_le⟩
    · exact ⟨le_rfl, le_rfl⟩
  · rw [hflow]
    refine forall_fin_three.mpr ⟨?_, ?_, ?_⟩ <;>
      simp only [net, threeBusNet_def, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    · exact hcap12
    · rw [abs_of_nonneg hcap23]
    · exact hcap13
  · rw [threeBus_busSusceptance_mulVec, hflow]
    refine ext_fin_three ?_ ?_ ?_ <;>
      simp only [Pi.sub_apply, d₀, threeBusCongestedDispatch_def, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val] <;>
      ring

/-- Closed-form global DC OPF optimality on the Ruiz--Rudkevich three-bus network in the congested
regime where line 2--3 saturates at `cap23`. -/
theorem threeBus_congested_isDCOPFOptimal {capGen1 capGen2 cap12 cap23 cap13 : ℝ}
    {load : Fin 3 → ℝ} (hg1_nn : 0 ≤ 3 * cap23 + load 1 - load 2)
    (hg1_le : 3 * cap23 + load 1 - load 2 ≤ capGen2)
    (hg0_nn : 0 ≤ load 0 + 2 * load 2 - 3 * cap23)
    (hg0_le : load 0 + 2 * load 2 - 3 * cap23 ≤ capGen1) (hcap23 : 0 ≤ cap23)
    (hcap12 : |load 2 - 2 * cap23| ≤ cap12) (hcap13 : |load 2 - cap23| ≤ cap13) :
    (threeBusNet capGen1 capGen2 cap12 cap23 cap13).IsDCOPFOptimal load
      (threeBusCongestedDispatch cap23 load) := by
  have hfeas₀ := threeBus_congested_isDCOPFFeasible hg1_nn hg1_le hg0_nn hg0_le hcap23 hcap12
    hcap13
  refine ⟨hfeas₀, fun d' hd' ↦ ?_⟩
  have hrel₀ := threeBus_feasible_relations hfeas₀
  have hrel' := threeBus_feasible_relations hd'
  have hf1₀ : (threeBusNet capGen1 capGen2 cap12 cap23 cap13).branchFlow
      (threeBusCongestedDispatch cap23 load) 1 = cap23 := by
    simp [threeBusNet_def, threeBusCongestedDispatch_def]
  linarith [hrel₀.2.2.2.2.2.1, hrel'.2.2.2.2.2.1, hrel'.2.2.2.2.2.2.2.2, hf1₀]

/-- Uniqueness of optimal generation and branch flows in the congested regime of the three-bus
network: every optimal DC OPF dispatch saturates line 2--3 at `cap23` and shares the exact
generation and branch-flow vectors of `threeBusCongestedDispatch cap23 load`. -/
theorem threeBus_congested_unique_gen_and_flow {capGen1 capGen2 cap12 cap23 cap13 : ℝ}
    {load : Fin 3 → ℝ} {d : DCOPFDispatch (Fin 3)} (hg1_nn : 0 ≤ 3 * cap23 + load 1 - load 2)
    (hg1_le : 3 * cap23 + load 1 - load 2 ≤ capGen2)
    (hg0_nn : 0 ≤ load 0 + 2 * load 2 - 3 * cap23)
    (hg0_le : load 0 + 2 * load 2 - 3 * cap23 ≤ capGen1) (hcap23 : 0 ≤ cap23)
    (hcap12 : |load 2 - 2 * cap23| ≤ cap12) (hcap13 : |load 2 - cap23| ≤ cap13)
    (hopt : (threeBusNet capGen1 capGen2 cap12 cap23 cap13).IsDCOPFOptimal load d) :
    d.gen = (threeBusCongestedDispatch cap23 load).gen ∧
      (threeBusNet capGen1 capGen2 cap12 cap23 cap13).branchFlow d =
        ![load 2 - 2 * cap23, cap23, load 2 - cap23] := by
  set net := threeBusNet capGen1 capGen2 cap12 cap23 cap13
  set d₀ := threeBusCongestedDispatch cap23 load
  have hfeas₀ := threeBus_congested_isDCOPFFeasible hg1_nn hg1_le hg0_nn hg0_le hcap23 hcap12
    hcap13
  have hle : net.dispatchCost d ≤ net.dispatchCost d₀ := hopt.2 d₀ hfeas₀
  have hrel₀ := threeBus_feasible_relations hfeas₀
  have hrel := threeBus_feasible_relations hopt.1
  have hf1₀ : net.branchFlow d₀ 1 = cap23 := by
    simp [net, threeBusNet_def, d₀, threeBusCongestedDispatch_def]
  have hf1_eq : net.branchFlow d 1 = cap23 := by
    linarith [hrel₀.2.2.2.2.2.1, hrel.2.2.2.2.2.1, hrel.2.2.2.2.2.2.2.2, hf1₀, hle]
  constructor
  · refine ext_fin_three ?_ ?_ ?_ <;>
      simp only [d₀, threeBusCongestedDispatch_def, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]
    · linarith [hrel.2.1, hf1_eq]
    · linarith [hrel.2.2.1, hf1_eq]
    · exact hrel.1
  · refine ext_fin_three ?_ ?_ ?_ <;>
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    · linarith [hrel.2.2.2.1, hf1_eq]
    · exact hf1_eq
    · linarith [hrel.2.2.2.2.1, hf1_eq]

/-- Uniqueness of the entire optimal DC OPF dispatch in the congested regime of the three-bus
network once the reference bus angle `d.angle 2 = 0` is fixed: every optimal dispatch equals
`threeBusCongestedDispatch cap23 load`. -/
theorem threeBus_congested_unique_dispatch_of_slack {capGen1 capGen2 cap12 cap23 cap13 : ℝ}
    {load : Fin 3 → ℝ} {d : DCOPFDispatch (Fin 3)} (hg1_nn : 0 ≤ 3 * cap23 + load 1 - load 2)
    (hg1_le : 3 * cap23 + load 1 - load 2 ≤ capGen2)
    (hg0_nn : 0 ≤ load 0 + 2 * load 2 - 3 * cap23)
    (hg0_le : load 0 + 2 * load 2 - 3 * cap23 ≤ capGen1) (hcap23 : 0 ≤ cap23)
    (hcap12 : |load 2 - 2 * cap23| ≤ cap12) (hcap13 : |load 2 - cap23| ≤ cap13)
    (hopt : (threeBusNet capGen1 capGen2 cap12 cap23 cap13).IsDCOPFOptimal load d)
    (hslack : d.angle 2 = 0) :
    d = threeBusCongestedDispatch cap23 load := by
  obtain ⟨hgen, hflow⟩ := threeBus_congested_unique_gen_and_flow hg1_nn hg1_le hg0_nn hg0_le hcap23
    hcap12 hcap13 hopt
  have hf1 := congrFun hflow 1
  have hf2 := congrFun hflow 2
  simp only [DCOPFNetwork.branchFlow_apply, threeBusNet_def, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val] at hf1 hf2
  refine DCOPFDispatch.ext hgen (ext_fin_three ?_ ?_ ?_) <;>
    simp only [threeBusCongestedDispatch_def, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val] <;>
    linarith

/-- Closed-form value of `dcopfOptimalEmissions` in the congested regime of the three-bus network:
`(9 / 10) * (load 0 + 2 * load 2 - 3 * cap23)`. -/
theorem threeBus_congested_dcopfOptimalEmissions {capGen1 capGen2 cap12 cap23 cap13 : ℝ}
    {load : Fin 3 → ℝ} (hg1_nn : 0 ≤ 3 * cap23 + load 1 - load 2)
    (hg1_le : 3 * cap23 + load 1 - load 2 ≤ capGen2)
    (hg0_nn : 0 ≤ load 0 + 2 * load 2 - 3 * cap23)
    (hg0_le : load 0 + 2 * load 2 - 3 * cap23 ≤ capGen1) (hcap23 : 0 ≤ cap23)
    (hcap12 : |load 2 - 2 * cap23| ≤ cap12) (hcap13 : |load 2 - cap23| ≤ cap13) :
    dcopfOptimalEmissions (threeBusNet capGen1 capGen2 cap12 cap23 cap13) load =
      (9 / 10) * (load 0 + 2 * load 2 - 3 * cap23) := by
  refine dcopfOptimalEmissions_eq_of_unique
    ⟨threeBusCongestedDispatch cap23 load,
      threeBus_congested_isDCOPFOptimal hg1_nn hg1_le hg0_nn hg0_le hcap23 hcap12 hcap13⟩
    fun d hd ↦ ?_
  have hgen := (threeBus_congested_unique_gen_and_flow hg1_nn hg1_le hg0_nn hg0_le hcap23 hcap12
    hcap13 hd).1
  rw [DCOPFNetwork.dispatchEmissions_def, hgen, systemEmissions_def, Fin.sum_univ_three]
  simp only [threeBusNet_def, threeBusCongestedDispatch_def, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
  ring

/-- Closed-form value of `dcopfOptimalCost` in the congested regime of the three-bus network:
`30 * load 0 + 20 * load 1 + 40 * load 2 - 30 * cap23`. -/
theorem threeBus_congested_dcopfOptimalCost {capGen1 capGen2 cap12 cap23 cap13 : ℝ}
    {load : Fin 3 → ℝ} (hg1_nn : 0 ≤ 3 * cap23 + load 1 - load 2)
    (hg1_le : 3 * cap23 + load 1 - load 2 ≤ capGen2)
    (hg0_nn : 0 ≤ load 0 + 2 * load 2 - 3 * cap23)
    (hg0_le : load 0 + 2 * load 2 - 3 * cap23 ≤ capGen1) (hcap23 : 0 ≤ cap23)
    (hcap12 : |load 2 - 2 * cap23| ≤ cap12) (hcap13 : |load 2 - cap23| ≤ cap13) :
    dcopfOptimalCost (threeBusNet capGen1 capGen2 cap12 cap23 cap13) load =
      30 * load 0 + 20 * load 1 + 40 * load 2 - 30 * cap23 := by
  have hopt := threeBus_congested_isDCOPFOptimal hg1_nn hg1_le hg0_nn hg0_le hcap23 hcap12 hcap13
  rw [dcopfOptimalCost_eq_of_isDCOPFOptimal hopt, DCOPFNetwork.dispatchCost_def,
    Fin.sum_univ_three]
  simp only [threeBusNet_def, threeBusCongestedDispatch_def, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
  ring

/-- Specialization of congested three-bus DC OPF optimality and optimal emissions to a pure Bus 3
demand profile `![0, 0, L]`. -/
theorem threeBus_bus3_congested {capGen1 capGen2 cap12 cap23 cap13 L : ℝ}
    (h1 : 0 ≤ 3 * cap23 - L) (h2 : 3 * cap23 - L ≤ capGen2) (h3 : 0 ≤ 2 * L - 3 * cap23)
    (h4 : 2 * L - 3 * cap23 ≤ capGen1) (h5 : 0 ≤ cap23) (h6 : |L - 2 * cap23| ≤ cap12)
    (h7 : |L - cap23| ≤ cap13) :
    let net := threeBusNet capGen1 capGen2 cap12 cap23 cap13
    let load : Fin 3 → ℝ := ![0, 0, L]
    net.IsDCOPFOptimal load (threeBusCongestedDispatch cap23 load) ∧
      dcopfOptimalEmissions net load = (9 / 10) * (2 * L - 3 * cap23) := by
  intro net load
  have hg1_nn : 0 ≤ 3 * cap23 + load 1 - load 2 := by
    simp only [load, Matrix.cons_val_one, Matrix.cons_val]; linarith
  have hg1_le : 3 * cap23 + load 1 - load 2 ≤ capGen2 := by
    simp only [load, Matrix.cons_val_one, Matrix.cons_val]; linarith
  have hg0_nn : 0 ≤ load 0 + 2 * load 2 - 3 * cap23 := by
    simp only [load, Matrix.cons_val_zero, Matrix.cons_val]; linarith
  have hg0_le : load 0 + 2 * load 2 - 3 * cap23 ≤ capGen1 := by
    simp only [load, Matrix.cons_val_zero, Matrix.cons_val]; linarith
  have hc12 : |load 2 - 2 * cap23| ≤ cap12 := by simpa only [load, Matrix.cons_val] using h6
  have hc13 : |load 2 - cap23| ≤ cap13 := by simpa only [load, Matrix.cons_val] using h7
  refine ⟨threeBus_congested_isDCOPFOptimal hg1_nn hg1_le hg0_nn hg0_le h5 hc12 hc13, ?_⟩
  rw [show net = threeBusNet capGen1 capGen2 cap12 cap23 cap13 from rfl,
    threeBus_congested_dcopfOptimalEmissions hg1_nn hg1_le hg0_nn hg0_le h5 hc12 hc13]
  simp only [load, Matrix.cons_val_zero, Matrix.cons_val]
  ring

/-- Closed-form global DC OPF optimality in the uncongested regime of the three-bus network: when
clean Bus 2 capacity and branch limits accommodate `threeBusUncongestedDispatch load`, Bus 2
supplies all demand at zero Scope 1 emissions and `dcopfOptimalEmissions` vanishes. -/
theorem threeBus_uncongested_isDCOPFOptimal {capGen1 capGen2 cap12 cap23 cap13 : ℝ}
    {load : Fin 3 → ℝ} (hcapGen1 : 0 ≤ capGen1) (hload_nn : 0 ≤ load 0 + load 1 + load 2)
    (hload_le : load 0 + load 1 + load 2 ≤ capGen2)
    (hcap12 : |(2 * load 0 + load 2) / 3| ≤ cap12)
    (hcap23 : |(load 0 + 2 * load 2) / 3| ≤ cap23)
    (hcap13 : |(load 2 - load 0) / 3| ≤ cap13) :
    let net := threeBusNet capGen1 capGen2 cap12 cap23 cap13
    net.IsDCOPFOptimal load (threeBusUncongestedDispatch load) ∧
      net.dispatchEmissions (threeBusUncongestedDispatch load) = 0 ∧
      dcopfOptimalEmissions net load = 0 := by
  intro net
  set d₀ := threeBusUncongestedDispatch load
  have hflow : net.branchFlow d₀ =
      ![-(2 * load 0 + load 2) / 3, (load 0 + 2 * load 2) / 3, (load 2 - load 0) / 3] := by
    refine ext_fin_three ?_ ?_ ?_ <;>
      simp only [DCOPFNetwork.branchFlow_apply, net, threeBusNet_def, d₀,
        threeBusUncongestedDispatch_def, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val] <;>
      ring
  have hfeas₀ : net.IsDCOPFFeasible load d₀ := by
    rw [net.isDCOPFFeasible_iff]
    refine ⟨?_, ?_, ?_⟩
    · refine forall_fin_three.mpr ⟨?_, ?_, ?_⟩ <;>
        simp only [net, threeBusNet_def, d₀, threeBusUncongestedDispatch_def, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val]
      · exact ⟨le_rfl, hcapGen1⟩
      · exact ⟨hload_nn, hload_le⟩
      · exact ⟨le_rfl, le_rfl⟩
    · rw [hflow]
      refine forall_fin_three.mpr ⟨?_, ?_, ?_⟩ <;>
        simp only [net, threeBusNet_def, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val]
      · rwa [neg_div, abs_neg]
      · exact hcap23
      · exact hcap13
    · rw [threeBus_busSusceptance_mulVec, hflow]
      refine ext_fin_three ?_ ?_ ?_ <;>
        simp only [Pi.sub_apply, d₀, threeBusUncongestedDispatch_def, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val] <;>
        ring
  have hopt₀ : net.IsDCOPFOptimal load d₀ := by
    refine ⟨hfeas₀, fun d' hd' ↦ ?_⟩
    have hrel₀ := threeBus_feasible_relations hfeas₀
    have hrel' := threeBus_feasible_relations hd'
    have hg0₀ : d₀.gen 0 = 0 := by simp [d₀, threeBusUncongestedDispatch_def]
    linarith [hrel₀.2.2.2.2.2.2.1, hrel'.2.2.2.2.2.2.1, hrel'.2.2.2.2.2.2.2.1, hg0₀]
  have hem₀ : net.dispatchEmissions d₀ = 0 := by
    rw [DCOPFNetwork.dispatchEmissions_def, systemEmissions_def, Fin.sum_univ_three]
    simp [net, threeBusNet_def, d₀, threeBusUncongestedDispatch_def]
  refine ⟨hopt₀, hem₀, dcopfOptimalEmissions_eq_of_unique ⟨d₀, hopt₀⟩ fun d hd ↦ ?_⟩
  have hle : net.dispatchCost d ≤ net.dispatchCost d₀ := hd.2 d₀ hfeas₀
  have hrel₀ := threeBus_feasible_relations hfeas₀
  have hrel := threeBus_feasible_relations hd.1
  have hg0₀ : d₀.gen 0 = 0 := by simp [d₀, threeBusUncongestedDispatch_def]
  have hg0 : d.gen 0 = 0 := by
    linarith [hrel₀.2.2.2.2.2.2.1, hrel.2.2.2.2.2.2.1, hrel.2.2.2.2.2.2.2.1, hg0₀, hle]
  rw [DCOPFNetwork.dispatchEmissions_def, systemEmissions_def, Fin.sum_univ_three]
  simp [net, threeBusNet_def, hg0]

/-- Low-load specialization of `threeBus_uncongested_isDCOPFOptimal` for a Bus 3 demand profile
`![0, 0, L]`: whenever `0 ≤ L ≤ capGen2`, `(1 / 3) * L ≤ cap12`, `(2 / 3) * L ≤ cap23`, and
`(1 / 3) * L ≤ cap13`, optimal generation is `![0, L, 0]` with branch flows
`![-L / 3, 2 * L / 3, L / 3]` and zero system emissions. -/
theorem threeBus_uncongested_lowLoad_optimal {capGen1 capGen2 cap12 cap23 cap13 L : ℝ}
    (hcapGen1 : 0 ≤ capGen1) (hL_nn : 0 ≤ L) (hL_gen : L ≤ capGen2)
    (hcap12 : (1 / 3) * L ≤ cap12) (hcap23 : (2 / 3) * L ≤ cap23)
    (hcap13 : (1 / 3) * L ≤ cap13) :
    let net := threeBusNet capGen1 capGen2 cap12 cap23 cap13
    let load : Fin 3 → ℝ := ![0, 0, L]
    let d₀ := threeBusUncongestedDispatch load
    net.IsDCOPFOptimal load d₀ ∧
      d₀.gen = ![0, L, 0] ∧
      net.branchFlow d₀ = ![-L / 3, 2 * L / 3, L / 3] ∧
      net.dispatchEmissions d₀ = 0 ∧
      dcopfOptimalEmissions net load = 0 := by
  intro net load d₀
  have hunc :
      net.IsDCOPFOptimal load d₀ ∧ net.dispatchEmissions d₀ = 0 ∧
        dcopfOptimalEmissions net load = 0 :=
    threeBus_uncongested_isDCOPFOptimal hcapGen1
      (by simp only [load, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; linarith)
      (by simp only [load, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; linarith)
      (by
        simp only [load, Matrix.cons_val_zero, Matrix.cons_val]
        rw [abs_of_nonneg (by positivity)]
        linarith)
      (by
        simp only [load, Matrix.cons_val_zero, Matrix.cons_val]
        rw [abs_of_nonneg (by positivity)]
        linarith)
      (by
        simp only [load, Matrix.cons_val_zero, Matrix.cons_val]
        rw [abs_of_nonneg (by positivity)]
        linarith)
  refine ⟨hunc.1, ?_, ?_, hunc.2.1, hunc.2.2⟩
  · refine ext_fin_three ?_ ?_ ?_ <;>
      simp only [d₀, threeBusUncongestedDispatch_def, load, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val];
      ring
  · refine ext_fin_three ?_ ?_ ?_ <;>
      simp only [DCOPFNetwork.branchFlow_apply, net, threeBusNet_def, d₀,
        threeBusUncongestedDispatch_def, load, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val] <;>
      ring

/-- In the interior of the uncongested regime of `threeBusNet`, `dcopfOptimalEmissions` vanishes
locally under demand perturbations at every bus, so `marginalEmissionsRate` is `0` at every bus. -/
theorem threeBus_uncongested_marginalEmissionsRate {capGen1 capGen2 cap12 cap23 cap13 : ℝ}
    {load : Fin 3 → ℝ} (hcapGen1 : 0 ≤ capGen1) (hload_pos : 0 < load 0 + load 1 + load 2)
    (hload_lt : load 0 + load 1 + load 2 < capGen2)
    (hcap12 : |(2 * load 0 + load 2) / 3| < cap12)
    (hcap23 : |(load 0 + 2 * load 2) / 3| < cap23)
    (hcap13 : |(load 2 - load 0) / 3| < cap13) (i : Fin 3) :
    marginalEmissionsRate
      (dcopfOptimalEmissions (threeBusNet capGen1 capGen2 cap12 cap23 cap13)) load i = 0 := by
  set net := threeBusNet capGen1 capGen2 cap12 cap23 cap13
  obtain ⟨h12_l, h12_u⟩ := abs_lt.mp hcap12
  obtain ⟨h23_l, h23_u⟩ := abs_lt.mp hcap23
  obtain ⟨h13_l, h13_u⟩ := abs_lt.mp hcap13
  let ε₁ := min (load 0 + load 1 + load 2) (capGen2 - (load 0 + load 1 + load 2))
  let ε₂ := min (cap12 - (2 * load 0 + load 2) / 3) (cap12 + (2 * load 0 + load 2) / 3)
  let ε₃ := min (cap23 - (load 0 + 2 * load 2) / 3) (cap23 + (load 0 + 2 * load 2) / 3)
  let ε₄ := min (cap13 - (load 2 - load 0) / 3) (cap13 + (load 2 - load 0) / 3)
  let ε := min (min ε₁ ε₂) (min ε₃ ε₄)
  have hε_pos : 0 < ε := by
    refine lt_min (lt_min (lt_min hload_pos (by linarith)) (lt_min (by linarith) (by linarith)))
      (lt_min (lt_min (by linarith) (by linarith)) (lt_min (by linarith) (by linarith)))
  have hev :
      (fun δ : ℝ ↦ dcopfOptimalEmissions net (Function.update load i (load i + δ))) =ᶠ[nhds 0]
      fun _ ↦ (0 : ℝ) := by
    refine Filter.eventuallyEq_of_mem (Ioo_mem_nhds (neg_lt_zero.mpr hε_pos) hε_pos) fun δ hδ ↦ ?_
    have hδ_lt : |δ| < ε := abs_lt.mpr hδ
    have hε1 : |δ| ≤ ε₁ :=
      le_of_lt (lt_of_lt_of_le hδ_lt (le_trans (min_le_left _ _) (min_le_left _ _)))
    have hε2 : |δ| ≤ ε₂ :=
      le_of_lt (lt_of_lt_of_le hδ_lt (le_trans (min_le_left _ _) (min_le_right _ _)))
    have hε3 : |δ| ≤ ε₃ :=
      le_of_lt (lt_of_lt_of_le hδ_lt (le_trans (min_le_right _ _) (min_le_left _ _)))
    have hε4 : |δ| ≤ ε₄ :=
      le_of_lt (lt_of_lt_of_le hδ_lt (le_trans (min_le_right _ _) (min_le_right _ _)))
    obtain ⟨hδ_l1, hδ_u1⟩ := abs_le.mp (le_trans hε1 (min_le_left _ _))
    obtain ⟨hδ_l1', hδ_u1'⟩ := abs_le.mp (le_trans hε1 (min_le_right _ _))
    obtain ⟨hδ_l2, hδ_u2⟩ := abs_le.mp (le_trans hε2 (min_le_left _ _))
    obtain ⟨hδ_l2', hδ_u2'⟩ := abs_le.mp (le_trans hε2 (min_le_right _ _))
    obtain ⟨hδ_l3, hδ_u3⟩ := abs_le.mp (le_trans hε3 (min_le_left _ _))
    obtain ⟨hδ_l3', hδ_u3'⟩ := abs_le.mp (le_trans hε3 (min_le_right _ _))
    obtain ⟨hδ_l4, hδ_u4⟩ := abs_le.mp (le_trans hε4 (min_le_left _ _))
    obtain ⟨hδ_l4', hδ_u4'⟩ := abs_le.mp (le_trans hε4 (min_le_right _ _))
    have hbds :
        ∀ j : Fin 3,
          let l' := Function.update load j (load j + δ)
          0 ≤ l' 0 + l' 1 + l' 2 ∧
            l' 0 + l' 1 + l' 2 ≤ capGen2 ∧
            |(2 * l' 0 + l' 2) / 3| ≤ cap12 ∧
            |(l' 0 + 2 * l' 2) / 3| ≤ cap23 ∧
            |(l' 2 - l' 0) / 3| ≤ cap13 := by
      refine forall_fin_three.mpr ⟨?_, ?_, ?_⟩ <;>
        simp only [Function.update_self, Function.update_of_ne (by decide : (0 : Fin 3) ≠ 1),
          Function.update_of_ne (by decide : (0 : Fin 3) ≠ 2),
          Function.update_of_ne (by decide : (1 : Fin 3) ≠ 0),
          Function.update_of_ne (by decide : (1 : Fin 3) ≠ 2),
          Function.update_of_ne (by decide : (2 : Fin 3) ≠ 0),
          Function.update_of_ne (by decide : (2 : Fin 3) ≠ 1)] <;>
        exact ⟨by linarith, by linarith, abs_le.mpr ⟨by linarith, by linarith⟩,
          abs_le.mpr ⟨by linarith, by linarith⟩, abs_le.mpr ⟨by linarith, by linarith⟩⟩
    obtain ⟨hb1, hb2, hb3, hb4, hb5⟩ := hbds i
    exact (threeBus_uncongested_isDCOPFOptimal hcapGen1 hb1 hb2 hb3 hb4 hb5).2.2
  exact marginalEmissionsRate_eq_of_hasDerivAt
    ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq hev)

end ThreeBusParametric

end Papers.arxiv_2511_19666

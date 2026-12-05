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

public import Papers.arxiv_2511_19666.SystemBalance
public import Papers.arxiv_2511_19666.DCOPF

/-!
# DC OPF Carbon Balance Integration and Merit-Order Responsiveness Analysis

DC Optimal Power Flow (DC OPF) system-wide `MER` carbon balance integration and two-generator
merit-order responsiveness under incremental load addition, formalizing Sections 4.1.2 and 4.2
of `arXiv:2511.19666v1` under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2511_19666.DCOPFNetwork.IsDCOPFFeasible.totalMerFootprint_eq`: direct bridge from
  DC OPF feasibility (`IsDCOPFFeasible`) to system-wide `MER` carbon balance
  (`totalMerFootprint = dispatchEmissions`).
- `Papers.arxiv_2511_19666.responsivenessNet`, `Papers.arxiv_2511_19666.responsivenessNet_def`,
  `Papers.arxiv_2511_19666.responsivenessDispatch`,
  `Papers.arxiv_2511_19666.responsivenessDispatch_def`,
  `Papers.arxiv_2511_19666.responsivenessNet_isDCOPFOptimal`,
  `Papers.arxiv_2511_19666.responsivenessNet_unique_gen`,
  `Papers.arxiv_2511_19666.responsivenessNet_dcopfOptimalEmissions`: four-bus merit-order DC OPF
  grid (`90` MW clean generator and `90` MW gas generator) and closed-form global optimality,
  generation uniqueness, and optimal Scope 1 emissions value function.
- `Papers.arxiv_2511_19666.responsivenessNet_mer_below_90`,
  `Papers.arxiv_2511_19666.responsivenessNet_mer_above_90`,
  `Papers.arxiv_2511_19666.responsivenessNet_mer_below_90_of_nonneg`,
  `Papers.arxiv_2511_19666.responsivenessNet_mer_above_90_of_nonneg`: exact nodal `MER` step
  transition (`0` below `90` MW to `1` above `90` MW) across the exact `lineCap = 300` interior
  `|load i| < 210` and without any per-bus upper bound for componentwise nonnegative loads.
- `Papers.arxiv_2511_19666.respLoadInit`, `Papers.arxiv_2511_19666.respLoadInit_def`,
  `Papers.arxiv_2511_19666.respLoadFinal`, `Papers.arxiv_2511_19666.respLoadFinal_def`,
  `Papers.arxiv_2511_19666.responsiveness_initial_state`,
  `Papers.arxiv_2511_19666.responsiveness_final_state`: exact GHGP location-based, GHGP
  market-based (`70` MW clean contract), and carbon-matching footprints before (`80` MW) and after
  (`100` MW) adding a `20` MW load.

## Source correspondence

Compiled `main.tex` (`arXiv:2511.19666v1`):
- Section 4.1.2 DC OPF feasibility integration:
  `Papers.arxiv_2511_19666.DCOPFNetwork.IsDCOPFFeasible.totalMerFootprint_eq`.
- Section 4.2, `\label{fig:3bus_response}`:
  `Papers.arxiv_2511_19666.responsivenessNet`, `Papers.arxiv_2511_19666.responsivenessDispatch`,
  `Papers.arxiv_2511_19666.responsivenessNet_isDCOPFOptimal`,
  `Papers.arxiv_2511_19666.responsivenessNet_unique_gen`,
  `Papers.arxiv_2511_19666.responsivenessNet_dcopfOptimalEmissions`,
  `Papers.arxiv_2511_19666.responsivenessNet_mer_below_90`,
  `Papers.arxiv_2511_19666.responsivenessNet_mer_above_90`,
  `Papers.arxiv_2511_19666.responsivenessNet_mer_below_90_of_nonneg`,
  `Papers.arxiv_2511_19666.responsivenessNet_mer_above_90_of_nonneg`,
  `Papers.arxiv_2511_19666.respLoadInit`, `Papers.arxiv_2511_19666.respLoadFinal`,
  `Papers.arxiv_2511_19666.responsiveness_initial_state`,
  `Papers.arxiv_2511_19666.responsiveness_final_state`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2511_19666

/-! ### 1. DC OPF System Balance Integration Corollary -/

section DCOPFBalance

/-- Every DC OPF feasible dispatch `d` on `net` satisfies exact system-wide `MER` carbon balance:
for any nodal marginal emissions rates `mer`, `totalMerFootprint` across loads, generators, and
DC branch flows equals `net.dispatchEmissions d`. -/
theorem DCOPFNetwork.IsDCOPFFeasible.totalMerFootprint_eq {V E_line : Type*} [Fintype V]
    [Fintype E_line] [DecidableEq V] [DecidableEq E_line] {net : DCOPFNetwork V E_line}
    {load : V → ℝ} {d : DCOPFDispatch V} (h : net.IsDCOPFFeasible load d) (mer : V → ℝ) :
    totalMerFootprint net.fromNode net.toNode net.emissionRate mer d.gen load (net.branchFlow d) =
      net.dispatchEmissions d := by
  rw [DCOPFNetwork.dispatchEmissions_def]
  exact mer_varying_system_balance net.emissionRate mer h.isNodalPowerBalanced

end DCOPFBalance

/-! ### 2. Two-Generator Merit-Order Dispatch and Responsiveness Analysis -/

section Responsiveness

/-- Four-bus merit-order DC OPF network (`Fin 4` buses `0, 1, 2, 3` and `Fin 3` tree branches
`0 → 2`, `1 → 2`, `2 → 3` of unit susceptance and `300` MW uncongested thermal capacity): Bus `0`
hosts a `90` MW zero-carbon generator (`$20`/MWh), Bus `1` hosts a `90` MW gas generator (`$30`/MWh,
`1` ton/MWh), Bus `2` hosts the existing load, and Bus `3` hosts the incremental new load. -/
@[expose] noncomputable def responsivenessNet : DCOPFNetwork (Fin 4) (Fin 3) where
  fromNode := ![0, 1, 2]
  toNode := ![2, 2, 3]
  susceptance := fun _ ↦ 1
  lineCap := fun _ ↦ 300
  genCap := ![90, 90, 0, 0]
  genCost := ![20, 30, 0, 0]
  emissionRate := ![0, 1, 0, 0]

theorem responsivenessNet_def :
    responsivenessNet =
      { fromNode := ![0, 1, 2]
        toNode := ![2, 2, 3]
        susceptance := fun _ ↦ 1
        lineCap := fun _ ↦ 300
        genCap := ![90, 90, 0, 0]
        genCost := ![20, 30, 0, 0]
        emissionRate := ![0, 1, 0, 0] } := rfl

/-- Merit-order DC OPF dispatch for `responsivenessNet` at nodal demand profile `load`, dispatching
clean Bus `0` up to `min (totalPower load) 90` first and gas Bus `1` for the residual
`max (totalPower load - 90) 0`, with exact tree phase angles referenced to Bus `2`. -/
@[expose] noncomputable def responsivenessDispatch (load : Fin 4 → ℝ) : DCOPFDispatch (Fin 4) where
  gen := ![min (totalPower load) 90, max (totalPower load - 90) 0, 0, 0]
  angle := ![min (totalPower load) 90 - load 0, max (totalPower load - 90) 0 - load 1, 0, -load 3]

theorem responsivenessDispatch_def (load : Fin 4 → ℝ) :
    responsivenessDispatch load =
      { gen := ![min (totalPower load) 90, max (totalPower load - 90) 0, 0, 0]
        angle := ![min (totalPower load) 90 - load 0, max (totalPower load - 90) 0 - load 1, 0,
          -load 3] } := rfl

private lemma forall_fin_four {P : Fin 4 → Prop} :
    (∀ i : Fin 4, P i) ↔ P 0 ∧ P 1 ∧ P 2 ∧ P 3 :=
  ⟨fun h ↦ ⟨h 0, h 1, h 2, h 3⟩, fun ⟨h0, h1, h2, h3⟩ i ↦
    match i with
    | ⟨0, _⟩ => h0
    | ⟨1, _⟩ => h1
    | ⟨2, _⟩ => h2
    | ⟨3, _⟩ => h3⟩

private lemma ext_fin_four {α : Type*} {f g : Fin 4 → α} (h0 : f 0 = g 0) (h1 : f 1 = g 1)
    (h2 : f 2 = g 2) (h3 : f 3 = g 3) : f = g :=
  funext (forall_fin_four.mpr ⟨h0, h1, h2, h3⟩)

private lemma forall_fin_three_resp {P : Fin 3 → Prop} :
    (∀ i : Fin 3, P i) ↔ P 0 ∧ P 1 ∧ P 2 :=
  ⟨fun h ↦ ⟨h 0, h 1, h 2⟩, fun ⟨h0, h1, h2⟩ i ↦
    match i with
    | ⟨0, _⟩ => h0
    | ⟨1, _⟩ => h1
    | ⟨2, _⟩ => h2⟩

private lemma min_ninety_add_max_sub (L : ℝ) : min L 90 + max (L - 90) 0 = L := by
  rcases le_or_gt L 90 with h | h
  · rw [min_eq_left h, max_eq_right (by linarith), add_zero]
  · rw [min_eq_right h.le, max_eq_left (by linarith)]
    ring

private lemma responsivenessNet_busSusceptance_mulVec (d : DCOPFDispatch (Fin 4)) :
    Matrix.mulVec
        (ElectricalNetwork.busSusceptanceMatrix responsivenessNet.fromNode
          responsivenessNet.toNode responsivenessNet.susceptance)
        d.angle =
      ![responsivenessNet.branchFlow d 0,
        responsivenessNet.branchFlow d 1,
        -responsivenessNet.branchFlow d 0 - responsivenessNet.branchFlow d 1 +
          responsivenessNet.branchFlow d 2,
        -responsivenessNet.branchFlow d 2] := by
  rw [ElectricalNetwork.busSusceptanceMatrix_def, ← Matrix.mulVec_mulVec,
    ← responsivenessNet.branchFlow_def, Matrix.neg_mulVec]
  refine ext_fin_four ?_ ?_ ?_ ?_ <;>
    simp only [Pi.neg_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      ElectricalNetwork.directedIncidenceMatrix_apply, responsivenessNet_def,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.reduceEq, ↓reduceIte] <;>
    ring

private lemma responsivenessNet_feasible_relations {load : Fin 4 → ℝ} {d : DCOPFDispatch (Fin 4)}
    (hfeas : responsivenessNet.IsDCOPFFeasible load d) :
    d.gen 2 = 0 ∧
      d.gen 3 = 0 ∧
      d.gen 0 + d.gen 1 = totalPower load ∧
      d.gen 0 ≤ min (totalPower load) 90 ∧
      responsivenessNet.dispatchCost d = 30 * totalPower load - 10 * d.gen 0 := by
  obtain ⟨hgen, _, _⟩ := (responsivenessNet.isDCOPFFeasible_iff load d).mp hfeas
  have hg2 : d.gen 2 = 0 :=
    le_antisymm (by simpa only [responsivenessNet_def, Matrix.cons_val] using (hgen 2).2) (hgen 2).1
  have hg3 : d.gen 3 = 0 :=
    le_antisymm (by simpa only [responsivenessNet_def, Matrix.cons_val] using (hgen 3).2) (hgen 3).1
  have hg0_90 : d.gen 0 ≤ 90 := by
    simpa only [responsivenessNet_def, Matrix.cons_val_zero] using (hgen 0).2
  have hg1_nn : 0 ≤ d.gen 1 := (hgen 1).1
  have hsum : totalPower load = d.gen 0 + d.gen 1 := by
    have hbal := hfeas.isNodalPowerBalanced.totalPower_load_eq_gen
    rw [hbal, totalPower_def, Fin.sum_univ_four, hg2, hg3]
    ring
  have hg0_min : d.gen 0 ≤ min (totalPower load) 90 :=
    le_min (by linarith) hg0_90
  have hcost : responsivenessNet.dispatchCost d = 30 * totalPower load - 10 * d.gen 0 := by
    rw [DCOPFNetwork.dispatchCost_def, Fin.sum_univ_four]
    simp only [responsivenessNet_def, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      hg2, hg3]
    linarith
  exact ⟨hg2, hg3, hsum.symm, hg0_min, hcost⟩

private lemma responsivenessNet_optimal_of_abs_le {load : Fin 4 → ℝ}
    (hL_nn : 0 ≤ totalPower load) (hL_le : totalPower load ≤ 180)
    (hbnd : ∀ i : Fin 4, |load i| ≤ 210) :
    responsivenessNet.IsDCOPFOptimal load (responsivenessDispatch load) ∧
      (∀ d : DCOPFDispatch (Fin 4),
        responsivenessNet.IsDCOPFOptimal load d →
          d.gen = ![min (totalPower load) 90, max (totalPower load - 90) 0, 0, 0]) ∧
      dcopfOptimalEmissions responsivenessNet load = max (totalPower load - 90) 0 := by
  set d₀ := responsivenessDispatch load
  have hmin_nn : 0 ≤ min (totalPower load) 90 := le_min hL_nn (by norm_num)
  have hmin_le : min (totalPower load) 90 ≤ 90 := min_le_right _ _
  have hmax_nn : 0 ≤ max (totalPower load - 90) 0 := le_max_right _ _
  have hmax_le : max (totalPower load - 90) 0 ≤ 90 :=
    max_le (by linarith) (by norm_num)
  obtain ⟨hl0_l, hl0_u⟩ := abs_le.mp (hbnd 0)
  obtain ⟨hl1_l, hl1_u⟩ := abs_le.mp (hbnd 1)
  obtain ⟨hl3_l, hl3_u⟩ := abs_le.mp (hbnd 3)
  have hflow :
      responsivenessNet.branchFlow d₀ =
        ![min (totalPower load) 90 - load 0, max (totalPower load - 90) 0 - load 1, load 3] := by
    funext e
    fin_cases e <;>
      simp only [DCOPFNetwork.branchFlow_apply, responsivenessNet_def, d₀,
        responsivenessDispatch_def, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;>
      ring
  have hfeas₀ : responsivenessNet.IsDCOPFFeasible load d₀ := by
    rw [responsivenessNet.isDCOPFFeasible_iff]
    refine ⟨?_, ?_, ?_⟩
    · refine forall_fin_four.mpr ⟨?_, ?_, ?_, ?_⟩ <;>
        simp only [responsivenessNet_def, d₀, responsivenessDispatch_def, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val]
      · exact ⟨hmin_nn, hmin_le⟩
      · exact ⟨hmax_nn, hmax_le⟩
      · exact ⟨le_rfl, le_rfl⟩
      · exact ⟨le_rfl, le_rfl⟩
    · rw [hflow]
      refine forall_fin_three_resp.mpr ⟨?_, ?_, ?_⟩ <;>
        simp only [responsivenessNet_def, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val]
      · exact abs_le.mpr ⟨by linarith, by linarith⟩
      · exact abs_le.mpr ⟨by linarith, by linarith⟩
      · exact abs_le.mpr ⟨by linarith, by linarith⟩
    · rw [responsivenessNet_busSusceptance_mulVec, hflow]
      have htot4 : totalPower load = load 0 + load 1 + load 2 + load 3 := by
        rw [totalPower_def, Fin.sum_univ_four]
      have hmin_max := min_ninety_add_max_sub (totalPower load)
      refine ext_fin_four ?_ ?_ ?_ ?_ <;>
        simp only [Pi.sub_apply, d₀, responsivenessDispatch_def, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val] <;>
        linarith
  have hopt₀ : responsivenessNet.IsDCOPFOptimal load d₀ := by
    refine ⟨hfeas₀, fun d' hd' ↦ ?_⟩
    have hrel₀ := responsivenessNet_feasible_relations hfeas₀
    have hrel' := responsivenessNet_feasible_relations hd'
    have hg0₀ : d₀.gen 0 = min (totalPower load) 90 := by
      simp [d₀, responsivenessDispatch_def]
    linarith [hrel₀.2.2.2.2, hrel'.2.2.2.2, hrel'.2.2.2.1, hg0₀]
  have huniq :
      ∀ d : DCOPFDispatch (Fin 4),
        responsivenessNet.IsDCOPFOptimal load d →
          d.gen = ![min (totalPower load) 90, max (totalPower load - 90) 0, 0, 0] := by
    intro d hd
    have hle : responsivenessNet.dispatchCost d ≤ responsivenessNet.dispatchCost d₀ :=
      hd.2 d₀ hfeas₀
    have hrel₀ := responsivenessNet_feasible_relations hfeas₀
    have hrel := responsivenessNet_feasible_relations hd.1
    have hg0₀ : d₀.gen 0 = min (totalPower load) 90 := by
      simp [d₀, responsivenessDispatch_def]
    have hg0 : d.gen 0 = min (totalPower load) 90 := by
      linarith [hrel₀.2.2.2.2, hrel.2.2.2.2, hrel.2.2.2.1, hg0₀, hle]
    have hmin_max := min_ninety_add_max_sub (totalPower load)
    have hg1 : d.gen 1 = max (totalPower load - 90) 0 := by
      linarith [hrel.2.2.1, hg0, hmin_max]
    refine ext_fin_four hg0 hg1 hrel.1 hrel.2.1
  refine ⟨hopt₀, huniq, dcopfOptimalEmissions_eq_of_unique ⟨d₀, hopt₀⟩ fun d hd ↦ ?_⟩
  rw [DCOPFNetwork.dispatchEmissions_def, huniq d hd, systemEmissions_def, Fin.sum_univ_four]
  simp only [responsivenessNet_def, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

private lemma abs_load_lt_two_hundred_ten_of_nonneg {load : Fin 4 → ℝ}
    (hload : ∀ i : Fin 4, 0 ≤ load i) (hL_le : totalPower load ≤ 180) (i : Fin 4) :
    |load i| < 210 := by
  have hi_le : load i ≤ totalPower load := by
    rw [totalPower_def]
    exact Finset.single_le_sum (fun j _ ↦ hload j) (Finset.mem_univ i)
  rw [abs_of_nonneg (hload i)]
  linarith

/-- For any componentwise nonnegative nodal load profile `load` with `totalPower load ≤ 180`,
`responsivenessDispatch load` is a globally cost-optimal DC OPF dispatch on `responsivenessNet`. -/
theorem responsivenessNet_isDCOPFOptimal {load : Fin 4 → ℝ} (hload : ∀ i : Fin 4, 0 ≤ load i)
    (hL_le : totalPower load ≤ 180) :
    responsivenessNet.IsDCOPFOptimal load (responsivenessDispatch load) :=
  (responsivenessNet_optimal_of_abs_le (totalPower_nonneg hload) hL_le
    (fun i ↦ (abs_load_lt_two_hundred_ten_of_nonneg hload hL_le i).le)).1

/-- Uniqueness of optimal merit-order generation on `responsivenessNet`: for any nonnegative load
profile `load` with `totalPower load ≤ 180`, every optimal DC OPF dispatch has generation vector
`![min (totalPower load) 90, max (totalPower load - 90) 0, 0, 0]`. -/
theorem responsivenessNet_unique_gen {load : Fin 4 → ℝ} {d : DCOPFDispatch (Fin 4)}
    (hload : ∀ i : Fin 4, 0 ≤ load i) (hL_le : totalPower load ≤ 180)
    (hopt : responsivenessNet.IsDCOPFOptimal load d) :
    d.gen = ![min (totalPower load) 90, max (totalPower load - 90) 0, 0, 0] :=
  (responsivenessNet_optimal_of_abs_le (totalPower_nonneg hload) hL_le
    (fun i ↦ (abs_load_lt_two_hundred_ten_of_nonneg hload hL_le i).le)).2.1 d hopt

/-- Closed-form optimal system Scope 1 emissions on `responsivenessNet`: for any nonnegative load
profile `load` with `totalPower load ≤ 180`, `dcopfOptimalEmissions responsivenessNet load` equals
`max (totalPower load - 90) 0`. -/
theorem responsivenessNet_dcopfOptimalEmissions {load : Fin 4 → ℝ}
    (hload : ∀ i : Fin 4, 0 ≤ load i) (hL_le : totalPower load ≤ 180) :
    dcopfOptimalEmissions responsivenessNet load = max (totalPower load - 90) 0 :=
  (responsivenessNet_optimal_of_abs_le (totalPower_nonneg hload) hL_le
    (fun i ↦ (abs_load_lt_two_hundred_ten_of_nonneg hload hL_le i).le)).2.2

private lemma totalPower_update_add_fin4 (load : Fin 4 → ℝ) (i : Fin 4) (δ : ℝ) :
    totalPower (Function.update load i (load i + δ)) = totalPower load + δ := by
  rw [totalPower_def, totalPower_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase _ load (Finset.mem_univ i), Function.update_self]
  have hrest : ∑ j ∈ Finset.univ.erase i, Function.update load i (load i + δ) j =
      ∑ j ∈ Finset.univ.erase i, load j :=
    Finset.sum_congr rfl fun j hj ↦ Function.update_of_ne (Finset.mem_erase.mp hj).1 _ _
  rw [hrest]
  ring

private lemma abs_update_add_le_two_hundred_ten {load : Fin 4 → ℝ}
    (hload : ∀ j : Fin 4, |load j| < 210) (i : Fin 4) (δ : ℝ)
    (hδ_l : -(210 - |load i|) ≤ δ) (hδ_u : δ ≤ 210 - |load i|) (j : Fin 4) :
    |Function.update load i (load i + δ) j| ≤ 210 := by
  by_cases hj : j = i
  · subst hj
    simp only [Function.update_self]
    have hδ_abs : |δ| ≤ 210 - |load j| := abs_le.mpr ⟨hδ_l, hδ_u⟩
    linarith [abs_add_le (load j) δ]
  · simp only [Function.update_of_ne hj]
    exact (hload j).le

/-- In the open merit-order regime `0 < totalPower load < 90` within the uncongested branch-limit
interior `|load i| < 210` at all buses, the carbon-free generator at Bus `0` is marginal and
`marginalEmissionsRate` vanishes at every bus `i : Fin 4`. -/
theorem responsivenessNet_mer_below_90 {load : Fin 4 → ℝ} (hL_pos : 0 < totalPower load)
    (hL_lt : totalPower load < 90) (hload : ∀ i : Fin 4, |load i| < 210) (i : Fin 4) :
    marginalEmissionsRate (dcopfOptimalEmissions responsivenessNet) load i = 0 := by
  let ε := min (min (totalPower load) (90 - totalPower load)) (210 - |load i|)
  have hε_pos : 0 < ε := lt_min (lt_min hL_pos (by linarith)) (sub_pos.mpr (hload i))
  have hev :
      (fun δ : ℝ ↦
        dcopfOptimalEmissions responsivenessNet (Function.update load i (load i + δ))) =ᶠ[nhds 0]
      fun _ ↦ (0 : ℝ) := by
    refine Filter.eventuallyEq_of_mem (Ioo_mem_nhds (neg_lt_zero.mpr hε_pos) hε_pos) fun δ hδ ↦ ?_
    obtain ⟨hδ_l, hδ_u⟩ := hδ
    have hε12 : ε ≤ min (totalPower load) (90 - totalPower load) := min_le_left _ _
    have hε1 : ε ≤ totalPower load := le_trans hε12 (min_le_left _ _)
    have hε2 : ε ≤ 90 - totalPower load := le_trans hε12 (min_le_right _ _)
    have hε3 : ε ≤ 210 - |load i| := min_le_right _ _
    have htot := totalPower_update_add_fin4 load i δ
    have hbnd := abs_update_add_le_two_hundred_ten hload i δ (by linarith) (by linarith)
    rw [(responsivenessNet_optimal_of_abs_le (by linarith) (by linarith) hbnd).2.2,
      max_eq_right (by linarith)]
  exact marginalEmissionsRate_eq_of_hasDerivAt
    ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq hev)

/-- In the open merit-order regime `90 < totalPower load < 180` within the uncongested branch-limit
interior `|load i| < 210` at all buses, the gas generator at Bus `1` is marginal and
`marginalEmissionsRate` equals `1` at every bus `i : Fin 4`. -/
theorem responsivenessNet_mer_above_90 {load : Fin 4 → ℝ} (hL_gt : 90 < totalPower load)
    (hL_lt : totalPower load < 180) (hload : ∀ i : Fin 4, |load i| < 210) (i : Fin 4) :
    marginalEmissionsRate (dcopfOptimalEmissions responsivenessNet) load i = 1 := by
  let ε := min (min (totalPower load - 90) (180 - totalPower load)) (210 - |load i|)
  have hε_pos : 0 < ε := lt_min (lt_min (by linarith) (by linarith)) (sub_pos.mpr (hload i))
  have hev :
      (fun δ : ℝ ↦
        dcopfOptimalEmissions responsivenessNet (Function.update load i (load i + δ))) =ᶠ[nhds 0]
      fun δ ↦
        (-90 : ℝ) + ∑ j : Fin 4,
          (fun _ : Fin 4 ↦ (1 : ℝ)) j * Function.update load i (load i + δ) j := by
    refine Filter.eventuallyEq_of_mem (Ioo_mem_nhds (neg_lt_zero.mpr hε_pos) hε_pos) fun δ hδ ↦ ?_
    obtain ⟨hδ_l, hδ_u⟩ := hδ
    have hε12 : ε ≤ min (totalPower load - 90) (180 - totalPower load) := min_le_left _ _
    have hε1 : ε ≤ totalPower load - 90 := le_trans hε12 (min_le_left _ _)
    have hε2 : ε ≤ 180 - totalPower load := le_trans hε12 (min_le_right _ _)
    have hε3 : ε ≤ 210 - |load i| := min_le_right _ _
    have htot := totalPower_update_add_fin4 load i δ
    have hbnd := abs_update_add_le_two_hundred_ten hload i δ (by linarith) (by linarith)
    rw [(responsivenessNet_optimal_of_abs_le (by linarith) (by linarith) hbnd).2.2,
      max_eq_left (by linarith), totalPower_def]
    simp only [one_mul]
    ring
  exact marginalEmissionsRate_eq_of_hasDerivAt
    ((hasDerivAt_affine_emissions (-90) (fun _ ↦ 1) load i).congr_of_eventuallyEq hev)

/-- In the open merit-order regime `0 < totalPower load < 90` for any componentwise nonnegative
nodal load profile `load`, the carbon-free generator at Bus `0` is marginal and
`marginalEmissionsRate` vanishes at every bus `i : Fin 4`. -/
theorem responsivenessNet_mer_below_90_of_nonneg {load : Fin 4 → ℝ} (hL_pos : 0 < totalPower load)
    (hL_lt : totalPower load < 90) (hload : ∀ i : Fin 4, 0 ≤ load i) (i : Fin 4) :
    marginalEmissionsRate (dcopfOptimalEmissions responsivenessNet) load i = 0 :=
  responsivenessNet_mer_below_90 hL_pos hL_lt
    (abs_load_lt_two_hundred_ten_of_nonneg hload (by linarith)) i

/-- In the open merit-order regime `90 < totalPower load < 180` for any componentwise nonnegative
nodal load profile `load`, the gas generator at Bus `1` is marginal and `marginalEmissionsRate`
equals `1` at every bus `i : Fin 4`. -/
theorem responsivenessNet_mer_above_90_of_nonneg {load : Fin 4 → ℝ} (hL_gt : 90 < totalPower load)
    (hL_lt : totalPower load < 180) (hload : ∀ i : Fin 4, 0 ≤ load i) (i : Fin 4) :
    marginalEmissionsRate (dcopfOptimalEmissions responsivenessNet) load i = 1 :=
  responsivenessNet_mer_above_90 hL_gt hL_lt
    (abs_load_lt_two_hundred_ten_of_nonneg hload (by linarith)) i

/-- Initial nodal demand profile `![0, 0, 80, 0]` (`80` MW existing load at Bus `2`). -/
@[expose] def respLoadInit : Fin 4 → ℝ :=
  ![0, 0, 80, 0]

theorem respLoadInit_def : respLoadInit = ![0, 0, 80, 0] := rfl

/-- Final nodal demand profile `![0, 0, 80, 20]` (`80` MW existing load at Bus `2` plus `20` MW new
load at Bus `3`). -/
@[expose] def respLoadFinal : Fin 4 → ℝ :=
  ![0, 0, 80, 20]

theorem respLoadFinal_def : respLoadFinal = ![0, 0, 80, 20] := rfl

/-- Initial `80` MW state on `responsivenessNet`: clean Bus `0` supplies all `80` MW at zero
Scope 1 emissions, so GHGP location-based (`AER = 0`), GHGP market-based with a `70` MW clean
contract (`RER = 0`), and carbon matching (`MER = 0` at every bus) all assign `0` ton/h footprint
to the existing load and `0` ton/h to the clean generator. -/
theorem responsiveness_initial_state :
    let d₀ := responsivenessDispatch respLoadInit
    let EcGen : Fin 1 → ℝ := ![0]
    let gcGen : Fin 1 → ℝ := ![70]
    let lc : Fin 4 → ℝ := ![0, 0, 70, 0]
    let mer : Fin 4 → ℝ := fun _ ↦ 0
    responsivenessNet.IsDCOPFOptimal respLoadInit d₀ ∧
      d₀.gen = ![80, 0, 0, 0] ∧
      dcopfOptimalEmissions responsivenessNet respLoadInit = 0 ∧
      averageEmissionsRate responsivenessNet.emissionRate d₀.gen = 0 ∧
      ghgpLocationFootprint responsivenessNet.emissionRate d₀.gen respLoadInit 2 = 0 ∧
      residualEmissionsRate responsivenessNet.emissionRate d₀.gen EcGen gcGen = 0 ∧
      ghgpMarketFootprint responsivenessNet.emissionRate d₀.gen EcGen gcGen 0 lc respLoadInit 2 =
        0 ∧
      (∀ i : Fin 4,
        marginalEmissionsRate (dcopfOptimalEmissions responsivenessNet) respLoadInit i = 0) ∧
      merLoadFootprint mer respLoadInit 2 = 0 ∧
      merGenFootprint responsivenessNet.emissionRate mer d₀.gen 0 = 0 ∧
      totalMerFootprint responsivenessNet.fromNode responsivenessNet.toNode
        responsivenessNet.emissionRate mer d₀.gen respLoadInit
        (responsivenessNet.branchFlow d₀) = 0 := by
  intro d₀ EcGen gcGen lc mer
  have hnn : ∀ i : Fin 4, 0 ≤ respLoadInit i :=
    forall_fin_four.mpr ⟨by norm_num [respLoadInit_def], by norm_num [respLoadInit_def],
      by norm_num [respLoadInit_def], by norm_num [respLoadInit_def]⟩
  have htot : totalPower respLoadInit = 80 := by
    rw [totalPower_def, Fin.sum_univ_four]; norm_num [respLoadInit_def]
  have hopt := responsivenessNet_isDCOPFOptimal hnn (by linarith)
  have hgen : d₀.gen = ![80, 0, 0, 0] := by
    refine ext_fin_four ?_ ?_ ?_ ?_ <;>
      simp only [d₀, responsivenessDispatch_def, htot, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val] <;> norm_num
  have haer : averageEmissionsRate responsivenessNet.emissionRate d₀.gen = 0 := by
    rw [averageEmissionsRate_def, systemEmissions_def, totalPower_def, hgen, Fin.sum_univ_four,
      Fin.sum_univ_four]; simp [responsivenessNet_def]
  have hrer : residualEmissionsRate responsivenessNet.emissionRate d₀.gen EcGen gcGen = 0 := by
    rw [residualEmissionsRate_def, systemEmissions_def, systemEmissions_def, totalPower_def,
      totalPower_def, hgen, Fin.sum_univ_four, Fin.sum_univ_four, Fin.sum_univ_one,
      Fin.sum_univ_one]; simp [responsivenessNet_def, EcGen, gcGen]
  have hbal :
      totalMerFootprint responsivenessNet.fromNode responsivenessNet.toNode
        responsivenessNet.emissionRate mer d₀.gen respLoadInit
        (responsivenessNet.branchFlow d₀) = 0 := by
    rw [hopt.1.totalMerFootprint_eq mer, DCOPFNetwork.dispatchEmissions_def, systemEmissions_def,
      hgen, Fin.sum_univ_four]; simp [responsivenessNet_def]
  exact ⟨hopt, hgen,
    by rw [responsivenessNet_dcopfOptimalEmissions hnn (by linarith), htot]; norm_num,
    haer, by rw [ghgpLocationFootprint_def, locationFootprint_def, haer, zero_mul], hrer,
    by rw [ghgpMarketFootprint_def, marketFootprint_def, hrer]; simp,
    responsivenessNet_mer_below_90_of_nonneg (by linarith) (by linarith) hnn,
    by simp [merLoadFootprint_def, mer],
    by rw [merGenFootprint_def, hgen]; simp [responsivenessNet_def, mer], hbal⟩

/-- Final `100` MW state (`80` MW at Bus `2` plus `20` MW new load at Bus `3`) on
`responsivenessNet`: optimal generation shifts to `![90, 10, 0, 0]` with `10` ton/h Scope 1
emissions; GHGP location-based accounting gives `AER = 1 / 10` (`8` and `2` ton/h footprints);
GHGP market-based accounting with a `70` MW clean contract gives `RER = 1 / 3` (`10 / 3` and
`20 / 3` ton/h footprints); and carbon matching jumps to `MER = 1` at all buses, assigning `80` and
`20` ton/h to the loads, `-90` ton/h to the clean generator at Bus `0`, `0` ton/h to the gas
generator at Bus `1`, and `10` ton/h net system total. -/
theorem responsiveness_final_state :
    let d₁ := responsivenessDispatch respLoadFinal
    let EcGen : Fin 1 → ℝ := ![0]
    let gcGen : Fin 1 → ℝ := ![70]
    let lc : Fin 4 → ℝ := ![0, 0, 70, 0]
    let mer : Fin 4 → ℝ := fun _ ↦ 1
    responsivenessNet.IsDCOPFOptimal respLoadFinal d₁ ∧
      d₁.gen = ![90, 10, 0, 0] ∧
      dcopfOptimalEmissions responsivenessNet respLoadFinal = 10 ∧
      averageEmissionsRate responsivenessNet.emissionRate d₁.gen = 1 / 10 ∧
      ghgpLocationFootprint responsivenessNet.emissionRate d₁.gen respLoadFinal 2 = 8 ∧
      ghgpLocationFootprint responsivenessNet.emissionRate d₁.gen respLoadFinal 3 = 2 ∧
      (∑ i : Fin 4,
        ghgpLocationFootprint responsivenessNet.emissionRate d₁.gen respLoadFinal i) = 10 ∧
      residualEmissionsRate responsivenessNet.emissionRate d₁.gen EcGen gcGen = 1 / 3 ∧
      ghgpMarketFootprint responsivenessNet.emissionRate d₁.gen EcGen gcGen 0 lc respLoadFinal 2 =
        10 / 3 ∧
      ghgpMarketFootprint responsivenessNet.emissionRate d₁.gen EcGen gcGen 0 lc respLoadFinal 3 =
        20 / 3 ∧
      (∑ i : Fin 4,
        ghgpMarketFootprint responsivenessNet.emissionRate d₁.gen EcGen gcGen 0 lc respLoadFinal
          i) = 10 ∧
      (∀ i : Fin 4,
        marginalEmissionsRate (dcopfOptimalEmissions responsivenessNet) respLoadFinal i = 1) ∧
      merLoadFootprint mer respLoadFinal 2 = 80 ∧
      merLoadFootprint mer respLoadFinal 3 = 20 ∧
      merGenFootprint responsivenessNet.emissionRate mer d₁.gen 0 = -90 ∧
      merGenFootprint responsivenessNet.emissionRate mer d₁.gen 1 = 0 ∧
      totalMerFootprint responsivenessNet.fromNode responsivenessNet.toNode
        responsivenessNet.emissionRate mer d₁.gen respLoadFinal
        (responsivenessNet.branchFlow d₁) = 10 := by
  intro d₁ EcGen gcGen lc mer
  have hnn : ∀ i : Fin 4, 0 ≤ respLoadFinal i :=
    forall_fin_four.mpr ⟨by norm_num [respLoadFinal_def], by norm_num [respLoadFinal_def],
      by norm_num [respLoadFinal_def], by norm_num [respLoadFinal_def]⟩
  have htot : totalPower respLoadFinal = 100 := by
    rw [totalPower_def, Fin.sum_univ_four]; norm_num [respLoadFinal_def]
  have hopt := responsivenessNet_isDCOPFOptimal hnn (by linarith)
  have hgen : d₁.gen = ![90, 10, 0, 0] := by
    refine ext_fin_four ?_ ?_ ?_ ?_ <;>
      simp only [d₁, responsivenessDispatch_def, htot, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val] <;> norm_num
  have haer : averageEmissionsRate responsivenessNet.emissionRate d₁.gen = 1 / 10 := by
    rw [averageEmissionsRate_def, systemEmissions_def, totalPower_def, hgen, Fin.sum_univ_four,
      Fin.sum_univ_four]; norm_num [responsivenessNet_def]
  have hrer : residualEmissionsRate responsivenessNet.emissionRate d₁.gen EcGen gcGen = 1 / 3 := by
    rw [residualEmissionsRate_def, systemEmissions_def, systemEmissions_def, totalPower_def,
      totalPower_def, hgen, Fin.sum_univ_four, Fin.sum_univ_four, Fin.sum_univ_one,
      Fin.sum_univ_one]; norm_num [responsivenessNet_def, EcGen, gcGen]
  have hmktSum :
      (∑ i : Fin 4,
        ghgpMarketFootprint responsivenessNet.emissionRate d₁.gen EcGen gcGen 0 lc respLoadFinal
          i) = 10 := by
    simp only [ghgpMarketFootprint_def]
    rw [sum_marketFootprint, hrer, systemEmissions_zero_left, htot, totalPower_def,
      Fin.sum_univ_four]; norm_num [lc]
  have hbal :
      totalMerFootprint responsivenessNet.fromNode responsivenessNet.toNode
        responsivenessNet.emissionRate mer d₁.gen respLoadFinal
        (responsivenessNet.branchFlow d₁) = 10 := by
    rw [hopt.1.totalMerFootprint_eq mer, DCOPFNetwork.dispatchEmissions_def, systemEmissions_def,
      hgen, Fin.sum_univ_four]; norm_num [responsivenessNet_def]
  refine ⟨hopt, hgen,
    by rw [responsivenessNet_dcopfOptimalEmissions hnn (by linarith), htot]; norm_num, haer, ?_,
    ?_, by rw [sum_ghgpLocationFootprint_eq_aer_mul_totalLoad, haer, htot]; norm_num, hrer, ?_,
    ?_, hmktSum, responsivenessNet_mer_above_90_of_nonneg (by linarith) (by linarith) hnn, ?_, ?_,
    ?_, ?_, hbal⟩
  · rw [ghgpLocationFootprint_def, locationFootprint_def, haer]; norm_num [respLoadFinal_def]
  · rw [ghgpLocationFootprint_def, locationFootprint_def, haer]; norm_num [respLoadFinal_def]
  · rw [ghgpMarketFootprint_def, marketFootprint_def, hrer]; norm_num [lc, respLoadFinal_def]
  · rw [ghgpMarketFootprint_def, marketFootprint_def, hrer]; norm_num [lc, respLoadFinal_def]
  · rw [merLoadFootprint_def]; norm_num [mer, respLoadFinal_def]
  · rw [merLoadFootprint_def]; norm_num [mer, respLoadFinal_def]
  · rw [merGenFootprint_def, hgen]; norm_num [responsivenessNet_def, mer]
  · rw [merGenFootprint_def, hgen]; norm_num [responsivenessNet_def, mer]

end Responsiveness

end Papers.arxiv_2511_19666

module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Eléa Prat, Richard Martin Lusby, and Pierre
Pinson, "Sufficient A Priori Conditions for the Linear Relaxation of the Energy Storage Scheduling
Problem", arXiv:2508.12999 (v1), https://arxiv.org/abs/2508.12999v1. Original paper copyright
(c) 2025 Eléa Prat, Richard Martin Lusby, and Pierre Pinson, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Papers.arxiv_2508_12999.IdealCases

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A Posteriori and Sufficient A Priori Conditions for Inexact Relaxation

This module formalizes Subsections 4.1–4.3 and Appendices C–E of Eléa Prat, Richard Martin Lusby,
and Pierre Pinson (`arXiv:2508.12999v1`).

## Main declarations

- **Single-period net-energy characterization**:
  `Papers.arxiv_2508_12999.EnergyStorage.hasSimultaneousCDAt_iff_netStateStep_ne`,
  `Papers.arxiv_2508_12999.EnergyStorage.lemma1`,
  `Papers.arxiv_2508_12999.EnergyStorage.lemma1_iff`, and
  `Papers.arxiv_2508_12999.EnergyStorage.lemma1_cross_solution_counterexample`.
- **Single-period and multi-period inexactness conditions**:
  `Papers.arxiv_2508_12999.EnergyStorage.corol2`,
  `Papers.arxiv_2508_12999.EnergyStorage.corol2_of_rho_eq_one`,
  `Papers.arxiv_2508_12999.EnergyStorage.IsLongestNegPriceInterval`,
  `Papers.arxiv_2508_12999.EnergyStorage.maxNegRunLength`,
  `Papers.arxiv_2508_12999.EnergyStorage.theorem1BoundarySet`,
  `Papers.arxiv_2508_12999.EnergyStorage.theorem1DisjointBoundarySet`,
  `Papers.arxiv_2508_12999.EnergyStorage.theorem1_of_disjoint`, and
  `Papers.arxiv_2508_12999.EnergyStorage.theorem1`.

## Source correspondence

Anchored to `sections/sections.tex` (`arXiv:2508.12999v1`),
Subsections 4.1–4.3 (Lemma 1 `\label{lemma1}`, Corollary 2 `\label{corol2}`, Theorem 1
`\label{theorem1}`) and `sections/appendix.tex`, Appendices C–E.

## Formalization Notes

In Lemma 1 (`sections.tex:412-415`), the interior-step condition determines simultaneous charge and
discharge for each individual LP-optimal schedule (`lemma1_iff`) and across optimal schedules
sharing the same state step (`lemma1`); under tied negative prices, distinct LP-optimal schedules
can have different state steps at `t` (`lemma1_cross_solution_counterexample`). Condition 2 of
Theorem 1 (`sections.tex:518`) omits `T^C ∩ T^D = ∅` (`theorem1_of_disjoint` generalizes
`theorem1`); see `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2508_12999.EnergyStorage

variable {T : ℕ}

/-! ### Feasible ray perturbation and single-period net-energy characterization -/

private def prevZero (f : Fin T → ℝ) (k : Fin T) : ℝ :=
  if k.1 = 0 then 0 else f ⟨k.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) k.2⟩
private noncomputable def rayStep (val dir lo hi : ℝ) : ℝ :=
  if dir < 0 then (val - lo) / (-dir) else if 0 < dir then (hi - val) / dir else 1

private lemma rayStep_pos {val dir lo hi : ℝ}
    (hneg : dir < 0 → lo < val) (hpos : 0 < dir → val < hi) : 0 < rayStep val dir lo hi := by
  dsimp [rayStep]; split_ifs with h1 h2
  · exact div_pos (sub_pos.mpr (hneg h1)) (neg_pos.mpr h1)
  · exact div_pos (sub_pos.mpr (hpos h2)) h2
  · exact zero_lt_one

private lemma mem_Icc_of_le_rayStep {val dir lo hi ε : ℝ}
    (hlo : lo ≤ val) (hhi : val ≤ hi) (hε0 : 0 ≤ ε) (hε : ε ≤ rayStep val dir lo hi) :
    lo ≤ val + ε * dir ∧ val + ε * dir ≤ hi := by
  dsimp [rayStep] at hε; split_ifs at hε with h1 h2
  · exact ⟨by linarith [(le_div_iff₀ (neg_pos.mpr h1)).mp hε],
      by linarith [mul_nonpos_of_nonneg_of_nonpos hε0 h1.le]⟩
  · exact ⟨by linarith [mul_nonneg hε0 h2.le], by linarith [(le_div_iff₀ h2).mp hε]⟩
  · simp [le_antisymm (not_lt.mp h2) (not_lt.mp h1), hlo, hhi]

private lemma not_isLPOptimal_of_feasible_dir {S : EnergyStorage T} {C : Fin T → ℝ}
    {x : StorageSchedule T} (hxOpt : IsLPOptimal S C x) (ws uc ud : Fin T → ℝ)
    (hdyn : ∀ k, ws k = S.rho * prevZero ws k + S.dt * (S.etaC * uc k - (1 / S.etaD) * ud k))
    (hs : ∀ k, 0 ≤ ws k ∧ (0 < ws k → x.state k < S.sMax))
    (hc : ∀ k, (uc k < 0 → 0 < x.charge k) ∧ (0 < uc k → x.charge k < S.pCMax))
    (hd : ∀ k, (ud k < 0 → 0 < x.discharge k) ∧ (0 < ud k → x.discharge k < S.pDMax))
    (hprof : 0 < ∑ k : Fin T, S.dt * C k * (ud k - uc k)) : False := by
  obtain ⟨hx, hxMax⟩ := (isLPOptimal_def S C x).mp hxOpt
  let stepFn (k : Fin T) : ℝ := min (rayStep (x.state k) (ws k) S.sMin S.sMax)
    (min (rayStep (x.charge k) (uc k) 0 S.pCMax) (rayStep (x.discharge k) (ud k) 0 S.pDMax))
  have hne : (Finset.univ : Finset (Fin T)).Nonempty := ⟨⟨0, S.horizon_pos⟩, Finset.mem_univ _⟩
  obtain ⟨k₀, _, hε_eq⟩ := Finset.exists_mem_eq_inf' hne stepFn
  let ε : ℝ := Finset.univ.inf' hne stepFn
  have hε_pos : 0 < ε := by
    change 0 < Finset.univ.inf' hne stepFn; rw [hε_eq]
    exact lt_min (rayStep_pos (fun h ↦ absurd h (not_lt.mpr (hs k₀).1)) (hs k₀).2)
      (lt_min (rayStep_pos (hc k₀).1 (hc k₀).2) (rayStep_pos (hd k₀).1 (hd k₀).2))
  let y : StorageSchedule T :=
    { state := fun k ↦ x.state k + ε * ws k
      charge := fun k ↦ x.charge k + ε * uc k
      discharge := fun k ↦ x.discharge k + ε * ud k }
  have hyFeas : IsLPFeasible S y := (isLPFeasible_iff S y).mpr ⟨fun k ↦ by
      have hprev : prevState S y k = prevState S x k + ε * prevZero ws k := by
        rw [prevState_def, prevState_def]; dsimp [y, prevZero]; split_ifs <;> ring
      dsimp [y]; rw [hprev, hx.state_eq k, hdyn k]; ring,
    fun k ↦ mem_Icc_of_le_rayStep (hx.sMin_le_state k) (hx.state_le_sMax k) hε_pos.le
      ((Finset.inf'_le stepFn (Finset.mem_univ k)).trans (min_le_left _ _)),
    fun k ↦ mem_Icc_of_le_rayStep (hx.charge_nonneg k) (hx.charge_le k) hε_pos.le
      (((Finset.inf'_le stepFn (Finset.mem_univ k)).trans (min_le_right _ _)).trans
        (min_le_left _ _)),
    fun k ↦ mem_Icc_of_le_rayStep (hx.discharge_nonneg k) (hx.discharge_le k) hε_pos.le
      (((Finset.inf'_le stepFn (Finset.mem_univ k)).trans (min_le_right _ _)).trans
        (min_le_right _ _))⟩
  have hdiff : profit S C y - profit S C x = ε * ∑ k : Fin T, S.dt * C k * (ud k - uc k) := by
    rw [profit_def, profit_def, ← Finset.sum_sub_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by dsimp [y]; ring
  linarith [hxMax y hyFeas, mul_pos hε_pos hprof]

/-- Every LP-feasible schedule satisfies `-maxNetDischargeStep ≤ netStateStep S x t` and
`netStateStep S x t ≤ maxNetChargeStep`. -/
theorem netStateStep_bounds {S : EnergyStorage T} {x : StorageSchedule T}
    (hx : IsLPFeasible S x) (t : Fin T) :
    -S.maxNetDischargeStep ≤ netStateStep S x t ∧ netStateStep S x t ≤ S.maxNetChargeStep := by
  rw [hx.netStateStep_eq t, S.maxNetDischargeStep_def, S.maxNetChargeStep_def]
  have hc0 := mul_nonneg S.etaC_pos.le (hx.charge_nonneg t)
  have hc1 := mul_le_mul_of_nonneg_left (hx.charge_le t) S.etaC_pos.le
  have hd0 := mul_nonneg (one_div_pos.mpr S.etaD_pos).le (hx.discharge_nonneg t)
  have hd1 := mul_le_mul_of_nonneg_left (hx.discharge_le t) (one_div_pos.mpr S.etaD_pos).le
  exact ⟨by linarith [mul_le_mul_of_nonneg_left (by linarith :
      -((1 / S.etaD) * S.pDMax) ≤ S.etaC * x.charge t - (1 / S.etaD) * x.discharge t) S.dt_pos.le],
    by linarith [mul_le_mul_of_nonneg_left (by linarith :
      S.etaC * x.charge t - (1 / S.etaD) * x.discharge t ≤ S.etaC * S.pCMax) S.dt_pos.le]⟩

/-- Attaining `maxNetChargeStep` forces maximum charging power and zero discharging power. -/
theorem charge_eq_pCMax_and_discharge_eq_zero_of_netStateStep_eq {S : EnergyStorage T}
    {x : StorageSchedule T} {t : Fin T} (hx : IsLPFeasible S x)
    (h : netStateStep S x t = S.maxNetChargeStep) : x.charge t = S.pCMax ∧ x.discharge t = 0 := by
  rw [hx.netStateStep_eq t, S.maxNetChargeStep_def] at h
  have hflow := mul_left_cancel₀ S.dt_ne_zero (by linarith :
    S.dt * (S.etaC * x.charge t - (1 / S.etaD) * x.discharge t) = S.dt * (S.etaC * S.pCMax))
  have hc1 := mul_le_mul_of_nonneg_left (hx.charge_le t) S.etaC_pos.le
  have hd0 := mul_nonneg (one_div_pos.mpr S.etaD_pos).le (hx.discharge_nonneg t)
  exact ⟨mul_left_cancel₀ S.etaC_ne_zero (by linarith), (mul_eq_zero.mp (by linarith :
    (1 / S.etaD) * x.discharge t = 0)).resolve_left (ne_of_gt (one_div_pos.mpr S.etaD_pos))⟩

/-- Attaining `-maxNetDischargeStep` forces zero charging power and maximum discharging power. -/
theorem charge_eq_zero_and_discharge_eq_pDMax_of_netStateStep_eq {S : EnergyStorage T}
    {x : StorageSchedule T} {t : Fin T} (hx : IsLPFeasible S x)
    (h : netStateStep S x t = -S.maxNetDischargeStep) :
    x.charge t = 0 ∧ x.discharge t = S.pDMax := by
  rw [hx.netStateStep_eq t, S.maxNetDischargeStep_def] at h
  have hflow := mul_left_cancel₀ S.dt_ne_zero (by linarith :
    S.dt * (S.etaC * x.charge t - (1 / S.etaD) * x.discharge t) = S.dt * -((1 / S.etaD) * S.pDMax))
  have hc0 := mul_nonneg S.etaC_pos.le (hx.charge_nonneg t)
  have hd1 := mul_le_mul_of_nonneg_left (hx.discharge_le t) (one_div_pos.mpr S.etaD_pos).le
  exact ⟨(mul_eq_zero.mp (by linarith : S.etaC * x.charge t = 0)).resolve_left S.etaC_ne_zero,
    mul_left_cancel₀ (ne_of_gt (one_div_pos.mpr S.etaD_pos)) (by linarith)⟩

/-- Attaining either extreme net energy step precludes simultaneous charge and discharge at `t`. -/
theorem not_hasSimultaneousCDAt_of_netStateStep_eq_max {S : EnergyStorage T}
    {x : StorageSchedule T} {t : Fin T} (hx : IsLPFeasible S x)
    (h : netStateStep S x t = S.maxNetChargeStep ∨ netStateStep S x t = -S.maxNetDischargeStep) :
    ¬ HasSimultaneousCDAt x t := by
  rw [hasSimultaneousCDAt_def]; rcases h with hmax | hmin
  · exact fun hsim ↦ by
      linarith [(charge_eq_pCMax_and_discharge_eq_zero_of_netStateStep_eq hx hmax).2, hsim.2]
  · exact fun hsim ↦ by
      linarith [(charge_eq_zero_and_discharge_eq_pDMax_of_netStateStep_eq hx hmin).1, hsim.1]

/-- Under `η < 1` and `C t < 0`, any LP-optimal schedule with strictly interior net energy step at
`t` exhibits simultaneous charging and discharging at `t`. -/
theorem hasSimultaneousCDAt_of_netStateStep_interior {S : EnergyStorage T} {C : Fin T → ℝ}
    {x : StorageSchedule T} {t : Fin T} (hlossy : S.roundTripEff < 1) (hx : IsLPOptimal S C x)
    (hCt : C t < 0) (hlow : -S.maxNetDischargeStep < netStateStep S x t)
    (hhigh : netStateStep S x t < S.maxNetChargeStep) : HasSimultaneousCDAt x t := by
  classical
  have hxFeas := ((isLPOptimal_def S C x).mp hx).1; by_contra hnsim
  have hc_lt : x.charge t < S.pCMax := lt_of_le_of_ne (hxFeas.charge_le t) fun hc_eq ↦ by
    have hd0 := le_antisymm (not_lt.mp fun hd_pos ↦ hnsim ((hasSimultaneousCDAt_iff x t).mpr
      ⟨hc_eq.symm ▸ S.pCMax_pos, hd_pos⟩)) (hxFeas.discharge_nonneg t)
    have hs : netStateStep S x t = S.maxNetChargeStep := by
      rw [hxFeas.netStateStep_eq t, hc_eq, hd0, S.maxNetChargeStep_def]; ring
    linarith
  have hd_lt : x.discharge t < S.pDMax := lt_of_le_of_ne (hxFeas.discharge_le t) fun hd_eq ↦ by
    have hc0 := le_antisymm (not_lt.mp fun hc_pos ↦ hnsim ((hasSimultaneousCDAt_iff x t).mpr
      ⟨hc_pos, hd_eq.symm ▸ S.pDMax_pos⟩)) (hxFeas.charge_nonneg t)
    have hs : netStateStep S x t = -S.maxNetDischargeStep := by
      rw [hxFeas.netStateStep_eq t, hc0, hd_eq, S.maxNetDischargeStep_def]; ring
    linarith
  let uc (k : Fin T) : ℝ := if k = t then 1 / S.roundTripEff else 0
  let ud (k : Fin T) : ℝ := if k = t then 1 else 0
  refine not_isLPOptimal_of_feasible_dir hx (fun _ ↦ 0) uc ud (fun k ↦ ?_)
    (fun _ ↦ ⟨le_rfl, fun h ↦ absurd h (lt_irrefl 0)⟩) (fun k ↦ ?_) (fun k ↦ ?_) ?_
  · have h0 : prevZero (fun _ : Fin T ↦ (0 : ℝ)) k = 0 := by dsimp [prevZero]; split_ifs <;> rfl
    rw [h0]; dsimp [uc, ud]; split_ifs
    · rw [S.roundTripEff_def]; have := S.etaC_ne_zero; have := S.etaD_ne_zero; field_simp; ring
    · ring
  · dsimp [uc]; split_ifs with hkt
    · exact ⟨fun h ↦ absurd h (not_lt.mpr (one_div_pos.mpr S.roundTripEff_pos).le),
        fun _ ↦ hkt ▸ hc_lt⟩
    · exact ⟨fun h ↦ absurd h (lt_irrefl 0), fun h ↦ absurd h (lt_irrefl 0)⟩
  · dsimp [ud]; split_ifs with hkt
    · exact ⟨fun h ↦ by linarith, fun _ ↦ hkt ▸ hd_lt⟩
    · exact ⟨fun h ↦ absurd h (lt_irrefl 0), fun h ↦ absurd h (lt_irrefl 0)⟩
  · rw [Finset.sum_eq_single t (fun k _ hkt ↦ by simp [uc, ud, hkt])
      (fun h ↦ absurd (Finset.mem_univ t) h)]; dsimp [uc, ud]; simp only [↓reduceIte]
    linarith [mul_pos (mul_pos S.dt_pos (neg_pos.mpr hCt))
      (sub_pos.mpr (one_lt_one_div S.roundTripEff_pos hlossy))]

/-- Under `η < 1` and `C t < 0`, simultaneous charge and discharge occurs at `t` iff
`netStateStep S x t` equals neither `maxNetChargeStep` nor `-maxNetDischargeStep`. -/
theorem hasSimultaneousCDAt_iff_netStateStep_ne {S : EnergyStorage T} {C : Fin T → ℝ}
    {x : StorageSchedule T} {t : Fin T} (hlossy : S.roundTripEff < 1) (hx : IsLPOptimal S C x)
    (hCt : C t < 0) : HasSimultaneousCDAt x t ↔
      netStateStep S x t ≠ S.maxNetChargeStep ∧ netStateStep S x t ≠ -S.maxNetDischargeStep := by
  have hxFeas : IsLPFeasible S x := ((isLPOptimal_def S C x).mp hx).1
  refine ⟨fun hsim ↦ ⟨fun h1 ↦ not_hasSimultaneousCDAt_of_netStateStep_eq_max hxFeas (Or.inl h1)
    hsim, fun h2 ↦ not_hasSimultaneousCDAt_of_netStateStep_eq_max hxFeas (Or.inr h2) hsim⟩,
    fun ⟨hne1, hne2⟩ ↦ ?_⟩
  obtain ⟨hlow_le, hhigh_le⟩ := netStateStep_bounds hxFeas t
  exact hasSimultaneousCDAt_of_netStateStep_interior hlossy hx hCt
    (lt_of_le_of_ne hlow_le (Ne.symm hne2)) (lt_of_le_of_ne hhigh_le hne1)

/-- At `t ∈ negPriceSet C` under `IsLossyAndNegPrice`, attaining either extreme net step precludes
simultaneous charge and discharge, whereas otherwise every LP-optimal schedule with the same state
trajectory exhibits simultaneous charge and discharge at `t`. -/
theorem lemma1 {S : EnergyStorage T} {C : Fin T → ℝ} {x : StorageSchedule T} {t : Fin T}
    (hass : S.IsLossyAndNegPrice C) (hx : IsLPOptimal S C x) (ht : t ∈ negPriceSet C) :
    ((netStateStep S x t = S.maxNetChargeStep ∨ netStateStep S x t = -S.maxNetDischargeStep) →
        ¬ HasSimultaneousCDAt x t) ∧
      (¬ (netStateStep S x t = S.maxNetChargeStep ∨ netStateStep S x t = -S.maxNetDischargeStep) →
        ∀ y : StorageSchedule T, IsLPOptimal S C y → y.state = x.state →
          HasSimultaneousCDAt y t) := by
  refine ⟨not_hasSimultaneousCDAt_of_netStateStep_eq_max (((isLPOptimal_def S C x).mp hx).1),
    fun hnot y hy hstate ↦ ?_⟩; push Not at hnot
  have hprev : prevState S y t = prevState S x t := by rw [prevState_def, prevState_def, hstate]
  have hstep : netStateStep S y t = netStateStep S x t := by
    rw [netStateStep_def, netStateStep_def, hstate, hprev]
  exact (hasSimultaneousCDAt_iff_netStateStep_ne ((isLossyAndNegPrice_def S C).mp hass).1 hy
    ((mem_negPriceSet C).mp ht)).mpr ⟨hstep ▸ hnot.1, hstep ▸ hnot.2⟩

/-- Equivalence characterization of simultaneous charge and discharge at `t ∈ negPriceSet C`. -/
theorem lemma1_iff {S : EnergyStorage T} {C : Fin T → ℝ} {x : StorageSchedule T} {t : Fin T}
    (hass : S.IsLossyAndNegPrice C) (hx : IsLPOptimal S C x) (ht : t ∈ negPriceSet C) :
    HasSimultaneousCDAt x t ↔
      netStateStep S x t ≠ S.maxNetChargeStep ∧ netStateStep S x t ≠ -S.maxNetDischargeStep :=
  hasSimultaneousCDAt_iff_netStateStep_ne
    ((isLossyAndNegPrice_def S C).mp hass).1 hx ((mem_negPriceSet C).mp ht)

/-- Under tied strictly negative prices (`C = (-1, -1)`), one LP-optimal schedule `x` can have a
strictly interior net step at `t = 0` while another LP-optimal schedule `y` with a distinct state
trajectory attains `maxNetChargeStep` at `t = 0` without simultaneous charge and discharge at
`t = 0`. -/
theorem lemma1_cross_solution_counterexample :
    ∃ (S : EnergyStorage 2) (C : Fin 2 → ℝ) (x y : StorageSchedule 2),
      S.IsLeakageRecoverable ∧ S.IsLossyAndNegPrice C ∧ (0 : Fin 2) ∈ negPriceSet C ∧
      IsLPOptimal S C x ∧ IsLPOptimal S C y ∧
      netStateStep S x 0 ≠ S.maxNetChargeStep ∧ netStateStep S x 0 ≠ -S.maxNetDischargeStep ∧
      HasSimultaneousCDAt x 0 ∧ ¬ HasSimultaneousCDAt y 0 := by
  let dev : StorageDevice :=
    { dt := 1, sMin := 0, sMax := 1, sInit := 0
      etaC := 1, etaD := 1 / 2, rho := 1, pCMax := 1, pDMax := 1 / 2 }
  let S : EnergyStorage 2 := EnergyStorage.mk dev
    (by rw [StorageDevice.isAdmissible_iff]; dsimp [dev]; norm_num)
  let C : Fin 2 → ℝ := ![-1, -1]
  let x : StorageSchedule 2 :=
    { state := ![1 / 2, 1], charge := ![1, 1], discharge := ![1 / 4, 1 / 4] }
  let y : StorageSchedule 2 := { state := ![1, 1], charge := ![1, 1], discharge := ![0, 1 / 2] }
  have hrec : S.IsLeakageRecoverable := S.isLeakageRecoverable_of_rho_eq_one (by simp [S, dev])
  have hass : S.IsLossyAndNegPrice C :=
    (S.isLossyAndNegPrice_iff C).mpr ⟨by simp [S, dev]; norm_num, ⟨0, by simp [C]⟩⟩
  have hub : ∀ z : StorageSchedule 2, IsLPFeasible S z → profit S C z ≤ 3 / 2 := fun z hz ↦ by
    have h0 := hz.state_eq 0; have h1 := hz.state_eq 1
    have hp1 : prevState S z 1 = z.state 0 := prevState_succ S z 0
    rw [prevState_zero] at h0; rw [hp1] at h1
    have hc0 := hz.charge_le 0; have hc1 := hz.charge_le 1; have hs1 := hz.state_le_sMax 1
    rw [profit_def, Fin.sum_univ_two]
    simp only [S, dev, dt_mk, sInit_mk, sMax_mk, etaC_mk, etaD_mk, rho_mk, pCMax_mk, C,
      Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1 hc0 hc1 hs1 ⊢
    linarith
  have hxFeas : IsLPFeasible S x := by
    rw [isLPFeasible_iff]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> (rintro ⟨_ | _ | k, hk⟩ <;> try omega) <;>
      simp [S, dev, x, prevState_def] <;> norm_num
  have hyFeas : IsLPFeasible S y := by
    rw [isLPFeasible_iff]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> (rintro ⟨_ | _ | k, hk⟩ <;> try omega) <;>
      simp [S, dev, y, prevState_def]
  have hxOpt : IsLPOptimal S C x := (isLPOptimal_def S C x).mpr ⟨hxFeas, fun z hz ↦ by
    have hpx : profit S C x = 3 / 2 := by
      rw [profit_def, Fin.sum_univ_two]; simp [S, dev, C, x]; norm_num
    linarith [hub z hz]⟩
  have hyOpt : IsLPOptimal S C y := (isLPOptimal_def S C y).mpr ⟨hyFeas, fun z hz ↦ by
    have hpy : profit S C y = 3 / 2 := by
      rw [profit_def, Fin.sum_univ_two]; simp [S, dev, C, y]; norm_num
    linarith [hub z hz]⟩
  refine ⟨S, C, x, y, hrec, hass, by simp [C], hxOpt, hyOpt, ?_, ?_, ?_, ?_⟩
  · rw [netStateStep_def, prevState_zero, S.maxNetChargeStep_def]; norm_num [S, dev, x]
  · rw [netStateStep_def, prevState_zero, S.maxNetDischargeStep_def]; norm_num [S, dev, x]
  · rw [hasSimultaneousCDAt_def]; simp [x]
  · rw [hasSimultaneousCDAt_def]; simp [y]

/-! ### First sufficient condition for inexact relaxation -/

/-- When one period of maximum charging from `S̲` exceeds `S̄` and one period of maximum
discharging from `S̄` drops below `S̲`, LP-optimal schedules exist and all exhibit simultaneous
charge and discharge on `negPriceSet C`. -/
theorem corol2_exists_optimal_and_forall_simultaneous {S : EnergyStorage T} {C : Fin T → ℝ}
    (hass : S.IsLossyAndNegPrice C) (hcharge : S.rho * S.sMin + S.maxNetChargeStep > S.sMax)
    (hdischarge : S.rho * S.sMax - S.maxNetDischargeStep < S.sMin) :
    (∃ x : StorageSchedule T, IsLPOptimal S C x) ∧
      ∀ x : StorageSchedule T, IsLPOptimal S C x →
        ∀ t ∈ negPriceSet C, HasSimultaneousCDAt x t := by
  refine ⟨exists_isLPOptimal_of_isLeakageRecoverable S C
    (S.isLeakageRecoverable_of_charge_exceeds_sMax hcharge), fun x hx t ht ↦ ?_⟩
  have hxFeas : IsLPFeasible S x := ((isLPOptimal_def S C x).mp hx).1
  rw [lemma1_iff hass hx ht]; refine ⟨fun hmax ↦ ?_, fun hmin ↦ ?_⟩
  · rw [netStateStep_def] at hmax; linarith [hxFeas.state_le_sMax t,
      mul_le_mul_of_nonneg_left (hxFeas.sMin_le_prevState t) S.rho_nonneg]
  · rw [netStateStep_def] at hmin; linarith [hxFeas.sMin_le_state t,
      mul_le_mul_of_nonneg_left (hxFeas.prevState_le_sMax t) S.rho_nonneg]

/-- If `IsLossyAndNegPrice` holds, `ρ * S̲ + maxNetChargeStep > S̄`, and
`ρ * S̄ - maxNetDischargeStep < S̲`, then the linear relaxation is inexact. -/
theorem corol2 {S : EnergyStorage T} {C : Fin T → ℝ} (hass : S.IsLossyAndNegPrice C)
    (hcharge : S.rho * S.sMin + S.maxNetChargeStep > S.sMax)
    (hdischarge : S.rho * S.sMax - S.maxNetDischargeStep < S.sMin) : ¬ IsExactRelaxation S C := by
  rw [not_isExactRelaxation_iff_forall_hasSimultaneousCD]; intro x hx
  obtain ⟨t, ht⟩ := ((isLossyAndNegPrice_def S C).mp hass).2
  have hsim := (corol2_exists_optimal_and_forall_simultaneous hass hcharge hdischarge).2 x hx t ht
  exact (hasSimultaneousCD_iff x).mpr ⟨t, (hasSimultaneousCDAt_def x t).mp hsim⟩

/-- Without self-discharge (`ρ = 1`), if `IsLossyAndNegPrice` holds and both charge and discharge
durations are strictly less than `Δt`, then the linear relaxation is inexact. -/
theorem corol2_of_rho_eq_one {S : EnergyStorage T} {C : Fin T → ℝ} (hass : S.IsLossyAndNegPrice C)
    (hrho : S.rho = 1) (hc : S.chargeDuration < S.dt) (hd : S.dischargeDuration < S.dt) :
    ¬ IsExactRelaxation S C :=
  corol2 hass ((S.chargeDuration_lt_dt_iff_of_rho_eq_one hrho).mp hc)
    ((S.dischargeDuration_lt_dt_iff_of_rho_eq_one hrho).mp hd)

/-! ### Contiguous negative-price runs and second sufficient condition for inexact relaxation -/

/-- Nonempty contiguous discrete interval `[τ₁, τ₂]` of strictly negative-price periods. -/
def IsNegPriceInterval (C : Fin T → ℝ) (τ₁ τ₂ : Fin T) : Prop :=
  τ₁ ≤ τ₂ ∧ Finset.Icc τ₁ τ₂ ⊆ negPriceSet C
lemma isNegPriceInterval_def (C : Fin T → ℝ) (τ₁ τ₂ : Fin T) :
    IsNegPriceInterval C τ₁ τ₂ ↔ τ₁ ≤ τ₂ ∧ Finset.Icc τ₁ τ₂ ⊆ negPriceSet C := by rfl
@[simp, grind =] lemma isNegPriceInterval_iff (C : Fin T → ℝ) (τ₁ τ₂ : Fin T) :
    IsNegPriceInterval C τ₁ τ₂ ↔ τ₁ ≤ τ₂ ∧ Finset.Icc τ₁ τ₂ ⊆ negPriceSet C :=
  isNegPriceInterval_def C τ₁ τ₂

/-- Every period `t` inside a contiguous negative-price interval `[τ₁, τ₂]` has `C t < 0`. -/
theorem IsNegPriceInterval.price_neg {C : Fin T → ℝ} {τ₁ τ₂ t : Fin T}
    (h : IsNegPriceInterval C τ₁ τ₂) (ht : t ∈ Finset.Icc τ₁ τ₂) : C t < 0 :=
  (mem_negPriceSet C).mp (((isNegPriceInterval_def C τ₁ τ₂).mp h).2 ht)

/-- Contiguous strictly negative-price interval `[τ₁, τ₂]` of maximum cardinality in `C`. -/
def IsLongestNegPriceInterval (C : Fin T → ℝ) (τ₁ τ₂ : Fin T) : Prop :=
  IsNegPriceInterval C τ₁ τ₂ ∧
    ∀ a b : Fin T, IsNegPriceInterval C a b → b.1 - a.1 + 1 ≤ τ₂.1 - τ₁.1 + 1
lemma isLongestNegPriceInterval_def (C : Fin T → ℝ) (τ₁ τ₂ : Fin T) :
    IsLongestNegPriceInterval C τ₁ τ₂ ↔ IsNegPriceInterval C τ₁ τ₂ ∧
      ∀ a b : Fin T, IsNegPriceInterval C a b → b.1 - a.1 + 1 ≤ τ₂.1 - τ₁.1 + 1 := by rfl
@[simp, grind =] lemma isLongestNegPriceInterval_iff (C : Fin T → ℝ) (τ₁ τ₂ : Fin T) :
    IsLongestNegPriceInterval C τ₁ τ₂ ↔ IsNegPriceInterval C τ₁ τ₂ ∧
      ∀ a b : Fin T, IsNegPriceInterval C a b → b.1 - a.1 + 1 ≤ τ₂.1 - τ₁.1 + 1 :=
  isLongestNegPriceInterval_def C τ₁ τ₂

/-- Maximum length `n̄` of a contiguous strictly negative-price interval (`0` if none exists). -/
noncomputable def maxNegRunLength (C : Fin T → ℝ) : ℕ :=
  Finset.univ.sup fun a : Fin T ↦ Finset.univ.sup fun b : Fin T ↦
    @ite _ (IsNegPriceInterval C a b) (Classical.propDecidable _) (b.1 - a.1 + 1) 0
lemma maxNegRunLength_def (C : Fin T → ℝ) :
    maxNegRunLength C = Finset.univ.sup fun a : Fin T ↦ Finset.univ.sup fun b : Fin T ↦
      @ite _ (IsNegPriceInterval C a b) (Classical.propDecidable _) (b.1 - a.1 + 1) 0 := by rfl

/-- Any negative-price interval `[a, b]` has length `b - a + 1 ≤ maxNegRunLength C`. -/
theorem IsNegPriceInterval.length_le_maxNegRunLength {C : Fin T → ℝ} {a b : Fin T}
    (h : IsNegPriceInterval C a b) : b.1 - a.1 + 1 ≤ maxNegRunLength C := by
  rw [maxNegRunLength_def]
  let g (x y : Fin T) : ℕ :=
    @ite _ (IsNegPriceInterval C x y) (Classical.propDecidable _) (y.1 - x.1 + 1) 0
  have hle := (Finset.le_sup (f := g a) (Finset.mem_univ b)).trans
    (Finset.le_sup (f := fun x ↦ Finset.univ.sup (g x)) (Finset.mem_univ a))
  have hg : g a b = b.1 - a.1 + 1 := by dsimp [g]; split_ifs; rfl
  exact hg ▸ hle

/-- Every longest contiguous negative-price interval `[τ₁, τ₂]` has length `maxNegRunLength C`. -/
theorem IsLongestNegPriceInterval.length_eq {C : Fin T → ℝ} {τ₁ τ₂ : Fin T}
    (h : IsLongestNegPriceInterval C τ₁ τ₂) : τ₂.1 - τ₁.1 + 1 = maxNegRunLength C := by
  rw [isLongestNegPriceInterval_def] at h; refine le_antisymm h.1.length_le_maxNegRunLength ?_
  rw [maxNegRunLength_def]; refine Finset.sup_le fun a _ ↦ Finset.sup_le fun b _ ↦ ?_
  split_ifs with hp
  · exact h.2 a b hp
  · exact Nat.zero_le _

/-- Whenever `negPriceSet C` is nonempty, a longest contiguous negative-price interval exists. -/
theorem exists_isLongestNegPriceInterval_of_nonempty {C : Fin T → ℝ}
    (hne : (negPriceSet C).Nonempty) :
    ∃ τ₁ τ₂ : Fin T, IsLongestNegPriceInterval C τ₁ τ₂ ∧ τ₂.1 - τ₁.1 + 1 = maxNegRunLength C := by
  obtain ⟨t₀, ht₀⟩ := hne
  have ht₀_ivl : IsNegPriceInterval C t₀ t₀ := (isNegPriceInterval_def C t₀ t₀).mpr
    ⟨le_rfl, fun x hx ↦ (Finset.mem_singleton.mp (Finset.Icc_self t₀ ▸ hx)) ▸ ht₀⟩
  have hpos : 0 < maxNegRunLength C := lt_of_lt_of_le (by omega) ht₀_ivl.length_le_maxNegRunLength
  have huniv : (Finset.univ : Finset (Fin T)).Nonempty := ⟨t₀, Finset.mem_univ t₀⟩
  let g (x y : Fin T) : ℕ :=
    @ite _ (IsNegPriceInterval C x y) (Classical.propDecidable _) (y.1 - x.1 + 1) 0
  obtain ⟨τ₁, _, hsup1⟩ := Finset.exists_mem_eq_sup Finset.univ huniv fun a ↦ Finset.univ.sup (g a)
  obtain ⟨τ₂, _, hsup2⟩ := Finset.exists_mem_eq_sup Finset.univ huniv (g τ₁)
  have heq : maxNegRunLength C = g τ₁ τ₂ := by rw [maxNegRunLength_def, hsup1, hsup2]
  dsimp [g] at heq; split_ifs at heq with hivl
  · exact ⟨τ₁, τ₂, (isLongestNegPriceInterval_def C τ₁ τ₂).mpr
      ⟨hivl, fun _ _ hab ↦ heq ▸ hab.length_le_maxNegRunLength⟩, heq.symm⟩
  · omega

/-- Boundary-attainment set of triples `(TC, TD, s)` with `TC ∪ TD = Finset.Icc τ₁ τ₂` and
`s ∈ [S̲, S̄]` (`0 ≤ s`) whose extreme-step terminal state equals `S̄`. -/
def theorem1BoundarySet (S : EnergyStorage T) (τ₁ τ₂ : Fin T) :
    Set (Finset (Fin T) × Finset (Fin T) × ℝ) :=
  {p | p.1 ∪ p.2.1 = Finset.Icc τ₁ τ₂ ∧ 0 ≤ p.2.2 ∧ S.sMin ≤ p.2.2 ∧ p.2.2 ≤ S.sMax ∧
    S.rho ^ (τ₂.1 - τ₁.1 + 1) * p.2.2 + S.dt * (S.etaC * S.pCMax *
      (∑ t ∈ p.1, S.rho ^ (τ₂.1 - t.1)) - (1 / S.etaD) * S.pDMax *
        (∑ t ∈ p.2.1, S.rho ^ (τ₂.1 - t.1))) = S.sMax}
lemma theorem1BoundarySet_def (S : EnergyStorage T) (τ₁ τ₂ : Fin T) :
    theorem1BoundarySet S τ₁ τ₂ =
      {p | p.1 ∪ p.2.1 = Finset.Icc τ₁ τ₂ ∧ 0 ≤ p.2.2 ∧ S.sMin ≤ p.2.2 ∧ p.2.2 ≤ S.sMax ∧
        S.rho ^ (τ₂.1 - τ₁.1 + 1) * p.2.2 + S.dt * (S.etaC * S.pCMax *
          (∑ t ∈ p.1, S.rho ^ (τ₂.1 - t.1)) - (1 / S.etaD) * S.pDMax *
            (∑ t ∈ p.2.1, S.rho ^ (τ₂.1 - t.1))) = S.sMax} := by rfl
@[simp, grind =] lemma mem_theorem1BoundarySet {S : EnergyStorage T} {τ₁ τ₂ : Fin T}
    {p : Finset (Fin T) × Finset (Fin T) × ℝ} : p ∈ theorem1BoundarySet S τ₁ τ₂ ↔
      p.1 ∪ p.2.1 = Finset.Icc τ₁ τ₂ ∧ 0 ≤ p.2.2 ∧ S.sMin ≤ p.2.2 ∧ p.2.2 ≤ S.sMax ∧
      S.rho ^ (τ₂.1 - τ₁.1 + 1) * p.2.2 + S.dt * (S.etaC * S.pCMax *
        (∑ t ∈ p.1, S.rho ^ (τ₂.1 - t.1)) - (1 / S.etaD) * S.pDMax *
          (∑ t ∈ p.2.1, S.rho ^ (τ₂.1 - t.1))) = S.sMax := by rfl

/-- Disjoint-partition subset of `theorem1BoundarySet` requiring `Disjoint TC TD`. -/
def theorem1DisjointBoundarySet (S : EnergyStorage T) (τ₁ τ₂ : Fin T) :
    Set (Finset (Fin T) × Finset (Fin T) × ℝ) :=
  {p | Disjoint p.1 p.2.1 ∧ p ∈ theorem1BoundarySet S τ₁ τ₂}
lemma theorem1DisjointBoundarySet_def (S : EnergyStorage T) (τ₁ τ₂ : Fin T) :
    theorem1DisjointBoundarySet S τ₁ τ₂ =
      {p | Disjoint p.1 p.2.1 ∧ p ∈ theorem1BoundarySet S τ₁ τ₂} := by rfl
@[simp, grind =] lemma mem_theorem1DisjointBoundarySet {S : EnergyStorage T} {τ₁ τ₂ : Fin T}
    {p : Finset (Fin T) × Finset (Fin T) × ℝ} :
    p ∈ theorem1DisjointBoundarySet S τ₁ τ₂ ↔
      Disjoint p.1 p.2.1 ∧ p ∈ theorem1BoundarySet S τ₁ τ₂ := by rfl

/-- The disjoint-partition boundary set is contained in `theorem1BoundarySet`. -/
theorem theorem1DisjointBoundarySet_subset_theorem1BoundarySet (S : EnergyStorage T)
    (τ₁ τ₂ : Fin T) : theorem1DisjointBoundarySet S τ₁ τ₂ ⊆ theorem1BoundarySet S τ₁ τ₂ := by
  intro _ hp; exact (mem_theorem1DisjointBoundarySet.mp hp).2

private lemma state_lt_sMax_of_shift_extreme {S : EnergyStorage T} {x : StorageSchedule T}
    {τ₁ τ₂ : Fin T} (hx : IsLPFeasible S x) (hle : τ₁ ≤ τ₂)
    (hcond2 : theorem1DisjointBoundarySet S τ₁ τ₂ = ∅) (d : ℕ) (hd_end : τ₂.1 + d < T)
    (hext : ∀ k ∈ Finset.Icc (⟨τ₁.1 + d, by have := hle; omega⟩ : Fin T) ⟨τ₂.1 + d, hd_end⟩,
      netStateStep S x k = S.maxNetChargeStep ∨ netStateStep S x k = -S.maxNetDischargeStep) :
    x.state ⟨τ₂.1 + d, hd_end⟩ < S.sMax := by
  classical
  let a : Fin T := ⟨τ₁.1 + d, by have := hle; omega⟩; let b : Fin T := ⟨τ₂.1 + d, hd_end⟩
  have hab : a ≤ b := Fin.mk_le_mk.mpr (Nat.add_le_add_right hle d)
  refine lt_of_le_of_ne (hx.state_le_sMax b) fun hstate_eq ↦ ?_
  let sh (t : Fin T) : Fin T := ⟨min (t.1 + d) b.1, Nat.lt_of_le_of_lt (min_le_right _ _) b.2⟩
  let pull (k : Fin T) : Fin T := ⟨k.1 - d, Nat.lt_of_le_of_lt (Nat.sub_le _ _) k.2⟩
  have hsh_val : ∀ {t : Fin T}, t ∈ Finset.Icc τ₁ τ₂ → (sh t).1 = t.1 + d := fun {t} ht ↦ by
    have : t.1 ≤ τ₂.1 := (Finset.mem_Icc.mp ht).2; exact min_eq_left (by dsimp [b]; omega)
  have hsh_mem : ∀ {t : Fin T}, t ∈ Finset.Icc τ₁ τ₂ → sh t ∈ Finset.Icc a b := fun ht ↦ by
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp ht
    exact Finset.mem_Icc.mpr ⟨Fin.le_def.mpr (by rw [hsh_val ht]; exact Nat.add_le_add_right h1 d),
      Fin.le_def.mpr (by rw [hsh_val ht]; exact Nat.add_le_add_right h2 d)⟩
  let TC := (Finset.Icc τ₁ τ₂).filter fun t ↦ netStateStep S x (sh t) = S.maxNetChargeStep
  let TD := (Finset.Icc τ₁ τ₂).filter fun t ↦ netStateStep S x (sh t) = -S.maxNetDischargeStep
  have hdisj : Disjoint TC TD := Finset.disjoint_left.mpr fun t htC htD ↦ by
    linarith [(Finset.mem_filter.mp htC).2, (Finset.mem_filter.mp htD).2,
      S.maxNetChargeStep_pos, S.maxNetDischargeStep_pos]
  have hunion : TC ∪ TD = Finset.Icc τ₁ τ₂ := by
    ext t; simp only [Finset.mem_union, Finset.mem_filter, TC, TD]
    exact ⟨by rintro (⟨ht, _⟩ | ⟨ht, _⟩) <;> exact ht,
      fun ht ↦ (hext (sh t) (hsh_mem ht)).imp (⟨ht, ·⟩) (⟨ht, ·⟩)⟩
  have hbij : (∑ k ∈ Finset.Icc a b,
      S.rho ^ (b.1 - k.1) * (S.etaC * x.charge k - (1 / S.etaD) * x.discharge k)) =
      ∑ t ∈ Finset.Icc τ₁ τ₂, S.rho ^ (b.1 - (sh t).1) *
        (S.etaC * x.charge (sh t) - (1 / S.etaD) * x.discharge (sh t)) :=
    (Finset.sum_nbij' sh pull (fun _ ht ↦ hsh_mem ht)
      (fun k hk ↦ by
        have h1 : τ₁.1 + d ≤ k.1 := (Finset.mem_Icc.mp hk).1
        have h2 : k.1 ≤ τ₂.1 + d := (Finset.mem_Icc.mp hk).2
        exact Finset.mem_Icc.mpr ⟨Fin.mk_le_mk.mpr (by omega), Fin.mk_le_mk.mpr (by omega)⟩)
      (fun _ ht ↦ Fin.ext (by dsimp [pull]; rw [hsh_val ht]; omega))
      (fun k hk ↦ by
        have h1 : τ₁.1 + d ≤ k.1 := (Finset.mem_Icc.mp hk).1
        have h2 : k.1 ≤ τ₂.1 + d := (Finset.mem_Icc.mp hk).2
        exact Fin.ext (by dsimp [sh, pull, b]; omega)) (fun _ _ ↦ rfl)).symm
  have hsum_split : (∑ k ∈ Finset.Icc a b,
      S.rho ^ (b.1 - k.1) * (S.etaC * x.charge k - (1 / S.etaD) * x.discharge k)) =
      S.etaC * S.pCMax * (∑ t ∈ TC, S.rho ^ (τ₂.1 - t.1)) -
        (1 / S.etaD) * S.pDMax * (∑ t ∈ TD, S.rho ^ (τ₂.1 - t.1)) := by
    rw [hbij, ← hunion, Finset.sum_union hdisj, Finset.mul_sum, Finset.mul_sum, sub_eq_add_neg,
      ← Finset.sum_neg_distrib]; congr 1
    · refine Finset.sum_congr rfl fun t ht ↦ ?_
      obtain ⟨hc, hd⟩ := charge_eq_pCMax_and_discharge_eq_zero_of_netStateStep_eq hx
        (Finset.mem_filter.mp ht).2
      rw [hc, hd, hsh_val (Finset.mem_filter.mp ht).1,
        show b.1 - (t.1 + d) = τ₂.1 - t.1 by dsimp [b]; omega]; ring
    · refine Finset.sum_congr rfl fun t ht ↦ ?_
      obtain ⟨hc, hd⟩ := charge_eq_zero_and_discharge_eq_pDMax_of_netStateStep_eq hx
        (Finset.mem_filter.mp ht).2
      rw [hc, hd, hsh_val (Finset.mem_filter.mp ht).1,
        show b.1 - (t.1 + d) = τ₂.1 - t.1 by dsimp [b]; omega]; ring
  have htel := hx.state_Icc_eq hab
  rw [hstate_eq, show b.1 - a.1 + 1 = τ₂.1 - τ₁.1 + 1 by dsimp [a, b]; omega, hsum_split] at htel
  have hmem_bd : (TC, TD, prevState S x a) ∈ theorem1DisjointBoundarySet S τ₁ τ₂ :=
    mem_theorem1DisjointBoundarySet.mpr ⟨hdisj, mem_theorem1BoundarySet.mpr ⟨hunion,
      S.sMin_nonneg.trans (hx.sMin_le_prevState a), hx.sMin_le_prevState a,
      hx.prevState_le_sMax a, htel.symm⟩⟩
  rw [hcond2] at hmem_bd; exact hmem_bd

private def windowImpulse (r : ℝ) (τ : Fin T) (b : ℕ) (k : Fin T) : ℝ :=
  if τ.1 ≤ k.1 ∧ k.1 < b then r ^ (k.1 - τ.1) else 0

private lemma windowImpulse_step (r : ℝ) {τ : Fin T} {b : ℕ} (hτb : τ.1 < b) (k : Fin T) :
    windowImpulse r τ b k = r * prevZero (windowImpulse r τ b) k +
      if k = τ then 1 else if k.1 = b then -(r ^ (b - τ.1)) else 0 := by
  dsimp [windowImpulse, prevZero]; by_cases hkτ : k = τ
  · subst hkτ; have hp : (if k.1 = 0 then (0 : ℝ) else
        if k.1 ≤ k.1 - 1 ∧ k.1 - 1 < b then r ^ (k.1 - 1 - k.1) else 0) = 0 := by
      split_ifs <;> first | rfl | omega
    rw [hp]; simp [hτb]
  · have hkne : k.1 ≠ τ.1 := fun h ↦ hkτ (Fin.ext h)
    by_cases hkb : k.1 = b
    · have hb0 : b ≠ 0 := by omega
      have hb1 : τ.1 ≤ b - 1 ∧ b - 1 < b := by omega
      simp only [hkb, lt_irrefl b, and_false, hb0, hb1, and_self, hkτ, ↓reduceIte,
        show b - τ.1 = (b - 1 - τ.1) + 1 by omega, pow_succ']; ring
    · by_cases hin : τ.1 ≤ k.1 ∧ k.1 < b
      · have hk0 : k.1 ≠ 0 := by omega
        have h1 : τ.1 ≤ k.1 - 1 ∧ k.1 - 1 < b := by omega
        simp only [hin, and_self, hk0, h1, hkτ, hkb, ↓reduceIte,
          show k.1 - τ.1 = (k.1 - 1 - τ.1) + 1 by omega, pow_succ']; ring
      · have hp : (if k.1 = 0 then (0 : ℝ) else
            if τ.1 ≤ k.1 - 1 ∧ k.1 - 1 < b then r ^ (k.1 - 1 - τ.1) else 0) = 0 := by
          split_ifs <;> first | rfl | omega
        rw [hp]; simp only [hin, hkτ, hkb, ↓reduceIte, mul_zero, add_zero]

private lemma not_isLPOptimal_of_window_impulse {S : EnergyStorage T} {C : Fin T → ℝ}
    {x : StorageSchedule T} {τ : Fin T} (hxOpt : IsLPOptimal S C x) (b : ℕ) (hτb : τ.1 < b)
    (hCτ : C τ < 0) (hdτ : 0 < x.discharge τ)
    (hlt : ∀ k : Fin T, τ.1 ≤ k.1 → k.1 < b → x.state k < S.sMax) (ucB udB : ℝ)
    (hb : ∀ u : Fin T, u.1 = b → 0 ≤ C u ∧ 0 ≤ udB - ucB ∧
      S.etaC * ucB - (1 / S.etaD) * udB = -(1 / S.etaD) * S.rho ^ (b - τ.1) ∧
      ((ucB < 0 → 0 < x.charge u) ∧ (0 < ucB → x.charge u < S.pCMax)) ∧
      ((udB < 0 → 0 < x.discharge u) ∧ (0 < udB → x.discharge u < S.pDMax))) : False := by
  classical
  have hunit : 0 < S.dt * (1 / S.etaD) := mul_pos S.dt_pos (one_div_pos.mpr S.etaD_pos)
  let ws (k : Fin T) : ℝ := S.dt * (1 / S.etaD) * windowImpulse S.rho τ b k
  let uc (k : Fin T) : ℝ := if k.1 = b then ucB else 0
  let ud (k : Fin T) : ℝ := if k = τ then -1 else if k.1 = b then udB else 0
  refine not_isLPOptimal_of_feasible_dir hxOpt ws uc ud (fun k ↦ ?_) (fun k ↦ ?_) (fun k ↦ ?_)
    (fun k ↦ ?_) ?_
  · have hprev : prevZero ws k = S.dt * (1 / S.etaD) * prevZero (windowImpulse S.rho τ b) k := by
      dsimp [ws, prevZero]; split_ifs <;> ring
    rw [hprev]; dsimp [ws, uc, ud]; rw [windowImpulse_step S.rho hτb k]
    by_cases hk1 : k = τ
    · subst hk1; simp only [ne_of_lt hτb, ↓reduceIte]; ring
    · by_cases hk2 : k.1 = b
      · simp only [hk1, hk2, ↓reduceIte]; have := congrArg (S.dt * ·) (hb k hk2).2.2.1; linarith
      · simp only [hk1, hk2, ↓reduceIte]; ring
  · dsimp [ws, windowImpulse]; split_ifs with hin
    · exact ⟨mul_nonneg hunit.le (pow_nonneg S.rho_nonneg _), fun _ ↦ hlt k hin.1 hin.2⟩
    · exact ⟨by norm_num, fun h ↦ by linarith⟩
  · dsimp [uc]; split_ifs with hk
    · exact (hb k hk).2.2.2.1
    · exact ⟨fun h ↦ absurd h (lt_irrefl 0), fun h ↦ absurd h (lt_irrefl 0)⟩
  · dsimp [ud]; split_ifs with hk1 hk2
    · exact hk1 ▸ ⟨fun _ ↦ hdτ, fun h ↦ by linarith⟩
    · exact (hb k hk2).2.2.2.2
    · exact ⟨fun h ↦ absurd h (lt_irrefl 0), fun h ↦ absurd h (lt_irrefl 0)⟩
  · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ τ)]
    have hhead : 0 < S.dt * C τ * (ud τ - uc τ) := by
      dsimp [uc, ud]; simp only [ne_of_lt hτb, ↓reduceIte]
      linarith [mul_pos S.dt_pos (neg_pos.mpr hCτ)]
    have htail : 0 ≤ ∑ k ∈ Finset.univ.erase τ, S.dt * C k * (ud k - uc k) :=
      Finset.sum_nonneg fun k hk ↦ by
        dsimp [uc, ud]; simp only [(Finset.mem_erase.mp hk).1, ↓reduceIte]; split_ifs with hkb
        · exact mul_nonneg (mul_nonneg S.dt_pos.le (hb k hkb).1) (hb k hkb).2.1
        · simp
    linarith

/-- Over any contiguous negative-price interval `[τ₁, τ₂]` of length `n = τ₂ - τ₁ + 1`, if
`IsLeakageRecoverable` and `η < 1` hold, `n` consecutive periods of maximum charging from `S̲`
exceed `S̄`, and `theorem1DisjointBoundarySet S τ₁ τ₂ = ∅`, then the linear relaxation is
inexact. -/
theorem theorem1_of_isNegPriceInterval {S : EnergyStorage T} {C : Fin T → ℝ} {τ₁ τ₂ : Fin T}
    (hass3 : S.IsLeakageRecoverable) (hlossy : S.roundTripEff < 1)
    (hivl : IsNegPriceInterval C τ₁ τ₂) (hcond1 : S.rho ^ (τ₂.1 - τ₁.1 + 1) * S.sMin +
      S.dt * S.etaC * S.pCMax * geomSum S.rho (τ₂.1 - τ₁.1 + 1) > S.sMax)
    (hcond2 : theorem1DisjointBoundarySet S τ₁ τ₂ = ∅) : ¬ IsExactRelaxation S C := by
  classical
  intro hex; obtain ⟨x, hxOpt, hxCC⟩ := (isExactRelaxation_def S C).mp hex
  obtain ⟨hx, _⟩ := (isLPOptimal_def S C x).mp hxOpt
  obtain ⟨_, hcomp⟩ := (isCCFeasible_def S x).mp hxCC
  have hivl_le : τ₁ ≤ τ₂ := ((isNegPriceInterval_def C τ₁ τ₂).mp hivl).1
  have hext_of_neg : ∀ k : Fin T, C k < 0 →
      netStateStep S x k = S.maxNetChargeStep ∨ netStateStep S x k = -S.maxNetDischargeStep := by
    intro k hCk; by_contra hnot; push Not at hnot
    have hsim := (hasSimultaneousCDAt_iff_netStateStep_ne hlossy hxOpt hCk).mpr hnot
    rw [hasSimultaneousCDAt_def] at hsim; linarith [mul_pos hsim.1 hsim.2, hcomp k]
  have hτ₂_lt : x.state τ₂ < S.sMax := by
    simpa using state_lt_sMax_of_shift_extreme hx hivl_le hcond2 0 (by simp) fun k hk ↦
      hext_of_neg k (hivl.price_neg (Finset.mem_Icc.mpr (by simpa using hk)))
  let TD := (Finset.Icc τ₁ τ₂).filter fun t ↦ netStateStep S x t = -S.maxNetDischargeStep
  have hTD_ne : TD.Nonempty := Finset.nonempty_iff_ne_empty.mpr fun hTD_empty ↦ by
    have htel := hx.state_Icc_eq hivl_le
    have hsum : (∑ t ∈ Finset.Icc τ₁ τ₂,
        S.rho ^ (τ₂.1 - t.1) * (S.etaC * x.charge t - (1 / S.etaD) * x.discharge t)) =
        S.etaC * S.pCMax * geomSum S.rho (τ₂.1 - τ₁.1 + 1) := by
      rw [← sum_Icc_pow_eq_geomSum S.rho hivl_le, Finset.mul_sum]
      refine Finset.sum_congr rfl fun t ht ↦ ?_
      rcases hext_of_neg t (hivl.price_neg ht) with hC | hD
      · obtain ⟨hc, hd⟩ := charge_eq_pCMax_and_discharge_eq_zero_of_netStateStep_eq hx hC
        rw [hc, hd]; ring
      · have hmem : t ∈ TD := Finset.mem_filter.mpr ⟨ht, hD⟩
        rw [hTD_empty] at hmem; exact absurd hmem (Finset.notMem_empty _)
    rw [hsum] at htel; linarith [mul_le_mul_of_nonneg_left (hx.sMin_le_prevState τ₁)
      (pow_nonneg S.rho_nonneg (τ₂.1 - τ₁.1 + 1))]
  obtain ⟨τ, hτ_mem, hτ_max⟩ : ∃ τ ∈ TD, ∀ k ∈ TD, k ≤ τ :=
    ⟨TD.max' hTD_ne, Finset.max'_mem TD hTD_ne, fun k hk ↦ Finset.le_max' TD k hk⟩
  have hτ_Icc : τ ∈ Finset.Icc τ₁ τ₂ := (Finset.mem_filter.mp hτ_mem).1
  have hCτ : C τ < 0 := hivl.price_neg hτ_Icc
  have hdτ : 0 < x.discharge τ := (charge_eq_zero_and_discharge_eq_pDMax_of_netStateStep_eq hx
    (Finset.mem_filter.mp hτ_mem).2).2 ▸ S.pDMax_pos
  have hcharge_after : ∀ k : Fin T, τ < k → k ≤ τ₂ → x.charge k = S.pCMax ∧ x.discharge k = 0 :=
    fun k hk1 hk2 ↦ by
      have hk_Icc := Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hτ_Icc).1.trans hk1.le, hk2⟩
      rcases hext_of_neg k (hivl.price_neg hk_Icc) with hC | hD
      · exact charge_eq_pCMax_and_discharge_eq_zero_of_netStateStep_eq hx hC
      · exact absurd hk1 (not_lt_of_ge (hτ_max k (Finset.mem_filter.mpr ⟨hk_Icc, hD⟩)))
  have hlt_on_Icc : ∀ k : Fin T, τ ≤ k → k ≤ τ₂ → x.state k < S.sMax := by
    intro k hk1 hk2; obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (show k.1 ≤ τ₂.1 from hk2)
    induction d generalizing k with
    | zero => exact Fin.ext (by omega) ▸ hτ₂_lt
    | succ d ih =>
      have hk_lt : k.1 + 1 < T := by omega
      let k' : Fin T := ⟨k.1 + 1, hk_lt⟩
      obtain ⟨hc, hd0⟩ := hcharge_after k' (Fin.mk_lt_mk.mpr (lt_of_le_of_lt hk1 (by omega)))
        (Fin.mk_le_mk.mpr (by omega))
      have hdyn := hx.state_eq k'; rw [prevState_mk_succ S x k.1 hk_lt, hc, hd0] at hdyn
      have hstep : S.chargeAffineStep (x.state k) = x.state k' := by
        rw [hdyn, S.chargeAffineStep_apply]; ring
      exact lt_sMax_of_chargeAffineStep_lt hass3 (hstep ▸ ih k'
        (Fin.mk_le_mk.mpr (le_trans hk1 (by omega))) (Fin.mk_le_mk.mpr (by omega))
        (by change τ₂.1 = (k.1 + 1) + d; omega))
  by_cases hhit : ∃ t : Fin T, τ ≤ t ∧ x.state t = S.sMax
  · let S_hit := Finset.univ.filter fun t : Fin T ↦ τ ≤ t ∧ x.state t = S.sMax
    have hS_hit : S_hit.Nonempty :=
      let ⟨t, ht⟩ := hhit; ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ t, ht⟩⟩
    obtain ⟨tmax, htmax_mem, htmax_min⟩ : ∃ tmax ∈ S_hit, ∀ k ∈ S_hit, tmax ≤ k :=
      ⟨S_hit.min' hS_hit, Finset.min'_mem _ hS_hit, fun k hk ↦ Finset.min'_le _ k hk⟩
    obtain ⟨hτ_le_tmax, htmax_eq⟩ := (Finset.mem_filter.mp htmax_mem).2
    have hτ₂_lt_tmax : τ₂ < tmax := by
      by_contra hle; exact ne_of_lt (hlt_on_Icc tmax hτ_le_tmax (not_lt.mp hle)) htmax_eq
    have hτ_lt_tmax : τ < tmax := lt_of_le_of_lt (Finset.mem_Icc.mp hτ_Icc).2 hτ₂_lt_tmax
    have hlt_before : ∀ k : Fin T, τ.1 ≤ k.1 → k.1 < tmax.1 → x.state k < S.sMax :=
      fun k hk1 hk2 ↦ lt_of_le_of_ne (hx.state_le_sMax k) fun h_eq ↦ not_le_of_gt
        (Fin.lt_def.mpr hk2)
        (htmax_min k (Finset.mem_filter.mpr ⟨Finset.mem_univ k, Fin.le_def.mpr hk1, h_eq⟩))
    by_cases hCtmax : 0 ≤ C tmax
    · have hcharge_pos : 0 < x.charge tmax := lt_of_le_of_ne (hx.charge_nonneg tmax) fun hc0 ↦ by
        have hlt_val : τ.1 < tmax.1 := hτ_lt_tmax
        have hprev_lt : prevState S x tmax < S.sMax := by
          rw [prevState_def]; split_ifs with h0
          · omega
          · exact hlt_before ⟨tmax.1 - 1, by omega⟩ (by dsimp; omega) (by dsimp; omega)
        have hrho_prev := lt_of_le_of_lt
          (mul_le_of_le_one_left (S.sMin_nonneg.trans (hx.sMin_le_prevState tmax)) S.rho_le_one)
          hprev_lt
        have hd_nonneg := mul_nonneg S.dt_pos.le
          (mul_nonneg (one_div_pos.mpr S.etaD_pos).le (hx.discharge_nonneg tmax))
        have hdyn := hx.state_eq tmax; rw [htmax_eq, ← hc0] at hdyn; linarith
      have hpos_div := div_pos (pow_pos S.rho_pos (tmax.1 - τ.1)) S.roundTripEff_pos
      exact not_isLPOptimal_of_window_impulse hxOpt tmax.1 hτ_lt_tmax hCτ hdτ hlt_before
        (-(S.rho ^ (tmax.1 - τ.1) / S.roundTripEff)) 0 fun u hu ↦ by
          cases Fin.ext hu; refine ⟨hCtmax, by linarith, ?_,
            ⟨fun _ ↦ hcharge_pos, fun h ↦ by linarith⟩,
            fun h ↦ absurd h (lt_irrefl 0), fun h ↦ absurd h (lt_irrefl 0)⟩
          rw [S.roundTripEff_def]; have := S.etaC_ne_zero; have := S.etaD_ne_zero; field_simp; ring
    · by_cases hex_τ' : ∃ τ' : Fin T, τ₂ < τ' ∧ τ' < tmax ∧ 0 ≤ C τ' ∧ x.discharge τ' < S.pDMax
      · obtain ⟨τ', hτ₂_τ', hτ'_tmax, hCτ', hdτ'_lt⟩ := hex_τ'
        have hτ_lt_τ' : τ < τ' := lt_of_le_of_lt (Finset.mem_Icc.mp hτ_Icc).2 hτ₂_τ'
        have hpow_pos := pow_pos S.rho_pos (τ'.1 - τ.1)
        exact not_isLPOptimal_of_window_impulse hxOpt τ'.1 hτ_lt_τ' hCτ hdτ
          (fun k hk1 hk2 ↦ hlt_before k hk1 (hk2.trans hτ'_tmax)) 0 (S.rho ^ (τ'.1 - τ.1))
          fun u hu ↦ by
            cases Fin.ext hu; exact ⟨hCτ', by linarith, by ring,
              ⟨fun h ↦ absurd h (lt_irrefl 0), fun h ↦ absurd h (lt_irrefl 0)⟩,
              fun h ↦ by linarith, fun _ ↦ hdτ'_lt⟩
      · push Not at hex_τ'; have hlt_τ₂ : τ₂.1 < tmax.1 := hτ₂_lt_tmax
        have hd_end : τ₂.1 + (tmax.1 - τ₂.1) < T := by omega
        have hlt_shift := state_lt_sMax_of_shift_extreme hx hivl_le hcond2
          (tmax.1 - τ₂.1) hd_end fun k hk ↦ by
            by_cases hCk : C k < 0
            · exact hext_of_neg k hCk
            · have hk1 : τ₁.1 + (tmax.1 - τ₂.1) ≤ k.1 := (Finset.mem_Icc.mp hk).1
              have hk2 : k.1 ≤ τ₂.1 + (tmax.1 - τ₂.1) := (Finset.mem_Icc.mp hk).2
              have hτ₂_lt_k : τ₂ < k := by
                by_contra hk_le_τ₂; exact hCk (hivl.price_neg
                  (Finset.mem_Icc.mpr ⟨Fin.mk_le_mk.mpr (by omega), not_lt.mp hk_le_τ₂⟩))
              have hk_lt_tmax : k < tmax := lt_of_le_of_ne (Fin.mk_le_mk.mpr (by omega))
                fun h_eq ↦ by subst h_eq; linarith
              have hdk_max : x.discharge k = S.pDMax :=
                le_antisymm (hx.discharge_le k) (hex_τ' k hτ₂_lt_k hk_lt_tmax (not_lt.mp hCk))
              have hck_zero : x.charge k = 0 :=
                (mul_eq_zero.mp (hcomp k)).resolve_right (hdk_max ▸ ne_of_gt S.pDMax_pos)
              right; rw [hx.netStateStep_eq k, hck_zero, hdk_max, S.maxNetDischargeStep_def]; ring
        rw [show (⟨τ₂.1 + (tmax.1 - τ₂.1), hd_end⟩ : Fin T) = tmax from Fin.ext (by simp; omega)]
          at hlt_shift; exact ne_of_lt hlt_shift htmax_eq
  · push Not at hhit; exact not_isLPOptimal_of_window_impulse hxOpt T τ.2 hCτ hdτ
      (fun k hk _ ↦ lt_of_le_of_ne (hx.state_le_sMax k) (hhit k (Fin.le_def.mpr hk))) 0 0
      fun u hu ↦ absurd hu (ne_of_lt u.2)

/-- Disjoint-partition formulation of the multi-period negative-price sufficient condition. -/
theorem theorem1_of_disjoint {S : EnergyStorage T} {C : Fin T → ℝ} {τ₁ τ₂ : Fin T}
    (hass3 : S.IsLeakageRecoverable) (hass : S.IsLossyAndNegPrice C)
    (hmax : IsLongestNegPriceInterval C τ₁ τ₂) (hcond1 : S.rho ^ maxNegRunLength C * S.sMin +
      S.dt * S.etaC * S.pCMax * geomSum S.rho (maxNegRunLength C) > S.sMax)
    (hcond2 : theorem1DisjointBoundarySet S τ₁ τ₂ = ∅) : ¬ IsExactRelaxation S C := by
  rw [← hmax.length_eq] at hcond1
  exact theorem1_of_isNegPriceInterval hass3 ((isLossyAndNegPrice_def S C).mp hass).1
    ((isLongestNegPriceInterval_def C τ₁ τ₂).mp hmax).1 hcond1 hcond2

/-- Under `IsLeakageRecoverable` and `IsLossyAndNegPrice`, if `[τ₁, τ₂]` is a longest contiguous
negative-price interval, `maxNegRunLength C` periods of maximum charging from `S̲` exceed `S̄`, and
`theorem1BoundarySet S τ₁ τ₂ = ∅`, then the linear relaxation is inexact. -/
theorem theorem1 {S : EnergyStorage T} {C : Fin T → ℝ} {τ₁ τ₂ : Fin T}
    (hass3 : S.IsLeakageRecoverable) (hass : S.IsLossyAndNegPrice C)
    (hmax : IsLongestNegPriceInterval C τ₁ τ₂) (hcond1 : S.rho ^ maxNegRunLength C * S.sMin +
      S.dt * S.etaC * S.pCMax * geomSum S.rho (maxNegRunLength C) > S.sMax)
    (hcond2 : theorem1BoundarySet S τ₁ τ₂ = ∅) : ¬ IsExactRelaxation S C :=
  theorem1_of_disjoint hass3 hass hmax hcond1
    (Set.eq_empty_of_subset (theorem1DisjointBoundarySet_subset_theorem1BoundarySet S τ₁ τ₂) hcond2)

/-- Combined LP-optimal existence and inexactness under the multi-period sufficient condition. -/
theorem theorem1_exists_optimal_and_not_exact {S : EnergyStorage T} {C : Fin T → ℝ}
    {τ₁ τ₂ : Fin T} (hass3 : S.IsLeakageRecoverable) (hass : S.IsLossyAndNegPrice C)
    (hmax : IsLongestNegPriceInterval C τ₁ τ₂) (hcond1 : S.rho ^ maxNegRunLength C * S.sMin +
      S.dt * S.etaC * S.pCMax * geomSum S.rho (maxNegRunLength C) > S.sMax)
    (hcond2 : theorem1BoundarySet S τ₁ τ₂ = ∅) :
    (∃ x : StorageSchedule T, IsLPOptimal S C x) ∧ ¬ IsExactRelaxation S C :=
  ⟨exists_isLPOptimal_of_isLeakageRecoverable S C hass3, theorem1 hass3 hass hmax hcond1 hcond2⟩

/-! ### Non-degenerate intended-domain non-vacuity witnesses -/

/-- Non-degenerate `T = 2` witness with `0 < S̲`, `ρ < 1`, and `η < 1` satisfying the single-period
sufficient conditions and admitting LP-optimal schedules while the relaxation is inexact. -/
theorem corol2_nonvacuous :
    ∃ (S : EnergyStorage 2) (C : Fin 2 → ℝ), 0 < S.sMin ∧ S.rho < 1 ∧ S.roundTripEff < 1 ∧
      S.IsLossyAndNegPrice C ∧ S.rho * S.sMin + S.maxNetChargeStep > S.sMax ∧
      S.rho * S.sMax - S.maxNetDischargeStep < S.sMin ∧
      (∃ x : StorageSchedule 2, IsLPOptimal S C x) ∧ ¬ IsExactRelaxation S C := by
  let dev : StorageDevice :=
    { dt := 1, sMin := 1 / 10, sMax := 1, sInit := 1 / 2
      etaC := 9 / 10, etaD := 9 / 10, rho := 9 / 10, pCMax := 2, pDMax := 2 }
  have hadm : dev.IsAdmissible 2 := by rw [StorageDevice.isAdmissible_iff]; dsimp [dev]; norm_num
  let S : EnergyStorage 2 := EnergyStorage.mk dev hadm; let C : Fin 2 → ℝ := ![-1, 2]
  have heta : S.roundTripEff < 1 := by simp [S, dev]; norm_num
  have hass : S.IsLossyAndNegPrice C := (isLossyAndNegPrice_iff S C).mpr ⟨heta, 0, by simp [C]⟩
  have hcharge : S.rho * S.sMin + S.maxNetChargeStep > S.sMax := by
    rw [S.maxNetChargeStep_def]; simp [S, dev]; norm_num
  have hdischarge : S.rho * S.sMax - S.maxNetDischargeStep < S.sMin := by
    rw [S.maxNetDischargeStep_def]; simp [S, dev]; norm_num
  exact ⟨S, C, by simp [S, dev], by simp [S, dev]; norm_num, heta, hass, hcharge, hdischarge,
    (corol2_exists_optimal_and_forall_simultaneous hass hcharge hdischarge).1,
    corol2 hass hcharge hdischarge⟩

/-- Non-degenerate `T = 3` witness with `0 < S̲`, `ρ < 1`, `η < 1`, `maxNegRunLength C = 2`, and
`ρ * S̲ + maxNetChargeStep < S̄`, satisfying the multi-period hypotheses and inexactness. -/
theorem theorem1_nonvacuous :
    ∃ (S : EnergyStorage 3) (C : Fin 3 → ℝ) (τ₁ τ₂ : Fin 3), 0 < S.sMin ∧ S.rho < 1 ∧
      S.roundTripEff < 1 ∧ S.rho * S.sMin + S.maxNetChargeStep < S.sMax ∧ maxNegRunLength C = 2 ∧
      S.IsLeakageRecoverable ∧ S.IsLossyAndNegPrice C ∧ IsLongestNegPriceInterval C τ₁ τ₂ ∧
      S.rho ^ maxNegRunLength C * S.sMin +
        S.dt * S.etaC * S.pCMax * geomSum S.rho (maxNegRunLength C) > S.sMax ∧
      theorem1BoundarySet S τ₁ τ₂ = ∅ ∧
      (∃ x : StorageSchedule 3, IsLPOptimal S C x) ∧ ¬ IsExactRelaxation S C := by
  let dev : StorageDevice :=
    { dt := 1, sMin := 1 / 20, sMax := 1, sInit := 1 / 2
      etaC := 3 / 5, etaD := 1 / 2, rho := 9 / 10, pCMax := 1, pDMax := 3 / 2 }
  have hadm : dev.IsAdmissible 3 := by rw [StorageDevice.isAdmissible_iff]; dsimp [dev]; norm_num
  let S : EnergyStorage 3 := EnergyStorage.mk dev hadm; let C : Fin 3 → ℝ := ![-2, -1, 3]
  let τ₁ : Fin 3 := 0; let τ₂ : Fin 3 := 1
  have heta : S.roundTripEff < 1 := by simp [S, dev]; norm_num
  have hsingle : S.rho * S.sMin + S.maxNetChargeStep < S.sMax := by
    rw [S.maxNetChargeStep_def]; simp [S, dev]; norm_num
  have hrec : S.IsLeakageRecoverable := by rw [isLeakageRecoverable_iff]; simp [S, dev]; norm_num
  have hass : S.IsLossyAndNegPrice C := (isLossyAndNegPrice_iff S C).mpr ⟨heta, 0, by simp [C]⟩
  have hCneg : ∀ t : Fin 3, C t < 0 ↔ t.1 ≤ 1 := by rintro ⟨_ | _ | _ | k, hk⟩ <;> simp [C]
  have hivl01 : IsNegPriceInterval C τ₁ τ₂ := (isNegPriceInterval_def C τ₁ τ₂).mpr
    ⟨by decide, fun t ht ↦ (mem_negPriceSet C).mpr ((hCneg t).mpr (Finset.mem_Icc.mp ht).2)⟩
  have hmax : IsLongestNegPriceInterval C τ₁ τ₂ := (isLongestNegPriceInterval_def C τ₁ τ₂).mpr
    ⟨hivl01, fun a b hab ↦ by
      have hb_le := (hCneg b).mp
        (hab.price_neg (Finset.right_mem_Icc.mpr ((isNegPriceInterval_def C a b).mp hab).1))
      dsimp [τ₁, τ₂]; omega⟩
  have hlen : maxNegRunLength C = 2 := by have heq := hmax.length_eq; dsimp [τ₁, τ₂] at heq; omega
  have hcond1 : S.rho ^ maxNegRunLength C * S.sMin +
      S.dt * S.etaC * S.pCMax * geomSum S.rho (maxNegRunLength C) > S.sMax := by
    rw [hlen, geomSum_succ_mul, geomSum_one]; simp [S, dev]; norm_num
  have hcond2 : theorem1BoundarySet S τ₁ τ₂ = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]; rintro ⟨TC, TD, s⟩ hmem
    rcases mem_theorem1BoundarySet.mp hmem with ⟨hunion : TC ∪ TD = _, _, hs_min, hs_max, heq⟩
    rw [show Finset.Icc τ₁ τ₂ = ({0, 1} : Finset (Fin 3)) by decide] at hunion
    have hsum01 : (∑ t ∈ ({0, 1} : Finset (Fin 3)), (9 / 10 : ℝ) ^ (1 - t.1)) = 19 / 10 := by
      rw [Finset.sum_pair (by decide : (0 : Fin 3) ≠ 1)]; norm_num
    simp only [S, dev, dt_mk, sMin_mk, sMax_mk, etaC_mk, etaD_mk, rho_mk, pCMax_mk, pDMax_mk,
      τ₁, τ₂, Fin.val_zero, Fin.val_one] at hs_min hs_max heq
    by_cases hTD : TD = ∅
    · rw [hTD, Finset.union_empty] at hunion; rw [hunion, hTD, Finset.sum_empty, hsum01] at heq
      linarith
    · obtain ⟨t₀, ht₀⟩ := Finset.nonempty_iff_ne_empty.mpr hTD
      have hTC_le : (∑ t ∈ TC, (9 / 10 : ℝ) ^ (1 - t.1)) ≤ 19 / 10 := hsum01 ▸
        Finset.sum_le_sum_of_subset_of_nonneg (hunion ▸ Finset.subset_union_left) fun _ _ _ ↦ by
          positivity
      have ht₀_val : (9 / 10 : ℝ) ≤ (9 / 10 : ℝ) ^ (1 - t₀.1) := by
        rcases Finset.mem_insert.mp ((hunion ▸ Finset.subset_union_right) ht₀) with rfl | ht₀1
        · norm_num
        · rw [Finset.mem_singleton.mp ht₀1]; norm_num
      have hTD_ge := ht₀_val.trans (Finset.single_le_sum
        (f := fun t : Fin 3 ↦ (9 / 10 : ℝ) ^ (1 - t.1)) (fun _ _ ↦ by positivity) ht₀)
      linarith
  exact ⟨S, C, τ₁, τ₂, by simp [S, dev], by simp [S, dev]; norm_num, heta, hsingle, hlen, hrec,
    hass, hmax, hcond1, hcond2, theorem1_exists_optimal_and_not_exact hrec hass hmax hcond1 hcond2⟩

end Papers.arxiv_2508_12999.EnergyStorage

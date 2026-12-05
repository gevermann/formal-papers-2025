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
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exactness for a Single Contiguous Negative-Price Interval

This module formalizes Subsection 4.4 and Appendix F of Eléa Prat, Richard Martin Lusby, and
Pierre Pinson (`arXiv:2508.12999v1`), establishing feasible dispatch perturbations and sufficient
a priori conditions for exactness of the linear relaxation when strictly negative market prices
occur in a single contiguous discrete interval.

## Main declarations

- **Optimality-contradiction perturbations**:
  `Papers.arxiv_2508_12999.EnergyStorage.not_isLPOptimal_of_state_lt_sMax`,
  `Papers.arxiv_2508_12999.EnergyStorage.not_isLPOptimal_of_sMax_on_nonneg`,
  `Papers.arxiv_2508_12999.EnergyStorage.not_isLPOptimal_of_shift_later`, and
  `Papers.arxiv_2508_12999.EnergyStorage.not_isLPOptimal_of_shift_earlier`.
- **Single negative-price interval exactness and specializations**:
  `Papers.arxiv_2508_12999.EnergyStorage.HasSingleNegPriceInterval`,
  `Papers.arxiv_2508_12999.EnergyStorage.hasSingleNegPriceInterval_iff_partition`,
  `Papers.arxiv_2508_12999.EnergyStorage.theorem2_of_isLPFeasible`,
  `Papers.arxiv_2508_12999.EnergyStorage.theorem2_literal_exp_of_isLPFeasible`,
  `Papers.arxiv_2508_12999.EnergyStorage.theorem2_of_isLeakageRecoverable`,
  `Papers.arxiv_2508_12999.EnergyStorage.theorem2_of_sMin_eq_zero`, and
  `Papers.arxiv_2508_12999.EnergyStorage.theorem2_of_rho_eq_one_sInit_eq_sMin`.
- **LP-infeasibility counterexample and intended-domain non-vacuity**:
  `Papers.arxiv_2508_12999.EnergyStorage.theorem2CounterexampleStorage`,
  `Papers.arxiv_2508_12999.EnergyStorage.theorem2CounterexamplePrices`,
  `Papers.arxiv_2508_12999.EnergyStorage.theorem2_literal_counterexample`, and
  `Papers.arxiv_2508_12999.EnergyStorage.theorem2_nonvacuous`.

## Source correspondence

Anchored to `sections/sections.tex` (`arXiv:2508.12999v1`),
Subsection 4.4 (Theorem 2 `\label{theorem2}`, lines 636–654), `sections/appendix.tex`,
Appendix F (`\label{app:thm2}`, lines 134–262), and `figures/{proof_1,proof_2}.tex`.

## Formalization Notes

1. Theorem 2 (`sections.tex:643-649`) omits an explicit LP-feasibility hypothesis (such as
   Assumption 1 `IsLeakageRecoverable` or `S̲ = 0`); when `S̲ > 0` and `ρ < 1`, self-discharge can
   exceed maximum charging so no LP-feasible schedule exists (`theorem2_literal_counterexample`).
2. Condition 2 of Theorem 2 (`sections.tex:647`) writes leading factor `ρ^(τ₂ - τ₁)` whereas the
   exact state evolution across `|T^-_1| = τ₂ - τ₁ + 1` periods (`appendix.tex:225` and Theorem 3
   `sections.tex:749` with `n₁ = τ₂ - τ₁ + 1`) has `ρ^(τ₂ - τ₁ + 1)`. Since `0 < ρ ≤ 1` and
   `0 ≤ S̲`, `ρ^(τ₂ - τ₁ + 1) * M ≤ ρ^(τ₂ - τ₁) * M`, so the literal exponent is strictly stronger
   while `ρ^(τ₂ - τ₁ + 1)` is sharp; both `theorem2_of_isLPFeasible` and
   `theorem2_literal_exp_of_isLPFeasible` are formalized under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2508_12999.EnergyStorage

/-! ### Feasible schedule perturbations excluding simultaneous charge and discharge -/

private lemma exists_pos_le_fin {T : ℕ} {f : Fin T → ℝ} (hf : ∀ t, 0 < f t) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ t, ε ≤ f t := by
  classical
  by_cases hne : (Finset.univ : Finset (Fin T)).Nonempty
  · refine ⟨(Finset.univ.image f).min' (hne.image f), ?_, fun t ↦ ?_⟩
    · obtain ⟨a, _, ha⟩ := Finset.mem_image.mp (Finset.min'_mem _ (hne.image f))
      linarith [hf a]
    · exact Finset.min'_le _ _ (Finset.mem_image_of_mem f (Finset.mem_univ t))
  · exact ⟨1, one_pos, fun t ↦ False.elim (hne ⟨t, Finset.mem_univ t⟩)⟩

private noncomputable def perturbSingle {T : ℕ} (S : EnergyStorage T)
    (x : StorageSchedule T) (t₀ : Fin T) (dc dd : ℝ) : StorageSchedule T where
  state t :=
    if t₀ ≤ t then
      x.state t + S.rho ^ (t.1 - t₀.1) * S.dt * (S.etaC * dc - (1 / S.etaD) * dd)
    else x.state t
  charge t := if t = t₀ then x.charge t + dc else x.charge t
  discharge t := if t = t₀ then x.discharge t + dd else x.discharge t

private lemma prevState_perturbSingle_eq_of_le {T : ℕ} (S : EnergyStorage T)
    (x : StorageSchedule T) {t t₀ : Fin T} (hle : t ≤ t₀) (dc dd : ℝ) :
    prevState S (perturbSingle S x t₀ dc dd) t = prevState S x t := by
  rw [prevState_def, prevState_def]
  split_ifs with h0
  · rfl
  · have hk : ¬ t₀ ≤ (⟨t.1 - 1, by omega⟩ : Fin T) := by
      rw [Fin.le_def]; have : t.1 ≤ t₀.1 := hle; simp; omega
    simp [perturbSingle, hk]

private lemma hasStorageDynamics_perturbSingle {T : ℕ} {S : EnergyStorage T}
    {x : StorageSchedule T} (hx : HasStorageDynamics S x) (t₀ : Fin T) (dc dd : ℝ) :
    HasStorageDynamics S (perturbSingle S x t₀ dc dd) := by
  rw [hasStorageDynamics_def] at hx ⊢
  intro t
  have hbase := hx t
  rcases lt_trichotomy t t₀ with hlt | rfl | hgt
  · rw [prevState_perturbSingle_eq_of_le S x (le_of_lt hlt)]; dsimp [perturbSingle]
    simpa [not_le.mpr hlt, ne_of_lt hlt] using hbase
  · rw [prevState_perturbSingle_eq_of_le S x le_rfl]; dsimp [perturbSingle]
    simp only [le_rfl, ↓reduceIte, Nat.sub_self, pow_zero, one_mul, hbase]; ring
  · have ht0 : t.1 ≠ 0 := by have : t₀.1 < t.1 := hgt; omega
    have hprev_le : t₀ ≤ (⟨t.1 - 1, by omega⟩ : Fin T) := by
      rw [Fin.le_def]; have : t₀.1 < t.1 := hgt; simp; omega
    have hprev : prevState S (perturbSingle S x t₀ dc dd) t =
        prevState S x t + S.rho ^ (t.1 - 1 - t₀.1) * S.dt * (S.etaC * dc - (1 / S.etaD) * dd) := by
      rw [prevState_def, prevState_def]; simp [ht0, perturbSingle, hprev_le]
    have hexp : t.1 - t₀.1 = (t.1 - 1 - t₀.1) + 1 := by have : t₀.1 < t.1 := hgt; omega
    rw [hprev]; dsimp [perturbSingle]
    simp only [le_of_lt hgt, ↓reduceIte, ne_of_gt hgt, hexp, pow_succ', hbase]; ring

private lemma profit_perturbSingle {T : ℕ} (S : EnergyStorage T) (C : Fin T → ℝ)
    (x : StorageSchedule T) (t₀ : Fin T) (dc dd : ℝ) :
    profit S C (perturbSingle S x t₀ dc dd) =
      profit S C x + S.dt * C t₀ * (dd - dc) := by
  have hdiff : profit S C (perturbSingle S x t₀ dc dd) - profit S C x =
      S.dt * C t₀ * (dd - dc) := by
    rw [profit_def, profit_def, ← Finset.sum_sub_distrib,
      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ t₀)]
    have herase : ∑ t ∈ Finset.univ.erase t₀,
        (S.dt * C t * ((perturbSingle S x t₀ dc dd).discharge t -
            (perturbSingle S x t₀ dc dd).charge t) -
          S.dt * C t * (x.discharge t - x.charge t)) = 0 :=
      Finset.sum_eq_zero fun t ht ↦ by simp [perturbSingle, (Finset.mem_erase.mp ht).1]
    rw [herase, add_zero]; simp [perturbSingle]; ring
  linarith

private lemma perturbSingle_two_state {T : ℕ} (S : EnergyStorage T) (x : StorageSchedule T)
    {t₁ t₂ : Fin T} (hlt : t₁ < t₂) {dc₁ dd₁ dc₂ dd₂ : ℝ}
    (hcancel : S.etaC * dc₂ - (1 / S.etaD) * dd₂ =
      -S.rho ^ (t₂.1 - t₁.1) * (S.etaC * dc₁ - (1 / S.etaD) * dd₁)) (t : Fin T) :
    (perturbSingle S (perturbSingle S x t₁ dc₁ dd₁) t₂ dc₂ dd₂).state t =
      if t₁ ≤ t ∧ t < t₂ then
        x.state t + S.rho ^ (t.1 - t₁.1) * S.dt * (S.etaC * dc₁ - (1 / S.etaD) * dd₁)
      else x.state t := by
  dsimp [perturbSingle]
  by_cases h2 : t₂ ≤ t
  · have hexp : t.1 - t₁.1 = (t.1 - t₂.1) + (t₂.1 - t₁.1) := by
      have : t₁.1 < t₂.1 := hlt; have : t₂.1 ≤ t.1 := h2; omega
    simp only [h2, (le_of_lt hlt).trans h2, not_lt_of_ge h2, and_false, ↓reduceIte, hcancel, hexp,
      pow_add]
    ring
  · by_cases h1 : t₁ ≤ t <;> simp [h1, h2, lt_of_not_ge h2]

private lemma ite_two_bounds {T : ℕ} {f : Fin T → ℝ} {t₁ t₂ : Fin T} (h12 : t₁ ≠ t₂)
    {d₁ d₂ M : ℝ} (hb : ∀ t, 0 ≤ f t ∧ f t ≤ M)
    (h₁ : 0 ≤ f t₁ + d₁ ∧ f t₁ + d₁ ≤ M) (h₂ : 0 ≤ f t₂ + d₂ ∧ f t₂ + d₂ ≤ M) (t : Fin T) :
    0 ≤ (if t = t₂ then (if t = t₁ then f t + d₁ else f t) + d₂
         else if t = t₁ then f t + d₁ else f t) ∧
      (if t = t₂ then (if t = t₁ then f t + d₁ else f t) + d₂
       else if t = t₁ then f t + d₁ else f t) ≤ M := by
  by_cases ht2 : t = t₂
  · subst ht2; simpa [h12.symm] using h₂
  · by_cases ht1 : t = t₁
    · subst ht1; simpa [h12] using h₁
    · simpa [ht1, ht2] using hb t

private lemma isLPFeasible_perturbTwo {T : ℕ} {S : EnergyStorage T} {x : StorageSchedule T}
    (hx : IsLPFeasible S x) {t₁ t₂ : Fin T} (hlt : t₁ < t₂) {dc₁ dd₁ dc₂ dd₂ : ℝ}
    (hcancel : S.etaC * dc₂ - (1 / S.etaD) * dd₂ =
      -S.rho ^ (t₂.1 - t₁.1) * (S.etaC * dc₁ - (1 / S.etaD) * dd₁))
    (hstate : ∀ t : Fin T, t₁ ≤ t ∧ t < t₂ →
      S.sMin ≤ x.state t + S.rho ^ (t.1 - t₁.1) * S.dt * (S.etaC * dc₁ - (1 / S.etaD) * dd₁) ∧
        x.state t + S.rho ^ (t.1 - t₁.1) * S.dt * (S.etaC * dc₁ - (1 / S.etaD) * dd₁) ≤ S.sMax)
    (hc₁ : 0 ≤ x.charge t₁ + dc₁ ∧ x.charge t₁ + dc₁ ≤ S.pCMax)
    (hc₂ : 0 ≤ x.charge t₂ + dc₂ ∧ x.charge t₂ + dc₂ ≤ S.pCMax)
    (hd₁ : 0 ≤ x.discharge t₁ + dd₁ ∧ x.discharge t₁ + dd₁ ≤ S.pDMax)
    (hd₂ : 0 ≤ x.discharge t₂ + dd₂ ∧ x.discharge t₂ + dd₂ ≤ S.pDMax) :
    IsLPFeasible S (perturbSingle S (perturbSingle S x t₁ dc₁ dd₁) t₂ dc₂ dd₂) := by
  have hdyn : HasStorageDynamics S x := (isLPFeasible_def S x).mp hx |>.1
  have h12 : t₁ ≠ t₂ := ne_of_lt hlt
  rw [isLPFeasible_def, hasStorageBounds_def]
  refine ⟨hasStorageDynamics_perturbSingle
    (hasStorageDynamics_perturbSingle hdyn t₁ dc₁ dd₁) t₂ dc₂ dd₂, fun t ↦ ?_,
    ite_two_bounds h12 (fun t ↦ ⟨hx.charge_nonneg t, hx.charge_le t⟩) hc₁ hc₂,
    ite_two_bounds h12 (fun t ↦ ⟨hx.discharge_nonneg t, hx.discharge_le t⟩) hd₁ hd₂⟩
  rw [perturbSingle_two_state S x hlt hcancel t]
  split_ifs with hin <;> [exact hstate t hin; exact ⟨hx.sMin_le_state t, hx.state_le_sMax t⟩]

private lemma state_bounds_of_reduce_discharge {T : ℕ} {S : EnergyStorage T}
    {x : StorageSchedule T} (hx : IsLPFeasible S x) {t : Fin T} {k : ℕ} {ε : ℝ}
    (hε : 0 ≤ ε) (hslack : ε ≤ (S.sMax - x.state t) / (S.dt * (1 / S.etaD))) :
    S.sMin ≤ x.state t + S.rho ^ k * S.dt * (S.etaC * 0 - (1 / S.etaD) * (-ε)) ∧
      x.state t + S.rho ^ k * S.dt * (S.etaC * 0 - (1 / S.etaD) * (-ε)) ≤ S.sMax := by
  have hden : 0 < S.dt * (1 / S.etaD) := mul_pos S.dt_pos (one_div_pos.mpr S.etaD_pos)
  have hε_sl : S.dt * (1 / S.etaD) * ε ≤ S.sMax - x.state t := by
    linarith [(le_div_iff₀ hden).mp hslack]
  have hstep : S.rho ^ k * S.dt * (S.etaC * 0 - (1 / S.etaD) * (-ε)) =
      S.rho ^ k * (S.dt * (1 / S.etaD) * ε) := by ring
  rw [hstep]
  have hnn : 0 ≤ S.rho ^ k * (S.dt * (1 / S.etaD) * ε) :=
    mul_nonneg (pow_nonneg S.rho_nonneg _) (mul_nonneg hden.le hε)
  have hle1 : S.rho ^ k * (S.dt * (1 / S.etaD) * ε) ≤ S.dt * (1 / S.etaD) * ε :=
    mul_le_of_le_one_left (mul_nonneg hden.le hε) (pow_le_one₀ S.rho_nonneg S.rho_le_one)
  exact ⟨by linarith [hx.sMin_le_state t], by linarith⟩

/-- No LP-optimal schedule can exhibit strictly positive discharging at a strictly negative-price
period `τ` if the state of energy remains strictly below `S̄` from `τ` through the end of the
horizon. -/
theorem not_isLPOptimal_of_state_lt_sMax {T : ℕ} {S : EnergyStorage T} {C : Fin T → ℝ}
    {x : StorageSchedule T} (hx : IsLPOptimal S C x) {τ : Fin T}
    (hd : 0 < x.discharge τ) (hCτ : C τ < 0)
    (hs : ∀ t : Fin T, τ ≤ t → x.state t < S.sMax) : False := by
  rw [isLPOptimal_def] at hx
  have hden : 0 < S.dt * (1 / S.etaD) := mul_pos S.dt_pos (one_div_pos.mpr S.etaD_pos)
  obtain ⟨ε₀, hε₀, hslack⟩ := exists_pos_le_fin
    (f := fun t : Fin T ↦ if τ ≤ t then (S.sMax - x.state t) / (S.dt * (1 / S.etaD)) else 1)
    fun t ↦ by split_ifs with h <;> [exact div_pos (sub_pos.mpr (hs t h)) hden; exact one_pos]
  let ε : ℝ := min ε₀ (x.discharge τ)
  have hε_pos : 0 < ε := lt_min hε₀ hd
  let x' := perturbSingle S x τ 0 (-ε)
  have hx'Feas : IsLPFeasible S x' := by
    have hdyn : HasStorageDynamics S x := (isLPFeasible_def S x).mp hx.1 |>.1
    rw [isLPFeasible_def, hasStorageBounds_def]
    refine ⟨hasStorageDynamics_perturbSingle hdyn τ 0 (-ε), fun t ↦ ?_, fun t ↦ ?_, fun t ↦ ?_⟩
    · dsimp [x', perturbSingle]
      split_ifs with hle
      · have h0 := hslack t; simp only [hle, ↓reduceIte] at h0
        exact state_bounds_of_reduce_discharge hx.1 hε_pos.le ((min_le_left _ _).trans h0)
      · exact ⟨hx.1.sMin_le_state t, hx.1.state_le_sMax t⟩
    · dsimp [x', perturbSingle]; split_ifs <;> simp [hx.1.charge_nonneg t, hx.1.charge_le t]
    · dsimp [x', perturbSingle]
      split_ifs with hteq
      · subst hteq
        exact ⟨by linarith [min_le_right ε₀ (x.discharge t)], by linarith [hx.1.discharge_le t]⟩
      · exact ⟨hx.1.discharge_nonneg t, hx.1.discharge_le t⟩
  have hprof := profit_perturbSingle S C x τ 0 (-ε)
  nlinarith [hx.2 x' hx'Feas, mul_pos S.dt_pos (neg_pos.mpr hCτ)]

/-- No LP-optimal schedule can exhibit strictly positive discharging at a strictly negative-price
period `τ` if the first subsequent period `tmax > τ` reaching `S̄` has nonnegative market price. -/
theorem not_isLPOptimal_of_sMax_on_nonneg {T : ℕ} {S : EnergyStorage T} {C : Fin T → ℝ}
    {x : StorageSchedule T} (hx : IsLPOptimal S C x) {τ tmax : Fin T}
    (hlt : τ < tmax) (hd : 0 < x.discharge τ) (hCτ : C τ < 0) (hCm : 0 ≤ C tmax)
    (hmax : x.state tmax = S.sMax)
    (hbefore : ∀ t : Fin T, τ ≤ t → t < tmax → x.state t < S.sMax) : False := by
  rw [isLPOptimal_def] at hx
  have hm0 : tmax.1 ≠ 0 := by have : τ.1 < tmax.1 := hlt; omega
  have hprev_lt : prevState S x tmax < S.sMax := by
    rw [prevState_def]; simp only [hm0, ↓reduceDIte]
    exact hbefore ⟨tmax.1 - 1, by omega⟩
      (Fin.mk_le_mk.mpr (by have : τ.1 < tmax.1 := hlt; omega)) (Fin.mk_lt_mk.mpr (by omega))
  have hc_pos : 0 < x.charge tmax := by
    by_contra hnc
    have hc0 : x.charge tmax = 0 := le_antisymm (not_lt.mp hnc) (hx.1.charge_nonneg tmax)
    have hdyn := hx.1.state_eq tmax
    rw [hmax, hc0] at hdyn
    have hp_nn : 0 ≤ prevState S x tmax := S.sMin_nonneg.trans (hx.1.sMin_le_prevState tmax)
    have hd_nn : 0 ≤ S.dt * ((1 / S.etaD) * x.discharge tmax) :=
      mul_nonneg S.dt_pos.le (mul_nonneg (one_div_pos.mpr S.etaD_pos).le
        (hx.1.discharge_nonneg tmax))
    nlinarith [S.rho_le_one]
  have hden : 0 < S.dt * (1 / S.etaD) := mul_pos S.dt_pos (one_div_pos.mpr S.etaD_pos)
  obtain ⟨ε₀, hε₀, hslack⟩ := exists_pos_le_fin
    (f := fun t : Fin T ↦
      if τ ≤ t ∧ t < tmax then (S.sMax - x.state t) / (S.dt * (1 / S.etaD)) else 1)
    fun t ↦ by
      split_ifs with h <;> [exact div_pos (sub_pos.mpr (hbefore t h.1 h.2)) hden; exact one_pos]
  have hpow_pos : 0 < S.rho ^ (tmax.1 - τ.1) := pow_pos S.rho_pos _
  let cBound : ℝ := x.charge tmax * S.roundTripEff / S.rho ^ (tmax.1 - τ.1)
  let ε : ℝ := min ε₀ (min (x.discharge τ) cBound)
  have hε_pos : 0 < ε :=
    lt_min hε₀ (lt_min hd (div_pos (mul_pos hc_pos S.roundTripEff_pos) hpow_pos))
  have hε_d : ε ≤ x.discharge τ := (min_le_right _ _).trans (min_le_left _ _)
  let δc : ℝ := S.rho ^ (tmax.1 - τ.1) * ε / S.roundTripEff
  have hδ_nn : 0 ≤ δc := div_nonneg (mul_nonneg hpow_pos.le hε_pos.le) S.roundTripEff_pos.le
  have hδ_le : δc ≤ x.charge tmax := by
    have hε_cb : ε ≤ cBound := (min_le_right _ _).trans (min_le_right _ _)
    dsimp [δc, cBound] at hε_cb ⊢
    rw [div_le_iff₀ S.roundTripEff_pos]
    linarith [(le_div_iff₀ hpow_pos).mp hε_cb]
  have hcancel : S.etaC * (-δc) - (1 / S.etaD) * 0 =
      -S.rho ^ (tmax.1 - τ.1) * (S.etaC * 0 - (1 / S.etaD) * (-ε)) := by
    dsimp [δc]; rw [S.roundTripEff_def]
    have := S.etaC_ne_zero; have := S.etaD_ne_zero; field_simp; ring
  let x' := perturbSingle S (perturbSingle S x τ 0 (-ε)) tmax (-δc) 0
  have hx'Feas : IsLPFeasible S x' :=
    isLPFeasible_perturbTwo hx.1 hlt hcancel
      (fun t hin ↦ by
        have h0 := hslack t; simp only [hin, and_self, ↓reduceIte] at h0
        exact state_bounds_of_reduce_discharge hx.1 hε_pos.le ((min_le_left _ _).trans h0))
      ⟨by linarith [hx.1.charge_nonneg τ], by linarith [hx.1.charge_le τ]⟩
      ⟨by linarith, by linarith [hx.1.charge_le tmax]⟩
      ⟨by linarith, by linarith [hx.1.discharge_le τ]⟩
      ⟨by linarith [hx.1.discharge_nonneg tmax], by linarith [hx.1.discharge_le tmax]⟩
  have hprof := hx.2 x' hx'Feas
  dsimp [x'] at hprof; rw [profit_perturbSingle, profit_perturbSingle] at hprof
  nlinarith [mul_pos S.dt_pos (neg_pos.mpr hCτ), mul_nonneg S.dt_pos.le hCm]

/-- No LP-optimal schedule can exhibit strictly positive discharging at a strictly negative-price
period `τ` if a later nonnegative-price period `τ' > τ` has slack `p_{τ'}^D < P̄^D` with state
strictly below `S̄` across `[τ, τ')`. -/
theorem not_isLPOptimal_of_shift_later {T : ℕ} {S : EnergyStorage T} {C : Fin T → ℝ}
    {x : StorageSchedule T} (hx : IsLPOptimal S C x) {τ τ' : Fin T}
    (hlt : τ < τ') (hd : 0 < x.discharge τ) (hd' : x.discharge τ' < S.pDMax)
    (hCτ : C τ < 0) (hCτ' : 0 ≤ C τ')
    (hbefore : ∀ t : Fin T, τ ≤ t → t < τ' → x.state t < S.sMax) : False := by
  rw [isLPOptimal_def] at hx
  have hden : 0 < S.dt * (1 / S.etaD) := mul_pos S.dt_pos (one_div_pos.mpr S.etaD_pos)
  obtain ⟨ε₀, hε₀, hslack⟩ := exists_pos_le_fin
    (f := fun t : Fin T ↦
      if τ ≤ t ∧ t < τ' then (S.sMax - x.state t) / (S.dt * (1 / S.etaD)) else 1)
    fun t ↦ by
      split_ifs with h <;> [exact div_pos (sub_pos.mpr (hbefore t h.1 h.2)) hden; exact one_pos]
  let ε : ℝ := min ε₀ (min (x.discharge τ) (S.pDMax - x.discharge τ'))
  have hε_pos : 0 < ε := lt_min hε₀ (lt_min hd (sub_pos.mpr hd'))
  have hε_d : ε ≤ x.discharge τ := (min_le_right _ _).trans (min_le_left _ _)
  let δd : ℝ := S.rho ^ (τ'.1 - τ.1) * ε
  have hδ_nn : 0 ≤ δd := mul_nonneg (pow_nonneg S.rho_nonneg _) hε_pos.le
  have hδ_le : δd ≤ S.pDMax - x.discharge τ' :=
    (mul_le_of_le_one_left hε_pos.le (pow_le_one₀ S.rho_nonneg S.rho_le_one)).trans
      ((min_le_right _ _).trans (min_le_right _ _))
  have hcancel : S.etaC * 0 - (1 / S.etaD) * δd =
      -S.rho ^ (τ'.1 - τ.1) * (S.etaC * 0 - (1 / S.etaD) * (-ε)) := by dsimp [δd]; ring
  let x' := perturbSingle S (perturbSingle S x τ 0 (-ε)) τ' 0 δd
  have hx'Feas : IsLPFeasible S x' :=
    isLPFeasible_perturbTwo hx.1 hlt hcancel
      (fun t hin ↦ by
        have h0 := hslack t; simp only [hin, and_self, ↓reduceIte] at h0
        exact state_bounds_of_reduce_discharge hx.1 hε_pos.le ((min_le_left _ _).trans h0))
      ⟨by linarith [hx.1.charge_nonneg τ], by linarith [hx.1.charge_le τ]⟩
      ⟨by linarith [hx.1.charge_nonneg τ'], by linarith [hx.1.charge_le τ']⟩
      ⟨by linarith, by linarith [hx.1.discharge_le τ]⟩
      ⟨by linarith [hx.1.discharge_nonneg τ'], by linarith⟩
  have hprof := hx.2 x' hx'Feas
  dsimp [x'] at hprof; rw [profit_perturbSingle, profit_perturbSingle] at hprof
  nlinarith [mul_pos S.dt_pos (neg_pos.mpr hCτ), mul_nonneg S.dt_pos.le hCτ']

/-- No LP-optimal schedule can exhibit strictly positive discharging at a strictly negative-price
period `τ` if an earlier nonnegative-price period `τ' < τ` has slack `p_{τ'}^D < P̄^D` with state
strictly above `S̲` across `[τ', τ)`. -/
theorem not_isLPOptimal_of_shift_earlier {T : ℕ} {S : EnergyStorage T} {C : Fin T → ℝ}
    {x : StorageSchedule T} (hx : IsLPOptimal S C x) {τ' τ : Fin T}
    (hlt : τ' < τ) (hd' : x.discharge τ' < S.pDMax) (hd : 0 < x.discharge τ)
    (hCτ' : 0 ≤ C τ') (hCτ : C τ < 0)
    (hbetween : ∀ t : Fin T, τ' ≤ t → t < τ → S.sMin < x.state t) : False := by
  rw [isLPOptimal_def] at hx
  have hden : 0 < S.dt * (1 / S.etaD) := mul_pos S.dt_pos (one_div_pos.mpr S.etaD_pos)
  obtain ⟨ε₀, hε₀, hslack⟩ := exists_pos_le_fin
    (f := fun t : Fin T ↦
      if τ' ≤ t ∧ t < τ then (x.state t - S.sMin) / (S.dt * (1 / S.etaD)) else 1)
    fun t ↦ by
      split_ifs with h <;> [exact div_pos (sub_pos.mpr (hbetween t h.1 h.2)) hden; exact one_pos]
  let ε : ℝ := min ε₀ (min (S.pDMax - x.discharge τ') (x.discharge τ))
  have hε_pos : 0 < ε := lt_min hε₀ (lt_min (sub_pos.mpr hd') hd)
  have hε_le : ε ≤ ε₀ := min_le_left _ _
  have hε_d' : ε ≤ S.pDMax - x.discharge τ' := (min_le_right _ _).trans (min_le_left _ _)
  let δd : ℝ := S.rho ^ (τ.1 - τ'.1) * ε
  have hδ_pos : 0 < δd := mul_pos (pow_pos S.rho_pos _) hε_pos
  have hδ_le : δd ≤ x.discharge τ :=
    (mul_le_of_le_one_left hε_pos.le (pow_le_one₀ S.rho_nonneg S.rho_le_one)).trans
      ((min_le_right _ _).trans (min_le_right _ _))
  have hcancel : S.etaC * 0 - (1 / S.etaD) * (-δd) =
      -S.rho ^ (τ.1 - τ'.1) * (S.etaC * 0 - (1 / S.etaD) * ε) := by dsimp [δd]; ring
  let x' := perturbSingle S (perturbSingle S x τ' 0 ε) τ 0 (-δd)
  have hx'Feas : IsLPFeasible S x' :=
    isLPFeasible_perturbTwo hx.1 hlt hcancel
      (fun t hin ↦ by
        have h0 := hslack t; simp only [hin, and_self, ↓reduceIte] at h0
        have hε_sl : S.dt * (1 / S.etaD) * ε ≤ x.state t - S.sMin := by
          linarith [(le_div_iff₀ hden).mp (hε_le.trans h0)]
        have hstep_eq : S.rho ^ (t.1 - τ'.1) * S.dt * (S.etaC * 0 - (1 / S.etaD) * ε) =
            -(S.rho ^ (t.1 - τ'.1) * (S.dt * (1 / S.etaD) * ε)) := by ring
        rw [hstep_eq]
        have hnn : 0 ≤ S.rho ^ (t.1 - τ'.1) * (S.dt * (1 / S.etaD) * ε) :=
          mul_nonneg (pow_nonneg S.rho_nonneg _) (mul_nonneg hden.le hε_pos.le)
        have hle1 : S.rho ^ (t.1 - τ'.1) * (S.dt * (1 / S.etaD) * ε) ≤ S.dt * (1 / S.etaD) * ε :=
          mul_le_of_le_one_left (mul_nonneg hden.le hε_pos.le)
            (pow_le_one₀ S.rho_nonneg S.rho_le_one)
        exact ⟨by linarith, by linarith [hx.1.state_le_sMax t]⟩)
      ⟨by linarith [hx.1.charge_nonneg τ'], by linarith [hx.1.charge_le τ']⟩
      ⟨by linarith [hx.1.charge_nonneg τ], by linarith [hx.1.charge_le τ]⟩
      ⟨by linarith [hx.1.discharge_nonneg τ'], by linarith⟩
      ⟨by linarith, by linarith [hx.1.discharge_le τ]⟩
  have hprof := hx.2 x' hx'Feas
  dsimp [x'] at hprof; rw [profit_perturbSingle, profit_perturbSingle] at hprof
  nlinarith [mul_pos S.dt_pos (neg_pos.mpr hCτ), mul_nonneg S.dt_pos.le hCτ']

/-! ### Single negative-price interval exactness and specializations -/

/-- Market price profile whose strictly negative-price periods form a single nonempty contiguous
discrete interval `[τ₁, τ₂]`. -/
def HasSingleNegPriceInterval {T : ℕ} (C : Fin T → ℝ) (τ₁ τ₂ : Fin T) : Prop :=
  τ₁ ≤ τ₂ ∧ negPriceSet C = Finset.Icc τ₁ τ₂

lemma hasSingleNegPriceInterval_def {T : ℕ} (C : Fin T → ℝ) (τ₁ τ₂ : Fin T) :
    HasSingleNegPriceInterval C τ₁ τ₂ ↔ τ₁ ≤ τ₂ ∧ negPriceSet C = Finset.Icc τ₁ τ₂ := by rfl

@[simp, grind =] lemma hasSingleNegPriceInterval_iff {T : ℕ} (C : Fin T → ℝ) (τ₁ τ₂ : Fin T) :
    HasSingleNegPriceInterval C τ₁ τ₂ ↔ τ₁ ≤ τ₂ ∧ negPriceSet C = Finset.Icc τ₁ τ₂ := by rfl

/-- Partition characterization of `HasSingleNegPriceInterval C τ₁ τ₂` into a prefix `{t | t < τ₁}`
of nonnegative prices, the nonempty negative-price interval `[τ₁, τ₂]`, and a suffix
`{t | τ₂ < t}` of nonnegative prices. -/
theorem hasSingleNegPriceInterval_iff_partition {T : ℕ} (C : Fin T → ℝ) (τ₁ τ₂ : Fin T) :
    HasSingleNegPriceInterval C τ₁ τ₂ ↔
      τ₁ ≤ τ₂ ∧
      Finset.Icc τ₁ τ₂ ⊆ negPriceSet C ∧
      Finset.univ.filter (· < τ₁) ⊆ nonnegPriceSet C ∧
      Finset.univ.filter (τ₂ < ·) ⊆ nonnegPriceSet C ∧
      (Finset.univ : Finset (Fin T)) =
        Finset.univ.filter (· < τ₁) ∪ Finset.Icc τ₁ τ₂ ∪ Finset.univ.filter (τ₂ < ·) := by
  rw [hasSingleNegPriceInterval_def]
  constructor
  · rintro ⟨hle, hneg⟩
    refine ⟨hle, by rw [hneg], fun t ht ↦ ?_, fun t ht ↦ ?_, ?_⟩
    · have hnot : t ∉ negPriceSet C := by
        rw [hneg, Finset.mem_Icc]; exact fun h ↦ not_le_of_gt (Finset.mem_filter.mp ht).2 h.1
      rwa [mem_negPriceSet, not_lt, ← mem_nonnegPriceSet] at hnot
    · have hnot : t ∉ negPriceSet C := by
        rw [hneg, Finset.mem_Icc]; exact fun h ↦ not_le_of_gt (Finset.mem_filter.mp ht).2 h.2
      rwa [mem_negPriceSet, not_lt, ← mem_nonnegPriceSet] at hnot
    · ext t
      simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, Finset.mem_Icc,
        true_and, true_iff]
      rcases lt_or_ge t τ₁ with h1 | h1
      · exact Or.inl (Or.inl h1)
      · rcases le_or_gt t τ₂ with h2 | h2 <;> [exact Or.inl (Or.inr ⟨h1, h2⟩); exact Or.inr h2]
  · rintro ⟨hle, hsub_neg, hsub_lt, hsub_gt, _⟩
    refine ⟨hle, Finset.Subset.antisymm (fun t ht ↦ ?_) hsub_neg⟩
    have hCt : C t < 0 := (mem_negPriceSet C).mp ht
    refine Finset.mem_Icc.mpr ⟨le_of_not_gt fun hlt ↦ ?_, le_of_not_gt fun hgt ↦ ?_⟩
    · linarith [(mem_nonnegPriceSet C).mp
        (hsub_lt (Finset.mem_filter.mpr ⟨Finset.mem_univ t, hlt⟩))]
    · linarith [(mem_nonnegPriceSet C).mp
        (hsub_gt (Finset.mem_filter.mpr ⟨Finset.mem_univ t, hgt⟩))]

/-- Under `IsLossyAndNegPrice`, a single negative-price interval `[τ₁, τ₂]`, nonempty LP feasible
set, and the sharp capacity upper bound across `τ₂ - τ₁ + 1` maximum-charging steps from the lowest
reachable pre-interval state, the linear relaxation is exact. -/
theorem theorem2_of_isLPFeasible {T : ℕ} {S : EnergyStorage T} {C : Fin T → ℝ}
    {τ₁ τ₂ : Fin T} (hass : S.IsLossyAndNegPrice C)
    (hsingle : HasSingleNegPriceInterval C τ₁ τ₂)
    (hfeas : ∃ x : StorageSchedule T, IsLPFeasible S x)
    (hcond :
      S.rho ^ (τ₂.1 - τ₁.1 + 1) *
        max (S.rho ^ τ₁.1 * S.sInit - S.maxNetDischargeStep * geomSum S.rho τ₁.1) S.sMin +
        S.maxNetChargeStep * geomSum S.rho (τ₂.1 - τ₁.1 + 1) ≤ S.sMax) :
    IsExactRelaxation S C := by
  classical
  obtain ⟨_, hneg_eq⟩ := (hasSingleNegPriceInterval_def C τ₁ τ₂).mp hsingle
  obtain ⟨x₀, hx₀⟩ := exists_isLPOptimal_of_isLPFeasible S C hfeas
  obtain ⟨x, hxOpt, _, hnonneg_comp, _⟩ :=
    exists_isLPOptimal_no_simultaneous_on_nonneg S ((isLossyAndNegPrice_def S C).mp hass).1 hx₀
  have hxFeas : IsLPFeasible S x := (isLPOptimal_def S C x).mp hxOpt |>.1
  by_cases hxCC : IsCCFeasible S x
  · exact (isExactRelaxation_def S C).mpr ⟨x, hxOpt, hxCC⟩
  exfalso
  have hhasSim : HasSimultaneousCD x := by
    by_contra hnsim
    exact hxCC ((isCCFeasible_iff_not_hasSimultaneousCD S x).mpr ⟨hxFeas, hnsim⟩)
  obtain ⟨τ, hsim⟩ := (hasSimultaneousCD_def x).mp hhasSim
  have hCτ : C τ < 0 := by
    by_contra hnn; nlinarith [hsim.1, hsim.2, hnonneg_comp τ (not_lt.mp hnn)]
  obtain ⟨hτ₁_le_τ, _⟩ := Finset.mem_Icc.mp (hneg_eq ▸ (mem_negPriceSet C).mpr hCτ)
  by_cases hall_lt : ∀ t : Fin T, τ ≤ t → x.state t < S.sMax
  · exact not_isLPOptimal_of_state_lt_sMax hxOpt hsim.2 hCτ hall_lt
  obtain ⟨t₁, ht₁_ge, ht₁_ge_max⟩ : ∃ t : Fin T, τ ≤ t ∧ S.sMax ≤ x.state t := by
    by_contra hno; exact hall_lt fun t ht ↦ lt_of_not_ge fun hge ↦ hno ⟨t, ht, hge⟩
  let sMaxSet : Finset (Fin T) := Finset.univ.filter fun t ↦ τ ≤ t ∧ x.state t = S.sMax
  have hsMaxNe : sMaxSet.Nonempty :=
    ⟨t₁, Finset.mem_filter.mpr ⟨Finset.mem_univ t₁, ht₁_ge,
      le_antisymm (hxFeas.state_le_sMax t₁) ht₁_ge_max⟩⟩
  let tmax : Fin T := sMaxSet.min' hsMaxNe
  have htmax_mem := Finset.mem_filter.mp (Finset.min'_mem sMaxSet hsMaxNe)
  have hτ_le_tmax : τ ≤ tmax := htmax_mem.2.1
  have htmax_eq : x.state tmax = S.sMax := htmax_mem.2.2
  have hass3 : S.IsLeakageRecoverable := hxFeas.isLeakageRecoverable_of_state_eq_sMax htmax_eq
  have hlt_before_tmax : ∀ t : Fin T, τ ≤ t → t < tmax → x.state t < S.sMax := fun t ht1 ht2 ↦
    lt_of_le_of_ne (hxFeas.state_le_sMax t) fun heq ↦ not_lt_of_ge
      (Finset.min'_le sMaxSet t (Finset.mem_filter.mpr ⟨Finset.mem_univ t, ht1, heq⟩)) ht2
  by_cases hCtmax : 0 ≤ C tmax
  · have hτ_lt_tmax : τ < tmax := lt_of_le_of_ne hτ_le_tmax fun h ↦ by linarith [h ▸ hCτ]
    exact not_isLPOptimal_of_sMax_on_nonneg hxOpt hτ_lt_tmax hsim.2 hCτ hCtmax htmax_eq
      hlt_before_tmax
  obtain ⟨hτ₁_le_tmax, htmax_le_τ₂⟩ :=
    Finset.mem_Icc.mp (hneg_eq ▸ (mem_negPriceSet C).mpr (lt_of_not_ge hCtmax))
  let M₁ : ℝ := max (S.rho ^ τ₁.1 * S.sInit - S.maxNetDischargeStep * geomSum S.rho τ₁.1) S.sMin
  have hM₁_full : S.chargeAffineStep^[τ₂.1 - τ₁.1 + 1] M₁ ≤ S.sMax := by
    rwa [S.iterate_chargeAffineStep_eq]
  let m : ℕ := tmax.1 + 1 - τ₁.1
  have hm_le : m ≤ τ₂.1 - τ₁.1 + 1 := by
    dsimp [m]; have : τ₁.1 ≤ tmax.1 := hτ₁_le_tmax; have : tmax.1 ≤ τ₂.1 := htmax_le_τ₂; omega
  have hM₁_m : S.chargeAffineStep^[m] M₁ ≤ S.sMax :=
    (iterate_chargeAffineStep_le_of_le hass3 hm_le hM₁_full).trans hM₁_full
  have hC_prefix : ∀ k : Fin T, k < τ₁ → 0 ≤ C k := fun k hk ↦ by
    have hnot : k ∉ negPriceSet C := by
      rw [hneg_eq, Finset.mem_Icc]; exact fun h ↦ not_le_of_gt hk h.1
    rwa [mem_negPriceSet, not_lt] at hnot
  have hex_sub : ∃ k : Fin T, k < τ₁ ∧ x.discharge k < S.pDMax := by
    by_contra hno
    have hmax_pre : ∀ k : Fin T, 0 ≤ k.1 → k.1 < 0 + τ₁.1 →
        x.charge k = 0 ∧ x.discharge k = S.pDMax := by
      intro k _ hk2
      have hk_lt : k < τ₁ := Fin.mk_lt_mk.mpr (by omega)
      have hdk : x.discharge k = S.pDMax :=
        le_antisymm (hxFeas.discharge_le k) (not_lt.mp fun hlt_d ↦ hno ⟨k, hk_lt, hlt_d⟩)
      exact ⟨(mul_eq_zero.mp (hnonneg_comp k (hC_prefix k hk_lt))).resolve_right
        (hdk ▸ ne_of_gt S.pDMax_pos), hdk⟩
    have hst_τ₁ := hxFeas.stateAt_add_eq_of_maxDischarge (show 0 + τ₁.1 ≤ T by have := τ₁.2; omega)
      hmax_pre
    simp only [Nat.zero_add, stateAt_mk_zero] at hst_τ₁
    have hst_le_M₁ : stateAt S x ⟨τ₁.1, by have := τ₁.2; omega⟩ ≤ M₁ :=
      hst_τ₁ ▸ le_max_left _ _
    have hbm_T : τ₁.1 + m ≤ T := by
      dsimp [m]; have : τ₁.1 ≤ tmax.1 := hτ₁_le_tmax; have := tmax.2; omega
    have hdis : ∃ k : Fin T, τ₁.1 ≤ k.1 ∧ k.1 < τ₁.1 + m ∧ 0 < x.discharge k :=
      ⟨τ, hτ₁_le_τ, by
        dsimp [m]; have : τ₁.1 ≤ τ.1 := hτ₁_le_τ; have : τ.1 ≤ tmax.1 := hτ_le_tmax; omega,
        hsim.2⟩
    have hlt_it := hxFeas.stateAt_add_lt_iterate_of_discharge_pos hbm_T hdis
    have hle_max := (S.monotone_iterate_chargeAffineStep m hst_le_M₁).trans hM₁_m
    have hst_eq : stateAt S x ⟨τ₁.1 + m, Nat.lt_succ_of_le hbm_T⟩ = x.state tmax := by
      rw [← stateAt_succ]; congr 1
      exact Fin.ext (by
        change τ₁.1 + m = tmax.1 + 1; dsimp [m]; have : τ₁.1 ≤ tmax.1 := hτ₁_le_tmax; omega)
    linarith
  let subSet : Finset (Fin T) := Finset.univ.filter fun k ↦ k < τ₁ ∧ x.discharge k < S.pDMax
  have hsubNe : subSet.Nonempty := by
    obtain ⟨k, hk1, hk2⟩ := hex_sub; exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk1, hk2⟩⟩
  let τ' : Fin T := subSet.max' hsubNe
  have hτ'_mem := Finset.mem_filter.mp (Finset.max'_mem subSet hsubNe)
  refine not_isLPOptimal_of_shift_earlier hxOpt (hτ'_mem.2.1.trans_le hτ₁_le_τ) hτ'_mem.2.2 hsim.2
    (hC_prefix τ' hτ'_mem.2.1) hCτ ?_
  intro tmin ht1 ht2
  refine lt_of_le_of_ne (hxFeas.sMin_le_state tmin) fun heq_min ↦ ?_
  let tnext : Fin T := ⟨tmin.1 + 1, by have : tmin.1 < τ.1 := ht2; have := τ.2; omega⟩
  have htnext_val : tnext.1 = tmin.1 + 1 := rfl
  rcases lt_or_ge tnext τ₁ with hnext_lt | hnext_ge
  · have hgt_τ' : τ' < tnext := by
      rw [Fin.lt_def, htnext_val]; have : τ'.1 ≤ tmin.1 := ht1; omega
    have hd_max : x.discharge tnext = S.pDMax :=
      le_antisymm (hxFeas.discharge_le tnext) (not_lt.mp fun hlt_d ↦ not_lt_of_ge
        (Finset.le_max' subSet tnext
          (Finset.mem_filter.mpr ⟨Finset.mem_univ tnext, hnext_lt, hlt_d⟩)) hgt_τ')
    have hc0 : x.charge tnext = 0 :=
      (mul_eq_zero.mp (hnonneg_comp tnext (hC_prefix tnext hnext_lt))).resolve_right
        (hd_max ▸ ne_of_gt S.pDMax_pos)
    have hprev_min : prevState S x tnext = S.sMin := by
      rw [prevState_def]; simp [tnext, heq_min.symm]
    have hdyn := hxFeas.state_eq tnext
    have hstep_eq : S.dt * (S.etaC * 0 - (1 / S.etaD) * S.pDMax) = -S.maxNetDischargeStep := by
      rw [S.maxNetDischargeStep_def]; ring
    rw [hprev_min, hc0, hd_max, hstep_eq] at hdyn
    nlinarith [S.sMin_nonneg, S.rho_le_one, hxFeas.sMin_le_state tnext, S.maxNetDischargeStep_pos]
  · let d : ℕ := tmax.1 + 1 - tnext.1
    have hd_le_m : d ≤ m := by dsimp [d, m]; have : τ₁.1 ≤ tnext.1 := hnext_ge; omega
    have hnd_T : tnext.1 + d ≤ T := by
      dsimp [d]; have : tmin.1 < τ.1 := ht2; have : τ.1 ≤ tmax.1 := hτ_le_tmax
      have := tmax.2; omega
    have hdis : ∃ k : Fin T, tnext.1 ≤ k.1 ∧ k.1 < tnext.1 + d ∧ 0 < x.discharge k :=
      ⟨τ, by have : tmin.1 < τ.1 := ht2; omega,
        by dsimp [d]; have : tmin.1 < τ.1 := ht2; have : τ.1 ≤ tmax.1 := hτ_le_tmax; omega,
        hsim.2⟩
    have hlt_it := hxFeas.stateAt_add_lt_iterate_of_discharge_pos hnd_T hdis
    have hst_next : stateAt S x ⟨tnext.1, by omega⟩ = S.sMin := by
      dsimp [tnext]; rw [stateAt_mk_succ S x tmin.1 tmin.2]; exact heq_min.symm
    have hle_max : S.chargeAffineStep^[d] (stateAt S x ⟨tnext.1, by omega⟩) ≤ S.sMax := by
      rw [hst_next]
      exact (S.monotone_iterate_chargeAffineStep d (le_max_right _ _)).trans
        ((iterate_chargeAffineStep_le_of_le hass3 hd_le_m hM₁_m).trans hM₁_m)
    have hst_eq : stateAt S x ⟨tnext.1 + d, Nat.lt_succ_of_le hnd_T⟩ = x.state tmax := by
      rw [← stateAt_succ]; congr 1
      exact Fin.ext (by
        change tnext.1 + d = tmax.1 + 1; dsimp [d]
        have : tmin.1 < τ.1 := ht2; have : τ.1 ≤ tmax.1 := hτ_le_tmax; omega)
    linarith

/-- Single-interval exactness under nonempty LP feasible set with the paper's literal `ρ^(τ₂ - τ₁)`
leading exponent, which is strictly stronger than the sharp `ρ^(τ₂ - τ₁ + 1)` exponent. -/
theorem theorem2_literal_exp_of_isLPFeasible {T : ℕ} {S : EnergyStorage T} {C : Fin T → ℝ}
    {τ₁ τ₂ : Fin T} (hass : S.IsLossyAndNegPrice C)
    (hsingle : HasSingleNegPriceInterval C τ₁ τ₂)
    (hfeas : ∃ x : StorageSchedule T, IsLPFeasible S x)
    (hcond :
      S.rho ^ (τ₂.1 - τ₁.1) *
        max (S.rho ^ τ₁.1 * S.sInit - S.maxNetDischargeStep * geomSum S.rho τ₁.1) S.sMin +
        S.maxNetChargeStep * geomSum S.rho (τ₂.1 - τ₁.1 + 1) ≤ S.sMax) :
    IsExactRelaxation S C := by
  refine theorem2_of_isLPFeasible hass hsingle hfeas ?_
  let M₁ : ℝ := max (S.rho ^ τ₁.1 * S.sInit - S.maxNetDischargeStep * geomSum S.rho τ₁.1) S.sMin
  have hpow : S.rho ^ (τ₂.1 - τ₁.1 + 1) ≤ S.rho ^ (τ₂.1 - τ₁.1) := by
    rw [pow_succ]; exact mul_le_of_le_one_right (pow_nonneg S.rho_nonneg _) S.rho_le_one
  have hmul : S.rho ^ (τ₂.1 - τ₁.1 + 1) * M₁ ≤ S.rho ^ (τ₂.1 - τ₁.1) * M₁ :=
    mul_le_mul_of_nonneg_right hpow (S.sMin_nonneg.trans (le_max_right _ _))
  linarith

/-- Single-interval exactness under `IsLeakageRecoverable`. -/
theorem theorem2_of_isLeakageRecoverable {T : ℕ} {S : EnergyStorage T} {C : Fin T → ℝ}
    {τ₁ τ₂ : Fin T} (hass3 : S.IsLeakageRecoverable) (hass : S.IsLossyAndNegPrice C)
    (hsingle : HasSingleNegPriceInterval C τ₁ τ₂)
    (hcond :
      S.rho ^ (τ₂.1 - τ₁.1 + 1) *
        max (S.rho ^ τ₁.1 * S.sInit - S.maxNetDischargeStep * geomSum S.rho τ₁.1) S.sMin +
        S.maxNetChargeStep * geomSum S.rho (τ₂.1 - τ₁.1 + 1) ≤ S.sMax) :
    IsExactRelaxation S C :=
  theorem2_of_isLPFeasible hass hsingle (exists_isLPFeasible_of_isLeakageRecoverable S hass3) hcond

/-- Single-interval exactness when `S̲ = 0`, requiring no leakage-recoverability assumption. -/
theorem theorem2_of_sMin_eq_zero {T : ℕ} {S : EnergyStorage T} {C : Fin T → ℝ}
    {τ₁ τ₂ : Fin T} (hsmin : S.sMin = 0) (hass : S.IsLossyAndNegPrice C)
    (hsingle : HasSingleNegPriceInterval C τ₁ τ₂)
    (hcond :
      S.rho ^ (τ₂.1 - τ₁.1 + 1) *
        max (S.rho ^ τ₁.1 * S.sInit - S.maxNetDischargeStep * geomSum S.rho τ₁.1) S.sMin +
        S.maxNetChargeStep * geomSum S.rho (τ₂.1 - τ₁.1 + 1) ≤ S.sMax) :
    IsExactRelaxation S C :=
  theorem2_of_isLPFeasible hass hsingle (exists_isLPFeasible_of_sMin_eq_zero S hsmin) hcond

/-- Without self-discharge (`ρ = 1`) and starting at `S^{init} = S̲`, the linear relaxation over a
single negative-price interval `[τ₁, τ₂]` is exact whenever the duration of charge is at least
`(τ₂ - τ₁ + 1) * Δt`. -/
theorem theorem2_of_rho_eq_one_sInit_eq_sMin {T : ℕ} {S : EnergyStorage T} {C : Fin T → ℝ}
    {τ₁ τ₂ : Fin T} (hass : S.IsLossyAndNegPrice C)
    (hsingle : HasSingleNegPriceInterval C τ₁ τ₂)
    (hrho : S.rho = 1) (hsinit : S.sInit = S.sMin)
    (hdur : (τ₂.1 - τ₁.1 + 1 : ℝ) * S.dt ≤ S.chargeDuration) :
    IsExactRelaxation S C := by
  refine theorem2_of_isLeakageRecoverable
    (S.isLeakageRecoverable_of_rho_eq_one hrho) hass hsingle ?_
  have hle : τ₁.1 ≤ τ₂.1 := ((hasSingleNegPriceInterval_def C τ₁ τ₂).mp hsingle).1
  rw [hrho, one_pow, one_pow, one_mul, one_mul, hsinit, geomSum_one_base, geomSum_one_base]
  have hdis_nn : 0 ≤ S.maxNetDischargeStep * (τ₁.1 : ℝ) :=
    mul_nonneg S.maxNetDischargeStep_pos.le (Nat.cast_nonneg _)
  have hmax : max (S.sMin - S.maxNetDischargeStep * (τ₁.1 : ℝ)) S.sMin = S.sMin :=
    max_eq_right (by linarith)
  rw [hmax]
  rw [S.chargeDuration_def, le_div_iff₀ S.chargeSpeed_pos, S.chargeSpeed_def] at hdur
  have hcast : ((τ₂.1 - τ₁.1 + 1 : ℕ) : ℝ) = (τ₂.1 : ℝ) - (τ₁.1 : ℝ) + 1 := by
    rw [Nat.cast_add, Nat.cast_sub hle, Nat.cast_one]
  rw [hcast, S.maxNetChargeStep_def]
  linarith

/-! ### Counterexample without LP feasibility and intended-domain non-vacuity -/

private noncomputable def theorem2CounterexampleDevice : StorageDevice :=
  { dt := 1, sMin := 1, sMax := 2, sInit := 1,
    etaC := 1 / 2, etaD := 1, rho := 1 / 2, pCMax := 1 / 5, pDMax := 1 / 5 }

private lemma theorem2CounterexampleDevice_isAdmissible :
    theorem2CounterexampleDevice.IsAdmissible 2 := by
  rw [StorageDevice.isAdmissible_iff]; dsimp [theorem2CounterexampleDevice]; norm_num

/-- Two-period lossy storage device (`Δt = 1`, `S̲ = 1`, `S̄ = 2`, `S^{init} = 1`, `η^C = 1/2`,
`η^D = 1`, `ρ = 1/2`, `P̄^C = P̄^D = 1/5`) whose self-discharge from `S̲` exceeds maximum charging,
making the LP feasible set empty. -/
noncomputable def theorem2CounterexampleStorage : EnergyStorage 2 :=
  EnergyStorage.mk theorem2CounterexampleDevice theorem2CounterexampleDevice_isAdmissible

/-- Two-period market price profile `(1, -1)` with a single strictly negative-price period at
`t = 1`. -/
def theorem2CounterexamplePrices (t : Fin 2) : ℝ :=
  if t = 0 then 1 else -1

@[simp, grind =] lemma theorem2CounterexamplePrices_apply (t : Fin 2) :
    theorem2CounterexamplePrices t = if t = 0 then 1 else -1 := by rfl

/-- When LP feasibility is omitted, all literal single-interval hypotheses hold on
`theorem2CounterexampleStorage` with `theorem2CounterexamplePrices`, yet `¬ IsExactRelaxation`
because no LP-feasible schedule exists. -/
theorem theorem2_literal_counterexample :
    let S := theorem2CounterexampleStorage
    let C := theorem2CounterexamplePrices
    S.IsLossyAndNegPrice C ∧
    HasSingleNegPriceInterval C 1 1 ∧
    S.rho ^ ((1 : Fin 2).1 - (1 : Fin 2).1) *
      max (S.rho ^ (1 : Fin 2).1 * S.sInit - S.maxNetDischargeStep * geomSum S.rho (1 : Fin 2).1)
        S.sMin +
      S.maxNetChargeStep * geomSum S.rho ((1 : Fin 2).1 - (1 : Fin 2).1 + 1) ≤ S.sMax ∧
    (∀ x : StorageSchedule 2, ¬ IsLPFeasible S x) ∧
    ¬ IsExactRelaxation S C := by
  set S := theorem2CounterexampleStorage
  set C := theorem2CounterexamplePrices
  have hlossy : S.IsLossyAndNegPrice C := by
    rw [isLossyAndNegPrice_iff]
    exact ⟨by simp [S, theorem2CounterexampleStorage, theorem2CounterexampleDevice]; norm_num,
      ⟨1, by simp [C]⟩⟩
  have hsingle : HasSingleNegPriceInterval C 1 1 := by
    rw [hasSingleNegPriceInterval_def]
    refine ⟨le_rfl, ?_⟩
    ext ⟨k, hk⟩
    rcases k with _ | _ | k <;> [simp [C]; simp [C]; omega]
  have hcond :
      S.rho ^ ((1 : Fin 2).1 - (1 : Fin 2).1) *
        max (S.rho ^ (1 : Fin 2).1 * S.sInit -
          S.maxNetDischargeStep * geomSum S.rho (1 : Fin 2).1) S.sMin +
        S.maxNetChargeStep * geomSum S.rho ((1 : Fin 2).1 - (1 : Fin 2).1 + 1) ≤ S.sMax := by
    rw [S.maxNetDischargeStep_def, S.maxNetChargeStep_def]
    simp [S, theorem2CounterexampleStorage, theorem2CounterexampleDevice]
    norm_num
  have hnofeas : ∀ x : StorageSchedule 2, ¬ IsLPFeasible S x := by
    intro x hx
    have hdyn := hx.state_eq 0
    have hprev : prevState S x 0 = 1 := by
      rw [prevState_zero]; simp [S, theorem2CounterexampleStorage, theorem2CounterexampleDevice]
    have hc : x.charge 0 ≤ 1 / 5 := by
      simpa [S, theorem2CounterexampleStorage, theorem2CounterexampleDevice] using hx.charge_le 0
    have hd : 0 ≤ x.discharge 0 := hx.discharge_nonneg 0
    have hs : 1 ≤ x.state 0 := by
      simpa [S, theorem2CounterexampleStorage, theorem2CounterexampleDevice] using
        hx.sMin_le_state 0
    rw [hprev] at hdyn
    simp [S, theorem2CounterexampleStorage, theorem2CounterexampleDevice] at hdyn
    linarith
  refine ⟨hlossy, hsingle, hcond, hnofeas, fun hex ↦ ?_⟩
  obtain ⟨x, hxLP, _⟩ := (isExactRelaxation_def S C).mp hex
  exact hnofeas x ((isLPOptimal_def S C x).mp hxLP).1

/-- Joint non-vacuity witness on the intended leaky lossy positive-minimum domain (`0 < S̲`,
`ρ < 1`, `η < 1`, `τ₁ < τ₂`) satisfying all single-interval exactness hypotheses and admitting an
exact linear relaxation. -/
theorem theorem2_nonvacuous :
    ∃ (S : EnergyStorage 4) (C : Fin 4 → ℝ) (τ₁ τ₂ : Fin 4),
      0 < S.sMin ∧ S.rho < 1 ∧ S.roundTripEff < 1 ∧ τ₁ < τ₂ ∧
      S.IsLeakageRecoverable ∧ S.IsLossyAndNegPrice C ∧
      HasSingleNegPriceInterval C τ₁ τ₂ ∧
      S.rho ^ (τ₂.1 - τ₁.1) *
        max (S.rho ^ τ₁.1 * S.sInit - S.maxNetDischargeStep * geomSum S.rho τ₁.1) S.sMin +
        S.maxNetChargeStep * geomSum S.rho (τ₂.1 - τ₁.1 + 1) ≤ S.sMax ∧
      IsExactRelaxation S C := by
  let dev : StorageDevice :=
    { dt := 1, sMin := 1 / 10, sMax := 1, sInit := 1 / 5,
      etaC := 4 / 5, etaD := 4 / 5, rho := 9 / 10, pCMax := 1 / 4, pDMax := 1 / 4 }
  have hadm : dev.IsAdmissible 4 := by
    rw [StorageDevice.isAdmissible_iff]; dsimp [dev]; norm_num
  let S : EnergyStorage 4 := EnergyStorage.mk dev hadm
  let C : Fin 4 → ℝ := ![1, -1, -1, 1]
  have hrec : S.IsLeakageRecoverable := by
    rw [isLeakageRecoverable_iff]; simp [S, dev]; norm_num
  have hlossy : S.IsLossyAndNegPrice C := by
    rw [isLossyAndNegPrice_iff]; exact ⟨by simp [S, dev]; norm_num, ⟨1, by simp [C]⟩⟩
  have hsingle : HasSingleNegPriceInterval C 1 2 := by
    rw [hasSingleNegPriceInterval_def]
    refine ⟨by decide, ?_⟩
    ext ⟨k, hk⟩
    rcases k with _ | _ | _ | _ | k <;> [simp [C]; simp [C]; simp [C]; simp [C]; omega]
  have hcond :
      S.rho ^ ((2 : Fin 4).1 - (1 : Fin 4).1) *
        max (S.rho ^ (1 : Fin 4).1 * S.sInit -
          S.maxNetDischargeStep * geomSum S.rho (1 : Fin 4).1) S.sMin +
        S.maxNetChargeStep * geomSum S.rho ((2 : Fin 4).1 - (1 : Fin 4).1 + 1) ≤ S.sMax := by
    have hg2 : geomSum S.rho 2 = S.rho + 1 := by rw [geomSum_succ_mul, geomSum_one, mul_one]
    rw [S.maxNetDischargeStep_def, S.maxNetChargeStep_def]
    change S.rho ^ 1 * max (S.rho ^ 1 * S.sInit - S.dt * (1 / S.etaD) * S.pDMax * geomSum S.rho 1)
      S.sMin + S.dt * S.etaC * S.pCMax * geomSum S.rho 2 ≤ S.sMax
    rw [geomSum_one, hg2]; simp [S, dev]; norm_num
  refine ⟨S, C, 1, 2, by simp [S, dev], by simp [S, dev]; norm_num, by simp [S, dev]; norm_num,
    by decide, hrec, hlossy, hsingle, hcond,
    theorem2_literal_exp_of_isLPFeasible hlossy hsingle
      (exists_isLPFeasible_of_isLeakageRecoverable S hrec) hcond⟩

end Papers.arxiv_2508_12999.EnergyStorage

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

public import Papers.arxiv_2508_12999.Formulations

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Karush-Kuhn-Tucker Conditions and Simultaneous Charge/Discharge Cancellation

This module formalizes the Karush-Kuhn-Tucker optimality system and the net-energy-preserving
simultaneous charge/discharge cancellation operator from Section 3 and Appendix A of
Eléa Prat, Richard Martin Lusby, and Pierre Pinson (`arXiv:2508.12999v1`).

## Main declarations

- **Karush-Kuhn-Tucker optimality system**:
  `Papers.arxiv_2508_12999.EnergyStorage.nextLam`,
  `Papers.arxiv_2508_12999.EnergyStorage.IsLPKKTPoint`,
  `Papers.arxiv_2508_12999.EnergyStorage.IsLPKKTPoint.simultaneous_cd_eq`, and
  `Papers.arxiv_2508_12999.EnergyStorage.IsLPKKTPoint.isLPOptimal`.
- **Simultaneous charge/discharge cancellation**:
  `Papers.arxiv_2508_12999.EnergyStorage.cancelSimultaneousCD`,
  `Papers.arxiv_2508_12999.EnergyStorage.cancelSimultaneousCD_netEnergy_eq`,
  `Papers.arxiv_2508_12999.EnergyStorage.cancelSimultaneousCD_isLPFeasible`,
  `Papers.arxiv_2508_12999.EnergyStorage.cancelSimultaneousCD_mul_eq_zero_of_mem`,
  `Papers.arxiv_2508_12999.EnergyStorage.profit_cancelSimultaneousCD_sub`,
  `Papers.arxiv_2508_12999.EnergyStorage.profit_le_profit_cancelSimultaneousCD`, and
  `Papers.arxiv_2508_12999.EnergyStorage.profit_lt_profit_cancelSimultaneousCD_singleton`.

## Source correspondence

Anchored to `sections/appendix.tex` (`arXiv:2508.12999v1`),
Appendix A (`\label{app:prop1}`, `\eqref{pb:opt_dual}`, `\eqref{pb:kkts}`, `\eqref{eq:contract}`).

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2508_12999.EnergyStorage

/-! ### Karush-Kuhn-Tucker conditions for the linear relaxation -/

section KKT

variable {T : ℕ} (S : EnergyStorage T)

/-- Next-period equality multiplier `λ_{t+1}`, equal to `0` at the final horizon period because the
terminal state of energy is unconstrained. -/
def nextLam (d : DualMultipliers T) (t : Fin T) : ℝ :=
  if h : t.1 + 1 < T then d.lam ⟨t.1 + 1, h⟩ else 0

lemma nextLam_def (d : DualMultipliers T) (t : Fin T) :
    nextLam d t = if h : t.1 + 1 < T then d.lam ⟨t.1 + 1, h⟩ else 0 := by rfl

/-- Karush-Kuhn-Tucker optimality conditions for a primal schedule `x` and dual multipliers `d` in
the linear relaxation problem. -/
def IsLPKKTPoint (C : Fin T → ℝ) (x : StorageSchedule T) (d : DualMultipliers T) : Prop :=
  IsLPFeasible S x ∧
  (∀ t : Fin T, -S.dt * C t + d.lam t * (S.dt / S.etaD) + d.deltaUpper t - d.deltaLower t = 0) ∧
  (∀ t : Fin T, S.dt * C t - d.lam t * S.dt * S.etaC + d.gammaUpper t - d.gammaLower t = 0) ∧
  (∀ t : Fin T, d.lam t - S.rho * nextLam d t + d.sigmaUpper t - d.sigmaLower t = 0) ∧
  (∀ t : Fin T, 0 ≤ d.sigmaLower t ∧ (x.state t - S.sMin) * d.sigmaLower t = 0) ∧
  (∀ t : Fin T, 0 ≤ d.sigmaUpper t ∧ (S.sMax - x.state t) * d.sigmaUpper t = 0) ∧
  (∀ t : Fin T, 0 ≤ d.gammaLower t ∧ x.charge t * d.gammaLower t = 0) ∧
  (∀ t : Fin T, 0 ≤ d.gammaUpper t ∧ (S.pCMax - x.charge t) * d.gammaUpper t = 0) ∧
  (∀ t : Fin T, 0 ≤ d.deltaLower t ∧ x.discharge t * d.deltaLower t = 0) ∧
  (∀ t : Fin T, 0 ≤ d.deltaUpper t ∧ (S.pDMax - x.discharge t) * d.deltaUpper t = 0)

lemma isLPKKTPoint_def (C : Fin T → ℝ) (x : StorageSchedule T) (d : DualMultipliers T) :
    IsLPKKTPoint S C x d ↔
      IsLPFeasible S x ∧
      (∀ t : Fin T,
        -S.dt * C t + d.lam t * (S.dt / S.etaD) + d.deltaUpper t - d.deltaLower t = 0) ∧
      (∀ t : Fin T, S.dt * C t - d.lam t * S.dt * S.etaC + d.gammaUpper t - d.gammaLower t = 0) ∧
      (∀ t : Fin T, d.lam t - S.rho * nextLam d t + d.sigmaUpper t - d.sigmaLower t = 0) ∧
      (∀ t : Fin T, 0 ≤ d.sigmaLower t ∧ (x.state t - S.sMin) * d.sigmaLower t = 0) ∧
      (∀ t : Fin T, 0 ≤ d.sigmaUpper t ∧ (S.sMax - x.state t) * d.sigmaUpper t = 0) ∧
      (∀ t : Fin T, 0 ≤ d.gammaLower t ∧ x.charge t * d.gammaLower t = 0) ∧
      (∀ t : Fin T, 0 ≤ d.gammaUpper t ∧ (S.pCMax - x.charge t) * d.gammaUpper t = 0) ∧
      (∀ t : Fin T, 0 ≤ d.deltaLower t ∧ x.discharge t * d.deltaLower t = 0) ∧
      (∀ t : Fin T, 0 ≤ d.deltaUpper t ∧ (S.pDMax - x.discharge t) * d.deltaUpper t = 0) := by rfl

/-- At any period `t` exhibiting simultaneous charge and discharge, the KKT multipliers satisfy
`Δt * C_t * (1 - η) + η * δ̄_t + γ̄_t = 0`. -/
theorem IsLPKKTPoint.simultaneous_cd_eq {S : EnergyStorage T} {C : Fin T → ℝ}
    {x : StorageSchedule T} {d : DualMultipliers T} (hkkt : IsLPKKTPoint S C x d) {t : Fin T}
    (hsim : HasSimultaneousCDAt x t) :
    S.dt * C t * (1 - S.roundTripEff) + S.roundTripEff * d.deltaUpper t + d.gammaUpper t = 0 := by
  rw [isLPKKTPoint_def] at hkkt
  rcases hkkt with ⟨_, hk1, hk2, _, _, _, hgl_all, _, hdl_all, _⟩
  rw [hasSimultaneousCDAt_def] at hsim
  have h1 := hk1 t
  have h2 := hk2 t
  have hgl : d.gammaLower t = 0 :=
    (mul_eq_zero.mp (hgl_all t).2).resolve_left (ne_of_gt hsim.1)
  have hdl : d.deltaLower t = 0 :=
    (mul_eq_zero.mp (hdl_all t).2).resolve_left (ne_of_gt hsim.2)
  rw [hgl] at h2
  rw [hdl] at h1
  have hetaD : S.etaD ≠ 0 := S.etaD_ne_zero
  have h1' : d.lam t * S.dt = S.etaD * (S.dt * C t - d.deltaUpper t) := by
    have hmul := congrArg (S.etaD * ·) h1
    have hdiv : S.etaD * (d.lam t * (S.dt / S.etaD)) = d.lam t * S.dt := by
      field_simp
    linarith
  rw [S.roundTripEff_def]
  calc
    S.dt * C t * (1 - S.etaC * S.etaD) + S.etaC * S.etaD * d.deltaUpper t + d.gammaUpper t
      = (S.dt * C t - (S.etaD * (S.dt * C t - d.deltaUpper t)) * S.etaC + d.gammaUpper t - 0) := by
          ring
    _ = S.dt * C t - (d.lam t * S.dt) * S.etaC + d.gammaUpper t - 0 := by rw [h1']
    _ = 0 := by simpa [mul_assoc] using h2

private lemma sum_lam_state_diff {T : ℕ} (S : EnergyStorage T) (d : DualMultipliers T)
    (x y : StorageSchedule T) :
    (∑ t : Fin T, d.lam t * ((y.state t - S.rho * prevState S y t) -
        (x.state t - S.rho * prevState S x t))) =
      ∑ t : Fin T, (d.lam t - S.rho * nextLam d t) * (y.state t - x.state t) := by
  have hsplit :
      (∑ t : Fin T, d.lam t * ((y.state t - S.rho * prevState S y t) -
          (x.state t - S.rho * prevState S x t))) =
        (∑ t : Fin T, d.lam t * (y.state t - x.state t)) -
          S.rho * ∑ t : Fin T, d.lam t * (prevState S y t - prevState S x t) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    ring
  have hshift :
      (∑ t : Fin T, d.lam t * (prevState S y t - prevState S x t)) =
        ∑ t : Fin T, nextLam d t * (y.state t - x.state t) := by
    cases T with
    | zero => simp
    | succ n =>
      rw [Fin.sum_univ_succ]
      have h0 : prevState S y 0 - prevState S x 0 = 0 := by simp
      rw [h0, mul_zero, zero_add]
      rw [Fin.sum_univ_castSucc]
      have hlast : nextLam d (Fin.last n) = 0 := by
        rw [nextLam_def]
        simp
      rw [hlast, zero_mul, add_zero]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [prevState_succ, prevState_succ, nextLam_def]
      have hi : (i.castSucc : Fin (n + 1)).1 + 1 < n + 1 := by
        simp
      simp only [hi, ↓reduceDIte]
      have hfin : (⟨(i.castSucc : Fin (n + 1)).1 + 1, hi⟩ : Fin (n + 1)) = i.succ := by
        ext
        simp
      rw [hfin]
  rw [hsplit, hshift, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  ring

/-- Every KKT point `(x, d)` of the linear relaxation is LP-optimal. -/
theorem IsLPKKTPoint.isLPOptimal {S : EnergyStorage T} {C : Fin T → ℝ}
    {x : StorageSchedule T} {d : DualMultipliers T} (hkkt : IsLPKKTPoint S C x d) :
    IsLPOptimal S C x := by
  rw [isLPKKTPoint_def] at hkkt
  rcases hkkt with ⟨hx, hk1, hk2, hk3, hsl, hsu, hgl, hgu, hdl, hdu⟩
  rw [isLPOptimal_def]
  refine ⟨hx, fun y hy ↦ ?_⟩
  have hprof :
      profit S C x - profit S C y =
        (∑ t : Fin T,
          ((d.deltaUpper t - d.deltaLower t) * (x.discharge t - y.discharge t) +
            (d.gammaUpper t - d.gammaLower t) * (x.charge t - y.charge t))) +
        ∑ t : Fin T, (d.lam t - S.rho * nextLam d t) * (y.state t - x.state t) := by
    have hdyn_term : ∀ t : Fin T,
        S.dt * C t * ((x.discharge t - x.charge t) - (y.discharge t - y.charge t)) =
          (d.deltaUpper t - d.deltaLower t) * (x.discharge t - y.discharge t) +
          (d.gammaUpper t - d.gammaLower t) * (x.charge t - y.charge t) +
          d.lam t * ((y.state t - S.rho * prevState S y t) -
            (x.state t - S.rho * prevState S x t)) := by
      intro t
      have hx_eq := hx.state_eq t
      have hy_eq := hy.state_eq t
      have h1 := hk1 t
      have h2 := hk2 t
      have hdiff : (y.state t - S.rho * prevState S y t) - (x.state t - S.rho * prevState S x t) =
          S.dt * S.etaC * (y.charge t - x.charge t) -
            (S.dt / S.etaD) * (y.discharge t - x.discharge t) := by
        rw [hx_eq, hy_eq]
        ring
      rw [hdiff]
      linear_combination -(x.discharge t - y.discharge t) * h1 - (x.charge t - y.charge t) * h2
    rw [profit_def, profit_def, ← Finset.sum_sub_distrib]
    have hsum1 :
        (∑ t : Fin T, (S.dt * C t * (x.discharge t - x.charge t) -
            S.dt * C t * (y.discharge t - y.charge t))) =
          ∑ t : Fin T,
            ((d.deltaUpper t - d.deltaLower t) * (x.discharge t - y.discharge t) +
              (d.gammaUpper t - d.gammaLower t) * (x.charge t - y.charge t) +
              d.lam t * ((y.state t - S.rho * prevState S y t) -
                (x.state t - S.rho * prevState S x t))) := by
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [← mul_sub, hdyn_term t]
    rw [hsum1, Finset.sum_add_distrib, sum_lam_state_diff]
  have hnonneg : 0 ≤ profit S C x - profit S C y := by
    rw [hprof, ← Finset.sum_add_distrib]
    refine Finset.sum_nonneg fun t _ ↦ ?_
    have hst : (d.lam t - S.rho * nextLam d t) * (y.state t - x.state t) =
        d.sigmaUpper t * (S.sMax - y.state t) + d.sigmaLower t * (y.state t - S.sMin) := by
      linear_combination (y.state t - x.state t) * (hk3 t) - (hsu t).2 - (hsl t).2
    have hch : (d.gammaUpper t - d.gammaLower t) * (x.charge t - y.charge t) =
        d.gammaUpper t * (S.pCMax - y.charge t) + d.gammaLower t * y.charge t := by
      linear_combination -(hgu t).2 - (hgl t).2
    have hdi : (d.deltaUpper t - d.deltaLower t) * (x.discharge t - y.discharge t) =
        d.deltaUpper t * (S.pDMax - y.discharge t) + d.deltaLower t * y.discharge t := by
      linear_combination -(hdu t).2 - (hdl t).2
    rw [hst, hch, hdi]
    have hy_smin : 0 ≤ y.state t - S.sMin := sub_nonneg.mpr (hy.sMin_le_state t)
    have hy_smax : 0 ≤ S.sMax - y.state t := sub_nonneg.mpr (hy.state_le_sMax t)
    have hy_cmin : 0 ≤ y.charge t := hy.charge_nonneg t
    have hy_cmax : 0 ≤ S.pCMax - y.charge t := sub_nonneg.mpr (hy.charge_le t)
    have hy_dmin : 0 ≤ y.discharge t := hy.discharge_nonneg t
    have hy_dmax : 0 ≤ S.pDMax - y.discharge t := sub_nonneg.mpr (hy.discharge_le t)
    nlinarith [(hsl t).1, (hsu t).1, (hgl t).1, (hgu t).1, (hdl t).1, (hdu t).1]
  linarith

end KKT

/-! ### Simultaneous charge/discharge cancellation operator -/

section Cancellation

variable {T : ℕ} (S : EnergyStorage T)

/-- Simultaneous charge/discharge cancellation on a subset of periods `R`: replaces `(p_t^C, p_t^D)`
by `(p_t^C - min(p_t^C, p_t^D / η), p_t^D - min(η * p_t^C, p_t^D))` for `t ∈ R`, preserving net
energy `η^C p_t^C - (1 / η^D) p_t^D` and the entire state trajectory `s`. -/
noncomputable def cancelSimultaneousCD (R : Finset (Fin T)) (x : StorageSchedule T) :
    StorageSchedule T where
  state := x.state
  charge t := by
    classical exact
      if t ∈ R then
        x.charge t - min (x.charge t) ((1 / S.roundTripEff) * x.discharge t)
      else x.charge t
  discharge t := by
    classical exact
      if t ∈ R then
        x.discharge t - min (S.roundTripEff * x.charge t) (x.discharge t)
      else x.discharge t

@[simp, grind =] lemma cancelSimultaneousCD_state (R : Finset (Fin T)) (x : StorageSchedule T)
    (t : Fin T) :
    (cancelSimultaneousCD S R x).state t = x.state t := by rfl

lemma cancelSimultaneousCD_charge_of_mem {R : Finset (Fin T)} (x : StorageSchedule T)
    {t : Fin T} (ht : t ∈ R) :
    (cancelSimultaneousCD S R x).charge t =
      x.charge t - min (x.charge t) ((1 / S.roundTripEff) * x.discharge t) := by
  classical simp [cancelSimultaneousCD, ht]

lemma cancelSimultaneousCD_charge_of_notMem {R : Finset (Fin T)} (x : StorageSchedule T)
    {t : Fin T} (ht : t ∉ R) :
    (cancelSimultaneousCD S R x).charge t = x.charge t := by
  classical simp [cancelSimultaneousCD, ht]

lemma cancelSimultaneousCD_discharge_of_mem {R : Finset (Fin T)} (x : StorageSchedule T)
    {t : Fin T} (ht : t ∈ R) :
    (cancelSimultaneousCD S R x).discharge t =
      x.discharge t - min (S.roundTripEff * x.charge t) (x.discharge t) := by
  classical simp [cancelSimultaneousCD, ht]

lemma cancelSimultaneousCD_discharge_of_notMem {R : Finset (Fin T)} (x : StorageSchedule T)
    {t : Fin T} (ht : t ∉ R) :
    (cancelSimultaneousCD S R x).discharge t = x.discharge t := by
  classical simp [cancelSimultaneousCD, ht]

private lemma min_mul_eff (a b η : ℝ) (hη : 0 < η) :
    η * min a ((1 / η) * b) = min (η * a) b := by
  have hη_ne : η ≠ 0 := ne_of_gt hη
  have hcancel : η * ((1 / η) * b) = b := by field_simp
  rcases le_total a ((1 / η) * b) with h | h
  · have h' : η * a ≤ b := hcancel ▸ mul_le_mul_of_nonneg_left h hη.le
    rw [min_eq_left h, min_eq_left h']
  · have h' : b ≤ η * a := hcancel ▸ mul_le_mul_of_nonneg_left h hη.le
    rw [min_eq_right h, min_eq_right h', hcancel]

/-- `cancelSimultaneousCD` preserves the net internal energy flow at every period `t`. -/
theorem cancelSimultaneousCD_netEnergy_eq (R : Finset (Fin T)) (x : StorageSchedule T)
    (t : Fin T) :
    S.etaC * (cancelSimultaneousCD S R x).charge t -
        (1 / S.etaD) * (cancelSimultaneousCD S R x).discharge t =
      S.etaC * x.charge t - (1 / S.etaD) * x.discharge t := by
  by_cases ht : t ∈ R
  · rw [cancelSimultaneousCD_charge_of_mem S x ht, cancelSimultaneousCD_discharge_of_mem S x ht]
    have hηC : S.etaC ≠ 0 := S.etaC_ne_zero
    have hηD : S.etaD ≠ 0 := S.etaD_ne_zero
    have hη : S.roundTripEff = S.etaC * S.etaD := S.roundTripEff_def
    have hη_ne : S.roundTripEff ≠ 0 := S.roundTripEff_ne_zero
    have hcancel : S.roundTripEff * ((1 / S.roundTripEff) * x.discharge t) = x.discharge t := by
      field_simp
    rcases le_total (x.charge t) ((1 / S.roundTripEff) * x.discharge t) with h | h
    · have hm : S.roundTripEff * x.charge t ≤ x.discharge t :=
        hcancel ▸ mul_le_mul_of_nonneg_left h S.roundTripEff_pos.le
      rw [min_eq_left h, min_eq_left hm, hη]
      field_simp
      ring
    · have hm : x.discharge t ≤ S.roundTripEff * x.charge t :=
        hcancel ▸ mul_le_mul_of_nonneg_left h S.roundTripEff_pos.le
      rw [min_eq_right h, min_eq_right hm, hη]
      field_simp
      ring
  · rw [cancelSimultaneousCD_charge_of_notMem S x ht,
      cancelSimultaneousCD_discharge_of_notMem S x ht]

/-- `cancelSimultaneousCD` preserves LP feasibility. -/
theorem cancelSimultaneousCD_isLPFeasible {R : Finset (Fin T)} {x : StorageSchedule T}
    (hx : IsLPFeasible S x) : IsLPFeasible S (cancelSimultaneousCD S R x) := by
  rw [isLPFeasible_iff]
  refine ⟨fun t ↦ ?_, fun t ↦ ?_, fun t ↦ ?_, fun t ↦ ?_⟩
  · have hprev : prevState S (cancelSimultaneousCD S R x) t = prevState S x t := by
      rw [prevState_def, prevState_def]
      split_ifs <;> rfl
    rw [cancelSimultaneousCD_state, hprev, cancelSimultaneousCD_netEnergy_eq]
    exact hx.state_eq t
  · simpa [cancelSimultaneousCD_state] using ⟨hx.sMin_le_state t, hx.state_le_sMax t⟩
  · by_cases ht : t ∈ R
    · rw [cancelSimultaneousCD_charge_of_mem S x ht]
      have hmin_nonneg : 0 ≤ min (x.charge t) ((1 / S.roundTripEff) * x.discharge t) := by
        refine le_min (hx.charge_nonneg t) ?_
        have := S.roundTripEff_pos
        have := hx.discharge_nonneg t
        positivity
      exact ⟨sub_nonneg.mpr (min_le_left _ _), by linarith [hx.charge_le t]⟩
    · rw [cancelSimultaneousCD_charge_of_notMem S x ht]
      exact ⟨hx.charge_nonneg t, hx.charge_le t⟩
  · by_cases ht : t ∈ R
    · rw [cancelSimultaneousCD_discharge_of_mem S x ht]
      have hmin_nonneg : 0 ≤ min (S.roundTripEff * x.charge t) (x.discharge t) := by
        refine le_min ?_ (hx.discharge_nonneg t)
        exact mul_nonneg S.roundTripEff_pos.le (hx.charge_nonneg t)
      exact ⟨sub_nonneg.mpr (min_le_right _ _), by linarith [hx.discharge_le t]⟩
    · rw [cancelSimultaneousCD_discharge_of_notMem S x ht]
      exact ⟨hx.discharge_nonneg t, hx.discharge_le t⟩

/-- On every period `t ∈ R`, `cancelSimultaneousCD` enforces complementarity
`p_t^C * p_t^D = 0`. -/
theorem cancelSimultaneousCD_mul_eq_zero_of_mem {R : Finset (Fin T)} {x : StorageSchedule T}
    {t : Fin T} (ht : t ∈ R) :
    (cancelSimultaneousCD S R x).charge t * (cancelSimultaneousCD S R x).discharge t = 0 := by
  rw [cancelSimultaneousCD_charge_of_mem S x ht, cancelSimultaneousCD_discharge_of_mem S x ht]
  have hη_ne : S.roundTripEff ≠ 0 := S.roundTripEff_ne_zero
  have hcancel : S.roundTripEff * ((1 / S.roundTripEff) * x.discharge t) = x.discharge t := by
    field_simp
  rcases le_total (x.charge t) ((1 / S.roundTripEff) * x.discharge t) with h | h
  · rw [min_eq_left h, sub_self, zero_mul]
  · have hm : x.discharge t ≤ S.roundTripEff * x.charge t :=
      hcancel ▸ mul_le_mul_of_nonneg_left h S.roundTripEff_pos.le
    rw [min_eq_right hm, sub_self, mul_zero]

/-- Outside `R`, `cancelSimultaneousCD` leaves both charging and discharging unchanged. -/
theorem cancelSimultaneousCD_charge_discharge_of_notMem {R : Finset (Fin T)}
    (x : StorageSchedule T) {t : Fin T} (ht : t ∉ R) :
    (cancelSimultaneousCD S R x).charge t = x.charge t ∧
      (cancelSimultaneousCD S R x).discharge t = x.discharge t :=
  ⟨cancelSimultaneousCD_charge_of_notMem S x ht, cancelSimultaneousCD_discharge_of_notMem S x ht⟩

/-- Exact formula for the profit increment `Z(x') - Z(x)` produced by `cancelSimultaneousCD` on
`R`. -/
theorem profit_cancelSimultaneousCD_sub (C : Fin T → ℝ) (R : Finset (Fin T))
    (x : StorageSchedule T) :
    profit S C (cancelSimultaneousCD S R x) - profit S C x =
      ∑ t ∈ R,
        S.dt * C t * (1 / S.roundTripEff - 1) *
          min (S.roundTripEff * x.charge t) (x.discharge t) := by
  classical
  rw [profit_def, profit_def, ← Finset.sum_sub_distrib, ← Finset.sum_filter_add_sum_filter_not
    (Finset.univ : Finset (Fin T)) (· ∈ R)]
  have hnot :
      ∑ t ∈ Finset.univ.filter (· ∉ R),
        (S.dt * C t * ((cancelSimultaneousCD S R x).discharge t -
            (cancelSimultaneousCD S R x).charge t) -
          S.dt * C t * (x.discharge t - x.charge t)) = 0 := by
    refine Finset.sum_eq_zero fun t ht ↦ ?_
    have hnt : t ∉ R := (Finset.mem_filter.mp ht).2
    rw [cancelSimultaneousCD_charge_of_notMem S x hnt,
      cancelSimultaneousCD_discharge_of_notMem S x hnt, sub_self]
  rw [hnot, add_zero]
  have hf : Finset.univ.filter (· ∈ R) = R := by
    ext t; simp
  rw [hf]
  refine Finset.sum_congr rfl fun t ht ↦ ?_
  rw [cancelSimultaneousCD_charge_of_mem S x ht, cancelSimultaneousCD_discharge_of_mem S x ht]
  have hmin :
      min (x.charge t) ((1 / S.roundTripEff) * x.discharge t) =
        (1 / S.roundTripEff) * min (S.roundTripEff * x.charge t) (x.discharge t) := by
    have hmul := min_mul_eff (x.charge t) (x.discharge t) S.roundTripEff S.roundTripEff_pos
    have hne := S.roundTripEff_ne_zero
    calc
      min (x.charge t) ((1 / S.roundTripEff) * x.discharge t)
        = (1 / S.roundTripEff) * (S.roundTripEff *
            min (x.charge t) ((1 / S.roundTripEff) * x.discharge t)) := by field_simp
      _ = (1 / S.roundTripEff) * min (S.roundTripEff * x.charge t) (x.discharge t) := by
            rw [hmul]
  rw [hmin]
  ring

/-- Whenever `0 ≤ C t * (1 - η)` for every `t ∈ R`, canceling simultaneous charge and discharge on
`R` does not decrease total profit. -/
theorem profit_le_profit_cancelSimultaneousCD (C : Fin T → ℝ) (R : Finset (Fin T))
    {x : StorageSchedule T} (hx : IsLPFeasible S x)
    (hnonneg : ∀ t ∈ R, 0 ≤ C t * (1 - S.roundTripEff)) :
    profit S C x ≤ profit S C (cancelSimultaneousCD S R x) := by
  rw [← sub_nonneg, profit_cancelSimultaneousCD_sub]
  refine Finset.sum_nonneg fun t ht ↦ ?_
  have hη_pos : 0 < S.roundTripEff := S.roundTripEff_pos
  have hmin : 0 ≤ min (S.roundTripEff * x.charge t) (x.discharge t) :=
    le_min (mul_nonneg hη_pos.le (hx.charge_nonneg t)) (hx.discharge_nonneg t)
  have hterm : 0 ≤ C t * (1 / S.roundTripEff - 1) := by
    have heq : C t * (1 / S.roundTripEff - 1) = (C t * (1 - S.roundTripEff)) / S.roundTripEff := by
      have := S.roundTripEff_ne_zero
      field_simp
    rw [heq]
    exact div_nonneg (hnonneg t ht) hη_pos.le
  have hdt : 0 ≤ S.dt := S.dt_pos.le
  calc
    0 ≤ S.dt * (C t * (1 / S.roundTripEff - 1)) *
          min (S.roundTripEff * x.charge t) (x.discharge t) :=
      mul_nonneg (mul_nonneg hdt hterm) hmin
    _ = S.dt * C t * (1 / S.roundTripEff - 1) *
          min (S.roundTripEff * x.charge t) (x.discharge t) := by ring

/-- Canceling simultaneous charge and discharge at a period `t` with `0 < C t` and `η < 1` strictly
increases total profit. -/
theorem profit_lt_profit_cancelSimultaneousCD_singleton (C : Fin T → ℝ) {x : StorageSchedule T}
    {t : Fin T} (hpos : 0 < C t) (hlossy : S.roundTripEff < 1) (hsim : HasSimultaneousCDAt x t) :
    profit S C x < profit S C (cancelSimultaneousCD S {t} x) := by
  rw [← sub_pos, profit_cancelSimultaneousCD_sub, Finset.sum_singleton]
  rw [hasSimultaneousCDAt_def] at hsim
  have hη_pos : 0 < S.roundTripEff := S.roundTripEff_pos
  have h1 : 0 < 1 / S.roundTripEff - 1 := sub_pos.mpr (one_lt_one_div hη_pos hlossy)
  have hmin : 0 < min (S.roundTripEff * x.charge t) (x.discharge t) :=
    lt_min (mul_pos hη_pos hsim.1) hsim.2
  have hdt := S.dt_pos
  positivity

end Cancellation

end Papers.arxiv_2508_12999.EnergyStorage

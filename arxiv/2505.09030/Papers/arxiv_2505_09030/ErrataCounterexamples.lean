module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Obidike Nnorom, Giray Ogut, Stephen Boyd,
   Philip Levis, "Aging-Aware Battery Control via Convex Optimization", arXiv:2505.09030,
   https://arxiv.org/abs/2505.09030. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_09030.Arbitrage
public import Papers.arxiv_2505_09030.LoadSmoothing

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Errata Counterexamples

Formal Lean 4 counterexamples witnessing the mathematical discrepancies identified in
`manuscript.tex` (`arXiv:2505.09030`), verified against the exact
models and standing assumptions of the paper.

## Main declarations

- **Constant-rate lifetime formula**: `constRateCounterCap`, `constRateCounterCap_agingRate`,
  `constRateCounterCap_lifetime`, `constRate_printed_lifetime_counterexample`.
- **Benchmark battery capacity**: `exampleBatteryCap_mwh_ne_printed`.
- **Shifted-index MPC formulations**: `arbitrageRaw_optimal_counterexample`,
  `smoothingRawNet`, `SmoothingMpcRawFeasible`, `smoothingMpcRawObj`,
  `isCompact_smoothingMpcRawFeasible`, `continuous_smoothingMpcRawObj`,
  `smoothingRawFeasible_violating_netLoad_and_cRate`, `smoothingRaw_optimal_counterexample`.
- **Markov load forecast inverse exponent**: `loadForecastPrintedInv`,
  `loadTransMatrix_det_eq`, `isUnit_loadTransMatrix_det`, `loadTransMatrix_inv_eq`,
  `loadForecastPrintedInv_counterexample`.

## Source correspondence

In `manuscript.tex`:
- Subsection 2.2 (constant aging rate lifetime formula):
  `constRate_printed_lifetime_counterexample`.
- Subsection 2.4 (benchmark battery capacity in MWh): `exampleBatteryCap_mwh_ne_printed`.
- Subsection 3.2 (arbitrage MPC index shift): `arbitrageRaw_optimal_counterexample`.
- Subsection 4.2 (load-smoothing MPC index shift):
  `smoothingRawFeasible_violating_netLoad_and_cRate`, `smoothingRaw_optimal_counterexample`.
- Subsection 4.4 (Markov load forecast exponent sign): `loadTransMatrix_det_eq`,
  `isUnit_loadTransMatrix_det`, `loadTransMatrix_inv_eq`,
  `loadForecastPrintedInv_counterexample`.
-/

@[expose] public section

namespace Papers.arxiv_2505_09030

open scoped Matrix

/-! ### Constant-rate lifetime formula counterexample -/

section ConstantRateLifetime

/-- Explicit cell capacity sequence `Q(k) = 2.5 * (1 - k * 0.25 * 1e-5)` (Ah) with interval
duration `δ = 0.25` (h) and constant aging rate `ρ = 1e-5` (1/h). -/
def constRateCounterCap (k : ℕ) : ℝ := 2.5 * (1 - (k : ℝ) * 0.25 * 1e-5)

/-- Definitional identity for `constRateCounterCap`. -/
theorem constRateCounterCap_def (k : ℕ) :
    constRateCounterCap k = 2.5 * (1 - (k : ℝ) * 0.25 * 1e-5) := rfl

/-- Pointwise evaluation of `constRateCounterCap`. -/
@[simp, grind =]
lemma constRateCounterCap_apply (k : ℕ) :
    constRateCounterCap k = 2.5 * (1 - (k : ℝ) * 0.25 * 1e-5) := rfl

/-- Under step duration `δ = 0.25`, `constRateCounterCap` has constant aging rate `1e-5` at every
step `k`. -/
theorem constRateCounterCap_agingRate (k : ℕ) :
    agingRate 0.25 constRateCounterCap k = 1e-5 := by
  rw [agingRate_apply, normalizedCapLoss_apply, normalizedCapLoss_apply]
  simp only [constRateCounterCap_apply, Nat.cast_add, Nat.cast_one, Nat.cast_zero]
  ring

/-- At retention threshold `θ = 0.8`, the discrete lifetime index of `constRateCounterCap` is
`80001`. -/
theorem constRateCounterCap_lifetime : IsCellLifetimeAt constRateCounterCap 0.8 80001 := by
  rw [isCellLifetimeAt_iff]
  refine ⟨by norm_num, fun k hk ↦ ?_, ?_⟩
  · have hk_le : (k : ℝ) ≤ 80000 := by exact_mod_cast Nat.lt_succ_iff.mp hk
    simp only [constRateCounterCap_apply, Nat.cast_zero]
    nlinarith
  · simp only [constRateCounterCap_apply, Nat.cast_zero]
    norm_num

/-- Counterexample showing that for a cell with step length `δ = 0.25` h and constant aging rate
`ρ = 1e-5` 1/h, all standing cell-aging assumptions hold while the actual `80%` retention lifetime
exceeds `20000` hours (`> 2` years), differing from `0.2 / 0.25 = 0.8 < 1` hours
(`2.28e-5 / 0.25 < 0.001` years). -/
theorem constRate_printed_lifetime_counterexample :
    (0 : ℝ) < 0.25 ∧
      (0 : ℝ) < 1e-5 ∧
      0 < constRateCounterCap 0 ∧
      (∀ k : ℕ, agingRate 0.25 constRateCounterCap k = 1e-5) ∧
      IsCellLifetimeAt constRateCounterCap 0.8 80001 ∧
      (20000 : ℝ) < (80001 : ℝ) * 0.25 ∧
      (80001 : ℝ) * 0.25 ≠ 0.2 / 0.25 ∧
      (0.2 : ℝ) / 0.25 < 1 ∧
      (2 : ℝ) < (80001 : ℝ) * 0.25 / (24 * 365) ∧
      (2.28e-5 : ℝ) / 0.25 < 0.001 := by
  refine ⟨by norm_num, by norm_num, ?_, constRateCounterCap_agingRate,
    constRateCounterCap_lifetime, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  simp only [constRateCounterCap_apply, Nat.cast_zero]
  norm_num

end ConstantRateLifetime

/-! ### Benchmark battery capacity counterexample -/

section BenchmarkBatteryCapacity

/-- For `N = 5000000` cells of `2.5` Ah at `3.3` V, the battery energy capacity in MWh is `41.25`
rather than `4.125`. -/
theorem exampleBatteryCap_mwh_ne_printed :
    batteryCap nominalCellVoltage exampleBatteryCells nominalCellCapAh / 1000000 = 41.25 ∧
      batteryCap nominalCellVoltage exampleBatteryCells nominalCellCapAh / 1000000 ≠ 4.125 := by
  rw [exampleBatteryCapWh_eq]
  constructor <;> norm_num

end BenchmarkBatteryCapacity

/-! ### Shifted-index MPC counterexamples -/

section ShiftedIndexMPC

/-- Optimal counterexample for the shifted-index arbitrage MPC formulation (`H = 2`, `δ = 1`,
`γ = 1`, `η = 1`, `μ = 1`, `ν = 0`, `C = 0.33`, `Q₀ = 10`, `q₀ = 10`, `p = ![0, 0]`): the plan
`(5, ![0, 0])` is feasible and globally optimal, every minimizer equals `(5, ![0, 0])`, and its
executed first power strictly violates the C-rate limit `|b_t| ≤ C * Q₀`. -/
theorem arbitrageRaw_optimal_counterexample :
    (5, (![0, 0] : Fin 2 → ℝ)) ∈ ArbitrageMpcRawFeasible 1 0.33 10 10 2 ∧
      IsMinOn (arbitrageMpcRawObj 2 1 1 1 1 0 10 10 ![0, 0])
        (ArbitrageMpcRawFeasible 1 0.33 10 10 2) (5, ![0, 0]) ∧
      ∀ xStar ∈ ArbitrageMpcRawFeasible 1 0.33 10 10 2,
        IsMinOn (arbitrageMpcRawObj 2 1 1 1 1 0 10 10 ![0, 0])
          (ArbitrageMpcRawFeasible 1 0.33 10 10 2) xStar →
        xStar = (5, ![0, 0]) ∧ 0.33 * 10 < |xStar.1| := by
  have hfeas : (5, (![0, 0] : Fin 2 → ℝ)) ∈ ArbitrageMpcRawFeasible 1 0.33 10 10 2 := by
    rw [arbitrageMpcRawFeasible_iff]
    refine ⟨fun k ↦ by fin_cases k <;> norm_num, fun k ↦ ?_⟩
    fin_cases k <;> simp [arbitrageRawRollout_succ] <;> norm_num
  have hval0 : arbitrageMpcRawObj 2 1 1 1 1 0 10 10 ![0, 0] (5, ![0, 0]) = 0 := by
    simp only [arbitrageMpcRawObj_apply, approxAgingRate_apply, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, arbitrageRawRollout_succ,
      arbitrageRawRollout_zero]
    norm_num
  have hobj_eq : ∀ x : ℝ × (Fin 2 → ℝ),
      arbitrageMpcRawObj 2 1 1 1 1 0 10 10 ![0, 0] x =
        (1 / 2 : ℝ) * (|x.2 0| + |x.2 1|) + (5 - x.1 - x.2 0) ^ 2 := fun x ↦ by
    simp only [arbitrageMpcRawObj_apply, approxAgingRate_apply, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, arbitrageRawRollout_succ,
      arbitrageRawRollout_zero]
    norm_num
    ring
  have hnonneg : ∀ x : ℝ × (Fin 2 → ℝ),
      0 ≤ arbitrageMpcRawObj 2 1 1 1 1 0 10 10 ![0, 0] x := fun x ↦ by
    rw [hobj_eq]
    positivity
  have hmin : IsMinOn (arbitrageMpcRawObj 2 1 1 1 1 0 10 10 ![0, 0])
      (ArbitrageMpcRawFeasible 1 0.33 10 10 2) (5, ![0, 0]) := by
    intro x _
    rw [hval0]
    exact hnonneg x
  refine ⟨hfeas, hmin, fun xStar _ hxMin ↦ ?_⟩
  have hle : arbitrageMpcRawObj 2 1 1 1 1 0 10 10 ![0, 0] xStar ≤ 0 :=
    (hxMin hfeas).trans_eq hval0
  rw [hobj_eq] at hle
  have h0_le : |xStar.2 0| ≤ 0 := by
    nlinarith [abs_nonneg (xStar.2 0), abs_nonneg (xStar.2 1), sq_nonneg (5 - xStar.1 - xStar.2 0)]
  have h1_le : |xStar.2 1| ≤ 0 := by
    nlinarith [abs_nonneg (xStar.2 0), abs_nonneg (xStar.2 1), sq_nonneg (5 - xStar.1 - xStar.2 0)]
  have hsq_le : (5 - xStar.1 - xStar.2 0) ^ 2 ≤ 0 := by
    nlinarith [abs_nonneg (xStar.2 0), abs_nonneg (xStar.2 1), sq_nonneg (5 - xStar.1 - xStar.2 0)]
  have hx0 : xStar.2 0 = 0 := abs_eq_zero.mp (le_antisymm h0_le (abs_nonneg _))
  have hx1 : xStar.2 1 = 0 := abs_eq_zero.mp (le_antisymm h1_le (abs_nonneg _))
  have hdiff : 5 - xStar.1 - xStar.2 0 = 0 :=
    sq_eq_zero_iff.mp (le_antisymm hsq_le (sq_nonneg _))
  have hx1_eq : xStar.1 = 5 := by linarith
  have hx2_eq : xStar.2 = ![0, 0] := by
    ext k
    fin_cases k <;> simp [hx0, hx1]
  have hxeq : xStar = (5, ![0, 0]) := Prod.ext hx1_eq hx2_eq
  refine ⟨hxeq, ?_⟩
  rw [hx1_eq]
  norm_num

/-- Total net load trajectory `(wCurr + x.1, wHat 0 + x.2 0, ..., wHat (H - 1) + x.2 (H - 1))`
for the shifted-index load-smoothing MPC formulation. -/
def smoothingRawNet (wCurr : ℝ) {H : ℕ} (wHat : Fin H → ℝ) (x : ℝ × (Fin H → ℝ))
    (k : Fin (H + 1)) : ℝ :=
  Fin.cases (wCurr + x.1) (fun i ↦ wHat i + x.2 i) k

/-- Definitional identity for `smoothingRawNet`. -/
theorem smoothingRawNet_def (wCurr : ℝ) {H : ℕ} (wHat : Fin H → ℝ) (x : ℝ × (Fin H → ℝ))
    (k : Fin (H + 1)) :
    smoothingRawNet wCurr wHat x k = Fin.cases (wCurr + x.1) (fun i ↦ wHat i + x.2 i) k := rfl

/-- Pointwise evaluation of `smoothingRawNet`. -/
@[grind =]
lemma smoothingRawNet_apply (wCurr : ℝ) {H : ℕ} (wHat : Fin H → ℝ) (x : ℝ × (Fin H → ℝ))
    (k : Fin (H + 1)) :
    smoothingRawNet wCurr wHat x k = Fin.cases (wCurr + x.1) (fun i ↦ wHat i + x.2 i) k := rfl

/-- Initial net load `smoothingRawNet wCurr wHat x 0` equals `wCurr + x.1`. -/
@[simp, grind =]
lemma smoothingRawNet_zero (wCurr : ℝ) {H : ℕ} (wHat : Fin H → ℝ) (x : ℝ × (Fin H → ℝ)) :
    smoothingRawNet wCurr wHat x 0 = wCurr + x.1 := rfl

/-- Future net load `smoothingRawNet wCurr wHat x i.succ` equals `wHat i + x.2 i`. -/
@[simp, grind =]
lemma smoothingRawNet_succ (wCurr : ℝ) {H : ℕ} (wHat : Fin H → ℝ) (x : ℝ × (Fin H → ℝ))
    (i : Fin H) :
    smoothingRawNet wCurr wHat x i.succ = wHat i + x.2 i := rfl

/-- Shifted-index feasible set of the load-smoothing MPC problem over `x = (b_t, u)`: constrains
C-rate bounds `|u k| ≤ C * Q₀`, nonnegative future net loads `0 ≤ wHat k + u k`, and battery
storage bounds `0 ≤ q_{t+k+1} ≤ Q₀`, while leaving `b_t` (`x.1`) unconstrained by `|b_t| ≤ C * Q₀`
and leaving `z_t = wCurr + b_t` unconstrained by `0 ≤ z_t`. -/
def SmoothingMpcRawFeasible (δ C Q₀ q₀ : ℝ) {H : ℕ} (wHat : Fin H → ℝ) :
    Set (ℝ × (Fin H → ℝ)) :=
  {x | (∀ k : Fin H, |x.2 k| ≤ C * Q₀) ∧
    (∀ k : Fin H, 0 ≤ wHat k + x.2 k) ∧
    (∀ k : Fin H, 0 ≤ arbitrageRawRollout δ q₀ x.1 x.2 (k.1 + 1) ∧
      arbitrageRawRollout δ q₀ x.1 x.2 (k.1 + 1) ≤ Q₀)}

/-- Definitional identity for `SmoothingMpcRawFeasible`. -/
theorem smoothingMpcRawFeasible_def (δ C Q₀ q₀ : ℝ) {H : ℕ} (wHat : Fin H → ℝ) :
    SmoothingMpcRawFeasible δ C Q₀ q₀ wHat =
      {x | (∀ k : Fin H, |x.2 k| ≤ C * Q₀) ∧
        (∀ k : Fin H, 0 ≤ wHat k + x.2 k) ∧
        (∀ k : Fin H, 0 ≤ arbitrageRawRollout δ q₀ x.1 x.2 (k.1 + 1) ∧
          arbitrageRawRollout δ q₀ x.1 x.2 (k.1 + 1) ≤ Q₀)} := rfl

/-- Membership characterization for `SmoothingMpcRawFeasible`. -/
@[simp, grind =]
lemma smoothingMpcRawFeasible_iff (δ C Q₀ q₀ : ℝ) {H : ℕ} (wHat : Fin H → ℝ)
    (x : ℝ × (Fin H → ℝ)) :
    x ∈ SmoothingMpcRawFeasible δ C Q₀ q₀ wHat ↔
      (∀ k : Fin H, |x.2 k| ≤ C * Q₀) ∧
        (∀ k : Fin H, 0 ≤ wHat k + x.2 k) ∧
        (∀ k : Fin H, 0 ≤ arbitrageRawRollout δ q₀ x.1 x.2 (k.1 + 1) ∧
          arbitrageRawRollout δ q₀ x.1 x.2 (k.1 + 1) ≤ Q₀) := Iff.rfl

/-- Shifted-index objective of the load-smoothing MPC problem over `x = (b_t, u)`. -/
noncomputable def smoothingMpcRawObj (H : ℕ) (δ γ η μ ν Q₀ q₀ wCurr : ℝ) (wHat : Fin H → ℝ)
    (x : ℝ × (Fin H → ℝ)) : ℝ :=
  (1 / (H : ℝ)) *
      ∑ k : Fin H,
        ((smoothingRawNet wCurr wHat x k.succ - smoothingRawNet wCurr wHat x k.castSucc) ^ 2 +
          γ * approxAgingRate μ ν Q₀ (x.2 k)) +
    η * (arbitrageRawRollout δ q₀ x.1 x.2 H - Q₀ / 2) ^ 2

/-- Definitional identity for `smoothingMpcRawObj`. -/
theorem smoothingMpcRawObj_def (H : ℕ) (δ γ η μ ν Q₀ q₀ wCurr : ℝ) (wHat : Fin H → ℝ)
    (x : ℝ × (Fin H → ℝ)) :
    smoothingMpcRawObj H δ γ η μ ν Q₀ q₀ wCurr wHat x =
      (1 / (H : ℝ)) *
          ∑ k : Fin H,
            ((smoothingRawNet wCurr wHat x k.succ - smoothingRawNet wCurr wHat x k.castSucc) ^ 2 +
              γ * approxAgingRate μ ν Q₀ (x.2 k)) +
        η * (arbitrageRawRollout δ q₀ x.1 x.2 H - Q₀ / 2) ^ 2 := rfl

/-- Pointwise evaluation of `smoothingMpcRawObj`. -/
@[simp, grind =]
lemma smoothingMpcRawObj_apply (H : ℕ) (δ γ η μ ν Q₀ q₀ wCurr : ℝ) (wHat : Fin H → ℝ)
    (x : ℝ × (Fin H → ℝ)) :
    smoothingMpcRawObj H δ γ η μ ν Q₀ q₀ wCurr wHat x =
      (1 / (H : ℝ)) *
          ∑ k : Fin H,
            ((smoothingRawNet wCurr wHat x k.succ - smoothingRawNet wCurr wHat x k.castSucc) ^ 2 +
              γ * approxAgingRate μ ν Q₀ (x.2 k)) +
        η * (arbitrageRawRollout δ q₀ x.1 x.2 H - Q₀ / 2) ^ 2 := rfl

private lemma continuous_arbitrageRawRollout {H : ℕ} (δ q₀ : ℝ) (m : ℕ) :
    Continuous (fun x : ℝ × (Fin H → ℝ) ↦ arbitrageRawRollout δ q₀ x.1 x.2 m) := by
  induction m with
  | zero =>
    simp only [arbitrageRawRollout_zero]
    exact continuous_const
  | succ m ih =>
    simp only [arbitrageRawRollout_succ]
    refine ih.sub (continuous_const.mul ?_)
    by_cases hm0 : m = 0
    · simp only [hm0, ↓reduceIte]
      exact continuous_fst
    · by_cases hmH : m - 1 < H
      · simp only [hm0, ↓reduceIte, hmH, ↓reduceDIte]
        exact (continuous_apply (⟨m - 1, hmH⟩ : Fin H)).comp continuous_snd
      · simp only [hm0, ↓reduceIte, hmH, ↓reduceDIte]
        exact continuous_const

private lemma continuous_smoothingRawNet (wCurr : ℝ) {H : ℕ} (wHat : Fin H → ℝ)
    (k : Fin (H + 1)) :
    Continuous (fun x : ℝ × (Fin H → ℝ) ↦ smoothingRawNet wCurr wHat x k) := by
  cases k using Fin.cases with
  | zero =>
    simp only [smoothingRawNet_zero]
    exact continuous_const.add continuous_fst
  | succ i =>
    simp only [smoothingRawNet_succ]
    exact continuous_const.add ((continuous_apply i).comp continuous_snd)

/-- Continuity of `smoothingMpcRawObj` in `x = (b_t, u)`. -/
theorem continuous_smoothingMpcRawObj (H : ℕ) (δ γ η μ ν Q₀ q₀ wCurr : ℝ) (wHat : Fin H → ℝ) :
    Continuous (smoothingMpcRawObj H δ γ η μ ν Q₀ q₀ wCurr wHat) := by
  unfold smoothingMpcRawObj
  refine Continuous.add ?_ ?_
  · refine continuous_const.mul (continuous_finsetSum Finset.univ fun k _ ↦ ?_)
    refine Continuous.add ?_ ?_
    · exact ((continuous_smoothingRawNet wCurr wHat k.succ).sub
        (continuous_smoothingRawNet wCurr wHat k.castSucc)).pow 2
    · simp only [approxAgingRate_apply]
      exact continuous_const.mul
        (continuous_const.mul (continuous_abs.comp ((continuous_apply k).comp continuous_snd)))
  · exact continuous_const.mul
      (((continuous_arbitrageRawRollout δ q₀ H).sub continuous_const).pow 2)

/-- Compactness of `SmoothingMpcRawFeasible` whenever `0 < H` and `δ ≠ 0`. -/
theorem isCompact_smoothingMpcRawFeasible {H : ℕ} (hH : 0 < H) {δ : ℝ} (hδ : δ ≠ 0)
    (C Q₀ q₀ : ℝ) (wHat : Fin H → ℝ) :
    IsCompact (SmoothingMpcRawFeasible δ C Q₀ q₀ wHat) := by
  have hclosed : IsClosed (SmoothingMpcRawFeasible δ C Q₀ q₀ wHat) := by
    have hset : SmoothingMpcRawFeasible δ C Q₀ q₀ wHat =
        (⋂ k : Fin H, {x : ℝ × (Fin H → ℝ) | |x.2 k| ≤ C * Q₀}) ∩
          ((⋂ k : Fin H, {x : ℝ × (Fin H → ℝ) | 0 ≤ wHat k + x.2 k}) ∩
            ((⋂ (k : Fin H), {x : ℝ × (Fin H → ℝ) |
                0 ≤ arbitrageRawRollout δ q₀ x.1 x.2 (k.1 + 1)}) ∩
              (⋂ (k : Fin H), {x : ℝ × (Fin H → ℝ) |
                arbitrageRawRollout δ q₀ x.1 x.2 (k.1 + 1) ≤ Q₀}))) := by
      ext x
      simp only [smoothingMpcRawFeasible_iff, Set.mem_inter_iff, Set.mem_iInter,
        Set.mem_ofPred_eq]
      exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, fun k ↦ (h3 k).1, fun k ↦ (h3 k).2⟩,
        fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, fun k ↦ ⟨h3 k, h4 k⟩⟩⟩
    rw [hset]
    refine (isClosed_iInter fun k ↦ isClosed_le
      (continuous_abs.comp ((continuous_apply k).comp continuous_snd)) continuous_const).inter
      ((isClosed_iInter fun k ↦ isClosed_le continuous_const
        (continuous_const.add ((continuous_apply k).comp continuous_snd))).inter
        ((isClosed_iInter fun k : Fin H ↦ isClosed_le continuous_const
          (continuous_arbitrageRawRollout δ q₀ (k.1 + 1))).inter
          (isClosed_iInter fun k : Fin H ↦ isClosed_le
            (continuous_arbitrageRawRollout δ q₀ (k.1 + 1)) continuous_const)))
  let B : ℝ := (|q₀| + |Q₀|) / |δ|
  have hbox : IsCompact
      (Set.Icc (-B) B ×ˢ Set.pi Set.univ fun _ : Fin H ↦ Set.Icc (-(C * Q₀)) (C * Q₀)) :=
    isCompact_Icc.prod (isCompact_univ_pi fun _ ↦ isCompact_Icc)
  refine hbox.of_isClosed_subset hclosed fun x hx ↦ ?_
  rw [smoothingMpcRawFeasible_iff] at hx
  refine ⟨?_, fun k _ ↦ abs_le.mp (hx.1 k)⟩
  have hstep1 := hx.2.2 ⟨0, hH⟩
  simp only [arbitrageRawRollout_succ, arbitrageRawRollout_zero, ↓reduceIte] at hstep1
  have habs_mul : |δ| * |x.1| ≤ |q₀| + |Q₀| := by
    have hq1 : |q₀ - δ * x.1| ≤ |Q₀| := by
      rw [abs_of_nonneg hstep1.1]
      exact hstep1.2.trans (le_abs_self Q₀)
    calc |δ| * |x.1| = |δ * x.1| := (abs_mul δ x.1).symm
      _ = |q₀ - (q₀ - δ * x.1)| := by ring_nf
      _ ≤ |q₀| + |q₀ - δ * x.1| := abs_sub _ _
      _ ≤ |q₀| + |Q₀| := add_le_add_right hq1 _
  have habs_le : |x.1| ≤ B := by
    rw [le_div_iff₀ (abs_pos.mpr hδ)]
    linarith [mul_comm |x.1| |δ|]
  exact abs_le.mp habs_le

/-- Feasible counterexample in `SmoothingMpcRawFeasible` (`H = 2`, `δ = 1`, `C = 0.3`, `Q₀ = 10`,
`q₀ = 0`, `wCurr = 5`, `wHat = ![5, 5]`): the plan `(-10, ![0, 0])` is feasible while producing a
negative initial net load `z_t = -5 < 0` and violating the C-rate limit `|b_t| ≤ C * Q₀`. -/
theorem smoothingRawFeasible_violating_netLoad_and_cRate :
    (-10, (![0, 0] : Fin 2 → ℝ)) ∈ SmoothingMpcRawFeasible 1 0.3 10 0 ![5, 5] ∧
      smoothingRawNet 5 ![5, 5] (-10, ![0, 0]) 0 = -5 ∧
      smoothingRawNet 5 ![5, 5] (-10, ![0, 0]) 0 < 0 ∧
      0.3 * 10 < |(-10 : ℝ)| := by
  refine ⟨?_, ?_, ?_, by norm_num⟩
  · rw [smoothingMpcRawFeasible_iff]
    refine ⟨fun k ↦ by fin_cases k <;> norm_num, fun k ↦ by fin_cases k <;> norm_num, fun k ↦ ?_⟩
    fin_cases k <;> simp [arbitrageRawRollout_succ]
  · simp
    norm_num
  · simp
    norm_num

/-- Optimal counterexample for the shifted-index load-smoothing MPC formulation (`H = 2`, `δ = 1`,
`C = 0.3`, `Q₀ = 10`, `q₀ = 10`, `wCurr = 5`, `wHat = ![5, 5]`, `η = 10`, `γ = 100`, `μ = 1`,
`ν = 0`): the feasible set is compact, `(5, ![0, 0])` is feasible with cost `12.5`, an optimal
minimizer exists, every feasible plan satisfying `|x.1| ≤ 0.3 * 10` has strictly larger cost than
`12.5`, and consequently every optimal minimizer strictly violates `|xStar.1| ≤ 0.3 * 10`. -/
theorem smoothingRaw_optimal_counterexample :
    let wHat : Fin 2 → ℝ := ![5, 5]
    let S := SmoothingMpcRawFeasible 1 0.3 10 10 wHat
    let obj := smoothingMpcRawObj 2 1 100 10 1 0 10 10 5 wHat
    IsCompact S ∧
      (5, (![0, 0] : Fin 2 → ℝ)) ∈ S ∧
      obj (5, ![0, 0]) = 12.5 ∧
      (∃ xStar ∈ S, IsMinOn obj S xStar) ∧
      (∀ x ∈ S, |x.1| ≤ 0.3 * 10 → 12.5 < obj x) ∧
      (∀ xStar ∈ S, IsMinOn obj S xStar → 0.3 * 10 < |xStar.1|) := by
  intro wHat S obj
  have hcomp : IsCompact S :=
    isCompact_smoothingMpcRawFeasible (by norm_num) one_ne_zero 0.3 10 10 wHat
  have hfeas : (5, (![0, 0] : Fin 2 → ℝ)) ∈ S := by
    rw [smoothingMpcRawFeasible_iff]
    refine ⟨fun k ↦ by fin_cases k <;> norm_num,
      fun k ↦ by fin_cases k <;> norm_num [wHat], fun k ↦ ?_⟩
    fin_cases k <;> simp [arbitrageRawRollout_succ] <;> norm_num
  have hcast1 : (1 : Fin 2).castSucc = (0 : Fin 2).succ := rfl
  have hval : obj (5, ![0, 0]) = 12.5 := by
    simp only [obj, smoothingMpcRawObj_apply, approxAgingRate_apply, Fin.sum_univ_two,
      Fin.castSucc_zero, hcast1, smoothingRawNet_zero, smoothingRawNet_succ,
      arbitrageRawRollout_succ, arbitrageRawRollout_zero]
    norm_num [wHat]
  have hex : ∃ xStar ∈ S, IsMinOn obj S xStar :=
    hcomp.exists_isMinOn ⟨(5, ![0, 0]), hfeas⟩
      (continuous_smoothingMpcRawObj 2 1 100 10 1 0 10 10 5 wHat).continuousOn
  have hstrict : ∀ x ∈ S, |x.1| ≤ 0.3 * 10 → 12.5 < obj x := by
    intro x _ hcrate
    have hx1_le : x.1 ≤ 3 := by linarith [(abs_le.mp hcrate).2]
    have hobj_ge : 50 * |x.2 0| + 10 * (5 - x.1 - x.2 0) ^ 2 ≤ obj x := by
      simp only [obj, smoothingMpcRawObj_apply, approxAgingRate_apply, Fin.sum_univ_two,
        Fin.castSucc_zero, hcast1, smoothingRawNet_zero, smoothingRawNet_succ,
        arbitrageRawRollout_succ, arbitrageRawRollout_zero]
      norm_num [wHat]
      nlinarith [sq_nonneg (x.2 0 - x.1), sq_nonneg (x.2 1 - x.2 0), abs_nonneg (x.2 1)]
    by_cases hu : x.2 0 ≤ 0.5
    · have hgap : 1.5 ≤ 5 - x.1 - x.2 0 := by linarith
      have hsq : 2.25 ≤ (5 - x.1 - x.2 0) ^ 2 := by nlinarith
      nlinarith [abs_nonneg (x.2 0)]
    · have hgt : 0.5 < |x.2 0| := lt_of_lt_of_le (not_le.mp hu) (le_abs_self _)
      nlinarith [sq_nonneg (5 - x.1 - x.2 0)]
  refine ⟨hcomp, hfeas, hval, hex, hstrict, fun xStar hxStar hmin ↦ ?_⟩
  by_contra hle
  push Not at hle
  have hgt := hstrict xStar hxStar hle
  have hmin_le : obj xStar ≤ 12.5 := (hmin hfeas).trans_eq hval
  linarith

end ShiftedIndexMPC

/-! ### Markov load forecast inverse exponent counterexample -/

section MarkovForecastInverse

/-- Load forecast evaluated using the inverse transition matrix power `(loadTransMatrix⁻¹ ^ k)`
from initial state distribution `s₀ : Fin 3 → ℝ`. -/
noncomputable def loadForecastPrintedInv (s₀ : Fin 3 → ℝ) (k : ℕ) : ℝ :=
  loadLevels ⬝ᵥ ((loadTransMatrix⁻¹ ^ k) *ᵥ s₀)

/-- Definitional identity for `loadForecastPrintedInv`. -/
theorem loadForecastPrintedInv_def (s₀ : Fin 3 → ℝ) (k : ℕ) :
    loadForecastPrintedInv s₀ k = loadLevels ⬝ᵥ ((loadTransMatrix⁻¹ ^ k) *ᵥ s₀) := rfl

/-- Pointwise evaluation of `loadForecastPrintedInv`. -/
@[simp, grind =]
lemma loadForecastPrintedInv_apply (s₀ : Fin 3 → ℝ) (k : ℕ) :
    loadForecastPrintedInv s₀ k = loadLevels ⬝ᵥ ((loadTransMatrix⁻¹ ^ k) *ᵥ s₀) := rfl

/-- Exact determinant of the 3-state Markov transition matrix `loadTransMatrix`. -/
theorem loadTransMatrix_det_eq : loadTransMatrix.det = 1649 / 5000 := by
  rw [Matrix.det_fin_three]
  norm_num [loadTransMatrix_apply]

/-- `loadTransMatrix.det` is a unit in `ℝ`. -/
theorem isUnit_loadTransMatrix_det : IsUnit loadTransMatrix.det := by
  rw [loadTransMatrix_det_eq]
  exact isUnit_iff_ne_zero.mpr (by norm_num)

/-- Exact inverse `loadTransMatrix⁻¹` of the 3-state Markov transition matrix. -/
theorem loadTransMatrix_inv_eq :
    loadTransMatrix⁻¹ =
      Matrix.of ![![120 / 97, -660 / 1649, 440 / 1649],
        ![10 / 97, 2370 / 1649, -1580 / 1649],
        ![-33 / 97, -61 / 1649, 2789 / 1649]] := by
  refine Matrix.inv_eq_right_inv ?_
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.mul_apply, Fin.sum_univ_three, loadTransMatrix_apply]

/-- Counterexample showing that the inverse transition power `P⁻¹` violates the load forecast
bounds `[5, 35]` kW at `k = 1`: from the low state `Pi.single 0 1`, `loadForecastPrintedInv`
produces `-355 / 97 < 0`, and from the high state `Pi.single 2 1`, it produces
`68215 / 1649 > 35`. -/
theorem loadForecastPrintedInv_counterexample :
    ProbabilityTheory.IsProbDist (Pi.single (0 : Fin 3) (1 : ℝ)) ∧
      loadForecastPrintedInv (Pi.single 0 1) 1 = -355 / 97 ∧
      loadForecastPrintedInv (Pi.single 0 1) 1 < 0 ∧
      loadForecastPrintedInv (Pi.single 0 1) 1 ∉ Set.Icc (5 : ℝ) 35 ∧
      ProbabilityTheory.IsProbDist (Pi.single (2 : Fin 3) (1 : ℝ)) ∧
      loadForecastPrintedInv (Pi.single 2 1) 1 = 68215 / 1649 ∧
      (35 : ℝ) < loadForecastPrintedInv (Pi.single 2 1) 1 ∧
      loadForecastPrintedInv (Pi.single 2 1) 1 ∉ Set.Icc (5 : ℝ) 35 := by
  have h0 : loadForecastPrintedInv (Pi.single 0 1) 1 = -355 / 97 := by
    simp only [loadForecastPrintedInv_apply, pow_one, loadTransMatrix_inv_eq,
      dotProduct, Matrix.mulVec, Fin.sum_univ_three]
    norm_num [loadLevels_apply, Pi.single_apply]
  have h2 : loadForecastPrintedInv (Pi.single 2 1) 1 = 68215 / 1649 := by
    simp only [loadForecastPrintedInv_apply, pow_one, loadTransMatrix_inv_eq,
      dotProduct, Matrix.mulVec, Fin.sum_univ_three]
    norm_num [loadLevels_apply, Pi.single_apply]
  refine ⟨ProbabilityTheory.isProbDist_pi_single 0, h0, ?_, ?_,
    ProbabilityTheory.isProbDist_pi_single 2, h2, ?_, ?_⟩
  · rw [h0]; norm_num
  · rw [h0]; simp [Set.mem_Icc]; norm_num
  · rw [h2]; norm_num
  · rw [h2]; simp [Set.mem_Icc]; norm_num

end MarkovForecastInverse

end Papers.arxiv_2505_09030

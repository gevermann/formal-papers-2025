module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Leoni Winschermann, Leander C. van der Bijl, Marco E. T. Gerards, and Johann Hurink,
"Carbon, Cost and Capacity: Multi-objective Charging of Electric Buses", arXiv:2504.06078 (v1,
submitted 2025-04-08), https://arxiv.org/abs/2504.06078. Original paper copyright (c) 2025 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical models, equivalences, and properties translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Order.Filter.Extr
public import Papers.arxiv_2504_06078.MultiObjective

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Evaluation Metric Bounds, Valley-Filling Optimality, and Baseload Flexibility

Evaluation metric inequalities connecting total energy, sum-of-squares flatness `flatnessObj`, and
peak power `unitPeakPower` / `peakPower`; first-order variational and pairwise valley-filling
characterizations of `shiftedFlatnessObj` and `weightedObj` minimizers; worst-case vs. coordinated
baseload peak-power flexibility bounds; and a concrete shared-grid baseload coordination witness
(`arXiv:2504.06078v1`).

## Main declarations

- **Evaluation metric inequalities (`\label{bus:sec:evalmetrics}`)**:
  `sq_sum_le_card_mul_flatnessObj`, `flatnessObj_sub_mean_sq`,
  `flatnessObj_eq_sq_sum_div_iff_const`, `flatnessObj_le_card_mul_unitPeakPower_sq`,
  `sum_le_card_mul_unitPeakPower`, `sum_le_sum_len_mul_peakPower`,
  `flatnessObj_le_sum_sq_len_mul_peakPower_sq`.
- **Variational and pairwise valley-filling optimality (`\label{sec:method:obj:flat}`,
  `\label{sec:method:obj:weighted}`, `\label{sec:results:baseloadflex}`)**:
  `isMinOn_shiftedFlatnessObj_convex_iff`, `transferSchedule`, `transferSchedule_def`,
  `transferSchedule_first`, `transferSchedule_second`, `transferSchedule_of_ne_job`,
  `transferSchedule_of_ne_interval`, `transferSchedule_mem_tightSet`,
  `aggLoad_transferSchedule_first`, `aggLoad_transferSchedule_second`,
  `valley_filling_of_isMinOn_shiftedFlatnessObj`, `valley_filling_of_isMinOn_flatnessObj`,
  `valley_filling_of_isMinOn_weightedObj`.
- **Shared-grid baseload flexibility (`\label{sec:results:baseloadflex}`)**:
  `worstCaseCombinedPeak_ge_actual`, `shiftedFlatnessObj_coord_le_uncoord`,
  `isMinOn_of_aggLoad_add_baseload_const`, `flexJobs`, `flexInstance`, `flexBaseload`,
  `flexUncoordSched`, `flexCoordSched`, `baseloadFlexibilityWitness`.

## Source correspondence

Corresponds to `main.tex` (Sections 2.A.2, 2.A.3, 2.B.2, and 3.B):
- `\label{bus:sec:evalmetrics}`: `sq_sum_le_card_mul_flatnessObj`,
  `flatnessObj_eq_sq_sum_div_iff_const`, `flatnessObj_le_card_mul_unitPeakPower_sq`,
  `sum_le_card_mul_unitPeakPower`, `sum_le_sum_len_mul_peakPower`,
  `flatnessObj_le_sum_sq_len_mul_peakPower_sq`.
- `\label{sec:method:obj:flat}`, `\label{sec:method:obj:weighted}`:
  `isMinOn_shiftedFlatnessObj_convex_iff`, `valley_filling_of_isMinOn_shiftedFlatnessObj`,
  `valley_filling_of_isMinOn_flatnessObj`, `valley_filling_of_isMinOn_weightedObj`.
- `\label{sec:results:baseloadflex}`, `\label{fig:power_profiles_rb}`:
  `worstCaseCombinedPeak_ge_actual`, `shiftedFlatnessObj_coord_le_uncoord`,
  `isMinOn_of_aggLoad_add_baseload_const`, `baseloadFlexibilityWitness`.
-/

@[expose] public section

namespace Papers.arxiv_2504_06078

/-! ### Evaluation metric bounds (`flatnessObj`, `unitPeakPower`, `peakPower`) -/

section MetricBounds

variable {M : Type*} [Fintype M]

/-- **Cauchy–Schwarz flatness lower bound**: for any horizon `M` and load profile `s : M → ℝ`,
`(∑ i, s i) ^ 2 ≤ Fintype.card M * flatnessObj s`. -/
theorem sq_sum_le_card_mul_flatnessObj (s : M → ℝ) :
    (∑ i : M, s i) ^ 2 ≤ (Fintype.card M : ℝ) * flatnessObj s := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset M) (fun _ ↦ (1 : ℝ)) s
  simpa [flatnessObj_apply] using hcs

/-- Variance identity relating `flatnessObj s` to the mean load `(∑ i, s i) / Fintype.card M` on a
nonempty horizon `M`. -/
theorem flatnessObj_sub_mean_sq [Nonempty M] (s : M → ℝ) :
    flatnessObj s - (∑ i : M, s i) ^ 2 / (Fintype.card M : ℝ) =
      ∑ i : M, (s i - (∑ k : M, s k) / (Fintype.card M : ℝ)) ^ 2 := by
  set c : ℝ := (Fintype.card M : ℝ)
  have hc : c ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  set μ : ℝ := (∑ k : M, s k) / c
  have hsum_s : ∑ k : M, s k = c * μ := by
    dsimp [μ]
    field_simp
  have hexpand : ∑ i : M, (s i - μ) ^ 2 =
      flatnessObj s - 2 * μ * (∑ i : M, s i) + c * μ ^ 2 := by
    have h1 : ∑ i : M, (s i - μ) ^ 2 = ∑ i : M, (s i ^ 2 - 2 * μ * s i + μ ^ 2) :=
      Finset.sum_congr rfl fun i _ ↦ by ring
    rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    simp [flatnessObj_apply, c]
  rw [hexpand, hsum_s]
  field_simp
  ring

/-- Equality `(∑ i, s i) ^ 2 = Fintype.card M * flatnessObj s` holds on a nonempty horizon `M` if
and only if `s` is perfectly flat (constant across all intervals). -/
theorem flatnessObj_eq_sq_sum_div_iff_const [Nonempty M] (s : M → ℝ) :
    flatnessObj s = (∑ i : M, s i) ^ 2 / (Fintype.card M : ℝ) ↔
      ∀ i j : M, s i = s j := by
  have hident := flatnessObj_sub_mean_sq s
  set μ : ℝ := (∑ k : M, s k) / (Fintype.card M : ℝ)
  constructor
  · intro heq
    have hzero : ∑ i : M, (s i - μ) ^ 2 = 0 := by linarith
    have hall := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ sq_nonneg _)).1 hzero
    intro i j
    have hi : s i = μ := sub_eq_zero.1 (sq_eq_zero_iff.1 (hall i (Finset.mem_univ i)))
    have hj : s j = μ := sub_eq_zero.1 (sq_eq_zero_iff.1 (hall j (Finset.mem_univ j)))
    exact hi.trans hj.symm
  · intro hconst
    have hμ : ∀ i : M, s i = μ := by
      intro i
      have hsum : ∑ k : M, s k = (Fintype.card M : ℝ) * s i := by
        calc
          ∑ k : M, s k = ∑ _k : M, s i := Finset.sum_congr rfl fun k _ ↦ hconst k i
          _ = (Fintype.card M : ℝ) * s i := by simp
      have hc : (Fintype.card M : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
      dsimp [μ]
      rw [hsum, mul_div_cancel_left₀ _ hc]
    have hzero : ∑ i : M, (s i - μ) ^ 2 = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by rw [hμ i, sub_self, sq, mul_zero]
    linarith

/-- Upper bound on `flatnessObj` in terms of `unitPeakPower` for nonnegative profiles:
`flatnessObj s ≤ Fintype.card M * unitPeakPower s ^ 2`. -/
theorem flatnessObj_le_card_mul_unitPeakPower_sq [Nonempty M] {s : M → ℝ}
    (hs : ∀ i, 0 ≤ s i) :
    flatnessObj s ≤ (Fintype.card M : ℝ) * unitPeakPower s ^ 2 := by
  calc
    flatnessObj s = ∑ i : M, s i ^ 2 := rfl
    _ ≤ ∑ _i : M, unitPeakPower s ^ 2 := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hle := le_unitPeakPower s i
      have hnn := hs i
      nlinarith
    _ = (Fintype.card M : ℝ) * unitPeakPower s ^ 2 := by simp

/-- Average-to-peak lower bound on `unitPeakPower`: total energy `∑ i, s i` is bounded above by
`Fintype.card M * unitPeakPower s`. -/
theorem sum_le_card_mul_unitPeakPower [Nonempty M] (s : M → ℝ) :
    ∑ i : M, s i ≤ (Fintype.card M : ℝ) * unitPeakPower s := by
  calc
    ∑ i : M, s i ≤ ∑ _i : M, unitPeakPower s :=
      Finset.sum_le_sum fun i _ ↦ le_unitPeakPower s i
    _ = (Fintype.card M : ℝ) * unitPeakPower s := by simp

/-- General-length total-energy bound: for positive interval lengths `len > 0`,
`∑ i, s i ≤ (∑ i, len i) * peakPower len s`. -/
theorem sum_le_sum_len_mul_peakPower [Nonempty M] {len : M → ℝ} (hlen : ∀ i, 0 < len i)
    (s : M → ℝ) :
    ∑ i : M, s i ≤ (∑ i : M, len i) * peakPower len s := by
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hdiv := le_peakPower len s i
  have hmul := (div_le_iff₀ (hlen i)).1 hdiv
  linarith

/-- General-length flatness upper bound for nonnegative loads `s ≥ 0` and positive interval lengths
`len > 0`: `flatnessObj s ≤ (∑ i, len i ^ 2) * peakPower len s ^ 2`. -/
theorem flatnessObj_le_sum_sq_len_mul_peakPower_sq [Nonempty M] {len s : M → ℝ}
    (hlen : ∀ i, 0 < len i) (hs : ∀ i, 0 ≤ s i) :
    flatnessObj s ≤ (∑ i : M, len i ^ 2) * peakPower len s ^ 2 := by
  rw [flatnessObj_apply, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hle : s i ≤ peakPower len s * len i := (div_le_iff₀ (hlen i)).1 (le_peakPower len s i)
  have hsi := hs i
  have hpk : 0 ≤ peakPower len s * len i := hsi.trans hle
  have hsq : s i ^ 2 ≤ (peakPower len s * len i) ^ 2 := by nlinarith
  calc
    s i ^ 2 ≤ (peakPower len s * len i) ^ 2 := hsq
    _ = len i ^ 2 * peakPower len s ^ 2 := by ring

end MetricBounds

/-! ### First-order variational and valley-filling optimality characterizations -/

section ValleyFilling

/-- Pairwise energy-transfer perturbation: shift `δ` units of energy of job `j₀` from interval
`i₁` to interval `i₂`, leaving all other entries unchanged. -/
noncomputable def transferSchedule {M J : Type*} (e : M → J → ℝ) (j₀ : J) (i₁ i₂ : M) (δ : ℝ) :
    M → J → ℝ := by
  classical
  exact fun i j ↦
    if j = j₀ then
      if i = i₁ then e i j - δ
      else if i = i₂ then e i j + δ
      else e i j
    else e i j

theorem transferSchedule_def {M J : Type*} (e : M → J → ℝ) (j₀ : J) (i₁ i₂ : M) (δ : ℝ) :
    transferSchedule e j₀ i₁ i₂ δ = by
      classical
      exact fun i j ↦
        if j = j₀ then
          if i = i₁ then e i j - δ
          else if i = i₂ then e i j + δ
          else e i j
        else e i j := rfl

@[simp, grind =] theorem transferSchedule_first {M J : Type*} (e : M → J → ℝ) (j₀ : J)
    (i₁ i₂ : M) (δ : ℝ) :
    transferSchedule e j₀ i₁ i₂ δ i₁ j₀ = e i₁ j₀ - δ := by
  classical simp [transferSchedule]

@[simp, grind =] theorem transferSchedule_second {M J : Type*} (e : M → J → ℝ) (j₀ : J)
    {i₁ i₂ : M} (hne : i₁ ≠ i₂) (δ : ℝ) :
    transferSchedule e j₀ i₁ i₂ δ i₂ j₀ = e i₂ j₀ + δ := by
  classical simp [transferSchedule, hne.symm]

@[simp, grind =] theorem transferSchedule_of_ne_job {M J : Type*} (e : M → J → ℝ) {j j₀ : J}
    (hj : j ≠ j₀) (i₁ i₂ i : M) (δ : ℝ) :
    transferSchedule e j₀ i₁ i₂ δ i j = e i j := by
  classical simp [transferSchedule, hj]

@[simp, grind =] theorem transferSchedule_of_ne_interval {M J : Type*} (e : M → J → ℝ) (j₀ : J)
    {i₁ i₂ i : M} (h₁ : i ≠ i₁) (h₂ : i ≠ i₂) (j : J) (δ : ℝ) :
    transferSchedule e j₀ i₁ i₂ δ i j = e i j := by
  classical
  by_cases hj : j = j₀ <;> simp [transferSchedule, hj, h₁, h₂]

/-- When `i₁ ≠ i₂` are both available for `j₀`, `0 ≤ δ ≤ e i₁ j₀`, and `e i₂ j₀ + δ ≤ maxRate j₀`,
shifting `δ` units of job `j₀`'s energy from `i₁` to `i₂` preserves `IsTightSchedule`. -/
theorem transferSchedule_mem_tightSet {M J : Type*} [Fintype M] {inst : ChargingInstance M J}
    {e : M → J → ℝ} (ht : inst.IsTightSchedule e) {j₀ : J} {i₁ i₂ : M} (hne : i₁ ≠ i₂)
    (hi₁ : inst.avail i₁ j₀) (hi₂ : inst.avail i₂ j₀) {δ : ℝ}
    (hδ0 : 0 ≤ δ) (hδ_sub : δ ≤ e i₁ j₀) (hδ_add : e i₂ j₀ + δ ≤ inst.maxRate j₀) :
    inst.IsTightSchedule (transferSchedule e j₀ i₁ i₂ δ) := by
  classical
  have hsum : ∀ j, ∑ i ∈ inst.availableIntervals j, transferSchedule e j₀ i₁ i₂ δ i j =
      inst.energyReq j := by
    intro j
    by_cases hj : j = j₀
    · subst hj
      have hmem₁ : i₁ ∈ inst.availableIntervals j := inst.mem_availableIntervals_iff.2 hi₁
      have hmem₂ : i₂ ∈ (inst.availableIntervals j).erase i₁ :=
        Finset.mem_erase.2 ⟨hne.symm, inst.mem_availableIntervals_iff.2 hi₂⟩
      rw [← Finset.add_sum_erase _ _ hmem₁, ← Finset.add_sum_erase _ _ hmem₂]
      have hrest : ∑ x ∈ ((inst.availableIntervals j).erase i₁).erase i₂,
          transferSchedule e j i₁ i₂ δ x j =
          ∑ x ∈ ((inst.availableIntervals j).erase i₁).erase i₂, e x j := by
        refine Finset.sum_congr rfl fun x hx ↦ ?_
        have hx₂ : x ≠ i₂ := (Finset.mem_erase.1 hx).1
        have hx₁ : x ≠ i₁ := (Finset.mem_erase.1 (Finset.mem_erase.1 hx).2).1
        simp [transferSchedule, hx₁, hx₂]
      have hv₁ : transferSchedule e j i₁ i₂ δ i₁ j = e i₁ j - δ := by simp [transferSchedule]
      have hv₂ : transferSchedule e j i₁ i₂ δ i₂ j = e i₂ j + δ := by
        simp [transferSchedule, hne.symm]
      rw [hv₁, hv₂, hrest]
      have horig := ht.sum_eq_energyReq j
      rw [← Finset.add_sum_erase _ _ hmem₁, ← Finset.add_sum_erase _ _ hmem₂] at horig
      linarith
    · have hsame : ∑ i ∈ inst.availableIntervals j, transferSchedule e j₀ i₁ i₂ δ i j =
          ∑ i ∈ inst.availableIntervals j, e i j :=
        Finset.sum_congr rfl fun i _ ↦ by simp [transferSchedule, hj]
      exact hsame.trans (ht.sum_eq_energyReq j)
  refine ⟨⟨?_, fun j ↦ (hsum j).ge, ?_, ?_⟩, hsum⟩
  · intro i j hna
    by_cases hj : j = j₀
    · subst hj
      have h1 : i ≠ i₁ := fun h ↦ hna (h ▸ hi₁)
      have h2 : i ≠ i₂ := fun h ↦ hna (h ▸ hi₂)
      simp [transferSchedule, h1, h2, ht.isFeasible.zero_of_not_avail hna]
    · simp [transferSchedule, hj, ht.isFeasible.zero_of_not_avail hna]
  · intro j i hi
    have hav := inst.mem_availableIntervals_iff.1 hi
    by_cases hj : j = j₀
    · subst hj
      by_cases h1 : i = i₁
      · subst h1; simp [transferSchedule]; linarith
      · by_cases h2 : i = i₂
        · subst h2
          simp only [transferSchedule, ↓reduceIte, h1]
          linarith [ht.isFeasible.nonneg_of_avail hav]
        · simp [transferSchedule, h1, h2, ht.isFeasible.nonneg_of_avail hav]
    · simp [transferSchedule, hj, ht.isFeasible.nonneg_of_avail hav]
  · intro j i hi
    have hav := inst.mem_availableIntervals_iff.1 hi
    by_cases hj : j = j₀
    · subst hj
      by_cases h1 : i = i₁
      · subst h1
        simp only [transferSchedule, ↓reduceIte]
        linarith [ht.isFeasible.le_maxRate_of_avail hav]
      · by_cases h2 : i = i₂
        · subst h2; simp [transferSchedule, h1, hδ_add]
        · simp [transferSchedule, h1, h2, ht.isFeasible.le_maxRate_of_avail hav]
    · simp [transferSchedule, hj, ht.isFeasible.le_maxRate_of_avail hav]

/-- Aggregated load of `transferSchedule e j₀ i₁ i₂ δ` at the donor interval `i₁`. -/
theorem aggLoad_transferSchedule_first {M J : Type*} [Fintype J] {inst : ChargingInstance M J}
    (e : M → J → ℝ) {j₀ : J} {i₁ i₂ : M} (hi₁ : inst.avail i₁ j₀) (δ : ℝ) :
    inst.aggLoad (transferSchedule e j₀ i₁ i₂ δ) i₁ = inst.aggLoad e i₁ - δ := by
  classical
  have hmem : j₀ ∈ inst.availableJobs i₁ := inst.mem_availableJobs_iff.2 hi₁
  rw [inst.aggLoad_apply, inst.aggLoad_apply, ← Finset.add_sum_erase _ _ hmem,
    ← Finset.add_sum_erase _ (fun j ↦ e i₁ j) hmem]
  have hrest : ∑ j ∈ (inst.availableJobs i₁).erase j₀, transferSchedule e j₀ i₁ i₂ δ i₁ j =
      ∑ j ∈ (inst.availableJobs i₁).erase j₀, e i₁ j :=
    Finset.sum_congr rfl fun j hj ↦ by simp [transferSchedule, (Finset.mem_erase.1 hj).1]
  have hv : transferSchedule e j₀ i₁ i₂ δ i₁ j₀ = e i₁ j₀ - δ := by simp [transferSchedule]
  rw [hv, hrest]
  ring

/-- Aggregated load of `transferSchedule e j₀ i₁ i₂ δ` at recipient interval `i₂` (`i₁ ≠ i₂`). -/
theorem aggLoad_transferSchedule_second {M J : Type*} [Fintype J] {inst : ChargingInstance M J}
    (e : M → J → ℝ) {j₀ : J} {i₁ i₂ : M} (hne : i₁ ≠ i₂) (hi₂ : inst.avail i₂ j₀) (δ : ℝ) :
    inst.aggLoad (transferSchedule e j₀ i₁ i₂ δ) i₂ = inst.aggLoad e i₂ + δ := by
  classical
  have hmem : j₀ ∈ inst.availableJobs i₂ := inst.mem_availableJobs_iff.2 hi₂
  rw [inst.aggLoad_apply, inst.aggLoad_apply, ← Finset.add_sum_erase _ _ hmem,
    ← Finset.add_sum_erase _ (fun j ↦ e i₂ j) hmem]
  have hrest : ∑ j ∈ (inst.availableJobs i₂).erase j₀, transferSchedule e j₀ i₁ i₂ δ i₂ j =
      ∑ j ∈ (inst.availableJobs i₂).erase j₀, e i₂ j :=
    Finset.sum_congr rfl fun j hj ↦ by simp [transferSchedule, (Finset.mem_erase.1 hj).1]
  have hv : transferSchedule e j₀ i₁ i₂ δ i₂ j₀ = e i₂ j₀ + δ := by
    simp [transferSchedule, hne.symm]
  rw [hv, hrest]
  ring

private lemma aggLoad_transferSchedule_other {M J : Type*} [Fintype J]
    {inst : ChargingInstance M J} (e : M → J → ℝ) {j₀ : J} {i₁ i₂ i : M}
    (h1 : i ≠ i₁) (h2 : i ≠ i₂) (δ : ℝ) :
    inst.aggLoad (transferSchedule e j₀ i₁ i₂ δ) i = inst.aggLoad e i := by
  classical
  rw [inst.aggLoad_apply, inst.aggLoad_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hj : j = j₀
  · subst hj; simp [transferSchedule, h1, h2]
  · simp [transferSchedule, hj]

variable {M J : Type*} [Fintype M] [Fintype J]

private lemma shiftedFlatnessObj_line_expansion (b s d : M → ℝ) (t : ℝ) :
    shiftedFlatnessObj b (s + t • d) =
      shiftedFlatnessObj b s + (2 * t) * (∑ i : M, (s i + b i) * d i) +
        t ^ 2 * flatnessObj d := by
  simp only [shiftedFlatnessObj_apply, flatnessObj_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have h1 : ∑ i : M, (s i + t * d i + b i) ^ 2 =
      ∑ i : M, ((s i + b i) ^ 2 + (2 * t) * ((s i + b i) * d i) + t ^ 2 * d i ^ 2) :=
    Finset.sum_congr rfl fun i _ ↦ by ring
  rw [h1, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]

/-- **First-order variational optimality characterization**: on any convex schedule set `S`
(`feasibleSet`, `tightSet`, or `capFeasibleSet`), a schedule `e ∈ S` minimizes
`shiftedFlatnessObj b ∘ inst.aggLoad` on `S` if and only if
`0 ≤ ∑ i, (inst.aggLoad e i + b i) * (inst.aggLoad e' i - inst.aggLoad e i)` for all `e' ∈ S`. -/
theorem isMinOn_shiftedFlatnessObj_convex_iff {inst : ChargingInstance M J}
    {S : Set (M → J → ℝ)} (hconv : Convex ℝ S) (b : M → ℝ) {e : M → J → ℝ} (he : e ∈ S) :
    IsMinOn (fun e' ↦ shiftedFlatnessObj b (inst.aggLoad e')) S e ↔
      ∀ e' ∈ S, 0 ≤ ∑ i : M, (inst.aggLoad e i + b i) * (inst.aggLoad e' i - inst.aggLoad e i) := by
  constructor
  · intro hmin e' he'
    set s := inst.aggLoad e
    set d := inst.aggLoad e' - s
    set g := ∑ i : M, (s i + b i) * d i
    have hg_def : g = ∑ i : M, (s i + b i) * (inst.aggLoad e' i - s i) := rfl
    rw [← hg_def]
    by_contra hneg
    push Not at hneg
    set q := flatnessObj d
    have hstep : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → 0 ≤ (2 * t) * g + t ^ 2 * q := by
      intro t ht0 ht1
      have hcomb : (1 - t) • e + t • e' ∈ S := hconv he he' (sub_nonneg.2 ht1) ht0 (by ring)
      have hload : inst.aggLoad ((1 - t) • e + t • e') = s + t • d := by
        ext i
        rw [inst.aggLoad_add, inst.aggLoad_smul, inst.aggLoad_smul]
        simp [s, d]
        ring
      have hle : shiftedFlatnessObj b s ≤
          shiftedFlatnessObj b (inst.aggLoad ((1 - t) • e + t • e')) := hmin hcomb
      rw [hload, shiftedFlatnessObj_line_expansion] at hle
      linarith
    by_cases hq : q ≤ 0
    · have h1 := hstep 1 zero_le_one le_rfl
      linarith
    · push Not at hq
      let t₀ := min 1 (-g / q)
      have ht₀_pos : 0 < t₀ := lt_min zero_lt_one (div_pos (neg_pos.2 hneg) hq)
      have ht₀_le1 : t₀ ≤ 1 := min_le_left _ _
      have ht₀_leq : t₀ ≤ -g / q := min_le_right _ _
      have hmul_q : t₀ * q ≤ -g := (le_div_iff₀ hq).1 ht₀_leq
      have hbound := hstep t₀ ht₀_pos.le ht₀_le1
      nlinarith
  · intro hvar e' he'
    set s := inst.aggLoad e
    set d := inst.aggLoad e' - s
    have hsum : inst.aggLoad e' = s + (1 : ℝ) • d := by
      ext i; simp [s, d]
    change shiftedFlatnessObj b s ≤ shiftedFlatnessObj b (inst.aggLoad e')
    rw [hsum, shiftedFlatnessObj_line_expansion]
    have hg : 0 ≤ ∑ i : M, (s i + b i) * d i := hvar e' he'
    have hq : 0 ≤ flatnessObj d := flatnessObj_nonneg d
    linarith

/-- **Pairwise valley-filling condition for `shiftedFlatnessObj`**: if `e ∈ inst.tightSet`
minimizes `shiftedFlatnessObj b ∘ inst.aggLoad` over `inst.tightSet`, then whenever job `j` is
available in both `i₁` and `i₂`, charges positively in `i₁` (`0 < e i₁ j`), and has spare rate
capacity in `i₂` (`e i₂ j < inst.maxRate j`), the total load at `i₁` cannot exceed that at `i₂`:
`inst.aggLoad e i₁ + b i₁ ≤ inst.aggLoad e i₂ + b i₂`. -/
theorem valley_filling_of_isMinOn_shiftedFlatnessObj {inst : ChargingInstance M J}
    {b : M → ℝ} {e : M → J → ℝ} (ht : inst.IsTightSchedule e)
    (hmin : IsMinOn (fun e' ↦ shiftedFlatnessObj b (inst.aggLoad e')) inst.tightSet e)
    {j : J} {i₁ i₂ : M} (hi₁ : inst.avail i₁ j) (hi₂ : inst.avail i₂ j)
    (hpos : 0 < e i₁ j) (hcap : e i₂ j < inst.maxRate j) :
    inst.aggLoad e i₁ + b i₁ ≤ inst.aggLoad e i₂ + b i₂ := by
  classical
  by_cases hne : i₁ = i₂
  · subst hne; exact le_rfl
  · have hne' : i₁ ≠ i₂ := hne
    let δ := min (e i₁ j) (inst.maxRate j - e i₂ j)
    have hδ_pos : 0 < δ := lt_min hpos (sub_pos.2 hcap)
    have he'_mem : transferSchedule e j i₁ i₂ δ ∈ inst.tightSet :=
      transferSchedule_mem_tightSet ht hne' hi₁ hi₂ hδ_pos.le (min_le_left _ _)
        (by linarith [min_le_right (e i₁ j) (inst.maxRate j - e i₂ j)])
    have hvar := (isMinOn_shiftedFlatnessObj_convex_iff (convex_tightSet inst) b ht).1
      hmin (transferSchedule e j i₁ i₂ δ) he'_mem
    have hmem₁ : i₁ ∈ (Finset.univ : Finset M) := Finset.mem_univ i₁
    have hmem₂ : i₂ ∈ (Finset.univ : Finset M).erase i₁ :=
      Finset.mem_erase.2 ⟨hne'.symm, Finset.mem_univ i₂⟩
    rw [← Finset.add_sum_erase _ _ hmem₁, ← Finset.add_sum_erase _ _ hmem₂] at hvar
    have hrest : ∑ x ∈ ((Finset.univ : Finset M).erase i₁).erase i₂,
        (inst.aggLoad e x + b x) *
          (inst.aggLoad (transferSchedule e j i₁ i₂ δ) x - inst.aggLoad e x) = 0 := by
      refine Finset.sum_eq_zero fun x hx ↦ ?_
      have hx₂ : x ≠ i₂ := (Finset.mem_erase.1 hx).1
      have hx₁ : x ≠ i₁ := (Finset.mem_erase.1 (Finset.mem_erase.1 hx).2).1
      rw [aggLoad_transferSchedule_other e hx₁ hx₂, sub_self, mul_zero]
    rw [aggLoad_transferSchedule_first e hi₁, aggLoad_transferSchedule_second e hne' hi₂,
      hrest, add_zero] at hvar
    have hprod : 0 ≤ δ * ((inst.aggLoad e i₂ + b i₂) - (inst.aggLoad e i₁ + b i₁)) := by linarith
    nlinarith

/-- Specialization of `valley_filling_of_isMinOn_shiftedFlatnessObj` to pure flatness (`b = 0`):
under any flatness-optimal tight schedule, no job can shift positive energy from a higher-load
interval `i₁` to an unsaturated lower-load interval `i₂`. -/
theorem valley_filling_of_isMinOn_flatnessObj {inst : ChargingInstance M J}
    {e : M → J → ℝ} (ht : inst.IsTightSchedule e)
    (hmin : IsMinOn (fun e' ↦ flatnessObj (inst.aggLoad e')) inst.tightSet e)
    {j : J} {i₁ i₂ : M} (hi₁ : inst.avail i₁ j) (hi₂ : inst.avail i₂ j)
    (hpos : 0 < e i₁ j) (hcap : e i₂ j < inst.maxRate j) :
    inst.aggLoad e i₁ ≤ inst.aggLoad e i₂ := by
  have hmin0 : IsMinOn (fun e' ↦ shiftedFlatnessObj 0 (inst.aggLoad e')) inst.tightSet e := by
    simpa using hmin
  have hvf := valley_filling_of_isMinOn_shiftedFlatnessObj ht hmin0 hi₁ hi₂ hpos hcap
  simpa using hvf

/-- Specialization of `valley_filling_of_isMinOn_shiftedFlatnessObj` to the weighted objective
(`0 < wF`), showing that weighted-optimal schedules balance aggregated load plus scaled emission
factors:
`aggLoad e i₁ + (wC / (2 * wF)) * co2 i₁ ≤ aggLoad e i₂ + (wC / (2 * wF)) * co2 i₂`. -/
theorem valley_filling_of_isMinOn_weightedObj {inst : ChargingInstance M J}
    {wC wF : ℝ} (hwF : 0 < wF) {co2 : M → ℝ} {e : M → J → ℝ} (ht : inst.IsTightSchedule e)
    (hmin : IsMinOn (fun e' ↦ weightedObj wC wF co2 (inst.aggLoad e')) inst.tightSet e)
    {j : J} {i₁ i₂ : M} (hi₁ : inst.avail i₁ j) (hi₂ : inst.avail i₂ j)
    (hpos : 0 < e i₁ j) (hcap : e i₂ j < inst.maxRate j) :
    inst.aggLoad e i₁ + (wC / (2 * wF)) * co2 i₁ ≤
      inst.aggLoad e i₂ + (wC / (2 * wF)) * co2 i₂ := by
  have hminS := (isMinOn_weightedObj_iff_shiftedFlatnessObj inst.aggLoad hwF co2).1 hmin
  simpa [weightedBaseload_apply] using
    valley_filling_of_isMinOn_shiftedFlatnessObj ht hminS hi₁ hi₂ hpos hcap

end ValleyFilling

/-! ### Shared-grid baseload coordination and flexibility bounds -/

section BaseloadFlexibility

variable {M J : Type*} [Fintype M] [Fintype J]

/-- Worst-case uncoordinated peak benchmark `unitPeakPower s + unitPeakPower b` always upper-bounds
the actual combined site peak `unitPeakPower (s + b)`. -/
theorem worstCaseCombinedPeak_ge_actual [Nonempty M] (s b : M → ℝ) :
    unitPeakPower (s + b) ≤ unitPeakPower s + unitPeakPower b :=
  unitPeakPower_add_le s b

/-- Coordinated baseload flattening (`e_coord` minimizing `shiftedFlatnessObj b` on `S`) achieves
no greater combined sum-of-squares than uncoordinated bus-only flattening (`e_uncoord` minimizing
`flatnessObj` on `S`). -/
theorem shiftedFlatnessObj_coord_le_uncoord {inst : ChargingInstance M J}
    {S : Set (M → J → ℝ)} {b : M → ℝ} {e_coord e_uncoord : M → J → ℝ}
    (huncoord : e_uncoord ∈ S)
    (hmin_coord : IsMinOn (fun e ↦ shiftedFlatnessObj b (inst.aggLoad e)) S e_coord) :
    shiftedFlatnessObj b (inst.aggLoad e_coord) ≤
      shiftedFlatnessObj b (inst.aggLoad e_uncoord) :=
  hmin_coord huncoord

/-- Any tight schedule `e ∈ inst.tightSet` achieving a constant combined site load
`inst.aggLoad e + b` across all intervals simultaneously minimizes both `shiftedFlatnessObj b`
and `unitPeakPower (inst.aggLoad · + b)` over `inst.tightSet`. -/
theorem isMinOn_of_aggLoad_add_baseload_const [Nonempty M] {inst : ChargingInstance M J}
    {b : M → ℝ} {e : M → J → ℝ} (ht : inst.IsTightSchedule e) {c : ℝ}
    (hconst : ∀ i : M, inst.aggLoad e i + b i = c) :
    IsMinOn (fun e' ↦ shiftedFlatnessObj b (inst.aggLoad e')) inst.tightSet e ∧
    IsMinOn (fun e' ↦ unitPeakPower (inst.aggLoad e' + b)) inst.tightSet e := by
  have hsum_eq : ∀ e' ∈ inst.tightSet,
      ∑ i : M, (inst.aggLoad e' i + b i) = ∑ i : M, (inst.aggLoad e i + b i) := by
    intro e' he'
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
      inst.sum_aggLoad_eq_sum_availableIntervals e', inst.sum_aggLoad_eq_sum_availableIntervals e]
    have hjobs : ∑ j : J, ∑ i ∈ inst.availableIntervals j, e' i j =
        ∑ j : J, ∑ i ∈ inst.availableIntervals j, e i j :=
      Finset.sum_congr rfl fun j _ ↦ (he'.sum_eq_energyReq j).trans (ht.sum_eq_energyReq j).symm
    rw [hjobs]
  have hsum_c : ∑ i : M, (inst.aggLoad e i + b i) = (Fintype.card M : ℝ) * c := by
    calc
      ∑ i : M, (inst.aggLoad e i + b i) = ∑ _i : M, c :=
        Finset.sum_congr rfl fun i _ ↦ hconst i
      _ = (Fintype.card M : ℝ) * c := by simp
  have hflat_e : shiftedFlatnessObj b (inst.aggLoad e) = (Fintype.card M : ℝ) * c ^ 2 := by
    calc
      shiftedFlatnessObj b (inst.aggLoad e) = ∑ i : M, (inst.aggLoad e i + b i) ^ 2 := rfl
      _ = ∑ _i : M, c ^ 2 := Finset.sum_congr rfl fun i _ ↦ by rw [hconst i]
      _ = (Fintype.card M : ℝ) * c ^ 2 := by simp
  have hpeak_e : unitPeakPower (inst.aggLoad e + b) = c := by
    apply le_antisymm
    · rw [unitPeakPower_le_iff]
      intro i
      exact (hconst i).le
    · obtain ⟨i₀⟩ := ‹Nonempty M›
      have hi₀ : (inst.aggLoad e + b) i₀ = c := hconst i₀
      exact hi₀.symm.trans_le (le_unitPeakPower (inst.aggLoad e + b) i₀)
  refine ⟨?_, ?_⟩
  · intro e' he'
    change shiftedFlatnessObj b (inst.aggLoad e) ≤ shiftedFlatnessObj b (inst.aggLoad e')
    have hcs := sq_sum_le_card_mul_flatnessObj (inst.aggLoad e' + b)
    have htot : ∑ i : M, (inst.aggLoad e' + b) i = (Fintype.card M : ℝ) * c :=
      (hsum_eq e' he').trans hsum_c
    rw [htot] at hcs
    have hcard_pos : (0 : ℝ) < Fintype.card M := Nat.cast_pos.2 Fintype.card_pos
    rw [hflat_e]
    change (Fintype.card M : ℝ) * c ^ 2 ≤ flatnessObj (inst.aggLoad e' + b)
    nlinarith
  · intro e' he'
    change unitPeakPower (inst.aggLoad e + b) ≤ unitPeakPower (inst.aggLoad e' + b)
    have hle := sum_le_card_mul_unitPeakPower (inst.aggLoad e' + b)
    have htot : ∑ i : M, (inst.aggLoad e' + b) i = (Fintype.card M : ℝ) * c :=
      (hsum_eq e' he').trans hsum_c
    rw [htot] at hle
    rw [hpeak_e]
    have hcard_pos : (0 : ℝ) < Fintype.card M := Nat.cast_pos.2 Fintype.card_pos
    nlinarith

/-- Concrete 2-bus job profile on 2 unit intervals (`[0, 1]` and `[1, 2]`), each requiring `180`
kWh with charger rate limit `200` kW (available across both intervals). -/
def flexJobs : Fin 2 → ChargingJob
  | _ => ⟨0, 2, 180, 200⟩

/-- Concrete 2-interval, 2-bus `ChargingInstance` for shared-grid baseload coordination. -/
def flexInstance : ChargingInstance (Fin 2) (Fin 2) :=
  ChargingInstance.ofWindows (fun i : Fin 2 ↦ unitWindow i.1) flexJobs

/-- Fluctuating neighboring baseload `(400, 40)` kW across the 2 unit intervals (`40`–`400` kW
high-fluctuation baseload range). -/
def flexBaseload : Fin 2 → ℝ
  | 0 => 400
  | 1 => 40

/-- Uncoordinated bus-only flatness-minimizing schedule: each bus charges `90` kW in both
intervals (`aggLoad = (180, 180)`, bus peak `180` kW, combined peak `580` kW). -/
def flexUncoordSched : Fin 2 → Fin 2 → ℝ
  | _, _ => 90

/-- Coordinated baseload-aware schedule: each bus charges `0` kW during the `400` kW baseload peak
and `180` kW during the `40` kW baseload valley (`aggLoad = (0, 360)`, combined profile
`(400, 400)` kW, reducing combined peak from `580` kW to `400` kW). -/
def flexCoordSched : Fin 2 → Fin 2 → ℝ
  | 0, _ => 0
  | 1, _ => 180

private lemma flex_avail (i j : Fin 2) : flexInstance.avail i j := by
  fin_cases i <;> fin_cases j <;> simp [flexInstance, flexJobs] <;> norm_num

private lemma flex_availableIntervals_eq (j : Fin 2) :
    flexInstance.availableIntervals j = Finset.univ := by
  ext i; simp [flex_avail]

private lemma flex_availableJobs_eq (i : Fin 2) :
    flexInstance.availableJobs i = Finset.univ := by
  ext j; simp [flex_avail]

/-- **Shared-grid baseload flexibility witness**: `flexUncoordSched` minimizes pure bus flatness
`flatnessObj` on `flexInstance.tightSet` (bus peak `180` kW + baseload peak `400` kW = `580` kW
combined peak), whereas `flexCoordSched` minimizes both `shiftedFlatnessObj flexBaseload` and
combined peak `unitPeakPower (aggLoad · + flexBaseload)` on `flexInstance.tightSet`, strictly
reducing the combined site peak from `580` kW to `400` kW. -/
theorem baseloadFlexibilityWitness :
    flexInstance.IsTightSchedule flexUncoordSched ∧
    flexInstance.IsTightSchedule flexCoordSched ∧
    IsMinOn (fun e ↦ flatnessObj (flexInstance.aggLoad e))
      flexInstance.tightSet flexUncoordSched ∧
    IsMinOn (fun e ↦ shiftedFlatnessObj flexBaseload (flexInstance.aggLoad e))
      flexInstance.tightSet flexCoordSched ∧
    IsMinOn (fun e ↦ unitPeakPower (flexInstance.aggLoad e + flexBaseload))
      flexInstance.tightSet flexCoordSched ∧
    unitPeakPower (flexInstance.aggLoad flexCoordSched + flexBaseload) = 400 ∧
    unitPeakPower (flexInstance.aggLoad flexUncoordSched + flexBaseload) = 580 ∧
    unitPeakPower (flexInstance.aggLoad flexUncoordSched) + unitPeakPower flexBaseload = 580 ∧
    unitPeakPower (flexInstance.aggLoad flexCoordSched + flexBaseload) <
      unitPeakPower (flexInstance.aggLoad flexUncoordSched) + unitPeakPower flexBaseload ∧
    shiftedFlatnessObj flexBaseload (flexInstance.aggLoad flexCoordSched) <
      shiftedFlatnessObj flexBaseload (flexInstance.aggLoad flexUncoordSched) := by
  have ht_un : flexInstance.IsTightSchedule flexUncoordSched := by
    have hsum : ∀ j, ∑ i ∈ flexInstance.availableIntervals j, flexUncoordSched i j =
        flexInstance.energyReq j := fun j ↦ by
      rw [flex_availableIntervals_eq, Fin.sum_univ_two]
      fin_cases j <;> simp [flexInstance, flexJobs, flexUncoordSched] <;> norm_num
    refine ⟨⟨fun _ _ h ↦ False.elim (h (flex_avail _ _)), fun j ↦ (hsum j).ge, ?_, ?_⟩, hsum⟩
    · intro j i _; fin_cases i <;> fin_cases j <;> simp [flexUncoordSched]
    · intro j i _; fin_cases i <;> fin_cases j <;>
        simp [flexInstance, flexJobs, flexUncoordSched] <;> norm_num
  have ht_co : flexInstance.IsTightSchedule flexCoordSched := by
    have hsum : ∀ j, ∑ i ∈ flexInstance.availableIntervals j, flexCoordSched i j =
        flexInstance.energyReq j := fun j ↦ by
      rw [flex_availableIntervals_eq, Fin.sum_univ_two]
      fin_cases j <;> simp [flexInstance, flexJobs, flexCoordSched]
    refine ⟨⟨fun _ _ h ↦ False.elim (h (flex_avail _ _)), fun j ↦ (hsum j).ge, ?_, ?_⟩, hsum⟩
    · intro j i _; fin_cases i <;> fin_cases j <;> simp [flexCoordSched]
    · intro j i _; fin_cases i <;> fin_cases j <;>
        simp [flexInstance, flexJobs, flexCoordSched] <;> norm_num
  have hun_const : ∀ i : Fin 2, flexInstance.aggLoad flexUncoordSched i + (0 : Fin 2 → ℝ) i =
      180 := by
    intro i
    fin_cases i <;>
      simp [ChargingInstance.aggLoad_apply, flex_availableJobs_eq, flexUncoordSched] <;> norm_num
  have hco_const : ∀ i : Fin 2, flexInstance.aggLoad flexCoordSched i + flexBaseload i = 400 := by
    intro i
    fin_cases i
    · simp [ChargingInstance.aggLoad_apply, flex_availableJobs_eq, flexCoordSched, flexBaseload]
    · simp [ChargingInstance.aggLoad_apply, flex_availableJobs_eq, flexCoordSched, flexBaseload]
      norm_num
  have hmin_un0 := (isMinOn_of_aggLoad_add_baseload_const ht_un hun_const).1
  have hmin_un : IsMinOn (fun e ↦ flatnessObj (flexInstance.aggLoad e))
      flexInstance.tightSet flexUncoordSched := by
    simpa using hmin_un0
  obtain ⟨hmin_co_flat, hmin_co_peak⟩ := isMinOn_of_aggLoad_add_baseload_const ht_co hco_const
  have hpk_co : unitPeakPower (flexInstance.aggLoad flexCoordSched + flexBaseload) = 400 := by
    apply le_antisymm
    · rw [unitPeakPower_le_iff]; intro i; exact (hco_const i).le
    · have h0 : (flexInstance.aggLoad flexCoordSched + flexBaseload) (0 : Fin 2) = 400 :=
        hco_const 0
      exact h0.symm.trans_le
        (le_unitPeakPower (flexInstance.aggLoad flexCoordSched + flexBaseload) (0 : Fin 2))
  have hun_vals : (flexInstance.aggLoad flexUncoordSched + flexBaseload) 0 = 580 ∧
      (flexInstance.aggLoad flexUncoordSched + flexBaseload) 1 = 220 := by
    refine ⟨?_, ?_⟩ <;>
      simp [ChargingInstance.aggLoad_apply, flex_availableJobs_eq, flexUncoordSched,
        flexBaseload] <;> norm_num
  have hpk_un_comb :
      unitPeakPower (flexInstance.aggLoad flexUncoordSched + flexBaseload) = 580 := by
    apply le_antisymm
    · rw [unitPeakPower_le_iff]
      intro i
      fin_cases i
      · exact hun_vals.1.le
      · change (flexInstance.aggLoad flexUncoordSched + flexBaseload) 1 ≤ 580
        linarith [hun_vals.2]
    · exact hun_vals.1.symm.trans_le
        (le_unitPeakPower (flexInstance.aggLoad flexUncoordSched + flexBaseload) (0 : Fin 2))
  have hpk_bus : unitPeakPower (flexInstance.aggLoad flexUncoordSched) = 180 := by
    apply le_antisymm
    · rw [unitPeakPower_le_iff]; intro i
      have h := hun_const i; simp at h; exact h.le
    · have h := hun_const 0; simp at h
      exact h.symm.trans_le (le_unitPeakPower (flexInstance.aggLoad flexUncoordSched) (0 : Fin 2))
  have hpk_base : unitPeakPower flexBaseload = 400 := by
    apply le_antisymm
    · rw [unitPeakPower_le_iff]
      intro i
      fin_cases i
      · simp [flexBaseload]
      · simp [flexBaseload]; norm_num
    · have h0 : flexBaseload (0 : Fin 2) = 400 := rfl
      exact h0.symm.trans_le (le_unitPeakPower flexBaseload (0 : Fin 2))
  have hsf_co : shiftedFlatnessObj flexBaseload (flexInstance.aggLoad flexCoordSched) = 320000 := by
    rw [shiftedFlatnessObj_apply, flatnessObj_apply, Fin.sum_univ_two, hco_const 0, hco_const 1]
    norm_num
  have hsf_un :
      shiftedFlatnessObj flexBaseload (flexInstance.aggLoad flexUncoordSched) = 384800 := by
    rw [shiftedFlatnessObj_apply, flatnessObj_apply, Fin.sum_univ_two]
    change ((flexInstance.aggLoad flexUncoordSched + flexBaseload) 0) ^ 2 +
      ((flexInstance.aggLoad flexUncoordSched + flexBaseload) 1) ^ 2 = 384800
    rw [hun_vals.1, hun_vals.2]; norm_num
  refine ⟨ht_un, ht_co, hmin_un, hmin_co_flat, hmin_co_peak, hpk_co, hpk_un_comb, ?_, ?_, ?_⟩
  · linarith
  · linarith
  · linarith

end BaseloadFlexibility

end Papers.arxiv_2504_06078

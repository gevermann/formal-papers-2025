module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Leoni Winschermann, Leander C. van der Bijl, Marco E. T. Gerards, and Johann Hurink,
"Carbon, Cost and Capacity: Multi-objective Charging of Electric Buses", arXiv:2504.06078 (v1,
submitted 2025-04-08), https://arxiv.org/abs/2504.06078. Original paper copyright (c) 2025 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical models, equivalences, and properties translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Optimization.Multiobjective.Basic
public import Mathlib.Analysis.Convex.Basic
public import Papers.arxiv_2504_06078.FlowReduction

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.Compact

/-!
# Multi-Objective Scalarization, Baseload Auxiliary Jobs, and Pareto Trade-offs

Completing-the-square reduction from the weighted multi-objective $W(s, w_c, w_f) = w_c C(s) +
w_f F(s)$ to shifted sum-of-squares profile flattening, exact baseload auxiliary-job augmentation
on `ChargingInstance M (J ⊕ M)`, Pareto efficiency of positive-weight and pure-flattening
minimizers via `PaperLib.Optimization.Multiobjective.Basic`, unique aggregated load profiles by
strict convexity, and weight-ratio trade-off monotonicity (`arXiv:2504.06078v1`).

## Main declarations

- **Completing-the-square equivalence (`\label{eq:weightedobjectiveDiscretized}`,
  `\label{eq:objectiveMinCostTransformed}`)**:
  `weightedBaseload`, `weightedObj_eq_shiftedFlatnessObj`,
  `isMinOn_weightedObj_iff_shiftedFlatnessObj`, `exists_isMinOn_weightedObj_feasibleSet`,
  `exists_isMinOn_flatnessObj_feasibleSet`.
- **Auxiliary baseload jobs (`\label{sec:method:obj:weighted}`)**:
  `ChargingInstance.withBaseloadJobs`, `extendWithBaseload`, `dropBaseload`,
  `tightBaseloadEquiv`, `aggLoad_extendWithBaseload`,
  `flatnessObj_extendWithBaseload_eq_shiftedFlatnessObj`,
  `isMinOn_weightedObj_tightSet_iff_withBaseloadJobs`,
  `isMinOn_weightedObj_feasibleSet_iff_withBaseloadJobs`.
- **Pareto efficiency, profile uniqueness, and trade-offs (`\label{sec:method:obj:flat}`,
  `\label{sec:method:obj:weighted}`, `\label{fig:results_costs_metrics}`)**:
  `biObjective`, `weightedObj_eq_multiobjective`, `convex_feasibleSet`, `convex_tightSet`,
  `convex_capFeasibleSet`, `aggLoad_eq_of_isMinOn_weightedObj`,
  `isEfficient_of_isMinOn_weightedObj_pos`, `isEfficient_of_isMinOn_flatnessObj`,
  `isWeaklyEfficient_of_isMinOn_co2Cost`, `tradeoff_mono_of_isMinOn_weightedObj`,
  `co2Cost_le_and_flatnessObj_le_of_endpoints`.
- **Multi-objective trade-off witness**: `tradeoffJobs`, `tradeoffInstance`, `tradeoffCo2`,
  `tradeoffCarbonSched`, `tradeoffFlatSched`, `tradeoffWeightedSched`,
  `tradeoffWitness_strict_conflict_and_compromise`.

## Source correspondence

Corresponds to `main.tex` (Sections 2.A.2, 2.A.3, and 3.A):
- `\label{sec:method:obj:flat}`, `\label{eq:flatobjectiveDiscretized}`:
  `exists_isMinOn_flatnessObj_feasibleSet`, `isEfficient_of_isMinOn_flatnessObj`.
- `\label{sec:method:obj:weighted}`, `\label{eq:weightedobjectiveDiscretized}`,
  `\label{eq:objectiveMinCostTransformed}`: `weightedBaseload`,
  `weightedObj_eq_shiftedFlatnessObj`, `isMinOn_weightedObj_iff_shiftedFlatnessObj`,
  `ChargingInstance.withBaseloadJobs`, `tightBaseloadEquiv`,
  `isMinOn_weightedObj_feasibleSet_iff_withBaseloadJobs`,
  `isEfficient_of_isMinOn_weightedObj_pos`.
- `\label{fig:results_costs_metrics}`: `tradeoff_mono_of_isMinOn_weightedObj`,
  `co2Cost_le_and_flatnessObj_le_of_endpoints`,
  `tradeoffWitness_strict_conflict_and_compromise`.
-/

@[expose] public section

namespace Papers.arxiv_2504_06078

/-! ### Completing-the-square identity and weighted objective equivalence -/

section CompletingTheSquare

section

variable {M : Type*}

/-- The synthetic baseload profile $\beta(i) = \frac{w_c}{2 w_f} \mathrm{CO}_2(i)$ derived by
completing the square in the weighted objective. -/
noncomputable def weightedBaseload (wC wF : ℝ) (co2 : M → ℝ) (i : M) : ℝ :=
  (wC / (2 * wF)) * co2 i

theorem weightedBaseload_def (wC wF : ℝ) (co2 : M → ℝ) :
    weightedBaseload wC wF co2 = fun i ↦ (wC / (2 * wF)) * co2 i := rfl

@[simp, grind =] theorem weightedBaseload_apply (wC wF : ℝ) (co2 : M → ℝ) (i : M) :
    weightedBaseload wC wF co2 i = (wC / (2 * wF)) * co2 i := rfl

/-- Nonnegativity of `weightedBaseload` when `0 ≤ wC`, `0 ≤ wF`, and `0 ≤ co2`. -/
theorem weightedBaseload_nonneg {wC wF : ℝ} {co2 : M → ℝ}
    (hwC : 0 ≤ wC) (hwF : 0 ≤ wF) (hco2 : ∀ i, 0 ≤ co2 i) (i : M) :
    0 ≤ weightedBaseload wC wF co2 i :=
  mul_nonneg (div_nonneg hwC (mul_nonneg zero_le_two hwF)) (hco2 i)

end

variable {M J : Type*} [Fintype M]

/-- Exact completing-the-square identity for `wF ≠ 0`:
$W(s, w_c, w_f) = w_f \sum_i (s(i) + \frac{w_c}{2 w_f}\mathrm{CO}_2(i))^2 -
\frac{w_c^2}{4 w_f} \sum_i \mathrm{CO}_2(i)^2$. -/
theorem weightedObj_eq_shiftedFlatnessObj {wC wF : ℝ} (hwF : wF ≠ 0) (co2 s : M → ℝ) :
    weightedObj wC wF co2 s =
      wF * shiftedFlatnessObj (weightedBaseload wC wF co2) s -
        (wC ^ 2 / (4 * wF)) * flatnessObj co2 := by
  have hterm : ∀ i : M,
      wC * (s i * co2 i) + wF * s i ^ 2 =
        wF * (s i + (wC / (2 * wF)) * co2 i) ^ 2 - (wC ^ 2 / (4 * wF)) * co2 i ^ 2 := by
    intro i
    field_simp [hwF]
    ring
  rw [weightedObj_apply, co2Cost_apply, flatnessObj_apply, shiftedFlatnessObj_apply,
    flatnessObj_apply, flatnessObj_apply, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ hterm i

/-- For `0 < wF`, minimizing `weightedObj wC wF co2 ∘ g` on any set `S` is equivalent to
minimizing `shiftedFlatnessObj (weightedBaseload wC wF co2) ∘ g` on `S`. -/
theorem isMinOn_weightedObj_iff_shiftedFlatnessObj {U : Type*} {S : Set U} (g : U → M → ℝ)
    {wC wF : ℝ} (hwF : 0 < wF) (co2 : M → ℝ) {u : U} :
    IsMinOn (fun x ↦ weightedObj wC wF co2 (g x)) S u ↔
      IsMinOn (fun x ↦ shiftedFlatnessObj (weightedBaseload wC wF co2) (g x)) S u := by
  simp only [isMinOn_iff, weightedObj_eq_shiftedFlatnessObj hwF.ne']
  refine forall_congr' fun x ↦ imp_congr_right fun _ ↦ ?_
  rw [sub_le_sub_iff_right, mul_le_mul_iff_right₀ hwF]

/-- Under `energyReq ≥ 0`, `wC, wF ≥ 0`, and `co2 ≥ 0`, a schedule minimizes `weightedObj` over
`inst.feasibleSet` iff it minimizes `weightedObj` over `inst.tightSet`. -/
theorem isMinOn_weightedObj_feasibleSet_iff_tightSet [Fintype J] {inst : ChargingInstance M J}
    {wC wF : ℝ} {co2 : M → ℝ} {e : M → J → ℝ}
    (hreq : ∀ j, 0 ≤ inst.energyReq j) (hwC : 0 ≤ wC) (hwF : 0 ≤ wF) (hco2 : ∀ i, 0 ≤ co2 i) :
    IsMinOn (fun e' ↦ weightedObj wC wF co2 (inst.aggLoad e')) inst.feasibleSet e ↔
      IsMinOn (fun e' ↦ weightedObj wC wF co2 (inst.aggLoad e')) inst.tightSet e := by
  refine ⟨fun h ↦ h.of_subset inst.tightSet_subset_feasibleSet, fun h e' he' ↦ ?_⟩
  exact (h (tightenSchedule_isTightSchedule hreq he')).trans
    (weightedObj_tightenSchedule_le hreq hwC hwF hco2 he')

/-- Under `energyReq ≥ 0`, a schedule minimizes `flatnessObj` over `inst.feasibleSet` iff it
minimizes `flatnessObj` over `inst.tightSet`. -/
theorem isMinOn_flatnessObj_feasibleSet_iff_tightSet [Fintype J] {inst : ChargingInstance M J}
    {e : M → J → ℝ} (hreq : ∀ j, 0 ≤ inst.energyReq j) :
    IsMinOn (fun e' ↦ flatnessObj (inst.aggLoad e')) inst.feasibleSet e ↔
      IsMinOn (fun e' ↦ flatnessObj (inst.aggLoad e')) inst.tightSet e := by
  refine ⟨fun h ↦ h.of_subset inst.tightSet_subset_feasibleSet, fun h e' he' ↦ ?_⟩
  exact (h (tightenSchedule_isTightSchedule hreq he')).trans
    (flatnessObj_tightenSchedule_le hreq he')

/-- Existence of a tight optimal schedule minimizing `weightedObj` on `inst.feasibleSet` whenever
`inst.feasibleSet.Nonempty` and `energyReq, wC, wF, co2 ≥ 0`. -/
theorem exists_isMinOn_weightedObj_feasibleSet [Fintype J] {inst : ChargingInstance M J}
    {wC wF : ℝ} {co2 : M → ℝ} (hreq : ∀ j, 0 ≤ inst.energyReq j)
    (hwC : 0 ≤ wC) (hwF : 0 ≤ wF) (hco2 : ∀ i, 0 ≤ co2 i) (hne : inst.feasibleSet.Nonempty) :
    ∃ e ∈ inst.tightSet,
      IsMinOn (fun e' ↦ weightedObj wC wF co2 (inst.aggLoad e')) inst.feasibleSet e := by
  have htne := (tightSet_nonempty_iff_feasibleSet_nonempty hreq).2 hne
  obtain ⟨e, he, hmin⟩ := (isCompact_tightSet inst).exists_isMinOn htne
    (continuous_weightedObj_aggLoad inst wC wF co2).continuousOn
  exact ⟨e, he, (isMinOn_weightedObj_feasibleSet_iff_tightSet hreq hwC hwF hco2).2 hmin⟩

/-- Existence of a tight optimal schedule minimizing `flatnessObj` on `inst.feasibleSet` whenever
`inst.feasibleSet.Nonempty` and `energyReq ≥ 0`. -/
theorem exists_isMinOn_flatnessObj_feasibleSet [Fintype J] {inst : ChargingInstance M J}
    (hreq : ∀ j, 0 ≤ inst.energyReq j) (hne : inst.feasibleSet.Nonempty) :
    ∃ e ∈ inst.tightSet,
      IsMinOn (fun e' ↦ flatnessObj (inst.aggLoad e')) inst.feasibleSet e := by
  have htne := (tightSet_nonempty_iff_feasibleSet_nonempty hreq).2 hne
  obtain ⟨e, he, hmin⟩ := (isCompact_tightSet inst).exists_isMinOn htne
    (continuous_flatnessObj_aggLoad inst).continuousOn
  exact ⟨e, he, (isMinOn_flatnessObj_feasibleSet_iff_tightSet hreq).2 hmin⟩

end CompletingTheSquare

/-! ### Auxiliary baseload jobs reduction -/

section BaseloadJobs

variable {M J : Type*}

/-- Augment `inst : ChargingInstance M J` with one single-interval auxiliary baseload job
`Sum.inr k` for each interval `k : M`, available solely in interval `k` with both energy
requirement and maximum rate equal to `b k`. -/
def ChargingInstance.withBaseloadJobs (inst : ChargingInstance M J) (b : M → ℝ) :
    ChargingInstance M (J ⊕ M) where
  avail i
    | .inl j => inst.avail i j
    | .inr k => i = k
  energyReq
    | .inl j => inst.energyReq j
    | .inr k => b k
  maxRate
    | .inl j => inst.maxRate j
    | .inr k => b k

section

variable (inst : ChargingInstance M J) (b : M → ℝ)

@[simp, grind =] theorem ChargingInstance.withBaseloadJobs_avail_inl (i : M) (j : J) :
    (inst.withBaseloadJobs b).avail i (.inl j) ↔ inst.avail i j := Iff.rfl

@[simp, grind =] theorem ChargingInstance.withBaseloadJobs_avail_inr (i k : M) :
    (inst.withBaseloadJobs b).avail i (.inr k) ↔ i = k := Iff.rfl

@[simp, grind =] theorem ChargingInstance.withBaseloadJobs_energyReq_inl (j : J) :
    (inst.withBaseloadJobs b).energyReq (.inl j) = inst.energyReq j := rfl

@[simp, grind =] theorem ChargingInstance.withBaseloadJobs_energyReq_inr (k : M) :
    (inst.withBaseloadJobs b).energyReq (.inr k) = b k := rfl

@[simp, grind =] theorem ChargingInstance.withBaseloadJobs_maxRate_inl (j : J) :
    (inst.withBaseloadJobs b).maxRate (.inl j) = inst.maxRate j := rfl

@[simp, grind =] theorem ChargingInstance.withBaseloadJobs_maxRate_inr (k : M) :
    (inst.withBaseloadJobs b).maxRate (.inr k) = b k := rfl

end

/-- Extend a schedule `e : M → J → ℝ` to `M → J ⊕ M → ℝ` by assigning `b i` to the diagonal
auxiliary baseload job `Sum.inr i` in interval `i` and `0` off the diagonal. -/
noncomputable def extendWithBaseload (b : M → ℝ) (e : M → J → ℝ) : M → J ⊕ M → ℝ := by
  classical
  exact fun i s ↦ match s with
    | .inl j => e i j
    | .inr k => if i = k then b i else 0

/-- Project a schedule `e' : M → J ⊕ M → ℝ` back onto the original bus jobs `J`. -/
def dropBaseload (e' : M → J ⊕ M → ℝ) : M → J → ℝ := fun i j ↦ e' i (.inl j)

@[simp, grind =] theorem dropBaseload_apply (e' : M → J ⊕ M → ℝ) (i : M) (j : J) :
    dropBaseload e' i j = e' i (.inl j) := rfl

@[simp, grind =] theorem extendWithBaseload_inl (b : M → ℝ) (e : M → J → ℝ) (i : M) (j : J) :
    extendWithBaseload b e i (.inl j) = e i j := rfl

@[simp, grind =] theorem extendWithBaseload_inr_self (b : M → ℝ) (e : M → J → ℝ) (i : M) :
    extendWithBaseload b e i (.inr i) = b i := by
  classical simp [extendWithBaseload]

@[simp, grind =] theorem extendWithBaseload_inr_of_ne (b : M → ℝ) (e : M → J → ℝ) {i k : M}
    (h : i ≠ k) : extendWithBaseload b e i (.inr k) = 0 := by
  classical simp [extendWithBaseload, h]

@[simp, grind =] theorem dropBaseload_extendWithBaseload (b : M → ℝ) (e : M → J → ℝ) :
    dropBaseload (extendWithBaseload b e) = e := rfl

variable [Fintype M]

private lemma availableIntervals_withBaseloadJobs_inl (inst : ChargingInstance M J) (b : M → ℝ)
    (j : J) :
    (inst.withBaseloadJobs b).availableIntervals (.inl j) = inst.availableIntervals j := by
  ext i
  simp

private lemma availableIntervals_withBaseloadJobs_inr
    (inst : ChargingInstance M J) (b : M → ℝ) (k : M) :
    (inst.withBaseloadJobs b).availableIntervals (.inr k) =
      by classical exact ({k} : Finset M) := by
  classical
  ext i
  simp

/-- Any feasible schedule `e'` of `inst.withBaseloadJobs b` is forced to schedule exactly `b i` on
auxiliary job `Sum.inr i` in interval `i` and `0` in all other intervals. -/
theorem feasible_withBaseloadJobs_inr_eq {inst : ChargingInstance M J} {b : M → ℝ}
    {e' : M → J ⊕ M → ℝ} (hf : (inst.withBaseloadJobs b).IsFeasible e') (i k : M) :
    e' i (.inr k) = by classical exact if i = k then b i else 0 := by
  classical
  split_ifs with hik
  · subst hik
    have hlow := hf.energyReq_le_sum (.inr i)
    rw [availableIntervals_withBaseloadJobs_inr, Finset.sum_singleton,
      ChargingInstance.withBaseloadJobs_energyReq_inr] at hlow
    have hhigh := hf.le_maxRate_of_avail (i := i) (j := .inr i) (by simp)
    rw [ChargingInstance.withBaseloadJobs_maxRate_inr] at hhigh
    exact le_antisymm hhigh hlow
  · exact hf.zero_of_not_avail (by simpa using hik)

/-- For `b ≥ 0`, `extendWithBaseload b e` is feasible for `inst.withBaseloadJobs b` iff `e` is
feasible for `inst`. -/
theorem isFeasible_extendWithBaseload_iff {inst : ChargingInstance M J} {b : M → ℝ}
    (hb : ∀ i, 0 ≤ b i) (e : M → J → ℝ) :
    (inst.withBaseloadJobs b).IsFeasible (extendWithBaseload b e) ↔ inst.IsFeasible e := by
  classical
  constructor
  · intro hf
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro i j hna
      simpa using hf.zero_of_not_avail (i := i) (j := .inl j) (by simpa using hna)
    · intro j
      have h := hf.energyReq_le_sum (.inl j)
      rwa [availableIntervals_withBaseloadJobs_inl] at h
    · intro j i hi
      exact hf.nonneg_of_avail (i := i) (j := .inl j)
        (by simpa using inst.mem_availableIntervals_iff.1 hi)
    · intro j i hi
      exact hf.le_maxRate_of_avail (i := i) (j := .inl j)
        (by simpa using inst.mem_availableIntervals_iff.1 hi)
  · intro hf
    refine ⟨?_, ?_, ?_, ?_⟩
    · rintro i (j | k) hna
      · exact hf.zero_of_not_avail (by simpa using hna)
      · exact extendWithBaseload_inr_of_ne b e (by simpa using hna)
    · rintro (j | k)
      · rw [availableIntervals_withBaseloadJobs_inl]
        exact hf.energyReq_le_sum j
      · rw [availableIntervals_withBaseloadJobs_inr, Finset.sum_singleton]
        simp
    · rintro (j | k) i hi
      · rw [availableIntervals_withBaseloadJobs_inl] at hi
        exact hf.nonneg_of_avail (inst.mem_availableIntervals_iff.1 hi)
      · rw [availableIntervals_withBaseloadJobs_inr, Finset.mem_singleton] at hi
        subst hi
        simpa using hb i
    · rintro (j | k) i hi
      · rw [availableIntervals_withBaseloadJobs_inl] at hi
        exact hf.le_maxRate_of_avail (inst.mem_availableIntervals_iff.1 hi)
      · rw [availableIntervals_withBaseloadJobs_inr, Finset.mem_singleton] at hi
        subst hi
        simp

/-- Projecting a feasible schedule of `inst.withBaseloadJobs b` via `dropBaseload` yields a
feasible schedule of `inst`, and `extendWithBaseload b` recovers the original schedule. -/
theorem extendWithBaseload_dropBaseload_eq {inst : ChargingInstance M J} {b : M → ℝ}
    {e' : M → J ⊕ M → ℝ} (hf : (inst.withBaseloadJobs b).IsFeasible e') :
    extendWithBaseload b (dropBaseload e') = e' := by
  ext i s
  rcases s with j | k
  · rfl
  · classical
    rw [feasible_withBaseloadJobs_inr_eq hf i k]
    by_cases hik : i = k <;> simp [hik]

/-- Projecting a feasible schedule of `inst.withBaseloadJobs b` gives a feasible schedule of
`inst`. -/
theorem isFeasible_dropBaseload {inst : ChargingInstance M J} {b : M → ℝ}
    {e' : M → J ⊕ M → ℝ} (hf : (inst.withBaseloadJobs b).IsFeasible e') :
    inst.IsFeasible (dropBaseload e') := by
  have hb : ∀ i, 0 ≤ b i := by
    intro i
    have h0 := hf.nonneg_of_avail (i := i) (j := .inr i) (by simp)
    rw [feasible_withBaseloadJobs_inr_eq hf i i] at h0
    simpa using h0
  rw [← extendWithBaseload_dropBaseload_eq hf] at hf
  exact (isFeasible_extendWithBaseload_iff hb _).1 hf

/-- Bijection between feasible schedules of `inst` and feasible schedules of
`inst.withBaseloadJobs b` under `b ≥ 0`. -/
noncomputable def feasibleBaseloadEquiv (inst : ChargingInstance M J) {b : M → ℝ}
    (hb : ∀ i, 0 ≤ b i) :
    {e : M → J → ℝ // inst.IsFeasible e} ≃
      {e' : M → J ⊕ M → ℝ // (inst.withBaseloadJobs b).IsFeasible e'} where
  toFun e := ⟨extendWithBaseload b e.1, (isFeasible_extendWithBaseload_iff hb e.1).2 e.2⟩
  invFun e' := ⟨dropBaseload e'.1, isFeasible_dropBaseload e'.2⟩
  left_inv e := Subtype.ext (dropBaseload_extendWithBaseload b e.1)
  right_inv e' := Subtype.ext (extendWithBaseload_dropBaseload_eq e'.2)

@[simp, grind =] theorem feasibleBaseloadEquiv_apply (inst : ChargingInstance M J) {b : M → ℝ}
    (hb : ∀ i, 0 ≤ b i) (e : {e : M → J → ℝ // inst.IsFeasible e}) :
    (feasibleBaseloadEquiv inst hb e).1 = extendWithBaseload b e.1 := rfl

@[simp, grind =] theorem feasibleBaseloadEquiv_symm_apply (inst : ChargingInstance M J) {b : M → ℝ}
    (hb : ∀ i, 0 ≤ b i)
    (e' : {e' : M → J ⊕ M → ℝ // (inst.withBaseloadJobs b).IsFeasible e'}) :
    ((feasibleBaseloadEquiv inst hb).symm e').1 = dropBaseload e'.1 := rfl

/-- Bijection between tight schedules of `inst` and tight schedules of `inst.withBaseloadJobs b`
under `b ≥ 0`. -/
noncomputable def tightBaseloadEquiv (inst : ChargingInstance M J) {b : M → ℝ}
    (hb : ∀ i, 0 ≤ b i) :
    {e : M → J → ℝ // inst.IsTightSchedule e} ≃
      {e' : M → J ⊕ M → ℝ // (inst.withBaseloadJobs b).IsTightSchedule e'} where
  toFun e := ⟨extendWithBaseload b e.1,
    ⟨(isFeasible_extendWithBaseload_iff hb e.1).2 e.2.isFeasible, by
      classical
      rintro (j | k)
      · rw [availableIntervals_withBaseloadJobs_inl]
        exact e.2.sum_eq_energyReq j
      · rw [availableIntervals_withBaseloadJobs_inr, Finset.sum_singleton]
        simp⟩⟩
  invFun e' := ⟨dropBaseload e'.1,
    ⟨isFeasible_dropBaseload e'.2.isFeasible, fun j ↦ by
      have h := e'.2.sum_eq_energyReq (.inl j)
      rwa [availableIntervals_withBaseloadJobs_inl] at h⟩⟩
  left_inv e := Subtype.ext (dropBaseload_extendWithBaseload b e.1)
  right_inv e' := Subtype.ext (extendWithBaseload_dropBaseload_eq e'.2.isFeasible)

@[simp, grind =] theorem tightBaseloadEquiv_apply (inst : ChargingInstance M J) {b : M → ℝ}
    (hb : ∀ i, 0 ≤ b i) (e : {e : M → J → ℝ // inst.IsTightSchedule e}) :
    (tightBaseloadEquiv inst hb e).1 = extendWithBaseload b e.1 := rfl

@[simp, grind =] theorem tightBaseloadEquiv_symm_apply (inst : ChargingInstance M J) {b : M → ℝ}
    (hb : ∀ i, 0 ≤ b i)
    (e' : {e' : M → J ⊕ M → ℝ // (inst.withBaseloadJobs b).IsTightSchedule e'}) :
    ((tightBaseloadEquiv inst hb).symm e').1 = dropBaseload e'.1 := rfl

/-- Aggregated load of `extendWithBaseload b e` on `inst.withBaseloadJobs b` shifts
`inst.aggLoad e` by `b`. -/
@[simp, grind =] theorem aggLoad_extendWithBaseload [Fintype J] (inst : ChargingInstance M J)
    (b : M → ℝ) (e : M → J → ℝ) (i : M) :
    (inst.withBaseloadJobs b).aggLoad (extendWithBaseload b e) i = inst.aggLoad e i + b i := by
  classical
  rw [ChargingInstance.aggLoad_apply, ChargingInstance.availableJobs_def, Finset.sum_filter,
    Fintype.sum_sum_type]
  have hleft :
      (∑ j : J, if (inst.withBaseloadJobs b).avail i (.inl j) then
        extendWithBaseload b e i (.inl j) else 0) = inst.aggLoad e i := by
    rw [ChargingInstance.aggLoad_apply, ChargingInstance.availableJobs_def, Finset.sum_filter]
    rfl
  have hright :
      (∑ k : M, if (inst.withBaseloadJobs b).avail i (.inr k) then
        extendWithBaseload b e i (.inr k) else 0) = b i := by
    rw [Fintype.sum_eq_single i]
    · simp
    · intro k hk
      simp [Ne.symm hk]
  rw [hleft, hright]

/-- Pure sum-of-squares `flatnessObj` on `inst.withBaseloadJobs b` coincides with
`shiftedFlatnessObj b` on `inst`. -/
@[grind =] theorem flatnessObj_extendWithBaseload_eq_shiftedFlatnessObj [Fintype J]
    (inst : ChargingInstance M J) (b : M → ℝ) (e : M → J → ℝ) :
    flatnessObj ((inst.withBaseloadJobs b).aggLoad (extendWithBaseload b e)) =
      shiftedFlatnessObj b (inst.aggLoad e) := by
  rw [shiftedFlatnessObj_apply]
  congr 1
  ext i
  exact aggLoad_extendWithBaseload inst b e i

/-- Auxiliary-job reduction on `tightSet`: for `0 ≤ wC`, `0 < wF`, and `0 ≤ co2`, `e` minimizes
`weightedObj wC wF co2` over `inst.tightSet` iff `extendWithBaseload (weightedBaseload wC wF co2) e`
minimizes `flatnessObj` over `(inst.withBaseloadJobs (weightedBaseload wC wF co2)).tightSet`. -/
theorem isMinOn_weightedObj_tightSet_iff_withBaseloadJobs [Fintype J]
    {inst : ChargingInstance M J} {wC wF : ℝ} {co2 : M → ℝ}
    (hwC : 0 ≤ wC) (hwF : 0 < wF) (hco2 : ∀ i, 0 ≤ co2 i) (e : M → J → ℝ) :
    IsMinOn (fun e' ↦ weightedObj wC wF co2 (inst.aggLoad e')) inst.tightSet e ↔
      IsMinOn (fun e'' ↦
          flatnessObj ((inst.withBaseloadJobs (weightedBaseload wC wF co2)).aggLoad e''))
        (inst.withBaseloadJobs (weightedBaseload wC wF co2)).tightSet
        (extendWithBaseload (weightedBaseload wC wF co2) e) := by
  have hb : ∀ i, 0 ≤ weightedBaseload wC wF co2 i := weightedBaseload_nonneg hwC hwF.le hco2
  rw [isMinOn_weightedObj_iff_shiftedFlatnessObj inst.aggLoad hwF co2, isMinOn_iff, isMinOn_iff]
  constructor
  · intro hmin e'' he''
    have hrec := extendWithBaseload_dropBaseload_eq he''.isFeasible
    have hdrop : dropBaseload e'' ∈ inst.tightSet :=
      ((tightBaseloadEquiv inst hb).symm ⟨e'', he''⟩).2
    rw [← hrec, flatnessObj_extendWithBaseload_eq_shiftedFlatnessObj,
      flatnessObj_extendWithBaseload_eq_shiftedFlatnessObj]
    exact hmin (dropBaseload e'') hdrop
  · intro hmin e' he'
    have hext : extendWithBaseload (weightedBaseload wC wF co2) e' ∈
        (inst.withBaseloadJobs (weightedBaseload wC wF co2)).tightSet :=
      (tightBaseloadEquiv inst hb ⟨e', he'⟩).2
    have hle := hmin (extendWithBaseload (weightedBaseload wC wF co2) e') hext
    rwa [flatnessObj_extendWithBaseload_eq_shiftedFlatnessObj,
      flatnessObj_extendWithBaseload_eq_shiftedFlatnessObj] at hle

/-- Auxiliary-job reduction on `feasibleSet`: for `0 ≤ wC`, `0 < wF`, and `0 ≤ co2`, `e` minimizes
`weightedObj wC wF co2` over `inst.feasibleSet` iff
`extendWithBaseload (weightedBaseload wC wF co2) e` minimizes `flatnessObj` over
`(inst.withBaseloadJobs (weightedBaseload wC wF co2)).feasibleSet`. -/
theorem isMinOn_weightedObj_feasibleSet_iff_withBaseloadJobs [Fintype J]
    {inst : ChargingInstance M J} {wC wF : ℝ} {co2 : M → ℝ}
    (hwC : 0 ≤ wC) (hwF : 0 < wF) (hco2 : ∀ i, 0 ≤ co2 i) (e : M → J → ℝ) :
    IsMinOn (fun e' ↦ weightedObj wC wF co2 (inst.aggLoad e')) inst.feasibleSet e ↔
      IsMinOn (fun e'' ↦
          flatnessObj ((inst.withBaseloadJobs (weightedBaseload wC wF co2)).aggLoad e''))
        (inst.withBaseloadJobs (weightedBaseload wC wF co2)).feasibleSet
        (extendWithBaseload (weightedBaseload wC wF co2) e) := by
  have hb : ∀ i, 0 ≤ weightedBaseload wC wF co2 i := weightedBaseload_nonneg hwC hwF.le hco2
  rw [isMinOn_weightedObj_iff_shiftedFlatnessObj inst.aggLoad hwF co2, isMinOn_iff, isMinOn_iff]
  constructor
  · intro hmin e'' he''
    have hrec := extendWithBaseload_dropBaseload_eq he''
    have hdrop : dropBaseload e'' ∈ inst.feasibleSet := isFeasible_dropBaseload he''
    rw [← hrec, flatnessObj_extendWithBaseload_eq_shiftedFlatnessObj,
      flatnessObj_extendWithBaseload_eq_shiftedFlatnessObj]
    exact hmin (dropBaseload e'') hdrop
  · intro hmin e' he'
    have hext : extendWithBaseload (weightedBaseload wC wF co2) e' ∈
        (inst.withBaseloadJobs (weightedBaseload wC wF co2)).feasibleSet :=
      (isFeasible_extendWithBaseload_iff hb e').2 he'
    have hle := hmin (extendWithBaseload (weightedBaseload wC wF co2) e') hext
    rwa [flatnessObj_extendWithBaseload_eq_shiftedFlatnessObj,
      flatnessObj_extendWithBaseload_eq_shiftedFlatnessObj] at hle

end BaseloadJobs

/-! ### Convexity, profile uniqueness, Pareto efficiency, and weight-ratio trade-offs -/

section ParetoAndTradeoffs

section ConvexSets

variable {M J : Type*} [Fintype M]

/-- Convexity of `inst.feasibleSet` over `ℝ`. -/
theorem convex_feasibleSet (inst : ChargingInstance M J) : Convex ℝ inst.feasibleSet := by
  intro e₁ he₁ e₂ he₂ a b ha hb hab
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i j hna
    simp [he₁.zero_of_not_avail hna, he₂.zero_of_not_avail hna]
  · intro j
    calc
      inst.energyReq j = (a + b) * inst.energyReq j := by rw [hab, one_mul]
      _ = a * inst.energyReq j + b * inst.energyReq j := add_mul a b _
      _ ≤ a * (∑ i ∈ inst.availableIntervals j, e₁ i j) +
            b * (∑ i ∈ inst.availableIntervals j, e₂ i j) :=
        add_le_add (mul_le_mul_of_nonneg_left (he₁.energyReq_le_sum j) ha)
          (mul_le_mul_of_nonneg_left (he₂.energyReq_le_sum j) hb)
      _ = ∑ i ∈ inst.availableIntervals j, (a • e₁ + b • e₂) i j := by
        simp [Finset.mul_sum, Finset.sum_add_distrib]
  · intro j i hi
    have hav := inst.mem_availableIntervals_iff.1 hi
    exact add_nonneg (mul_nonneg ha (he₁.nonneg_of_avail hav))
      (mul_nonneg hb (he₂.nonneg_of_avail hav))
  · intro j i hi
    have hav := inst.mem_availableIntervals_iff.1 hi
    calc
      a * e₁ i j + b * e₂ i j ≤ a * inst.maxRate j + b * inst.maxRate j :=
        add_le_add (mul_le_mul_of_nonneg_left (he₁.le_maxRate_of_avail hav) ha)
          (mul_le_mul_of_nonneg_left (he₂.le_maxRate_of_avail hav) hb)
      _ = (a + b) * inst.maxRate j := (add_mul a b _).symm
      _ = inst.maxRate j := by rw [hab, one_mul]

/-- Convexity of `inst.tightSet` over `ℝ`. -/
theorem convex_tightSet (inst : ChargingInstance M J) : Convex ℝ inst.tightSet := by
  intro e₁ he₁ e₂ he₂ a b ha hb hab
  refine ⟨convex_feasibleSet inst he₁.isFeasible he₂.isFeasible ha hb hab, fun j ↦ ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
    he₁.sum_eq_energyReq j, he₂.sum_eq_energyReq j]
  rw [← add_mul, hab, one_mul]

end ConvexSets

variable {M J : Type*} [Fintype M] [Fintype J]

/-- The two-criterion objective vector
`![co2Cost co2 (inst.aggLoad e), flatnessObj (inst.aggLoad e)]` mapping `e` to
`(C(s), F(s)) : Fin 2 → ℝ`. -/
noncomputable def biObjective (inst : ChargingInstance M J) (co2 : M → ℝ) (e : M → J → ℝ) :
    Fin 2 → ℝ :=
  ![co2Cost co2 (inst.aggLoad e), flatnessObj (inst.aggLoad e)]

@[simp, grind =] theorem biObjective_zero (inst : ChargingInstance M J) (co2 : M → ℝ)
    (e : M → J → ℝ) :
    biObjective inst co2 e 0 = co2Cost co2 (inst.aggLoad e) := rfl

@[simp, grind =] theorem biObjective_one (inst : ChargingInstance M J) (co2 : M → ℝ)
    (e : M → J → ℝ) :
    biObjective inst co2 e 1 = flatnessObj (inst.aggLoad e) := rfl

/-- Bridge identifying `weightedObj wC wF co2 (inst.aggLoad e)` with
`Multiobjective.weightedObj ![wC, wF] (biObjective inst co2) e`. -/
theorem weightedObj_eq_multiobjective (inst : ChargingInstance M J) (wC wF : ℝ) (co2 : M → ℝ)
    (e : M → J → ℝ) :
    weightedObj wC wF co2 (inst.aggLoad e) =
      Multiobjective.weightedObj ![wC, wF] (biObjective inst co2) e := by
  rw [Multiobjective.weightedObj_fin_two]
  rfl

/-- Convexity of `inst.capFeasibleSet cap` over `ℝ`. -/
theorem convex_capFeasibleSet (inst : ChargingInstance M J) (cap : M → ℝ) :
    Convex ℝ (inst.capFeasibleSet cap) := by
  intro e₁ he₁ e₂ he₂ a b ha hb hab
  refine ⟨convex_feasibleSet inst he₁.isFeasible he₂.isFeasible ha hb hab, fun i ↦ ?_⟩
  rw [inst.aggLoad_add, inst.aggLoad_smul, inst.aggLoad_smul]
  calc
    a * inst.aggLoad e₁ i + b * inst.aggLoad e₂ i ≤ a * cap i + b * cap i :=
      add_le_add (mul_le_mul_of_nonneg_left (he₁.aggLoad_le i) ha)
        (mul_le_mul_of_nonneg_left (he₂.aggLoad_le i) hb)
    _ = (a + b) * cap i := (add_mul a b _).symm
    _ = cap i := by rw [hab, one_mul]

/-- Midpoint strict convexity identity for `flatnessObj`:
`flatnessObj ((1/2) • s₁ + (1/2) • s₂) + (1/4) * ∑ i, (s₁ i - s₂ i)^2 =
(1/2) * flatnessObj s₁ + (1/2) * flatnessObj s₂`. -/
theorem flatnessObj_midpoint_add_sq_diff (s₁ s₂ : M → ℝ) :
    flatnessObj ((1 / 2 : ℝ) • s₁ + (1 / 2 : ℝ) • s₂) +
        (1 / 4 : ℝ) * ∑ i : M, (s₁ i - s₂ i) ^ 2 =
      (1 / 2 : ℝ) * flatnessObj s₁ + (1 / 2 : ℝ) * flatnessObj s₂ := by
  rw [flatnessObj_apply, flatnessObj_apply, flatnessObj_apply, Finset.mul_sum, Finset.mul_sum,
    Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- On any convex schedule set `S`, if `0 < wF`, any two minimizers of `weightedObj wC wF co2`
induce the exact same aggregated power profile `inst.aggLoad e₁ = inst.aggLoad e₂`. -/
theorem aggLoad_eq_of_isMinOn_weightedObj {inst : ChargingInstance M J} {S : Set (M → J → ℝ)}
    (hconv : Convex ℝ S) {wC wF : ℝ} (hwF : 0 < wF) {co2 : M → ℝ} {e₁ e₂ : M → J → ℝ}
    (he₁ : e₁ ∈ S) (he₂ : e₂ ∈ S)
    (hmin₁ : IsMinOn (fun e ↦ weightedObj wC wF co2 (inst.aggLoad e)) S e₁)
    (hmin₂ : IsMinOn (fun e ↦ weightedObj wC wF co2 (inst.aggLoad e)) S e₂) :
    inst.aggLoad e₁ = inst.aggLoad e₂ := by
  let emid : M → J → ℝ := (1 / 2 : ℝ) • e₁ + (1 / 2 : ℝ) • e₂
  have hemid : emid ∈ S := hconv he₁ he₂ (by norm_num) (by norm_num) (by norm_num)
  have hle₁ : wC * co2Cost co2 (inst.aggLoad e₁) + wF * flatnessObj (inst.aggLoad e₁) ≤
      wC * co2Cost co2 (inst.aggLoad emid) + wF * flatnessObj (inst.aggLoad emid) := hmin₁ hemid
  have hle₂ : wC * co2Cost co2 (inst.aggLoad e₂) + wF * flatnessObj (inst.aggLoad e₂) ≤
      wC * co2Cost co2 (inst.aggLoad emid) + wF * flatnessObj (inst.aggLoad emid) := hmin₂ hemid
  have hagg : inst.aggLoad emid =
      (1 / 2 : ℝ) • inst.aggLoad e₁ + (1 / 2 : ℝ) • inst.aggLoad e₂ := by
    ext i
    simp [emid]
  have hco2_mid : co2Cost co2 (inst.aggLoad emid) =
      (1 / 2 : ℝ) * co2Cost co2 (inst.aggLoad e₁) +
        (1 / 2 : ℝ) * co2Cost co2 (inst.aggLoad e₂) := by
    rw [hagg, co2Cost_add, co2Cost_smul, co2Cost_smul]
  have hco2_wC : wC * co2Cost co2 (inst.aggLoad emid) =
      (1 / 2 : ℝ) * (wC * co2Cost co2 (inst.aggLoad e₁)) +
        (1 / 2 : ℝ) * (wC * co2Cost co2 (inst.aggLoad e₂)) := by
    rw [hco2_mid]; ring
  have hflat_mid := flatnessObj_midpoint_add_sq_diff (inst.aggLoad e₁) (inst.aggLoad e₂)
  rw [← hagg] at hflat_mid
  have hprod_nonpos :
      wF * ((1 / 4 : ℝ) * ∑ i : M, (inst.aggLoad e₁ i - inst.aggLoad e₂ i) ^ 2) ≤ 0 := by
    have hmul : wF * flatnessObj (inst.aggLoad emid) +
        wF * ((1 / 4 : ℝ) * ∑ i : M, (inst.aggLoad e₁ i - inst.aggLoad e₂ i) ^ 2) =
        (1 / 2 : ℝ) * (wF * flatnessObj (inst.aggLoad e₁)) +
          (1 / 2 : ℝ) * (wF * flatnessObj (inst.aggLoad e₂)) := by
      have h := congrArg (wF * ·) hflat_mid
      linarith
    linarith
  have hdiff_nonpos : ∑ i : M, (inst.aggLoad e₁ i - inst.aggLoad e₂ i) ^ 2 ≤ 0 := by
    nlinarith
  have hdiff_zero : ∑ i : M, (inst.aggLoad e₁ i - inst.aggLoad e₂ i) ^ 2 = 0 :=
    le_antisymm hdiff_nonpos (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)
  have hall := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ sq_nonneg _)).1 hdiff_zero
  ext i
  exact sub_eq_zero.1 (sq_eq_zero_iff.1 (hall i (Finset.mem_univ i)))

/-- Every minimizer of `weightedObj wC wF co2` with strictly positive weights `0 < wC` and
`0 < wF` is Pareto efficient for `(C(s), F(s))` on `S`. -/
theorem isEfficient_of_isMinOn_weightedObj_pos {inst : ChargingInstance M J}
    {S : Set (M → J → ℝ)} {wC wF : ℝ} (hwC : 0 < wC) (hwF : 0 < wF) {co2 : M → ℝ}
    {e : M → J → ℝ} (he : e ∈ S)
    (hmin : IsMinOn (fun e' ↦ weightedObj wC wF co2 (inst.aggLoad e')) S e) :
    Multiobjective.IsEfficient S (biObjective inst co2) e := by
  have hw : ∀ k : Fin 2, 0 < (![wC, wF] : Fin 2 → ℝ) k := by
    intro k; fin_cases k <;> assumption
  have hmin' : IsMinOn (Multiobjective.weightedObj ![wC, wF] (biObjective inst co2)) S e := by
    intro e' he'
    have hle : weightedObj wC wF co2 (inst.aggLoad e) ≤
        weightedObj wC wF co2 (inst.aggLoad e') := hmin he'
    rwa [weightedObj_eq_multiobjective, weightedObj_eq_multiobjective] at hle
  exact Multiobjective.isEfficient_of_isMinOn_weightedObj he hw hmin'

/-- On any convex schedule set `S` (such as `feasibleSet`, `tightSet`, or `capFeasibleSet`),
every minimizer of the pure sum-of-squares flatness objective `flatnessObj` is Pareto efficient
for `(C(s), F(s))` because its aggregated load profile is unique. -/
theorem isEfficient_of_isMinOn_flatnessObj {inst : ChargingInstance M J} {S : Set (M → J → ℝ)}
    (hconv : Convex ℝ S) (co2 : M → ℝ) {e : M → J → ℝ} (he : e ∈ S)
    (hmin : IsMinOn (fun e' ↦ flatnessObj (inst.aggLoad e')) S e) :
    Multiobjective.IsEfficient S (biObjective inst co2) e := by
  have hw : ∀ k : Fin 2, 0 ≤ (![(0 : ℝ), 1] : Fin 2 → ℝ) k := by
    intro k; fin_cases k <;> norm_num
  have hminW : IsMinOn (fun e' ↦ weightedObj 0 1 co2 (inst.aggLoad e')) S e := by
    intro e' he'
    simpa [weightedObj_apply] using hmin he'
  have hminM : IsMinOn (Multiobjective.weightedObj ![0, 1] (biObjective inst co2)) S e := by
    intro e' he'
    have hle : weightedObj 0 1 co2 (inst.aggLoad e) ≤
        weightedObj 0 1 co2 (inst.aggLoad e') := hminW he'
    rwa [weightedObj_eq_multiobjective, weightedObj_eq_multiobjective] at hle
  refine Multiobjective.isEfficient_of_isMinOn_weightedObj_of_obj_eq he hw hminM ?_
  intro u hu heq
  have hmin_u : IsMinOn (fun e' ↦ weightedObj 0 1 co2 (inst.aggLoad e')) S u := by
    intro v hv
    have heq' : weightedObj 0 1 co2 (inst.aggLoad u) = weightedObj 0 1 co2 (inst.aggLoad e) := by
      rwa [weightedObj_eq_multiobjective, weightedObj_eq_multiobjective]
    exact heq'.trans_le (hminW hv)
  have hload := aggLoad_eq_of_isMinOn_weightedObj hconv zero_lt_one hu he hmin_u hminW
  ext k
  fin_cases k <;> simp [hload]

/-- Every minimizer of pure $\mathrm{CO}_2$ emissions `co2Cost co2` is weakly Pareto efficient
for `(C(s), F(s))` on `S`. -/
theorem isWeaklyEfficient_of_isMinOn_co2Cost {inst : ChargingInstance M J}
    {S : Set (M → J → ℝ)} (co2 : M → ℝ) {e : M → J → ℝ} (he : e ∈ S)
    (hmin : IsMinOn (fun e' ↦ co2Cost co2 (inst.aggLoad e')) S e) :
    Multiobjective.IsWeaklyEfficient S (biObjective inst co2) e := by
  have hw : ∀ k : Fin 2, 0 ≤ (![(1 : ℝ), 0] : Fin 2 → ℝ) k := by
    intro k; fin_cases k <;> norm_num
  have hpos : ∃ k : Fin 2, 0 < (![(1 : ℝ), 0] : Fin 2 → ℝ) k := ⟨0, zero_lt_one⟩
  have hminM : IsMinOn (Multiobjective.weightedObj ![1, 0] (biObjective inst co2)) S e := by
    intro e' he'
    have hle : weightedObj 1 0 co2 (inst.aggLoad e) ≤
        weightedObj 1 0 co2 (inst.aggLoad e') := by
      simpa [weightedObj_apply] using hmin he'
    rwa [weightedObj_eq_multiobjective, weightedObj_eq_multiobjective] at hle
  exact Multiobjective.isWeaklyEfficient_of_isMinOn_weightedObj he hw hpos hminM

/-- **Weight-ratio trade-off monotonicity**: for fixed `0 < wC` and strictly increasing flatness
weight `0 ≤ wF₁ < wF₂`, corresponding minimizers `e₁` and `e₂` on `S` satisfy
`flatnessObj (aggLoad e₂) ≤ flatnessObj (aggLoad e₁)` and
`co2Cost co2 (aggLoad e₁) ≤ co2Cost co2 (aggLoad e₂)`. -/
theorem tradeoff_mono_of_isMinOn_weightedObj {inst : ChargingInstance M J} {S : Set (M → J → ℝ)}
    {wC wF₁ wF₂ : ℝ} (hwC : 0 < wC) (hwF₁ : 0 ≤ wF₁) (h12 : wF₁ < wF₂) {co2 : M → ℝ}
    {e₁ e₂ : M → J → ℝ} (he₁ : e₁ ∈ S) (he₂ : e₂ ∈ S)
    (hmin₁ : IsMinOn (fun e ↦ weightedObj wC wF₁ co2 (inst.aggLoad e)) S e₁)
    (hmin₂ : IsMinOn (fun e ↦ weightedObj wC wF₂ co2 (inst.aggLoad e)) S e₂) :
    flatnessObj (inst.aggLoad e₂) ≤ flatnessObj (inst.aggLoad e₁) ∧
      co2Cost co2 (inst.aggLoad e₁) ≤ co2Cost co2 (inst.aggLoad e₂) := by
  have hle₁ : weightedObj wC wF₁ co2 (inst.aggLoad e₁) ≤
      weightedObj wC wF₁ co2 (inst.aggLoad e₂) := hmin₁ he₂
  have hle₂ : weightedObj wC wF₂ co2 (inst.aggLoad e₂) ≤
      weightedObj wC wF₂ co2 (inst.aggLoad e₁) := hmin₂ he₁
  rw [weightedObj_apply, weightedObj_apply] at hle₁ hle₂
  have hsum : (wF₂ - wF₁) *
      (flatnessObj (inst.aggLoad e₂) - flatnessObj (inst.aggLoad e₁)) ≤ 0 := by linarith
  have hflat : flatnessObj (inst.aggLoad e₂) ≤ flatnessObj (inst.aggLoad e₁) := by
    have hpos : 0 < wF₂ - wF₁ := sub_pos.2 h12
    nlinarith
  have hco2 : co2Cost co2 (inst.aggLoad e₁) ≤ co2Cost co2 (inst.aggLoad e₂) := by
    have hmul : wC * (co2Cost co2 (inst.aggLoad e₁) - co2Cost co2 (inst.aggLoad e₂)) ≤
        wF₁ * (flatnessObj (inst.aggLoad e₂) - flatnessObj (inst.aggLoad e₁)) := by linarith
    have hrhs : wF₁ * (flatnessObj (inst.aggLoad e₂) - flatnessObj (inst.aggLoad e₁)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hwF₁ (sub_nonpos.2 hflat)
    nlinarith
  exact ⟨hflat, hco2⟩

/-- Any weighted minimizer `eW` (`0 < wC`, `0 < wF`) is sandwiched between any pure
$\mathrm{CO}_2$ minimizer `eC` and any pure flatness minimizer `eF`:
`C(eC) ≤ C(eW) ≤ C(eF)` and `F(eF) ≤ F(eW) ≤ F(eC)`. -/
theorem co2Cost_le_and_flatnessObj_le_of_endpoints {inst : ChargingInstance M J}
    {S : Set (M → J → ℝ)} {wC wF : ℝ} (hwC : 0 < wC) (hwF : 0 < wF) {co2 : M → ℝ}
    {eC eW eF : M → J → ℝ} (heC : eC ∈ S) (heW : eW ∈ S) (heF : eF ∈ S)
    (hminC : IsMinOn (fun e ↦ co2Cost co2 (inst.aggLoad e)) S eC)
    (hminW : IsMinOn (fun e ↦ weightedObj wC wF co2 (inst.aggLoad e)) S eW)
    (hminF : IsMinOn (fun e ↦ flatnessObj (inst.aggLoad e)) S eF) :
    co2Cost co2 (inst.aggLoad eC) ≤ co2Cost co2 (inst.aggLoad eW) ∧
      co2Cost co2 (inst.aggLoad eW) ≤ co2Cost co2 (inst.aggLoad eF) ∧
      flatnessObj (inst.aggLoad eF) ≤ flatnessObj (inst.aggLoad eW) ∧
      flatnessObj (inst.aggLoad eW) ≤ flatnessObj (inst.aggLoad eC) := by
  have hCW : co2Cost co2 (inst.aggLoad eC) ≤ co2Cost co2 (inst.aggLoad eW) := hminC heW
  have hFW : flatnessObj (inst.aggLoad eF) ≤ flatnessObj (inst.aggLoad eW) := hminF heW
  have hWC : weightedObj wC wF co2 (inst.aggLoad eW) ≤
      weightedObj wC wF co2 (inst.aggLoad eC) := hminW heC
  have hWF : weightedObj wC wF co2 (inst.aggLoad eW) ≤
      weightedObj wC wF co2 (inst.aggLoad eF) := hminW heF
  rw [weightedObj_apply, weightedObj_apply] at hWC hWF
  refine ⟨hCW, ?_, hFW, ?_⟩
  · nlinarith
  · nlinarith

end ParetoAndTradeoffs

/-! ### Multi-objective trade-off witness -/

section TradeoffWitness

/-- Two identical bus charging jobs available across both unit intervals `[0, 1]` and `[1, 2]`,
each requiring `10` kWh with charging rate limit `10` kW. -/
def tradeoffJobs : Fin 2 → ChargingJob
  | _ => ⟨0, 2, 10, 10⟩

/-- Concrete 2-interval, 2-bus `ChargingInstance` where every bus is available in both intervals. -/
def tradeoffInstance : ChargingInstance (Fin 2) (Fin 2) :=
  ChargingInstance.ofWindows (fun i : Fin 2 ↦ unitWindow i.1) tradeoffJobs

/-- Emission factors `(5, 1)` on the 2 intervals (high-carbon night vs. low-carbon midday). -/
def tradeoffCo2 : Fin 2 → ℝ
  | 0 => 5
  | 1 => 1

/-- Pure $\mathrm{CO}_2$-minimizing schedule: both buses charge all `10` kWh in low-carbon
interval `1` (`aggLoad = (0, 20)`, `C = 20`, `F = 400`). -/
def tradeoffCarbonSched : Fin 2 → Fin 2 → ℝ
  | 0, _ => 0
  | 1, _ => 10

/-- Pure flatness-minimizing schedule: both buses split charging evenly `(5, 5)` across intervals
(`aggLoad = (10, 10)`, `C = 60`, `F = 200`). -/
def tradeoffFlatSched : Fin 2 → Fin 2 → ℝ
  | _, _ => 5

/-- Weighted-optimal compromise schedule for `wC = 2`, `wF = 1`: each bus charges `4` kWh in
interval `0` and `6` kWh in interval `1` (`aggLoad = (8, 12)`, `C = 52`, `F = 208`). -/
def tradeoffWeightedSched : Fin 2 → Fin 2 → ℝ
  | 0, _ => 4
  | 1, _ => 6

private lemma tradeoff_avail (i j : Fin 2) : tradeoffInstance.avail i j := by
  fin_cases i <;> fin_cases j <;> simp [tradeoffInstance, tradeoffJobs] <;> norm_num

private lemma tradeoff_availableIntervals_eq (j : Fin 2) :
    tradeoffInstance.availableIntervals j = Finset.univ := by
  ext i
  simp [tradeoff_avail]

private lemma tradeoff_availableJobs_eq (i : Fin 2) :
    tradeoffInstance.availableJobs i = Finset.univ := by
  ext j
  simp [tradeoff_avail]

/-- Non-degenerate multi-objective trade-off witness: `tradeoffCarbonSched`,
`tradeoffWeightedSched`, and `tradeoffFlatSched` are all tight and Pareto efficient on
`tradeoffInstance.tightSet`, strictly ordered on both objectives
(`20 < 52 < 60` in $\mathrm{CO}_2$ emissions and `200 < 208 < 400` in flatness). -/
theorem tradeoffWitness_strict_conflict_and_compromise :
    tradeoffInstance.IsTightSchedule tradeoffCarbonSched ∧
    tradeoffInstance.IsTightSchedule tradeoffWeightedSched ∧
    tradeoffInstance.IsTightSchedule tradeoffFlatSched ∧
    co2Cost tradeoffCo2 (tradeoffInstance.aggLoad tradeoffCarbonSched) <
      co2Cost tradeoffCo2 (tradeoffInstance.aggLoad tradeoffWeightedSched) ∧
    co2Cost tradeoffCo2 (tradeoffInstance.aggLoad tradeoffWeightedSched) <
      co2Cost tradeoffCo2 (tradeoffInstance.aggLoad tradeoffFlatSched) ∧
    flatnessObj (tradeoffInstance.aggLoad tradeoffFlatSched) <
      flatnessObj (tradeoffInstance.aggLoad tradeoffWeightedSched) ∧
    flatnessObj (tradeoffInstance.aggLoad tradeoffWeightedSched) <
      flatnessObj (tradeoffInstance.aggLoad tradeoffCarbonSched) ∧
    Multiobjective.IsEfficient tradeoffInstance.tightSet
      (biObjective tradeoffInstance tradeoffCo2) tradeoffWeightedSched ∧
    Multiobjective.IsEfficient tradeoffInstance.tightSet
      (biObjective tradeoffInstance tradeoffCo2) tradeoffFlatSched := by
  have hC_tight : tradeoffInstance.IsTightSchedule tradeoffCarbonSched := by
    have hsum : ∀ j, ∑ i ∈ tradeoffInstance.availableIntervals j, tradeoffCarbonSched i j =
        tradeoffInstance.energyReq j := by
      intro j
      rw [tradeoff_availableIntervals_eq, Fin.sum_univ_two]
      fin_cases j <;> simp [tradeoffInstance, tradeoffJobs, tradeoffCarbonSched]
    refine ⟨⟨fun _ _ h ↦ False.elim (h (tradeoff_avail _ _)), fun j ↦ (hsum j).ge, ?_, ?_⟩, hsum⟩
    · intro j i _; fin_cases i <;> fin_cases j <;> simp [tradeoffCarbonSched]
    · intro j i _; fin_cases i <;> fin_cases j <;>
        simp [tradeoffInstance, tradeoffJobs, tradeoffCarbonSched]
  have hW_tight : tradeoffInstance.IsTightSchedule tradeoffWeightedSched := by
    have hsum : ∀ j, ∑ i ∈ tradeoffInstance.availableIntervals j, tradeoffWeightedSched i j =
        tradeoffInstance.energyReq j := by
      intro j
      rw [tradeoff_availableIntervals_eq, Fin.sum_univ_two]
      fin_cases j <;> simp [tradeoffInstance, tradeoffJobs, tradeoffWeightedSched] <;> norm_num
    refine ⟨⟨fun _ _ h ↦ False.elim (h (tradeoff_avail _ _)), fun j ↦ (hsum j).ge, ?_, ?_⟩, hsum⟩
    · intro j i _; fin_cases i <;> fin_cases j <;> simp [tradeoffWeightedSched]
    · intro j i _; fin_cases i <;> fin_cases j <;>
        simp [tradeoffInstance, tradeoffJobs, tradeoffWeightedSched] <;> norm_num
  have hF_tight : tradeoffInstance.IsTightSchedule tradeoffFlatSched := by
    have hsum : ∀ j, ∑ i ∈ tradeoffInstance.availableIntervals j, tradeoffFlatSched i j =
        tradeoffInstance.energyReq j := by
      intro j
      rw [tradeoff_availableIntervals_eq, Fin.sum_univ_two]
      fin_cases j <;> simp [tradeoffInstance, tradeoffJobs, tradeoffFlatSched] <;> norm_num
    refine ⟨⟨fun _ _ h ↦ False.elim (h (tradeoff_avail _ _)), fun j ↦ (hsum j).ge, ?_, ?_⟩, hsum⟩
    · intro j i _; fin_cases i <;> fin_cases j <;> simp [tradeoffFlatSched]
    · intro j i _; fin_cases i <;> fin_cases j <;>
        simp [tradeoffInstance, tradeoffJobs, tradeoffFlatSched] <;> norm_num
  have hC_val : co2Cost tradeoffCo2 (tradeoffInstance.aggLoad tradeoffCarbonSched) = 20 := by
    simp [co2Cost_apply, ChargingInstance.aggLoad_apply, tradeoff_availableJobs_eq,
      Fin.sum_univ_two, tradeoffCo2, tradeoffCarbonSched]
    norm_num
  have hW_co2 : co2Cost tradeoffCo2 (tradeoffInstance.aggLoad tradeoffWeightedSched) = 52 := by
    simp [co2Cost_apply, ChargingInstance.aggLoad_apply, tradeoff_availableJobs_eq,
      Fin.sum_univ_two, tradeoffCo2, tradeoffWeightedSched]
    norm_num
  have hF_co2 : co2Cost tradeoffCo2 (tradeoffInstance.aggLoad tradeoffFlatSched) = 60 := by
    simp [co2Cost_apply, ChargingInstance.aggLoad_apply, tradeoff_availableJobs_eq,
      Fin.sum_univ_two, tradeoffCo2, tradeoffFlatSched]
    norm_num
  have hF_flat : flatnessObj (tradeoffInstance.aggLoad tradeoffFlatSched) = 200 := by
    simp [flatnessObj_apply, ChargingInstance.aggLoad_apply, tradeoff_availableJobs_eq,
      tradeoffFlatSched]
    norm_num
  have hW_flat : flatnessObj (tradeoffInstance.aggLoad tradeoffWeightedSched) = 208 := by
    simp [flatnessObj_apply, ChargingInstance.aggLoad_apply, tradeoff_availableJobs_eq,
      Fin.sum_univ_two, tradeoffWeightedSched]
    norm_num
  have hC_flat : flatnessObj (tradeoffInstance.aggLoad tradeoffCarbonSched) = 400 := by
    simp [flatnessObj_apply, ChargingInstance.aggLoad_apply, tradeoff_availableJobs_eq,
      Fin.sum_univ_two, tradeoffCarbonSched]
    norm_num
  have hreq0 : tradeoffInstance.energyReq 0 = 10 := rfl
  have hreq1 : tradeoffInstance.energyReq 1 = 10 := rfl
  have hsum_tight : ∀ e ∈ tradeoffInstance.tightSet,
      tradeoffInstance.aggLoad e 0 + tradeoffInstance.aggLoad e 1 = 20 := by
    intro e he
    have htot := tradeoffInstance.sum_aggLoad_eq_sum_availableIntervals e
    rw [Fin.sum_univ_two, Fin.sum_univ_two, he.sum_eq_energyReq 0, he.sum_eq_energyReq 1,
      hreq0, hreq1] at htot
    linarith
  have hminW : IsMinOn (fun e ↦ weightedObj 2 1 tradeoffCo2 (tradeoffInstance.aggLoad e))
      tradeoffInstance.tightSet tradeoffWeightedSched := by
    intro e he
    have hs := hsum_tight e he
    set s0 := tradeoffInstance.aggLoad e 0
    have hs1 : tradeoffInstance.aggLoad e 1 = 20 - s0 := by linarith
    change weightedObj 2 1 tradeoffCo2 (tradeoffInstance.aggLoad tradeoffWeightedSched) ≤
      weightedObj 2 1 tradeoffCo2 (tradeoffInstance.aggLoad e)
    rw [weightedObj_apply, hW_co2, hW_flat, weightedObj_apply, co2Cost_apply, flatnessObj_apply,
      Fin.sum_univ_two, Fin.sum_univ_two]
    dsimp [tradeoffCo2]
    change 2 * 52 + 1 * 208 ≤
      2 * (s0 * 5 + tradeoffInstance.aggLoad e 1 * 1) +
        1 * (s0 ^ 2 + tradeoffInstance.aggLoad e 1 ^ 2)
    rw [hs1]
    have hsq : 2 * (s0 * 5 + (20 - s0) * 1) + 1 * (s0 ^ 2 + (20 - s0) ^ 2) -
        (2 * 52 + 1 * 208) = 2 * (s0 - 8) ^ 2 := by ring
    linarith [sq_nonneg (s0 - 8)]
  have hminF : IsMinOn (fun e ↦ flatnessObj (tradeoffInstance.aggLoad e))
      tradeoffInstance.tightSet tradeoffFlatSched := by
    intro e he
    have hs := hsum_tight e he
    set s0 := tradeoffInstance.aggLoad e 0
    have hs1 : tradeoffInstance.aggLoad e 1 = 20 - s0 := by linarith
    change flatnessObj (tradeoffInstance.aggLoad tradeoffFlatSched) ≤
      flatnessObj (tradeoffInstance.aggLoad e)
    rw [hF_flat, flatnessObj_apply, Fin.sum_univ_two]
    change 200 ≤ s0 ^ 2 + tradeoffInstance.aggLoad e 1 ^ 2
    rw [hs1]
    have hsq : s0 ^ 2 + (20 - s0) ^ 2 - 200 = 2 * (s0 - 10) ^ 2 := by ring
    linarith [sq_nonneg (s0 - 10)]
  refine ⟨hC_tight, hW_tight, hF_tight, ?_, ?_, ?_, ?_,
    isEfficient_of_isMinOn_weightedObj_pos zero_lt_two zero_lt_one hW_tight hminW,
    isEfficient_of_isMinOn_flatnessObj (convex_tightSet tradeoffInstance) tradeoffCo2
      hF_tight hminF⟩
  · rw [hC_val, hW_co2]; norm_num
  · rw [hW_co2, hF_co2]; norm_num
  · rw [hF_flat, hW_flat]; norm_num
  · rw [hW_flat, hC_flat]; norm_num

end TradeoffWitness

end Papers.arxiv_2504_06078

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davod Hosseini, Borzou Rostami, Mojtaba
   Araghi, "Service Time Window Design in Last-Mile Delivery", arXiv:2508.01032,
   https://arxiv.org/abs/2508.01032. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_01032.FullyKnown
public import Papers.arxiv_2508_01032.Network
public import Papers.arxiv_2508_01032.SampleApprox

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Order.Interval.Finset.Nat

/-!
# Waiting Policy Extension and Multi-Vehicle Cutset Generalization

Formalizes Extension 2 ("Waiting before Time Windows' Lower Bounds", Section 3.3,
`FullyKnown.tex:179-234`) and the multi-vehicle capacitated routing remark (Section 4,
`Integrated.tex:28-39`) of "Service Time Window Design in Last-Mile Delivery"
(`arXiv:2508.01032`):
1. Recursive service start times (`recStartTime`, `recStartBranch`, `recStartTime_eq_sup`,
   `recStartTime_mono_left`, `sum_stepArcTime_le_recStartTime`) and the route-flow bridge
   (`cycleArcTimes`, `sum_cycleArcTimes_eq_arrivalTime`, `arrivalTime_le_recStartTime`).
2. Expected waiting cost and convexity (`waitingWindowCost`, `waitingTotalCost`,
   `integrable_recStartTime`, `convexOn_recStartTime`, `convexOn_waitingTotalCost`).
3. Linearized waiting SAA LP equivalence (`IsWaitingSAAPrimalFeasible`, `waitingSAAPrimalObj`,
   `waitingSAACost`, `waitingSAAPrimal_equiv_waitingSAACost`) and Proposition 2 disruption
   (`waiting_breaks_tardiness_quantile`).
4. Multi-vehicle capacitated VRP cutset generalization (`IsMultiVehicleRouteFlow`,
   `cutset_ge_one_of_isRouteFlow`, `IsRouteFlow.toIsMultiVehicleRouteFlow`).
5. Concrete 2-customer, 2-sample waiting LP witness (`waiting_saa_witness`).

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2508_01032

open Finset MeasureTheory ProbabilityTheory Set

/-! ### Section 1: Recursive Service Start Times, Unrolling, and Route Flow Bridge -/

section RecursiveStartTimes

/-- Stop lower bound at index `r` (`0` at depot `r = 0` or out of range, `l ⟨r - 1, _⟩` else). -/
@[expose] def stopLower {m : ℕ} (l : Fin m → ℝ) (r : ℕ) : ℝ :=
  if h : 0 < r ∧ r ≤ m then l ⟨r - 1, by omega⟩ else 0
lemma stopLower_def {m : ℕ} (l : Fin m → ℝ) (r : ℕ) :
    stopLower l r = if h : 0 < r ∧ r ≤ m then l ⟨r - 1, by omega⟩ else 0 := rfl
@[simp] theorem stopLower_zero {m : ℕ} (l : Fin m → ℝ) : stopLower l 0 = 0 := by
  simp [stopLower_def]
@[simp] theorem stopLower_succ_of_lt {m : ℕ} (l : Fin m → ℝ) {r : ℕ} (hr : r < m) :
    stopLower l (r + 1) = l ⟨r, hr⟩ := by
  have h : 0 < r + 1 ∧ r + 1 ≤ m := by omega
  simp [stopLower_def, h]

/-- Step travel time at index `j` (`arcTimes ⟨j, _⟩` for `j < m`, `0` otherwise). -/
@[expose] def stepArcTime {m : ℕ} (arcTimes : Fin m → ℝ) (j : ℕ) : ℝ :=
  if h : j < m then arcTimes ⟨j, h⟩ else 0
lemma stepArcTime_def {m : ℕ} (arcTimes : Fin m → ℝ) (j : ℕ) :
    stepArcTime arcTimes j = if h : j < m then arcTimes ⟨j, h⟩ else 0 := rfl
@[simp] theorem stepArcTime_of_lt {m : ℕ} (arcTimes : Fin m → ℝ) {j : ℕ} (hj : j < m) :
    stepArcTime arcTimes j = arcTimes ⟨j, hj⟩ := by
  simp [stepArcTime_def, hj]

/-- Candidate service start time at step `k` restarting from `stopLower l r` at stop `r`. -/
@[expose] def recStartBranch {m : ℕ} (arcTimes l : Fin m → ℝ) (k r : ℕ) : ℝ :=
  stopLower l r + ∑ j ∈ Finset.Ico r k, stepArcTime arcTimes j
lemma recStartBranch_def {m : ℕ} (arcTimes l : Fin m → ℝ) (k r : ℕ) :
    recStartBranch arcTimes l k r =
      stopLower l r + ∑ j ∈ Finset.Ico r k, stepArcTime arcTimes j := rfl
@[simp] theorem recStartBranch_self {m : ℕ} (arcTimes l : Fin m → ℝ) (k : ℕ) :
    recStartBranch arcTimes l k k = stopLower l k := by
  simp [recStartBranch_def]

/-- Recursive actual service start time `T^k` at step `k` (`0` at depot `k = 0`). -/
@[expose] def recStartTime {m : ℕ} (arcTimes l : Fin m → ℝ) : ℕ → ℝ
  | 0 => 0
  | k + 1 =>
    if hk : k < m then max (recStartTime arcTimes l k + arcTimes ⟨k, hk⟩) (l ⟨k, hk⟩)
    else recStartTime arcTimes l k
@[simp] theorem recStartTime_zero {m : ℕ} (arcTimes l : Fin m → ℝ) :
    recStartTime arcTimes l 0 = 0 := rfl
@[simp] theorem recStartTime_succ_of_lt {m : ℕ} (arcTimes l : Fin m → ℝ) {k : ℕ} (hk : k < m) :
    recStartTime arcTimes l (k + 1) =
      max (recStartTime arcTimes l k + arcTimes ⟨k, hk⟩) (l ⟨k, hk⟩) := by
  simp [recStartTime, hk]
@[simp] theorem recStartTime_succ_of_le {m : ℕ} (arcTimes l : Fin m → ℝ) {k : ℕ} (hk : m ≤ k) :
    recStartTime arcTimes l (k + 1) = recStartTime arcTimes l k := by
  simp [recStartTime, not_lt.mpr hk]

private lemma sup'_add_const {α : Type*} {s : Finset α} (hs : s.Nonempty) (f : α → ℝ) (c : ℝ) :
    s.sup' hs f + c = s.sup' hs (fun r ↦ f r + c) :=
  le_antisymm
    (add_le_of_le_sub_right (Finset.sup'_le hs _ fun r hr ↦
      le_sub_right_of_add_le (Finset.le_sup' (fun r ↦ f r + c) hr)))
    (Finset.sup'_le hs _ fun r hr ↦ by linarith [Finset.le_sup' f hr])

/-- Unrolling identity (`eq:recursive_2`): for `k ≤ m`, `recStartTime` equals the supremum of
`recStartBranch arcTimes l k r` over `r ∈ Finset.range (k + 1)`. -/
theorem recStartTime_eq_sup {m : ℕ} (arcTimes l : Fin m → ℝ) {k : ℕ} (hk : k ≤ m) :
    recStartTime arcTimes l k =
      Finset.sup' (Finset.range (k + 1)) ⟨0, by simp⟩ (recStartBranch arcTimes l k) := by
  induction k with
  | zero =>
    have hrange : Finset.range 1 = {0} := rfl
    simp [hrange]
  | succ k ih =>
    have hk_lt : k < m := hk
    rw [recStartTime_succ_of_lt arcTimes l hk_lt, ih hk_lt.le, sup'_add_const ⟨0, by simp⟩]
    have hpt : ∀ r ∈ Finset.range (k + 1),
        recStartBranch arcTimes l k r + arcTimes ⟨k, hk_lt⟩ =
          recStartBranch arcTimes l (k + 1) r := fun r hr ↦ by
      have hrk : r ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      simp only [recStartBranch_def]
      rw [add_assoc, ← stepArcTime_of_lt arcTimes hk_lt, Finset.sum_Ico_succ_top hrk]
    have hshift :
        Finset.sup' (Finset.range (k + 1)) ⟨0, by simp⟩
            (fun r ↦ recStartBranch arcTimes l k r + arcTimes ⟨k, hk_lt⟩) =
          Finset.sup' (Finset.range (k + 1)) ⟨0, by simp⟩
            (recStartBranch arcTimes l (k + 1)) :=
      le_antisymm
        (Finset.sup'_le _ _ fun r hr ↦ (hpt r hr) ▸ Finset.le_sup' _ hr)
        (Finset.sup'_le _ _ fun r hr ↦ (hpt r hr).symm ▸
          Finset.le_sup' (fun r ↦ recStartBranch arcTimes l k r + arcTimes ⟨k, hk_lt⟩) hr)
    have hrange : Finset.range (k + 2) = insert (k + 1) (Finset.range (k + 1)) := by
      ext x; simp [Finset.mem_range, Nat.lt_succ_iff_lt_or_eq, or_comm]
    rw [hshift, max_comm]
    calc max (l ⟨k, hk_lt⟩) (Finset.sup' (Finset.range (k + 1)) ⟨0, by simp⟩
          (recStartBranch arcTimes l (k + 1)))
        = Finset.sup' (insert (k + 1) (Finset.range (k + 1))) (Finset.insert_nonempty _ _)
            (recStartBranch arcTimes l (k + 1)) := by
            rw [Finset.sup'_insert (H := ⟨0, by simp⟩)]; simp [stopLower_succ_of_lt l hk_lt]
      _ = Finset.sup' (Finset.range (k + 2)) ⟨0, by simp⟩
            (recStartBranch arcTimes l (k + 1)) := by
            refine le_antisymm ?_ ?_ <;> exact Finset.sup'_le _ _ fun r hr ↦
              Finset.le_sup' _ (by simpa [hrange] using hr)

/-- Monotonicity of `recStartTime` with respect to the lower bounds `l`. -/
theorem recStartTime_mono_left {m : ℕ} (arcTimes : Fin m → ℝ) {l₁ l₂ : Fin m → ℝ}
    (hl : ∀ i, l₁ i ≤ l₂ i) (k : ℕ) :
    recStartTime arcTimes l₁ k ≤ recStartTime arcTimes l₂ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    by_cases hk : k < m
    · rw [recStartTime_succ_of_lt _ _ hk, recStartTime_succ_of_lt _ _ hk]
      exact max_le_max (by linarith [ih]) (hl ⟨k, hk⟩)
    · have hle : m ≤ k := not_lt.mp hk
      rw [recStartTime_succ_of_le _ _ hle, recStartTime_succ_of_le _ _ hle]; exact ih

/-- The free-arrival prefix sum of step travel times is at most `recStartTime` for `k ≤ m`. -/
theorem sum_stepArcTime_le_recStartTime {m : ℕ} (arcTimes l : Fin m → ℝ) {k : ℕ} (hk : k ≤ m) :
    (∑ j ∈ Finset.range k, stepArcTime arcTimes j) ≤ recStartTime arcTimes l k := by
  rw [recStartTime_eq_sup arcTimes l hk]
  calc (∑ j ∈ Finset.range k, stepArcTime arcTimes j)
      = recStartBranch arcTimes l k 0 := by simp [recStartBranch_def, Nat.Ico_zero_eq_range]
    _ ≤ Finset.sup' (Finset.range (k + 1)) ⟨0, by simp⟩ (recStartBranch arcTimes l k) :=
          Finset.le_sup' (recStartBranch arcTimes l k) (Finset.mem_range.mpr (Nat.succ_pos k))

/-- For zero lower bounds and nonnegative travel times, `recStartTime` equals the prefix sum. -/
theorem recStartTime_zero_bounds {m : ℕ} {arcTimes : Fin m → ℝ} (ht : ∀ j, 0 ≤ arcTimes j)
    {k : ℕ} (hk : k ≤ m) :
    recStartTime arcTimes 0 k = ∑ j ∈ Finset.range k, stepArcTime arcTimes j := by
  refine le_antisymm ?_ (sum_stepArcTime_le_recStartTime arcTimes 0 hk)
  rw [recStartTime_eq_sup arcTimes 0 hk]
  refine Finset.sup'_le ⟨0, by simp⟩ _ fun r _ ↦ ?_
  have hstop : stopLower (0 : Fin m → ℝ) r = 0 := by rw [stopLower_def]; split_ifs <;> rfl
  rw [recStartBranch_def, hstop, zero_add]
  refine Finset.sum_le_sum_of_subset_of_nonneg
    (fun j hj ↦ Finset.mem_range.mpr (Finset.mem_Ico.mp hj).2) fun j _ _ ↦ ?_
  rw [stepArcTime_def]; split_ifs with hj; exacts [ht ⟨j, hj⟩, le_rfl]

section RouteBridge

variable {V : Type*} [Fintype V] [DecidableEq V] {D : Digraph V} [DecidableRel D.Adj]
  {depot : V} {x : NetworkArc D → ℝ} {y : Customer depot → NetworkArc D → ℝ}

/-- The `j`-th forward arc along the Hamiltonian cycle of `h : IsRouteFlow D depot x y`. -/
@[expose] noncomputable def cycleArc (h : IsRouteFlow D depot x y)
    (j : Fin (Fintype.card V - 1)) : NetworkArc D :=
  let σ := h.oneFactorPerm
  ⟨((σ^[j.val]) depot, σ ((σ^[j.val]) depot)), h.isOneFactor_oneFactorPerm _⟩

/-- Travel times along the `Fintype.card V - 1` forward arcs of the Hamiltonian cycle. -/
@[expose] noncomputable def cycleArcTimes (h : IsRouteFlow D depot x y)
    (t : EuclideanSpace ℝ (NetworkArc D)) (j : Fin (Fintype.card V - 1)) : ℝ :=
  t.ofLp (cycleArc h j)
@[simp] theorem cycleArcTimes_apply (h : IsRouteFlow D depot x y)
    (t : EuclideanSpace ℝ (NetworkArc D)) (j : Fin (Fintype.card V - 1)) :
    cycleArcTimes h t j = t.ofLp (cycleArc h j) := rfl

/-- The cycle position of any customer lies strictly between `0` and `Fintype.card V`. -/
theorem customer_cycleIdx_pos_lt (h : IsRouteFlow D depot x y) (customer : Customer depot) :
    let idx := (Digraph.permCycleList h.oneFactorPerm depot).idxOf customer.1
    0 < idx ∧ idx < Fintype.card V := by
  intro idx; set C := Digraph.permCycleList h.oneFactorPerm depot
  have hmem : customer.1 ∈ C := h.mem_permCycleList customer.1
  refine ⟨?_, h.permCycleList_length ▸ List.idxOf_lt_length_iff.mpr hmem⟩
  by_contra h0
  have hidx0 : idx = 0 := by omega
  have hcard : 0 < C.length := h.permCycleList_length.symm ▸ Fintype.card_pos_iff.mpr ⟨depot⟩
  have hget0 : C[0]'hcard = depot := by simp [C, Digraph.permCycleList_def]
  have hget : C[idx]'(List.idxOf_lt_length_iff.mpr hmem) = customer.1 :=
    List.getElem_idxOf (List.idxOf_lt_length_iff.mpr hmem)
  exact customer.2 (hget.symm.trans (by simp only [hidx0]; exact hget0))

/-- Along any route flow `h`, the prefix sum of `cycleArcTimes` matches `arrivalTime (y c) t`. -/
theorem sum_cycleArcTimes_eq_arrivalTime (h : IsRouteFlow D depot x y) (customer : Customer depot)
    (t : EuclideanSpace ℝ (NetworkArc D)) :
    (∑ j : Fin (Fintype.card V - 1) with
      j.val < (Digraph.permCycleList h.oneFactorPerm depot).idxOf customer.1,
        cycleArcTimes h t j) = arrivalTime (y customer) t := by
  set σ := h.oneFactorPerm; set C := Digraph.permCycleList σ depot
  have hClen : C.length = Fintype.card V := h.permCycleList_length
  have hnd : C.Nodup := Digraph.permCycleList_nodup σ depot
  have hC_get : ∀ {r : ℕ} (hr : r < Fintype.card V), C[r]'(hClen ▸ hr) = (σ^[r]) depot :=
    fun hr ↦ by simp [C, Digraph.permCycleList_def]
  have hC_idxOf : ∀ {r : ℕ} (hr : r < Fintype.card V), C.idxOf ((σ^[r]) depot) = r :=
    fun {r} hr ↦ by
      have hidx : C.idxOf (C[r]'(hClen ▸ hr)) = r := by
        simpa [List.get_eq_getElem] using List.get_idxOf hnd ⟨r, hClen ▸ hr⟩
      simpa [hC_get hr] using hidx
  have hk_lt : C.idxOf customer.1 < Fintype.card V := (customer_cycleIdx_pos_lt h customer).2
  rw [arrivalTime_def]
  simp_rw [h.y_eq_cycle_prefix_indicator customer, ite_mul, one_mul, zero_mul]
  rw [← Finset.sum_filter]
  refine Finset.sum_bij (fun j _ ↦ cycleArc h j) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro j hj
    have hj_lt : j.val < C.idxOf customer.1 := (Finset.mem_filter.mp hj).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, ?_⟩
    change C.idxOf ((σ^[j.val]) depot) < C.idxOf customer.1
    rwa [hC_idxOf (by omega)]
  · intro j₁ _ j₂ _ heq
    have h1 := congrArg (fun a : NetworkArc D ↦ C.idxOf a.1.1) heq
    change C.idxOf ((σ^[j₁.val]) depot) = C.idxOf ((σ^[j₂.val]) depot) at h1
    rw [hC_idxOf (by have := j₁.isLt; omega), hC_idxOf (by have := j₂.isLt; omega)] at h1
    exact Fin.ext h1
  · intro a ha
    obtain ⟨_, ha_succ, ha_lt⟩ := Finset.mem_filter.mp ha
    set r := C.idxOf a.1.1; change r < C.idxOf customer.1 at ha_lt
    have hr_lt : r < Fintype.card V - 1 := by omega
    have hr_eq : (σ^[r]) depot = a.1.1 := by
      rw [← hC_get (by omega)]; exact List.getElem_idxOf (by omega)
    refine ⟨⟨r, hr_lt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha_lt⟩, ?_⟩
    exact Subtype.ext (Prod.ext hr_eq (by dsimp [cycleArc]; rw [hr_eq, ha_succ]))

/-- Along any route flow `h`, `arrivalTime (y customer) t ≤ recStartTime ...`. -/
theorem arrivalTime_le_recStartTime (h : IsRouteFlow D depot x y)
    (l : Fin (Fintype.card V - 1) → ℝ) (customer : Customer depot)
    (t : EuclideanSpace ℝ (NetworkArc D)) :
    arrivalTime (y customer) t ≤
      recStartTime (cycleArcTimes h t) l
        ((Digraph.permCycleList h.oneFactorPerm depot).idxOf customer.1) := by
  set idx := (Digraph.permCycleList h.oneFactorPerm depot).idxOf customer.1
  have hidx_le : idx ≤ Fintype.card V - 1 := by
    have := (customer_cycleIdx_pos_lt h customer).2; omega
  rw [← sum_cycleArcTimes_eq_arrivalTime h customer t]
  have hsum :
      (∑ j : Fin (Fintype.card V - 1) with j.val < idx, cycleArcTimes h t j) =
        ∑ j ∈ Finset.range idx, stepArcTime (cycleArcTimes h t) j := by
    refine Finset.sum_bij (fun j _ ↦ j.val)
      (fun j hj ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hj).2)
      (fun _ _ _ _ heq ↦ Fin.ext heq)
      (fun j hj ↦ ⟨⟨j, by have := Finset.mem_range.mp hj; omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hj⟩, rfl⟩)
      (fun j _ ↦ (stepArcTime_of_lt _ j.isLt).symm)
  rw [hsum]; exact sum_stepArcTime_le_recStartTime (cycleArcTimes h t) l hidx_le

end RouteBridge

end RecursiveStartTimes

/-! ### Section 2: Expected Waiting Cost and Joint Convexity -/

section ExpectedWaitingCost

/-- Expected waiting-policy service time window cost `a_w (u - l) + a_u E[(T - u)^+]`. -/
@[expose] noncomputable def waitingWindowCost {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (T : Ω → ℝ) (w : TimeWindowWeights) (l u : ℝ) : ℝ :=
  w.aW * (u - l) + w.aU * stochTardiness P T u
lemma waitingWindowCost_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (T : Ω → ℝ)
    (w : TimeWindowWeights) (l u : ℝ) :
    waitingWindowCost P T w l u = w.aW * (u - l) + w.aU * stochTardiness P T u := rfl
@[simp] theorem waitingWindowCost_apply {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (T : Ω → ℝ) (w : TimeWindowWeights) (l u : ℝ) :
    waitingWindowCost P T w l u = w.aW * (u - l) + w.aU * stochTardiness P T u := rfl

/-- Total expected waiting-policy window cost across all `m` customers along a route. -/
@[expose] noncomputable def waitingTotalCost {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {m : ℕ} (arcTimes : Ω → Fin m → ℝ) (w : Fin m → TimeWindowWeights) (l u : Fin m → ℝ) : ℝ :=
  ∑ k : Fin m,
    waitingWindowCost P (fun ω ↦ recStartTime (arcTimes ω) l k.val.succ) (w k) (l k) (u k)
lemma waitingTotalCost_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {m : ℕ} (arcTimes : Ω → Fin m → ℝ) (w : Fin m → TimeWindowWeights) (l u : Fin m → ℝ) :
    waitingTotalCost P arcTimes w l u = ∑ k : Fin m,
      waitingWindowCost P (fun ω ↦ recStartTime (arcTimes ω) l k.val.succ)
        (w k) (l k) (u k) := rfl
@[simp] theorem waitingTotalCost_apply {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {m : ℕ} (arcTimes : Ω → Fin m → ℝ) (w : Fin m → TimeWindowWeights) (l u : Fin m → ℝ) :
    waitingTotalCost P arcTimes w l u = ∑ k : Fin m,
      waitingWindowCost P (fun ω ↦ recStartTime (arcTimes ω) l k.val.succ)
        (w k) (l k) (u k) := rfl

private lemma integrable_max_const {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {f : Ω → ℝ} (hf : Integrable f P) (c : ℝ) :
    Integrable (fun ω ↦ max (f ω) c) P := by
  have hmeas : AEStronglyMeasurable (fun ω ↦ max (f ω) c) P :=
    (continuous_id.max continuous_const).comp_aestronglyMeasurable hf.aestronglyMeasurable
  refine (hf.norm.add (integrable_const |c|)).mono' hmeas (Filter.Eventually.of_forall fun ω ↦ ?_)
  simp only [Pi.add_apply, Real.norm_eq_abs, abs_le]
  exact ⟨by linarith [neg_abs_le (f ω), le_max_left (f ω) c, abs_nonneg c],
    max_le ((le_abs_self (f ω)).trans (by linarith [abs_nonneg c]))
      ((le_abs_self c).trans (by linarith [abs_nonneg (f ω)]))⟩

/-- Integrability of `ω ↦ recStartTime (arcTimes ω) l k` under integrable arc times. -/
theorem integrable_recStartTime {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {m : ℕ} {arcTimes : Ω → Fin m → ℝ}
    (harc : ∀ j : Fin m, Integrable (fun ω ↦ arcTimes ω j) P) (l : Fin m → ℝ) (k : ℕ) :
    Integrable (fun ω ↦ recStartTime (arcTimes ω) l k) P := by
  induction k with
  | zero => simp
  | succ k ih =>
    by_cases hk : k < m
    · simp_rw [recStartTime_succ_of_lt _ _ hk]
      exact integrable_max_const (ih.add (harc ⟨k, hk⟩)) (l ⟨k, hk⟩)
    · simp_rw [recStartTime_succ_of_le _ _ (not_lt.mp hk)]; exact ih

/-- Convexity of `l ↦ recStartTime arcTimes l k` on `Fin m → ℝ`. -/
theorem convexOn_recStartTime {m : ℕ} (arcTimes : Fin m → ℝ) (k : ℕ) :
    ConvexOn ℝ Set.univ (fun l : Fin m → ℝ ↦ recStartTime arcTimes l k) := by
  refine ⟨convex_univ, fun l₁ _ l₂ _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  induction k with
  | zero => simp
  | succ k ih =>
    by_cases hk : k < m
    · rw [recStartTime_succ_of_lt _ _ hk, recStartTime_succ_of_lt _ _ hk,
        recStartTime_succ_of_lt _ _ hk]
      refine max_le ?_ ?_
      · have hlin : arcTimes ⟨k, hk⟩ = a * arcTimes ⟨k, hk⟩ + b * arcTimes ⟨k, hk⟩ := by
          calc arcTimes ⟨k, hk⟩ = (a + b) * arcTimes ⟨k, hk⟩ := by rw [hab, one_mul]
            _ = a * arcTimes ⟨k, hk⟩ + b * arcTimes ⟨k, hk⟩ := add_mul a b _
        have h1 : a * (recStartTime arcTimes l₁ k + arcTimes ⟨k, hk⟩) ≤
            a * max (recStartTime arcTimes l₁ k + arcTimes ⟨k, hk⟩) (l₁ ⟨k, hk⟩) :=
          mul_le_mul_of_nonneg_left (le_max_left _ _) ha
        have h2 : b * (recStartTime arcTimes l₂ k + arcTimes ⟨k, hk⟩) ≤
            b * max (recStartTime arcTimes l₂ k + arcTimes ⟨k, hk⟩) (l₂ ⟨k, hk⟩) :=
          mul_le_mul_of_nonneg_left (le_max_left _ _) hb
        linarith
      · have h1 : a * l₁ ⟨k, hk⟩ ≤
            a * max (recStartTime arcTimes l₁ k + arcTimes ⟨k, hk⟩) (l₁ ⟨k, hk⟩) :=
          mul_le_mul_of_nonneg_left (le_max_right _ _) ha
        have h2 : b * l₂ ⟨k, hk⟩ ≤
            b * max (recStartTime arcTimes l₂ k + arcTimes ⟨k, hk⟩) (l₂ ⟨k, hk⟩) :=
          mul_le_mul_of_nonneg_left (le_max_right _ _) hb
        change a * l₁ ⟨k, hk⟩ + b * l₂ ⟨k, hk⟩ ≤ _; linarith
    · have hle : m ≤ k := not_lt.mp hk
      rw [recStartTime_succ_of_le _ _ hle, recStartTime_succ_of_le _ _ hle,
        recStartTime_succ_of_le _ _ hle]; exact ih

/-- Joint convexity of a single customer's expected waiting window cost in `(l, u)`. -/
theorem convexOn_waitingWindowCost {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {m : ℕ} {arcTimes : Ω → Fin m → ℝ}
    (harc : ∀ j : Fin m, Integrable (fun ω ↦ arcTimes ω j) P)
    (w : TimeWindowWeights) (k : Fin m) :
    ConvexOn ℝ Set.univ (fun p : (Fin m → ℝ) × (Fin m → ℝ) ↦
      waitingWindowCost P (fun ω ↦ recStartTime (arcTimes ω) p.1 k.val.succ)
        w (p.1 k) (p.2 k)) := by
  refine ⟨convex_univ, fun p₁ _ p₂ _ a b ha hb hab ↦ ?_⟩
  simp only [waitingWindowCost_apply, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
    smul_eq_mul, stochTardiness_def]
  have hintc := integrable_tardiness
    (integrable_recStartTime harc (a • p₁.1 + b • p₂.1) k.val.succ) ((a • p₁.2 + b • p₂.2) k)
  have hint₁ := (integrable_tardiness (integrable_recStartTime harc p₁.1 k.val.succ)
    (p₁.2 k)).const_mul a
  have hint₂ := (integrable_tardiness (integrable_recStartTime harc p₂.1 k.val.succ)
    (p₂.2 k)).const_mul b
  have htar :
      (∫ ω, tardiness (recStartTime (arcTimes ω) (a • p₁.1 + b • p₂.1) k.val.succ)
          ((a • p₁.2 + b • p₂.2) k) ∂P) ≤
        a * (∫ ω, tardiness (recStartTime (arcTimes ω) p₁.1 k.val.succ) (p₁.2 k) ∂P) +
          b * (∫ ω, tardiness (recStartTime (arcTimes ω) p₂.1 k.val.succ) (p₂.2 k) ∂P) := by
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add hint₁ hint₂]
    refine integral_mono hintc (hint₁.add hint₂) fun ω ↦ ?_
    have hrec := (convexOn_recStartTime (arcTimes ω) k.val.succ).2
      (mem_univ p₁.1) (mem_univ p₂.1) ha hb hab
    simp only [smul_eq_mul] at hrec; rw [tardiness_def, tardiness_def, tardiness_def]
    refine max_le ?_ (by positivity)
    have hsub : recStartTime (arcTimes ω) (a • p₁.1 + b • p₂.1) k.val.succ -
          ((a • p₁.2 + b • p₂.2) k) ≤
        a * (recStartTime (arcTimes ω) p₁.1 k.val.succ - p₁.2 k) +
          b * (recStartTime (arcTimes ω) p₂.1 k.val.succ - p₂.2 k) := by
      change recStartTime (arcTimes ω) (a • p₁.1 + b • p₂.1) k.val.succ -
          (a * p₁.2 k + b * p₂.2 k) ≤ _; linarith
    exact hsub.trans (add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) ha)
      (mul_le_mul_of_nonneg_left (le_max_left _ _) hb))
  have hlin : w.aW * ((a • p₁.2 + b • p₂.2) k - (a • p₁.1 + b • p₂.1) k) =
      a * (w.aW * (p₁.2 k - p₁.1 k)) + b * (w.aW * (p₂.2 k - p₂.1 k)) := by
    change w.aW * (a * p₁.2 k + b * p₂.2 k - (a * p₁.1 k + b * p₂.1 k)) = _; ring
  nlinarith [w.aU_nonneg]

/-- Joint convexity of the total expected waiting window cost in `(l, u)` (`eq:Hfunction_ext`). -/
theorem convexOn_waitingTotalCost {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {m : ℕ} {arcTimes : Ω → Fin m → ℝ}
    (harc : ∀ j : Fin m, Integrable (fun ω ↦ arcTimes ω j) P)
    (w : Fin m → TimeWindowWeights) :
    ConvexOn ℝ Set.univ (fun p : (Fin m → ℝ) × (Fin m → ℝ) ↦
      waitingTotalCost P arcTimes w p.1 p.2) := by
  refine ⟨convex_univ, fun p₁ _ p₂ _ a b ha hb hab ↦ ?_⟩
  simp only [waitingTotalCost_apply, smul_eq_mul, Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  simpa only [smul_eq_mul] using
    (convexOn_waitingWindowCost P harc (w k) k).2 (mem_univ p₁) (mem_univ p₂) ha hb hab

end ExpectedWaitingCost

/-! ### Section 3: Linearized Waiting SAA LP and Proposition 2 Non-Applicability -/

section LinearizedWaitingSAA

/-- Primal feasibility of `(l, u, T, v)` for the linearized waiting SAA LP (`eq:SM_ext`). -/
@[expose] def IsWaitingSAAPrimalFeasible {m Q : ℕ} (arcTimes : Fin Q → Fin m → ℝ)
    (l u : Fin m → ℝ) (T v : Fin m → Fin Q → ℝ) : Prop :=
  (∀ k, IsWindowFeasible (l k) (u k)) ∧ (∀ k q, 0 ≤ v k q) ∧
  (∀ k q, T k q - u k ≤ v k q) ∧
  (∀ k q, ∀ r ≤ k.val + 1, recStartBranch (arcTimes q) l (k.val + 1) r ≤ T k q)
lemma isWaitingSAAPrimalFeasible_def {m Q : ℕ} (arcTimes : Fin Q → Fin m → ℝ)
    (l u : Fin m → ℝ) (T v : Fin m → Fin Q → ℝ) :
    IsWaitingSAAPrimalFeasible arcTimes l u T v =
      ((∀ k, IsWindowFeasible (l k) (u k)) ∧ (∀ k q, 0 ≤ v k q) ∧
        (∀ k q, T k q - u k ≤ v k q) ∧
        (∀ k q, ∀ r ≤ k.val + 1, recStartBranch (arcTimes q) l (k.val + 1) r ≤ T k q)) := rfl
@[simp, grind =] lemma isWaitingSAAPrimalFeasible_iff {m Q : ℕ}
    {arcTimes : Fin Q → Fin m → ℝ} {l u : Fin m → ℝ} {T v : Fin m → Fin Q → ℝ} :
    IsWaitingSAAPrimalFeasible arcTimes l u T v ↔
      (∀ k, IsWindowFeasible (l k) (u k)) ∧ (∀ k q, 0 ≤ v k q) ∧
        (∀ k q, T k q - u k ≤ v k q) ∧
        (∀ k q, ∀ r ≤ k.val + 1, recStartBranch (arcTimes q) l (k.val + 1) r ≤ T k q) := .rfl

/-- Objective function of the linearized waiting SAA LP (`eq:SM_obj_ext`). -/
@[expose] noncomputable def waitingSAAPrimalObj {m Q : ℕ} (w : Fin m → TimeWindowWeights)
    (l u : Fin m → ℝ) (v : Fin m → Fin Q → ℝ) : ℝ :=
  ∑ k : Fin m, ((w k).aW * (u k - l k) + ((w k).aU / (Q : ℝ)) * ∑ q : Fin Q, v k q)
lemma waitingSAAPrimalObj_def {m Q : ℕ} (w : Fin m → TimeWindowWeights)
    (l u : Fin m → ℝ) (v : Fin m → Fin Q → ℝ) :
    waitingSAAPrimalObj w l u v =
      ∑ k : Fin m, ((w k).aW * (u k - l k) + ((w k).aU / (Q : ℝ)) * ∑ q : Fin Q, v k q) := rfl

/-- Nonnegativity of `waitingSAAPrimalObj` on any feasible tuple. -/
theorem waitingSAAPrimalObj_nonneg {m Q : ℕ} {arcTimes : Fin Q → Fin m → ℝ}
    {w : Fin m → TimeWindowWeights} {l u : Fin m → ℝ} {T v : Fin m → Fin Q → ℝ}
    (hf : IsWaitingSAAPrimalFeasible arcTimes l u T v) :
    0 ≤ waitingSAAPrimalObj w l u v :=
  Finset.sum_nonneg fun k _ ↦ add_nonneg
    (mul_nonneg (w k).aW_nonneg (sub_nonneg.mpr (hf.1 k).le))
    (mul_nonneg (div_nonneg (w k).aU_nonneg (Nat.cast_nonneg Q))
      (Finset.sum_nonneg fun q _ ↦ hf.2.1 k q))

/-- Nonlinear sample average waiting tardiness objective in `(l, u)`. -/
@[expose] noncomputable def waitingSAACost {m Q : ℕ} (arcTimes : Fin Q → Fin m → ℝ)
    (w : Fin m → TimeWindowWeights) (l u : Fin m → ℝ) : ℝ :=
  ∑ k : Fin m, ((w k).aW * (u k - l k) +
    (w k).aU * saaTardiness (fun q ↦ recStartTime (arcTimes q) l (k.val + 1)) (u k))
lemma waitingSAACost_def {m Q : ℕ} (arcTimes : Fin Q → Fin m → ℝ)
    (w : Fin m → TimeWindowWeights) (l u : Fin m → ℝ) :
    waitingSAACost arcTimes w l u = ∑ k : Fin m, ((w k).aW * (u k - l k) +
      (w k).aU * saaTardiness (fun q ↦ recStartTime (arcTimes q) l (k.val + 1)) (u k)) := rfl

/-- Nonnegativity of `waitingSAACost` for feasible windows `(l, u)`. -/
theorem waitingSAACost_nonneg {m Q : ℕ} {arcTimes : Fin Q → Fin m → ℝ}
    {w : Fin m → TimeWindowWeights} {l u : Fin m → ℝ}
    (hlu : ∀ k, IsWindowFeasible (l k) (u k)) : 0 ≤ waitingSAACost arcTimes w l u :=
  Finset.sum_nonneg fun k _ ↦ add_nonneg
    (mul_nonneg (w k).aW_nonneg (sub_nonneg.mpr (hlu k).le))
    (mul_nonneg (w k).aU_nonneg (saaTardiness_nonneg _ _))

/-- Lifting feasible windows `(l, u)` to `IsWaitingSAAPrimalFeasible` via `recStartTime`. -/
theorem isWaitingSAAPrimalFeasible_canonical {m Q : ℕ} (arcTimes : Fin Q → Fin m → ℝ)
    {l u : Fin m → ℝ} (hlu : ∀ k, IsWindowFeasible (l k) (u k)) :
    IsWaitingSAAPrimalFeasible arcTimes l u
      (fun k q ↦ recStartTime (arcTimes q) l (k.val + 1))
      (fun k q ↦ tardiness (recStartTime (arcTimes q) l (k.val + 1)) (u k)) := by
  refine ⟨hlu, fun _ _ ↦ tardiness_nonneg _ _, fun k q ↦ ?_, fun k q r hr ↦ ?_⟩
  · dsimp only; rw [tardiness_def]; exact le_max_left _ _
  · dsimp only; rw [recStartTime_eq_sup (arcTimes q) l k.isLt]
    exact Finset.le_sup' (recStartBranch (arcTimes q) l (k.val + 1))
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hr))

/-- On canonical slacks, `waitingSAAPrimalObj` equals `waitingSAACost`. -/
theorem waitingSAAPrimalObj_canonical_eq {m Q : ℕ} (arcTimes : Fin Q → Fin m → ℝ)
    (w : Fin m → TimeWindowWeights) (l u : Fin m → ℝ) :
    waitingSAAPrimalObj w l u
        (fun k q ↦ tardiness (recStartTime (arcTimes q) l (k.val + 1)) (u k)) =
      waitingSAACost arcTimes w l u := by
  rw [waitingSAAPrimalObj_def, waitingSAACost_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [saaTardiness_def]; ring

/-- Any feasible waiting LP tuple satisfies `waitingSAACost ≤ waitingSAAPrimalObj`. -/
theorem waitingSAACost_le_waitingSAAPrimalObj {m Q : ℕ} {arcTimes : Fin Q → Fin m → ℝ}
    {w : Fin m → TimeWindowWeights} {l u : Fin m → ℝ} {T v : Fin m → Fin Q → ℝ}
    (hf : IsWaitingSAAPrimalFeasible arcTimes l u T v) :
    waitingSAACost arcTimes w l u ≤ waitingSAAPrimalObj w l u v := by
  rw [← waitingSAAPrimalObj_canonical_eq arcTimes w l u, waitingSAAPrimalObj_def,
    waitingSAAPrimalObj_def]
  refine Finset.sum_le_sum fun k _ ↦ add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun q _ ↦ ?_) (div_nonneg (w k).aU_nonneg (Nat.cast_nonneg Q)))
  have hrec : recStartTime (arcTimes q) l (k.val + 1) ≤ T k q := by
    rw [recStartTime_eq_sup (arcTimes q) l k.isLt]
    exact Finset.sup'_le ⟨0, by simp⟩ _ fun r hr ↦
      hf.2.2.2 k q r (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr))
  rw [tardiness_def]; exact max_le (by linarith [hf.2.2.1 k q]) (hf.2.1 k q)

/-- Exact equivalence between the linearized waiting SAA LP infimum (`eq:SM_ext`) and the
nonlinear `waitingSAACost` infimum. -/
theorem waitingSAAPrimal_equiv_waitingSAACost {m Q : ℕ} (arcTimes : Fin Q → Fin m → ℝ)
    (w : Fin m → TimeWindowWeights) :
    sInf {z | ∃ l u T v, IsWaitingSAAPrimalFeasible arcTimes l u T v ∧
        z = waitingSAAPrimalObj w l u v} =
      sInf {z | ∃ l u, (∀ k, IsWindowFeasible (l k) (u k)) ∧
        z = waitingSAACost arcTimes w l u} := by
  let S₁ := {z | ∃ l u T v, IsWaitingSAAPrimalFeasible arcTimes l u T v ∧
    z = waitingSAAPrimalObj w l u v}
  let S₂ := {z | ∃ l u, (∀ k, IsWindowFeasible (l k) (u k)) ∧ z = waitingSAACost arcTimes w l u}
  have hbdd₁ : BddBelow S₁ :=
    ⟨0, by rintro _ ⟨_, _, _, _, hf, rfl⟩; exact waitingSAAPrimalObj_nonneg hf⟩
  have hbdd₂ : BddBelow S₂ :=
    ⟨0, by rintro _ ⟨_, _, hlu, rfl⟩; exact waitingSAACost_nonneg hlu⟩
  have hfeas₀ : ∀ k : Fin m, IsWindowFeasible (0 : ℝ) 0 := fun _ ↦ ⟨le_rfl, le_rfl⟩
  refine le_antisymm (le_csInf ⟨_, 0, 0, hfeas₀, rfl⟩ ?_)
    (le_csInf ⟨_, 0, 0, _, _, isWaitingSAAPrimalFeasible_canonical arcTimes hfeas₀, rfl⟩ ?_)
  · rintro _ ⟨l, u, hlu, rfl⟩
    exact csInf_le hbdd₁ ⟨l, u, _, _, isWaitingSAAPrimalFeasible_canonical arcTimes hlu,
      (waitingSAAPrimalObj_canonical_eq arcTimes w l u).symm⟩
  · rintro _ ⟨l, u, T, v, hf, rfl⟩
    exact (csInf_le hbdd₂ ⟨l, u, hf.1, rfl⟩).trans (waitingSAACost_le_waitingSAAPrimalObj hf)

/-- Two-customer uniform waiting counterexample (`FullyKnown.tex:234`): forced waiting `l₀ = 10`
under `uniformMeasure 1 2` shifts `T₂ = 11` a.e., breaking the Proposition 2 tardiness quantile
`u₂ = stochOptUpper (P.map τ₂) w = 5 / 2` and making `u₂` strictly suboptimal. -/
theorem waiting_breaks_tardiness_quantile :
    let P := TauCeti.Probability.uniformMeasure (1 : ℝ) 2
    let w : TimeWindowWeights :=
      { aW := 1 / 4, aL := 1, aU := 1 / 2
        aW_pos := by norm_num, aL_pos := by norm_num, aU_pos := by norm_num
        aW_le_one := by norm_num, aL_le_one := by norm_num, aU_le_one := by norm_num }
    let arcTimes : ℝ → Fin 2 → ℝ := fun ω ↦ ![ω, 1]
    let τ₂ : ℝ → ℝ := fun ω ↦ arcTimes ω 0 + arcTimes ω 1
    let l : Fin 2 → ℝ := ![10, 0]
    let T₂ : ℝ → ℝ := fun ω ↦ recStartTime (arcTimes ω) l 2
    let u₂ : ℝ := stochOptUpper (P.map τ₂) w
    u₂ = 5 / 2 ∧
    P.real {ω | u₂ < τ₂ ω} = w.aW / w.aU ∧
    P.real {ω | u₂ < T₂ ω} = 1 ∧
    P.real {ω | u₂ < T₂ ω} ≠ P.real {ω | u₂ < τ₂ ω} ∧
    (∀ u : ℝ, P.real {ω | u < T₂ ω} ≠ w.aW / w.aU) ∧
    waitingWindowCost P T₂ w (l 1) 11 < waitingWindowCost P T₂ w (l 1) u₂ := by
  intro P w arcTimes τ₂ l T₂ u₂
  have h12 : (1 : ℝ) < 2 := by norm_num
  have := TauCeti.Probability.isProbabilityMeasure_uniformMeasure h12
  have hnullP := nullSingletonClass_uniformMeasure 1 2
  have hτ₂_eq : τ₂ = fun ω : ℝ ↦ ω + 1 := funext fun ω ↦ by simp [τ₂, arcTimes]
  have hτ₂_meas : Measurable τ₂ := by rw [hτ₂_eq]; exact measurable_id.add measurable_const
  have hnullMap : NullSingletonClass (P.map τ₂) := ⟨fun x ↦ by
    rw [Measure.map_apply hτ₂_meas (measurableSet_singleton x),
      show τ₂ ⁻¹' {x} = {x - 1} by
        ext ω; simp only [Set.mem_preimage, Set.mem_singleton_iff, hτ₂_eq]
        exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩]
    exact measure_singleton (x - 1)⟩
  have hcdf_eq : ∀ x : ℝ, cdf (P.map τ₂) x = cdf P (x - 1) := fun x ↦ by
    have h1 : P.real {ω | τ₂ ω ≤ x} = cdf (P.map τ₂) x :=
      (Measure.cdf_map P τ₂ hτ₂_meas.aemeasurable x).symm
    have h2 : {ω | τ₂ ω ≤ x} = Set.Iic (x - 1) := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_Iic, hτ₂_eq]; exact ⟨fun h ↦ by linarith,
        fun h ↦ by linarith⟩
    rw [← h1, h2, ← cdf_eq_real]
  have hstrict : StrictMonoOn (cdf (P.map τ₂)) (cdf (P.map τ₂) ⁻¹' Set.Ioo 0 1) := by
    intro x hx y hy hxy
    simp only [Set.mem_preimage, Set.mem_Ioo, hcdf_eq, P,
      TauCeti.Probability.cdf_uniformMeasure h12] at hx hy ⊢
    split_ifs at hx hy ⊢ <;> linarith
  have hu₂_eq : u₂ = 5 / 2 := by
    rw [show u₂ = stochOptUpper (P.map τ₂) w from rfl, stochOptUpper_def]
    refine Measure.quantile_eq_of_cdf_eq (P.map τ₂) hstrict ?_ ?_
    · rw [hcdf_eq]; dsimp only [P]; rw [TauCeti.Probability.cdf_uniformMeasure h12]; norm_num [w]
    · norm_num [w]
  have hprob_tau : P.real {ω | u₂ < τ₂ ω} = w.aW / w.aU := by
    have hset : {ω | u₂ < τ₂ ω} = (Set.Iic (u₂ - 1))ᶜ := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_Iic, hτ₂_eq, not_le]
      exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
    rw [hset, probReal_compl_eq_one_sub measurableSet_Iic, ← cdf_eq_real]
    dsimp only [P]; rw [hu₂_eq, TauCeti.Probability.cdf_uniformMeasure h12]; norm_num [w]
  have hT₂_ae : T₂ =ᵐ[P] fun _ : ℝ ↦ (11 : ℝ) := by
    refine TauCeti.Probability.ae_mem_Ioc_uniformMeasure.mono fun ω hω ↦ ?_
    have hmax : max (0 + ω) 10 = 10 := max_eq_right (by linarith [hω.2])
    have h1 : recStartTime (arcTimes ω) l 1 = 10 := by
      rw [recStartTime_succ_of_lt _ _ (by decide), recStartTime_zero]
      simpa [arcTimes, l] using hmax
    rw [show T₂ ω = recStartTime (arcTimes ω) l 2 from rfl,
      recStartTime_succ_of_lt _ _ (by decide), h1]
    norm_num [arcTimes, l]
  have hprob_T : ∀ u : ℝ, P.real {ω | u < T₂ ω} = if u < 11 then 1 else 0 := fun u ↦ by
    have hae : ({ω | u < T₂ ω} : Set ℝ) =ᵐ[P] {ω | u < (11 : ℝ)} :=
      hT₂_ae.mono fun ω hω ↦ by simp [hω]
    rw [measureReal_congr hae]
    split_ifs with hu
    · rw [show ({ω : ℝ | u < (11 : ℝ)} : Set ℝ) = Set.univ from
        Set.eq_univ_iff_forall.mpr fun _ ↦ hu, measureReal_def]; simp
    · rw [show ({ω : ℝ | u < (11 : ℝ)} : Set ℝ) = ∅ from
        Set.eq_empty_iff_forall_notMem.mpr fun _ h ↦ hu h]; simp
  have hprob_Tu₂ : P.real {ω | u₂ < T₂ ω} = 1 := by rw [hprob_T u₂, hu₂_eq]; norm_num
  have hne_all : ∀ u : ℝ, P.real {ω | u < T₂ ω} ≠ w.aW / w.aU := fun u ↦ by
    rw [hprob_T u]; split_ifs <;> norm_num [w]
  have hcost_lt : waitingWindowCost P T₂ w (l 1) 11 < waitingWindowCost P T₂ w (l 1) u₂ := by
    have htar_eq : ∀ u : ℝ, stochTardiness P T₂ u = tardiness 11 u := fun u ↦ by
      have hcon : (fun ω ↦ tardiness (T₂ ω) u) =ᵐ[P] fun _ ↦ tardiness 11 u :=
        hT₂_ae.mono fun ω hω ↦ by simp [hω]
      rw [stochTardiness_def, integral_congr_ae hcon, integral_const, smul_eq_mul, measureReal_def]
      simp
    simp only [waitingWindowCost_apply, htar_eq, tardiness_def, l, Matrix.cons_val_one, hu₂_eq]
    norm_num [w]
  exact ⟨hu₂_eq, hprob_tau, hprob_Tu₂, by rw [hprob_Tu₂, hprob_tau]; norm_num [w], hne_all,
    hcost_lt⟩

end LinearizedWaitingSAA

/-! ### Section 4: Multi-Vehicle Capacitated VRP Cutset Generalization -/

section MultiVehicleVRP

/-- Multi-vehicle capacitated VRP feasible route family over vehicle set `H` and cutset demand
function `γ : Finset (Customer depot) → ℝ` (`Integrated.tex:28-39`). -/
@[expose] def IsMultiVehicleRouteFlow {V H : Type*} [Fintype V] [DecidableEq V] [Fintype H]
    (D : Digraph V) [DecidableRel D.Adj] (depot : V) (γ : Finset (Customer depot) → ℝ)
    (x : H → NetworkArc D → ℝ) (y : H → Customer depot → NetworkArc D → ℝ) : Prop :=
  (∀ h a, x h a = 0 ∨ x h a = 1) ∧ (∀ h k a, 0 ≤ y h k a) ∧
  (∀ h i, (∑ a : NetworkArc D with a.1.1 = i, x h a) =
    ∑ a : NetworkArc D with a.1.2 = i, x h a) ∧
  (∀ k : Customer depot, (∑ h : H, ∑ a : NetworkArc D with a.1.1 = k.1, x h a) = 1) ∧
  (∀ h, (∑ a : NetworkArc D with a.1.1 = depot, x h a) ≤ 1) ∧
  (∀ k : Customer depot, ∀ i : V,
    (∑ h : H, ((∑ a : NetworkArc D with a.1.1 = i, y h k a) -
      (∑ a : NetworkArc D with a.1.2 = i, y h k a))) =
      if i = depot then 1 else if i = k.1 then -1 else 0) ∧
  (∀ h k a, y h k a ≤ x h a) ∧
  (∀ S : Finset (Customer depot), S.Nonempty →
    γ S ≤ ∑ h : H, ∑ a : NetworkArc D with
      a.1.1 ∉ S.map ⟨Subtype.val, Subtype.val_injective⟩ ∧
      a.1.2 ∈ S.map ⟨Subtype.val, Subtype.val_injective⟩, x h a)

lemma isMultiVehicleRouteFlow_def {V H : Type*} [Fintype V] [DecidableEq V] [Fintype H]
    (D : Digraph V) [DecidableRel D.Adj] (depot : V) (γ : Finset (Customer depot) → ℝ)
    (x : H → NetworkArc D → ℝ) (y : H → Customer depot → NetworkArc D → ℝ) :
    IsMultiVehicleRouteFlow D depot γ x y =
      ((∀ h a, x h a = 0 ∨ x h a = 1) ∧ (∀ h k a, 0 ≤ y h k a) ∧
      (∀ h i, (∑ a : NetworkArc D with a.1.1 = i, x h a) =
        ∑ a : NetworkArc D with a.1.2 = i, x h a) ∧
      (∀ k : Customer depot, (∑ h : H, ∑ a : NetworkArc D with a.1.1 = k.1, x h a) = 1) ∧
      (∀ h, (∑ a : NetworkArc D with a.1.1 = depot, x h a) ≤ 1) ∧
      (∀ k : Customer depot, ∀ i : V,
        (∑ h : H, ((∑ a : NetworkArc D with a.1.1 = i, y h k a) -
          (∑ a : NetworkArc D with a.1.2 = i, y h k a))) =
          if i = depot then 1 else if i = k.1 then -1 else 0) ∧
      (∀ h k a, y h k a ≤ x h a) ∧
      (∀ S : Finset (Customer depot), S.Nonempty →
        γ S ≤ ∑ h : H, ∑ a : NetworkArc D with
          a.1.1 ∉ S.map ⟨Subtype.val, Subtype.val_injective⟩ ∧
          a.1.2 ∈ S.map ⟨Subtype.val, Subtype.val_injective⟩, x h a)) := rfl

/-- Any single-vehicle route flow sends at least unit flow into every nonempty customer subset. -/
theorem cutset_ge_one_of_isRouteFlow {V : Type*} [Fintype V] [DecidableEq V]
    {D : Digraph V} [DecidableRel D.Adj] {depot : V}
    {x : NetworkArc D → ℝ} {y : Customer depot → NetworkArc D → ℝ}
    (h : IsRouteFlow D depot x y) (S : Finset (Customer depot)) (hS : S.Nonempty) :
    1 ≤ ∑ a : NetworkArc D with
      a.1.1 ∉ S.map ⟨Subtype.val, Subtype.val_injective⟩ ∧
      a.1.2 ∈ S.map ⟨Subtype.val, Subtype.val_injective⟩, x a := by
  classical
  obtain ⟨k, hkS⟩ := hS
  let SV : Finset V := S.map ⟨Subtype.val, Subtype.val_injective⟩
  have hk_mem : k.1 ∈ SV := Finset.mem_map.mpr ⟨k, hkS, rfl⟩
  have hdep_not : depot ∉ SV := fun hmem ↦
    let ⟨c, _, hc⟩ := Finset.mem_map.mp hmem; c.2 hc
  have hsum := Finset.sum_congr (rfl : SV = SV) fun i _ ↦ h.flow_conservation k i
  have hRHS : (∑ i ∈ SV, if i = depot then (1 : ℝ) else if i = k.1 then -1 else 0) = -1 := by
    calc (∑ i ∈ SV, if i = depot then (1 : ℝ) else if i = k.1 then -1 else 0)
        = ∑ i ∈ SV, if i = k.1 then (-1 : ℝ) else 0 := Finset.sum_congr rfl fun i hi ↦ by
            by_cases hdep : i = depot
            · exact (hdep_not (hdep ▸ hi)).elim
            · simp [hdep]
      _ = -1 := by simp [Finset.sum_ite_eq', hk_mem]
  have hout : (∑ i ∈ SV, ∑ a : NetworkArc D with a.1.1 = i, y k a) =
      ∑ a : NetworkArc D, if a.1.1 ∈ SV then y k a else 0 := by
    simp_rw [Finset.sum_filter]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp [eq_comm]
  have hin : (∑ i ∈ SV, ∑ a : NetworkArc D with a.1.2 = i, y k a) =
      ∑ a : NetworkArc D, if a.1.2 ∈ SV then y k a else 0 := by
    simp_rw [Finset.sum_filter]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp [eq_comm]
  rw [Finset.sum_sub_distrib, hout, hin, hRHS] at hsum
  have hcut_y : (1 : ℝ) = ∑ a : NetworkArc D,
      ((if a.1.2 ∈ SV then y k a else 0) - (if a.1.1 ∈ SV then y k a else 0)) := by
    rw [Finset.sum_sub_distrib]; linarith
  rw [hcut_y, show (∑ a : NetworkArc D with a.1.1 ∉ S.map ⟨Subtype.val, Subtype.val_injective⟩ ∧
      a.1.2 ∈ S.map ⟨Subtype.val, Subtype.val_injective⟩, x a) =
      ∑ a : NetworkArc D, if a.1.1 ∉ SV ∧ a.1.2 ∈ SV then x a else 0 from
    Finset.sum_filter _ _]
  refine Finset.sum_le_sum fun a _ ↦ ?_
  by_cases h1 : a.1.1 ∈ SV <;> by_cases h2 : a.1.2 ∈ SV
  · simp [h1, h2]
  · suffices -y k a ≤ 0 by simpa [h1, h2]
    exact neg_nonpos.mpr (h.y_nonneg k a)
  · suffices y k a ≤ x a by simpa [h1, h2]
    exact h.y_le_x k a
  · simp [h1, h2]

/-- Embedding of any single-vehicle route flow into `IsMultiVehicleRouteFlow` over `Unit`. -/
theorem IsRouteFlow.toIsMultiVehicleRouteFlow {V : Type*} [Fintype V] [DecidableEq V]
    {D : Digraph V} [DecidableRel D.Adj] {depot : V}
    {x : NetworkArc D → ℝ} {y : Customer depot → NetworkArc D → ℝ}
    (h : IsRouteFlow D depot x y) (γ : Finset (Customer depot) → ℝ)
    (hγ : ∀ S, S.Nonempty → γ S ≤ 1) :
    IsMultiVehicleRouteFlow D depot γ (fun _ : Unit ↦ x) (fun _ : Unit ↦ y) := by
  refine ⟨fun _ a ↦ h.x_mem_zero_one a, fun _ k a ↦ h.y_nonneg k a,
    fun _ i ↦ (h.out_sum_x i).trans (h.in_sum_x i).symm,
    fun k ↦ by simpa using h.out_sum_x k.1, fun _ ↦ (h.out_sum_x depot).le,
    fun k i ↦ by simpa using h.flow_conservation k i, fun _ k a ↦ h.y_le_x k a,
    fun S hS ↦ by simpa using (hγ S hS).trans (cutset_ge_one_of_isRouteFlow h S hS)⟩

end MultiVehicleVRP

/-! ### Section 5: Non-Vacuity and Non-Tautology Witnesses -/

section Witnesses

/-- Sample weights for the 2-customer, 2-sample waiting SAA witness. -/
@[expose] noncomputable def waitingWitnessWeights : Fin 2 → TimeWindowWeights := fun _ ↦
  { aW := 1 / 4, aL := 1, aU := 1 / 2
    aW_pos := by norm_num, aL_pos := by norm_num, aU_pos := by norm_num
    aW_le_one := by norm_num, aL_le_one := by norm_num, aU_le_one := by norm_num }

/-- Two-sample arc travel times (`![1, 2]` and `![4, 1]`) for the waiting SAA witness. -/
@[expose] noncomputable def waitingWitnessArcTimes : Fin 2 → Fin 2 → ℝ | 0 => ![1, 2] | 1 => ![4, 1]
/-- Lower bounds `![2, 0]` forcing waiting in sample 0 at customer 1. -/
@[expose] noncomputable def waitingWitnessL : Fin 2 → ℝ := ![2, 0]
/-- Upper bounds `![3, 4]` for the waiting SAA witness. -/
@[expose] noncomputable def waitingWitnessU : Fin 2 → ℝ := ![3, 4]
/-- Exact waiting service start times `T k q` for the waiting SAA witness. -/
@[expose] noncomputable def waitingWitnessT : Fin 2 → Fin 2 → ℝ | 0 => ![2, 4] | 1 => ![4, 5]
/-- Exact tardiness slacks `v k q` for the waiting SAA witness. -/
@[expose] noncomputable def waitingWitnessV : Fin 2 → Fin 2 → ℝ | 0 => ![0, 1] | 1 => ![0, 1]

/-- Concrete 2-customer, 2-sample waiting SAA witness verifying `recStartTime_eq_sup`,
`IsWaitingSAAPrimalFeasible`, objective equivalence, and a negative slack non-tautology check. -/
theorem waiting_saa_witness :
    recStartTime (waitingWitnessArcTimes 0) waitingWitnessL 2 =
      Finset.sup' (Finset.range 3) ⟨0, by simp⟩
        (recStartBranch (waitingWitnessArcTimes 0) waitingWitnessL 2) ∧
    recStartTime (waitingWitnessArcTimes 0) waitingWitnessL 2 = 4 ∧
    IsWaitingSAAPrimalFeasible waitingWitnessArcTimes waitingWitnessL waitingWitnessU
      waitingWitnessT waitingWitnessV ∧
    waitingSAAPrimalObj waitingWitnessWeights waitingWitnessL waitingWitnessU waitingWitnessV =
      waitingSAACost waitingWitnessArcTimes waitingWitnessWeights waitingWitnessL
        waitingWitnessU ∧
    ¬ IsWaitingSAAPrimalFeasible waitingWitnessArcTimes waitingWitnessL waitingWitnessU
      waitingWitnessT (fun _ _ ↦ 0) := by
  have hsup := recStartTime_eq_sup (waitingWitnessArcTimes 0) waitingWitnessL (k := 2) (by decide)
  have hval01 : recStartTime (waitingWitnessArcTimes 0) waitingWitnessL 1 = 2 := by
    rw [recStartTime_succ_of_lt _ _ (by decide), recStartTime_zero]
    norm_num [waitingWitnessArcTimes, waitingWitnessL]
  have hval02 : recStartTime (waitingWitnessArcTimes 0) waitingWitnessL 2 = 4 := by
    rw [recStartTime_succ_of_lt _ _ (by decide), hval01]
    norm_num [waitingWitnessArcTimes, waitingWitnessL]
  have hT_eq : waitingWitnessT = fun k q ↦
      recStartTime (waitingWitnessArcTimes q) waitingWitnessL (k.val + 1) := by
    ext k q; fin_cases k <;> fin_cases q <;>
      norm_num [waitingWitnessT, waitingWitnessArcTimes, waitingWitnessL]
  have hV_eq : waitingWitnessV = fun k q ↦
      tardiness (recStartTime (waitingWitnessArcTimes q) waitingWitnessL (k.val + 1))
        (waitingWitnessU k) := by
    ext k q; fin_cases k <;> fin_cases q <;>
      norm_num [waitingWitnessV, tardiness_def, waitingWitnessArcTimes, waitingWitnessL,
        waitingWitnessU]
  have hlu : ∀ k : Fin 2, IsWindowFeasible (waitingWitnessL k) (waitingWitnessU k) := fun k ↦ by
    fin_cases k <;> simp [isWindowFeasible_iff, waitingWitnessL, waitingWitnessU]; norm_num
  have hfeas : IsWaitingSAAPrimalFeasible waitingWitnessArcTimes waitingWitnessL waitingWitnessU
      waitingWitnessT waitingWitnessV := by
    rw [hT_eq, hV_eq]; exact isWaitingSAAPrimalFeasible_canonical waitingWitnessArcTimes hlu
  have hobj : waitingSAAPrimalObj waitingWitnessWeights waitingWitnessL waitingWitnessU
      waitingWitnessV = waitingSAACost waitingWitnessArcTimes waitingWitnessWeights
        waitingWitnessL waitingWitnessU := by
    rw [hV_eq]; exact waitingSAAPrimalObj_canonical_eq waitingWitnessArcTimes waitingWitnessWeights
      waitingWitnessL waitingWitnessU
  have hnot : ¬ IsWaitingSAAPrimalFeasible waitingWitnessArcTimes waitingWitnessL waitingWitnessU
      waitingWitnessT (fun _ _ ↦ 0) := fun hf ↦ by
    have hbad := hf.2.2.1 0 1; norm_num [waitingWitnessT, waitingWitnessU] at hbad
  exact ⟨hsup, hval02, hfeas, hobj, hnot⟩

end Witnesses

end Papers.arxiv_2508_01032

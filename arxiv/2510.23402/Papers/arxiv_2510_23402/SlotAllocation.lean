module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thinh Hoang, Daniel Delahaye, "A Sequential
   Planning Framework for the Operational Reality of Interacting Air Traffic Flow Regulations
   and Traffic Flow Programs", arXiv:2510.23402, https://arxiv.org/abs/2510.23402v1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Sort
public import Papers.arxiv_2510_23402.Regulations

import Mathlib.Data.List.Pairwise
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# FPFS Slot Allocation, Sequential Plan Objective, and Regulation Cascading

FPFS FIFO slot allocation, post-regulation rolling-hour demand bounds, sequential regulation plans,
scalar objective $J(s)$, step-improvement telescoping, and cascading order sensitivity for Hoang and
Delahaye (`arXiv:2510.23402v1`).

## Main declarations

- `Papers.arxiv_2510_23402.FlowRegulation.slotSpacing`,
  `Papers.arxiv_2510_23402.TrafficSchedule.regulatedFlights`,
  `Papers.arxiv_2510_23402.TrafficSchedule.orderedRegulatedFlights`,
  `Papers.arxiv_2510_23402.TrafficSchedule.fpfsSlotIndices`,
  `Papers.arxiv_2510_23402.TrafficSchedule.fpfsFlightDelay`,
  `Papers.arxiv_2510_23402.TrafficSchedule.applyFlowRegulation`: FPFS FIFO slot allocation,
  nonnegative delays, inter-flight spacing, and strict FIFO order preservation.
- `Papers.arxiv_2510_23402.TrafficSchedule.card_regulatedFlights_entering_rollingWindow_le_rate`,
  `Papers.arxiv_2510_23402.TrafficSchedule.applyRegulation_rollingDemand_le_rate_of_interior`,
  `Papers.arxiv_2510_23402.exists_trailingBin_regulated_demand_gt_rate`: post-regulation demand
  bounds and trailing-bin boundary counterexample.
- `Papers.arxiv_2510_23402.RegulationPlan`, `Papers.arxiv_2510_23402.TrafficSchedule.applyPlan`,
  `Papers.arxiv_2510_23402.netFlightDelay`, `Papers.arxiv_2510_23402.planObjective`,
  `Papers.arxiv_2510_23402.sum_stepImprovement_eq`,
  `Papers.arxiv_2510_23402.exists_regulation_cascading_order_sensitive`: sequential plans,
  objective $J(s)$, telescoping step improvements, and cascading order sensitivity.

## Source correspondence

`main.tex` (`arXiv:2510.23402v1`), Sections 3.2, 3.3.1–3.3.3, and
3.5–3.6.

## Formalization Notes

Section 3.3.1 (line 247 of `arXiv:2510.23402v1`) states $D_{v_c,t}^{(\rho)} \le \tau_c$ for all
$t \in I_c^{\mathrm{eff}}$. While FPFS bounds regulated entries from $\mathcal{F}_c$ per rolling
hour by $\tau_c$, and $D_{v_c,t}^{(\rho)} \le \tau_c$ holds on interior bins
($t + 3 \le t_{f,c} + \Delta_r$) and when $[b_c, b_c + 3\Delta)$ has no entries, trailing bins in
$I_c^{\mathrm{eff}}$ can exceed $\tau_c$ (`exists_trailingBin_regulated_demand_gt_rate`).
-/

@[expose] public section
noncomputable section

namespace Papers.arxiv_2510_23402

open Set

/-! ### 1. Slot Spacing, Anchored Slot Sequence, and Regulated Flight Ordering -/

namespace Regulation
variable {V : Type*} (ρ : Regulation V)
/-- Inter-slot spacing $\sigma_c = 60 / \tau_c$ (minutes) of a volume-wide regulation $\rho$. -/
def slotSpacing : ℝ := 60 / (ρ.rate : ℝ)
lemma slotSpacing_def : ρ.slotSpacing = 60 / (ρ.rate : ℝ) := rfl
lemma slotSpacing_pos {ρ : Regulation V} (h : 1 ≤ ρ.rate) : 0 < ρ.slotSpacing :=
  div_pos (by norm_num) (by exact_mod_cast Nat.succ_le_iff.mp h)
lemma rate_mul_slotSpacing {ρ : Regulation V} (h : 1 ≤ ρ.rate) :
    (ρ.rate : ℝ) * ρ.slotSpacing = 4 * binWidth := by
  have hr : (ρ.rate : ℝ) ≠ 0 := by exact_mod_cast (Nat.pos_of_ne_zero (by omega)).ne'
  rw [slotSpacing_def, binWidth_def, mul_div_cancel₀ _ hr]; norm_num
/-- Anchored slot timestamp $s_{c,k} = a_c + k \sigma_c$ for $k \in \mathbb{N}$. -/
def slotTime (m : RegulationMargins) (k : ℕ) : ℝ := ρ.windowStart m + (k : ℝ) * ρ.slotSpacing
lemma slotTime_def (m : RegulationMargins) (k : ℕ) :
    ρ.slotTime m k = ρ.windowStart m + (k : ℝ) * ρ.slotSpacing := rfl
@[simp] lemma slotTime_zero (m : RegulationMargins) : ρ.slotTime m 0 = ρ.windowStart m := by
  simp [slotTime]
end Regulation

namespace FlowRegulation
variable {V F : Type*} (ρ : FlowRegulation V F)
/-- Inter-slot spacing $\sigma_c = 60 / \tau_c$ (minutes) of a flow-scoped regulation $\rho$. -/
def slotSpacing : ℝ := 60 / (ρ.rate : ℝ)
lemma slotSpacing_def : ρ.slotSpacing = 60 / (ρ.rate : ℝ) := rfl
lemma slotSpacing_pos {ρ : FlowRegulation V F} (h : 1 ≤ ρ.rate) : 0 < ρ.slotSpacing :=
  ρ.toRegulation.slotSpacing_pos h
lemma rate_mul_slotSpacing {ρ : FlowRegulation V F} (h : 1 ≤ ρ.rate) :
    (ρ.rate : ℝ) * ρ.slotSpacing = 4 * binWidth := ρ.toRegulation.rate_mul_slotSpacing h
/-- Anchored slot timestamp $s_{c,k} = a_c + k \sigma_c$ for $k \in \mathbb{N}$. -/
def slotTime (m : RegulationMargins) (k : ℕ) : ℝ :=
  ρ.toRegulation.windowStart m + (k : ℝ) * ρ.slotSpacing
lemma slotTime_def (m : RegulationMargins) (k : ℕ) :
    ρ.slotTime m k = ρ.toRegulation.windowStart m + (k : ℝ) * ρ.slotSpacing := rfl
@[simp] lemma slotTime_zero (m : RegulationMargins) :
    ρ.slotTime m 0 = ρ.toRegulation.windowStart m := by simp [slotTime]
end FlowRegulation

namespace TrafficSchedule

section RegulatedSet
variable {V F : Type*} [DecidableEq V] (S : TrafficSchedule V F)
/-- Subset $\mathcal{F}_c$ of flights in `ρ.scope` traversing `ρ.volume` with planned entry in
$W_c^{\mathrm{eff}} = [a_c, b_c)$. -/
def regulatedFlights (ρ : FlowRegulation V F) (m : RegulationMargins) : Finset F := by
  classical exact ρ.scope.filter fun f ↦
    ρ.volume ∈ S.footprint f ∧ S.entryTime ρ.volume f ∈ ρ.toRegulation.effectiveWindow m
@[simp, grind =] lemma mem_regulatedFlights_iff (ρ : FlowRegulation V F) (m : RegulationMargins)
    (f : F) : f ∈ S.regulatedFlights ρ m ↔ f ∈ ρ.scope ∧ ρ.volume ∈ S.footprint f ∧
      S.entryTime ρ.volume f ∈ ρ.toRegulation.effectiveWindow m := by
  classical simp [regulatedFlights]
lemma mem_regulatedFlights_toFlowRegulation_iff [Fintype F] (r : Regulation V)
    (m : RegulationMargins) (f : F) : f ∈ S.regulatedFlights r.toFlowRegulation m ↔
      r.volume ∈ S.footprint f ∧ S.entryTime r.volume f ∈ r.effectiveWindow m := by
  simp [Regulation.toFlowRegulation_def, FlowRegulation.toRegulation_def]
end RegulatedSet

section EntryOrder
variable {V F : Type*} [LinearOrder F] (S : TrafficSchedule V F) (v : V)
/-- Lexicographic planned-entry order at volume `v` with deterministic tie-breaking on `F`. -/
def entryOrder (f g : F) : Prop :=
  S.entryTime v f < S.entryTime v g ∨ (S.entryTime v f = S.entryTime v g ∧ f ≤ g)
/-- Transitivity of `TrafficSchedule.entryOrder`. -/
instance instIsTransEntryOrder : IsTrans F (S.entryOrder v) := ⟨fun _ _ _ a b ↦ by
  rcases a with h | ⟨e, h⟩ <;> rcases b with h' | ⟨e', h'⟩
  exacts [Or.inl (h.trans h'), Or.inl (e' ▸ h), Or.inl (e.symm ▸ h'),
    Or.inr ⟨e.trans e', h.trans h'⟩]⟩
/-- Antisymmetry of `TrafficSchedule.entryOrder`. -/
instance instAntisymmEntryOrder : Std.Antisymm (S.entryOrder v) := ⟨fun _ _ a b ↦ by
  rcases a with h | ⟨e, h⟩ <;> rcases b with h' | ⟨e', h'⟩
  exacts [absurd (h.trans h') (lt_irrefl _), absurd (e' ▸ h) (lt_irrefl _),
    absurd (e ▸ h') (lt_irrefl _), le_antisymm h h']⟩
/-- Totality of `TrafficSchedule.entryOrder`. -/
instance instTotalEntryOrder : Std.Total (S.entryOrder v) := ⟨fun f g ↦
  (lt_trichotomy (S.entryTime v f) (S.entryTime v g)).elim (Or.inl ∘ Or.inl) fun h ↦
    h.elim (fun e ↦ (le_total f g).imp (fun h ↦ Or.inr ⟨e, h⟩) fun h ↦ Or.inr ⟨e.symm, h⟩)
      (Or.inr ∘ Or.inl)⟩
end EntryOrder

section SlotAux
variable {V F : Type*}
/-- One-step FIFO slot transition
$m_j = \max\{m_{j-1} + 1, \lceil (e_{v_c,f} - s_{c,0}) / \sigma_c \rceil\}$. -/
def fpfsStepSlot (S : TrafficSchedule V F) (ρ : FlowRegulation V F) (m : RegulationMargins)
    (prev : ℤ) (f : F) : ℤ :=
  max (prev + 1) ⌈(S.entryTime ρ.volume f - ρ.toRegulation.windowStart m) / ρ.slotSpacing⌉
/-- Recursive FIFO slot-index list along a flight queue starting after slot `prev`. -/
def fpfsSlotIndicesAux (S : TrafficSchedule V F) (ρ : FlowRegulation V F)
    (m : RegulationMargins) : ℤ → List F → List ℤ
  | _, [] => []
  | prev, f :: fs =>
    let mj := S.fpfsStepSlot ρ m prev f
    mj :: S.fpfsSlotIndicesAux ρ m mj fs

variable (S : TrafficSchedule V F) (ρ : FlowRegulation V F) (m : RegulationMargins)
private lemma length_fpfsSlotIndicesAux (prev : ℤ) (fs : List F) :
    (S.fpfsSlotIndicesAux ρ m prev fs).length = fs.length := by
  induction fs generalizing prev with | nil => rfl | cons _ _ ih => simp [fpfsSlotIndicesAux, ih]
private lemma fpfsSlotIndicesAux_zero (prev : ℤ) (fs : List F) (h0 : 0 < fs.length) :
    (S.fpfsSlotIndicesAux ρ m prev fs)[0]'(by rwa [length_fpfsSlotIndicesAux]) =
      S.fpfsStepSlot ρ m prev (fs[0]'h0) := by cases fs <;> [simp at h0; rfl]
private lemma getElem_fpfsSlotIndicesAux_ge_step (prev : ℤ) (fs : List F) (j : ℕ)
    (hj : j < (S.fpfsSlotIndicesAux ρ m prev fs).length) :
    prev + (j : ℤ) + 1 ≤ (S.fpfsSlotIndicesAux ρ m prev fs)[j] ∧
      ⌈(S.entryTime ρ.volume (fs[j]'(by simpa [length_fpfsSlotIndicesAux] using hj)) -
          ρ.toRegulation.windowStart m) / ρ.slotSpacing⌉ ≤
        (S.fpfsSlotIndicesAux ρ m prev fs)[j] := by
  induction fs generalizing prev j with
  | nil => simp [fpfsSlotIndicesAux] at hj
  | cons f fs ih =>
    cases j with
    | zero =>
      simp only [fpfsSlotIndicesAux, List.getElem_cons_zero, Nat.cast_zero, add_zero]
      exact ⟨le_max_left _ _, le_max_right _ _⟩
    | succ j =>
      have ⟨hge, hceil⟩ := ih (S.fpfsStepSlot ρ m prev f) j (by simpa [fpfsSlotIndicesAux] using hj)
      have hp : prev + 1 ≤ S.fpfsStepSlot ρ m prev f := le_max_left _ _
      simp only [fpfsSlotIndicesAux, List.getElem_cons_succ]; exact ⟨by push_cast; omega, hceil⟩
private lemma getElem_succ_fpfsSlotIndicesAux (prev : ℤ) (fs : List F) (j : ℕ)
    (hj : j + 1 < fs.length) :
    (S.fpfsSlotIndicesAux ρ m prev fs)[j + 1]'(by rwa [length_fpfsSlotIndicesAux]) =
      S.fpfsStepSlot ρ m
        ((S.fpfsSlotIndicesAux ρ m prev fs)[j]'(by rw [length_fpfsSlotIndicesAux]; omega))
        (fs[j + 1]'hj) := by
  induction fs generalizing prev j with
  | nil => simp at hj
  | cons f fs ih =>
    cases j with
    | zero => rcases fs with _ | ⟨_, _⟩ <;> [simp at hj; rfl]
    | succ j => exact ih (S.fpfsStepSlot ρ m prev f) j (Nat.lt_of_succ_lt_succ hj)
end SlotAux

/-! ### 2. FPFS FIFO Slot-Index Recursion, Delays, and Order Preservation -/

section FPFSQueue
variable {V F : Type*} [DecidableEq V] [LinearOrder F] (S : TrafficSchedule V F)
  (ρ : FlowRegulation V F) (m : RegulationMargins)
/-- Regulated flights ordered deterministically by nondecreasing planned entry time at
`ρ.volume`. -/
def orderedRegulatedFlights : List F :=
  by classical exact (S.regulatedFlights ρ m).sort (S.entryOrder ρ.volume)
theorem orderedRegulatedFlights_nodup : (S.orderedRegulatedFlights ρ m).Nodup := by
  classical exact (S.regulatedFlights ρ m).sort_nodup (S.entryOrder ρ.volume)
@[simp, grind =] theorem mem_orderedRegulatedFlights_iff (f : F) :
    f ∈ S.orderedRegulatedFlights ρ m ↔ f ∈ S.regulatedFlights ρ m := by
  classical exact (S.regulatedFlights ρ m).mem_sort (S.entryOrder ρ.volume)
@[simp, grind =] theorem length_orderedRegulatedFlights :
    (S.orderedRegulatedFlights ρ m).length = (S.regulatedFlights ρ m).card := by
  classical exact (S.regulatedFlights ρ m).length_sort (S.entryOrder ρ.volume)
theorem pairwise_orderedRegulatedFlights : (S.orderedRegulatedFlights ρ m).Pairwise fun f g ↦
    S.entryTime ρ.volume f < S.entryTime ρ.volume g ∨
      (S.entryTime ρ.volume f = S.entryTime ρ.volume g ∧ f < g) := by
  classical
  exact (((S.regulatedFlights ρ m).pairwise_sort (S.entryOrder ρ.volume)).and
    (S.orderedRegulatedFlights_nodup ρ m)).imp fun ⟨hord, hne⟩ ↦
      hord.imp_right fun ⟨heq, hle⟩ ↦ ⟨heq, lt_of_le_of_ne hle hne⟩
theorem pairwise_entryTime_le_orderedRegulatedFlights :
    (S.orderedRegulatedFlights ρ m).Pairwise fun f g ↦
      S.entryTime ρ.volume f ≤ S.entryTime ρ.volume g :=
  (S.pairwise_orderedRegulatedFlights ρ m).imp fun h ↦ h.elim le_of_lt fun ⟨heq, _⟩ ↦ heq.le
private lemma orderedRegulatedFlights_eq_of_pairwise {l : List F} (hnd : l.Nodup)
    (hmem : ∀ f, f ∈ l ↔ f ∈ S.regulatedFlights ρ m) (hpw : l.Pairwise (S.entryOrder ρ.volume)) :
    S.orderedRegulatedFlights ρ m = l := by
  classical
  exact ((List.perm_ext_iff_of_nodup (S.orderedRegulatedFlights_nodup ρ m) hnd).mpr fun f ↦
    by rw [S.mem_orderedRegulatedFlights_iff ρ m, hmem]).eq_of_pairwise'
      ((S.regulatedFlights ρ m).pairwise_sort (S.entryOrder ρ.volume)) hpw

/-- Slot-index sequence $(m_1, \dots, m_{N_c})$ from $m_0 = -1$ along `orderedRegulatedFlights`. -/
def fpfsSlotIndices : List ℤ := S.fpfsSlotIndicesAux ρ m (-1) (S.orderedRegulatedFlights ρ m)
@[simp, grind =] lemma length_fpfsSlotIndices :
    (S.fpfsSlotIndices ρ m).length = (S.orderedRegulatedFlights ρ m).length :=
  S.length_fpfsSlotIndicesAux ρ m (-1) _
theorem fpfsSlotIndices_zero (h0 : 0 < (S.orderedRegulatedFlights ρ m).length) :
    (S.fpfsSlotIndices ρ m)[0]'(by rwa [length_fpfsSlotIndices]) =
      max 0 ⌈(S.entryTime ρ.volume ((S.orderedRegulatedFlights ρ m)[0]'h0) -
        ρ.toRegulation.windowStart m) / ρ.slotSpacing⌉ := by
  have heq : (S.fpfsSlotIndices ρ m)[0]'(by rwa [length_fpfsSlotIndices]) =
      (S.fpfsSlotIndicesAux ρ m (-1) (S.orderedRegulatedFlights ρ m))[0]'(by
        rwa [length_fpfsSlotIndicesAux]) := rfl
  rw [heq, S.fpfsSlotIndicesAux_zero ρ m (-1) _ h0]; simp [fpfsStepSlot]
theorem fpfsSlotIndices_succ {j : ℕ} (hj : j + 1 < (S.orderedRegulatedFlights ρ m).length) :
    (S.fpfsSlotIndices ρ m)[j + 1]'(by rwa [length_fpfsSlotIndices]) =
      max (((S.fpfsSlotIndices ρ m)[j]'(by rw [length_fpfsSlotIndices]; omega)) + 1)
        ⌈(S.entryTime ρ.volume ((S.orderedRegulatedFlights ρ m)[j + 1]'hj) -
          ρ.toRegulation.windowStart m) / ρ.slotSpacing⌉ :=
  S.getElem_succ_fpfsSlotIndicesAux ρ m (-1) _ j hj
theorem fpfsSlotIndices_add_one_le_succ {j : ℕ}
    (hj : j + 1 < (S.orderedRegulatedFlights ρ m).length) :
    (S.fpfsSlotIndices ρ m)[j]'(by rw [length_fpfsSlotIndices]; omega) + 1 ≤
      (S.fpfsSlotIndices ρ m)[j + 1]'(by rwa [length_fpfsSlotIndices]) := by
  rw [S.fpfsSlotIndices_succ ρ m hj]; exact le_max_left _ _
theorem fpfsSlotIndices_nonneg_and_strictMono :
    (∀ j : Fin (S.fpfsSlotIndices ρ m).length, 0 ≤ (S.fpfsSlotIndices ρ m)[j.1]) ∧
      StrictMono (fun j : Fin (S.fpfsSlotIndices ρ m).length ↦ (S.fpfsSlotIndices ρ m)[j.1]) := by
  refine ⟨fun j ↦ ?_, fun ⟨i, hi⟩ ⟨j, hj⟩ hij ↦ ?_⟩
  · dsimp only [fpfsSlotIndices]
    have := (S.getElem_fpfsSlotIndicesAux_ge_step ρ m (-1) _ j.1 j.2).1; omega
  · change i < j at hij; induction j with
    | zero => omega
    | succ j ih =>
      have := S.fpfsSlotIndices_add_one_le_succ ρ m (by rwa [← S.length_fpfsSlotIndices ρ m])
      rcases Nat.lt_succ_iff_lt_or_eq.mp hij with hlt | rfl
      · have hprev := ih (Nat.lt_of_succ_lt hj) hlt; dsimp only at hprev ⊢; omega
      · dsimp only; omega

/-- Assigned FPFS slot index $m_j$ for flight $f$ (`0` when $f \notin \mathcal{F}_c$). -/
def fpfsSlotIndex (f : F) : ℤ :=
  let idx := (S.orderedRegulatedFlights ρ m).idxOf f
  if h : idx < (S.fpfsSlotIndices ρ m).length then (S.fpfsSlotIndices ρ m)[idx] else 0
lemma fpfsSlotIndex_getElem_ordered {j : ℕ} (hj : j < (S.orderedRegulatedFlights ρ m).length) :
    S.fpfsSlotIndex ρ m ((S.orderedRegulatedFlights ρ m)[j]) =
      (S.fpfsSlotIndices ρ m)[j]'(by rwa [length_fpfsSlotIndices]) := by
  have hidx := (S.orderedRegulatedFlights_nodup ρ m).idxOf_getElem j hj
  have hcard : j < (S.regulatedFlights ρ m).card := by rwa [← S.length_orderedRegulatedFlights ρ m]
  simp [fpfsSlotIndex, hidx, hcard]
private lemma exists_fin_ordered_of_mem {f : F} (hf : f ∈ S.regulatedFlights ρ m) :
    ∃ i : Fin (S.orderedRegulatedFlights ρ m).length, (S.orderedRegulatedFlights ρ m)[i.1] = f ∧
      S.fpfsSlotIndex ρ m f =
        (S.fpfsSlotIndices ρ m)[i.1]'(by rw [length_fpfsSlotIndices]; exact i.2) := by
  have hi := List.idxOf_lt_length_of_mem ((S.mem_orderedRegulatedFlights_iff ρ m f).mpr hf)
  have hfi : (S.orderedRegulatedFlights ρ m)[(S.orderedRegulatedFlights ρ m).idxOf f] = f :=
    List.getElem_idxOf hi
  exact ⟨⟨_, hi⟩, hfi, by rw [← S.fpfsSlotIndex_getElem_ordered ρ m hi, hfi]⟩
theorem injOn_fpfsSlotIndex : Set.InjOn (S.fpfsSlotIndex ρ m) (S.regulatedFlights ρ m) := by
  intro f hf g hg heq
  obtain ⟨i, rfl, hi⟩ := S.exists_fin_ordered_of_mem ρ m hf
  obtain ⟨j, rfl, hj⟩ := S.exists_fin_ordered_of_mem ρ m hg
  let fi : Fin (S.fpfsSlotIndices ρ m).length := ⟨i.1, by rw [length_fpfsSlotIndices]; exact i.2⟩
  let fj : Fin (S.fpfsSlotIndices ρ m).length := ⟨j.1, by rw [length_fpfsSlotIndices]; exact j.2⟩
  have hij := (S.fpfsSlotIndices_nonneg_and_strictMono ρ m).2.injective
    (show (S.fpfsSlotIndices ρ m)[fi.1] = (S.fpfsSlotIndices ρ m)[fj.1] by rwa [hi, hj] at heq)
  have hij' : i = j := Fin.ext (show fi.1 = fj.1 from congrArg Fin.val hij)
  simp [hij']

/-- Post-regulation realized entry time $\hat{e}_{v_c,f}^{(\rho)}$ at `ρ.volume`. -/
def fpfsRealizedEntryTime (f : F) : ℝ := by
  classical exact if f ∈ S.regulatedFlights ρ m then
    ρ.toRegulation.windowStart m + (S.fpfsSlotIndex ρ m f : ℝ) * ρ.slotSpacing
  else S.entryTime ρ.volume f
lemma fpfsRealizedEntryTime_of_mem {f : F} (hf : f ∈ S.regulatedFlights ρ m) :
    S.fpfsRealizedEntryTime ρ m f =
      ρ.toRegulation.windowStart m + (S.fpfsSlotIndex ρ m f : ℝ) * ρ.slotSpacing := by
  classical simp [fpfsRealizedEntryTime, hf]
lemma fpfsRealizedEntryTime_of_not_mem {f : F} (hf : f ∉ S.regulatedFlights ρ m) :
    S.fpfsRealizedEntryTime ρ m f = S.entryTime ρ.volume f := by
  classical simp [fpfsRealizedEntryTime, hf]
/-- Concrete FPFS delay $d_f^{(\rho)} = \hat{e}_{v_c,f}^{(\rho)} - e_{v_c,f}$ (`0` off
$\mathcal{F}_c$). -/
def fpfsFlightDelay (f : F) : ℝ := S.fpfsRealizedEntryTime ρ m f - S.entryTime ρ.volume f
theorem fpfsFlightDelay_eq_zero_of_not_mem {f : F} (hf : f ∉ S.regulatedFlights ρ m) :
    S.fpfsFlightDelay ρ m f = 0 := by
  rw [fpfsFlightDelay, S.fpfsRealizedEntryTime_of_not_mem ρ m hf, sub_self]
/-- Post-regulation schedule shifting each flight's trajectory by `S.fpfsFlightDelay ρ m`. -/
def applyFlowRegulation : TrafficSchedule V F := S.shiftDelays (S.fpfsFlightDelay ρ m)
@[simp, grind =] lemma applyFlowRegulation_route : (S.applyFlowRegulation ρ m).route = S.route :=
  rfl
@[simp, grind =] lemma applyFlowRegulation_footprint (f : F) :
    (S.applyFlowRegulation ρ m).footprint f = S.footprint f := rfl
@[simp, grind =] lemma applyFlowRegulation_entryTime (v : V) (f : F) :
    (S.applyFlowRegulation ρ m).entryTime v f = S.entryTime v f + S.fpfsFlightDelay ρ m f := rfl
/-- At the regulated volume `ρ.volume`, `applyFlowRegulation` realizes `fpfsRealizedEntryTime`. -/
theorem applyFlowRegulation_entryTime_volume (f : F) :
    (S.applyFlowRegulation ρ m).entryTime ρ.volume f = S.fpfsRealizedEntryTime ρ m f := by
  rw [applyFlowRegulation_entryTime, fpfsFlightDelay, add_sub_cancel]

private lemma fpfsFlightDelay_of_ordered {l : List F} (hord : S.orderedRegulatedFlights ρ m = l)
    (f : F) : S.fpfsFlightDelay ρ m f = if h : f ∈ l then
      ρ.toRegulation.windowStart m +
        ((S.fpfsSlotIndicesAux ρ m (-1) l)[l.idxOf f]'(by
          rw [S.length_fpfsSlotIndicesAux]; exact List.idxOf_lt_length_of_mem h) : ℝ) *
          ρ.slotSpacing - S.entryTime ρ.volume f else 0 := by
  have hmem : f ∈ S.regulatedFlights ρ m ↔ f ∈ l := by
    rw [← S.mem_orderedRegulatedFlights_iff ρ m, hord]
  by_cases hf : f ∈ l
  · have hlt : l.idxOf f < (S.fpfsSlotIndicesAux ρ m (-1) l).length := by
      rw [S.length_fpfsSlotIndicesAux]; exact List.idxOf_lt_length_of_mem hf
    simp [fpfsFlightDelay, S.fpfsRealizedEntryTime_of_mem ρ m (hmem.mpr hf), fpfsSlotIndex,
      fpfsSlotIndices, hord, hf, hlt]
  · simp [S.fpfsFlightDelay_eq_zero_of_not_mem ρ m (mt hmem.mp hf), hf]
end FPFSQueue

section FPFSProps
variable {V F : Type*} [DecidableEq V] [LinearOrder F] (S : TrafficSchedule V F)
/-- Post-regulation schedule under a volume-wide regulation `r : Regulation V`. -/
def applyRegulation [Fintype F] (r : Regulation V) (m : RegulationMargins) : TrafficSchedule V F :=
  S.applyFlowRegulation r.toFlowRegulation m

theorem fpfsFlightDelay_nonneg {ρ : FlowRegulation V F} (hρ : 1 ≤ ρ.rate) (m : RegulationMargins)
    (f : F) : 0 ≤ S.fpfsFlightDelay ρ m f := by
  by_cases hf : f ∈ S.regulatedFlights ρ m
  · rw [fpfsFlightDelay, S.fpfsRealizedEntryTime_of_mem ρ m hf]
    obtain ⟨i, rfl, hidx⟩ := S.exists_fin_ordered_of_mem ρ m hf
    have hceil := (S.getElem_fpfsSlotIndicesAux_ge_step ρ m (-1) _ i.1
      (by rw [length_fpfsSlotIndicesAux]; exact i.2)).2
    have hle : (S.entryTime ρ.volume (S.orderedRegulatedFlights ρ m)[i.1] -
        ρ.toRegulation.windowStart m) / ρ.slotSpacing ≤
          (S.fpfsSlotIndex ρ m (S.orderedRegulatedFlights ρ m)[i.1] : ℝ) := by
      rw [hidx]; dsimp only [fpfsSlotIndices]; exact (Int.le_ceil _).trans (by exact_mod_cast hceil)
    linarith [(div_le_iff₀ (ρ.slotSpacing_pos hρ)).mp hle]
  · rw [S.fpfsFlightDelay_eq_zero_of_not_mem ρ m hf]

theorem slotSpacing_le_fpfsRealizedEntryTime_sub {ρ : FlowRegulation V F} (hρ : 1 ≤ ρ.rate)
    (m : RegulationMargins) {j : ℕ} (hj : j + 1 < (S.orderedRegulatedFlights ρ m).length) :
    ρ.slotSpacing ≤ S.fpfsRealizedEntryTime ρ m ((S.orderedRegulatedFlights ρ m)[j + 1]'hj) -
      S.fpfsRealizedEntryTime ρ m ((S.orderedRegulatedFlights ρ m)[j]'(by omega)) := by
  have hj0 : j < (S.orderedRegulatedFlights ρ m).length := by omega
  rw [S.fpfsRealizedEntryTime_of_mem ρ m ((S.mem_orderedRegulatedFlights_iff ρ m _).mp
      (List.getElem_mem hj)), S.fpfsRealizedEntryTime_of_mem ρ m
      ((S.mem_orderedRegulatedFlights_iff ρ m _).mp (List.getElem_mem hj0)),
    S.fpfsSlotIndex_getElem_ordered ρ m hj, S.fpfsSlotIndex_getElem_ordered ρ m hj0]
  have hstep : (((S.fpfsSlotIndices ρ m)[j]'(by rw [length_fpfsSlotIndices]; omega) : ℝ) + 1) ≤
      ((S.fpfsSlotIndices ρ m)[j + 1]'(by rwa [length_fpfsSlotIndices]) : ℝ) := by
    exact_mod_cast S.fpfsSlotIndices_add_one_le_succ ρ m hj
  nlinarith [(ρ.slotSpacing_pos hρ).le]

/-- Strict FIFO order preservation on $\mathcal{F}_c$. -/
theorem fpfsRealizedEntryTime_lt_of_entryTime_lt {ρ : FlowRegulation V F} (hρ : 1 ≤ ρ.rate)
    (m : RegulationMargins) {f g : F} (hf : f ∈ S.regulatedFlights ρ m)
    (hg : g ∈ S.regulatedFlights ρ m) (hlt : S.entryTime ρ.volume f < S.entryTime ρ.volume g) :
    S.fpfsRealizedEntryTime ρ m f < S.fpfsRealizedEntryTime ρ m g := by
  obtain ⟨i, rfl, hidx_i⟩ := S.exists_fin_ordered_of_mem ρ m hf
  obtain ⟨j, rfl, hidx_j⟩ := S.exists_fin_ordered_of_mem ρ m hg
  have hij : i.1 < j.1 := by
    by_contra hnot; rcases eq_or_lt_of_le (Nat.le_of_not_lt hnot) with heq | hji
    · rw [show j = i from Fin.ext heq] at hlt; exact lt_irrefl _ hlt
    · linarith [List.pairwise_iff_getElem.mp
        (S.pairwise_entryTime_le_orderedRegulatedFlights ρ m) j.1 i.1 j.2 i.2 hji]
  let fi : Fin (S.fpfsSlotIndices ρ m).length := ⟨i.1, by rw [length_fpfsSlotIndices]; exact i.2⟩
  let fj : Fin (S.fpfsSlotIndices ρ m).length := ⟨j.1, by rw [length_fpfsSlotIndices]; exact j.2⟩
  have hmlt : ((S.fpfsSlotIndices ρ m)[fi.1] : ℝ) < ((S.fpfsSlotIndices ρ m)[fj.1] : ℝ) := by
    exact_mod_cast (S.fpfsSlotIndices_nonneg_and_strictMono ρ m).2 (show fi < fj from hij)
  rw [S.fpfsRealizedEntryTime_of_mem ρ m hf, S.fpfsRealizedEntryTime_of_mem ρ m hg, hidx_i, hidx_j]
  nlinarith [ρ.slotSpacing_pos hρ]

/-! ### 3. Post-Regulation Rolling-Hour Demand Bounds and Trailing-Bin Counterexample -/

/-- At most $\tau_c$ regulated flights from `S.regulatedFlights ρ m` enter `ρ.volume` in any
rolling-hour window `[tΔ, (t + 4)Δ)` after FPFS when $\tau_c \ge 1$. -/
theorem card_regulatedFlights_entering_rollingWindow_le_rate {ρ : FlowRegulation V F}
    (hρ : 1 ≤ ρ.rate) (m : RegulationMargins) (t : ℤ) :
    (by classical exact ((S.regulatedFlights ρ m).filter fun f ↦
      (S.applyFlowRegulation ρ m).entryTime ρ.volume f ∈ rollingWindowInterval t).card) ≤
      ρ.rate := by
  classical
  have hσ := ρ.slotSpacing_pos hρ
  set α : ℝ := ((t : ℝ) * binWidth - ρ.toRegulation.windowStart m) / ρ.slotSpacing
  refine (Finset.card_le_card_of_injOn (S.fpfsSlotIndex ρ m)
    (t := Finset.Ico ⌈α⌉ (⌈α⌉ + (ρ.rate : ℤ))) (fun f hf ↦ ?_)
    ((S.injOn_fpfsSlotIndex ρ m).mono fun _ hf ↦ (Finset.mem_filter.mp hf).1)).trans_eq (by simp)
  rw [Finset.mem_coe, Finset.mem_filter] at hf
  rw [S.applyFlowRegulation_entryTime_volume ρ m f, S.fpfsRealizedEntryTime_of_mem ρ m hf.1,
    rollingWindowInterval_def, Set.mem_Ico] at hf
  have h4 : (((t + 4 : ℤ) : ℝ) * binWidth) =
      (t : ℝ) * binWidth + (ρ.rate : ℝ) * ρ.slotSpacing := by
    rw [ρ.rate_mul_slotSpacing hρ]; push_cast; ring
  have hlo : α ≤ (S.fpfsSlotIndex ρ m f : ℝ) := (div_le_iff₀ hσ).mpr (by linarith [hf.2.1])
  have hdiv := (lt_div_iff₀ hσ).mpr (show (S.fpfsSlotIndex ρ m f : ℝ) * ρ.slotSpacing <
    ((t : ℝ) * binWidth - ρ.toRegulation.windowStart m) + (ρ.rate : ℝ) * ρ.slotSpacing by
    linarith [hf.2.2, h4])
  rw [add_div, mul_div_cancel_right₀ _ hσ.ne'] at hdiv
  have hk_lt : (S.fpfsSlotIndex ρ m f : ℝ) < ((⌈α⌉ + (ρ.rate : ℤ) : ℤ) : ℝ) := by
    have := Int.le_ceil α; push_cast; linarith
  exact Finset.mem_coe.mpr (Finset.mem_Ico.mpr ⟨Int.ceil_le.mpr hlo, by exact_mod_cast hk_lt⟩)

private lemma applyRegulation_rollingDemand_le_rate_of_lt_end [Fintype F] {r : Regulation V}
    (hr : 1 ≤ r.rate) (m : RegulationMargins) {t : ℤ} (hlo : r.tStart - (m.deltaEarly : ℤ) ≤ t)
    (hhi : ∀ f : F, r.volume ∈ S.footprint f → S.entryTime r.volume f ∈ rollingWindowInterval t →
      S.entryTime r.volume f < r.windowEnd m) :
    (S.applyRegulation r m).rollingDemand r.volume t ≤ r.rate := by
  classical
  rw [(S.applyRegulation r m).rollingDemand_eq_card_rollingWindowInterval r.volume t]
  dsimp only [applyRegulation]
  refine (Finset.card_le_card fun f hf ↦ ?_).trans
    (S.card_regulatedFlights_entering_rollingWindow_le_rate (ρ := r.toFlowRegulation) hr m t)
  have ⟨hf1, hf2⟩ : r.volume ∈ S.footprint f ∧
      (S.applyFlowRegulation r.toFlowRegulation m).entryTime r.volume f ∈
        rollingWindowInterval t := by simpa using hf
  rw [Finset.mem_filter]; refine ⟨?_, hf2⟩; by_contra hnot
  rw [applyFlowRegulation_entryTime, S.fpfsFlightDelay_eq_zero_of_not_mem _ m hnot, add_zero] at hf2
  have hloR : (((r.tStart - (m.deltaEarly : ℤ) : ℤ) : ℝ)) ≤ (t : ℝ) := by exact_mod_cast hlo
  have hge : r.windowStart m ≤ S.entryTime r.volume f :=
    (Regulation.windowStart_def r m).symm ▸
      (mul_le_mul_of_nonneg_right hloR binWidth_pos.le).trans hf2.1
  exact hnot ((S.mem_regulatedFlights_toFlowRegulation_iff r m f).mpr ⟨hf1, hge, hhi f hf1 hf2⟩)

/-- Post-regulation rolling-hour demand satisfies $D_{v_c,t}^{(r)} \le \tau_c$ on all interior bins
$t$ with $[t\Delta, (t+4)\Delta) \subseteq W_c^{\mathrm{eff}}$. -/
theorem applyRegulation_rollingDemand_le_rate_of_interior [Fintype F] {r : Regulation V}
    (hr : 1 ≤ r.rate) (m : RegulationMargins) {t : ℤ}
    (hlo : r.tStart - (m.deltaEarly : ℤ) ≤ t) (hhi : t + 3 ≤ r.tEnd + (m.deltaRelease : ℤ)) :
    (S.applyRegulation r m).rollingDemand r.volume t ≤ r.rate := by
  refine S.applyRegulation_rollingDemand_le_rate_of_lt_end hr m hlo fun _ _ hf2 ↦ ?_
  rw [rollingWindowInterval_def, Set.mem_Ico] at hf2; rw [Regulation.windowEnd_def]
  have hhiR : (((t + 4 : ℤ) : ℝ)) ≤ ((r.tEnd + (m.deltaRelease : ℤ) + 1 : ℤ) : ℝ) := by
    exact_mod_cast (by omega : t + 4 ≤ r.tEnd + (m.deltaRelease : ℤ) + 1)
  exact hf2.2.trans_le (mul_le_mul_of_nonneg_right hhiR binWidth_pos.le)

/-- Post-regulation rolling-hour demand satisfies $D_{v_c,t}^{(r)} \le \tau_c$ across every
$t \in I_c^{\mathrm{eff}}$ when no flight enters `r.volume` in $[b_c, b_c + 3\Delta)$. -/
theorem applyRegulation_rollingDemand_le_rate_of_no_postWindow_entries [Fintype F]
    {r : Regulation V} (hr : 1 ≤ r.rate) (m : RegulationMargins)
    (hpost : ∀ f : F, r.volume ∈ S.footprint f →
      S.entryTime r.volume f ∉ Set.Ico (r.windowEnd m) (r.windowEnd m + 3 * binWidth))
    {t : ℤ} (ht : t ∈ r.effectiveActiveBins m) :
    (S.applyRegulation r m).rollingDemand r.volume t ≤ r.rate := by
  rw [Regulation.mem_effectiveActiveBins_iff] at ht
  refine S.applyRegulation_rollingDemand_le_rate_of_lt_end hr m ht.1.1 fun f hf1 hf2 ↦
    lt_of_not_ge fun hge_end ↦ hpost f hf1 ⟨hge_end, ?_⟩
  rw [rollingWindowInterval_def, Set.mem_Ico] at hf2; rw [Regulation.windowEnd_def]
  have hhiZ : ((t + 4 : ℤ) : ℝ) ≤ ((r.tEnd + (m.deltaRelease : ℤ) + 1 : ℤ) : ℝ) + 3 := by
    exact_mod_cast (by omega : t + 4 ≤ (r.tEnd + (m.deltaRelease : ℤ) + 1) + 3)
  nlinarith [hf2.2, binWidth_pos]
end FPFSProps

end TrafficSchedule

private lemma reg_admissible_of_bounds {V : Type*} (v : V) {a b : ℤ} {r : ℕ}
    (h : 0 ≤ a ∧ a ≤ b ∧ b ≤ 95 ∧ 1 ≤ r) : (Regulation.mk v a b r).IsAdmissible :=
  ⟨h.2.1, fun _ ht ↦ mem_planningBins_iff.mpr ⟨by simp [Finset.mem_Icc] at ht; omega,
    by simp [Finset.mem_Icc] at ht; omega⟩, h.2.2.2⟩

private lemma delay_singleton {V F : Type*} [DecidableEq V] [Fintype F] [LinearOrder F]
    (S : TrafficSchedule V F) (r : Regulation V) (m : RegulationMargins) (f₀ : F) (d : ℝ)
    (hmem : ∀ f, f = f₀ ↔ r.volume ∈ S.route f ∧
      ((r.tStart - (m.deltaEarly : ℤ) : ℤ) : ℝ) * 15 ≤ S.entryTime r.volume f ∧
      S.entryTime r.volume f < ((r.tEnd + (m.deltaRelease : ℤ) + 1 : ℤ) : ℝ) * 15)
    (hv : ((r.tStart - (m.deltaEarly : ℤ) : ℤ) : ℝ) * 15 +
      (max 0 ⌈(S.entryTime r.volume f₀ -
        ((r.tStart - (m.deltaEarly : ℤ) : ℤ) : ℝ) * 15) / (60 / (r.rate : ℝ))⌉ : ℝ) *
          (60 / (r.rate : ℝ)) - S.entryTime r.volume f₀ = d) (f : F) :
    S.fpfsFlightDelay r.toFlowRegulation m f = if f = f₀ then d else 0 := by
  have hord := S.orderedRegulatedFlights_eq_of_pairwise r.toFlowRegulation m
    (List.nodup_singleton f₀) (fun g ↦ by
      simp only [List.mem_singleton, TrafficSchedule.mem_regulatedFlights_toFlowRegulation_iff,
        TrafficSchedule.mem_footprint_iff, Regulation.effectiveWindow_def,
        Regulation.windowStart_def, Regulation.windowEnd_def, binWidth_def, Set.mem_Ico]
      exact hmem g) (List.pairwise_singleton _ _)
  have hr_eq : r.toFlowRegulation (F := F).toRegulation = r := rfl
  push_cast at hv; rw [S.fpfsFlightDelay_of_ordered r.toFlowRegulation m hord]
  by_cases hf : f = f₀
  · subst hf; simpa [TrafficSchedule.fpfsSlotIndicesAux, TrafficSchedule.fpfsStepSlot, hr_eq,
      Regulation.windowStart_def, binWidth_def, FlowRegulation.slotSpacing_def] using hv
  · simp [hf]

/-- Trailing-bin boundary counterexample to uniform $D_{v_c,t}^{(\rho)} \le \tau_c$ across all
$t \in I_c^{\mathrm{eff}}$. -/
theorem exists_trailingBin_regulated_demand_gt_rate :
    ∃ (S : TrafficSchedule (Fin 2) (Fin 2)) (r : Regulation (Fin 2))
      (m : RegulationMargins) (t : ℤ),
      S.IsInitialDaySchedule ∧ r.IsAdmissible ∧ t ∈ r.effectiveActiveBins m ∧
        r.rate < (S.applyRegulation r m).rollingDemand r.volume t := by
  let S : TrafficSchedule (Fin 2) (Fin 2) :=
    { route := fun _ ↦ [0], entryTime := fun _ f ↦ if f = 0 then 165 else 180
      exitTime := fun _ f ↦ if f = 0 then 175 else 190
      lt_exit := fun f _ _ ↦ by fin_cases f <;> norm_num
      route_chain := fun _ ↦ List.isChain_singleton _ }
  let r : Regulation (Fin 2) := ⟨0, 10, 10, 1⟩
  let m : RegulationMargins := ⟨0, 1, by decide, by decide⟩
  refine ⟨S, r, m, 11, fun f v hv ↦ by fin_cases f <;>
    simp [S, TrafficSchedule.footprint_def, planningHorizon_def] at hv ⊢ <;> norm_num,
    reg_admissible_of_bounds 0 (by decide),
    by rw [Regulation.mem_effectiveActiveBins_iff]; simp [r, m], ?_⟩
  have hd := delay_singleton S r m 0 45
    (fun f ↦ by fin_cases f <;> simp [S, r, m] <;> norm_num) (by simp [S, r, m]; norm_num)
  classical
  rw [(S.applyRegulation r m).rollingDemand_eq_card_rollingWindowInterval r.volume 11]
  have huniv : ({f : Fin 2 | r.volume ∈ (S.applyRegulation r m).footprint f ∧
      (S.applyRegulation r m).entryTime r.volume f ∈ rollingWindowInterval 11} :
        Finset (Fin 2)) = Finset.univ := by
    ext f; fin_cases f <;> simp [TrafficSchedule.applyRegulation, S, r, hd,
      TrafficSchedule.footprint_def, rollingWindowInterval_def, binWidth_def] <;> norm_num
  rw [huniv]; simp [r]

/-! ### 4. Sequential Plans, Objective $J(s)$, and Cascading Order Sensitivity -/

/-- Ordered sequence $s = (\rho^1, \dots, \rho^K)$ of flow-scoped ATFM regulations. -/
abbrev RegulationPlan (V F : Type*) : Type _ := List (FlowRegulation V F)

namespace RegulationPlan
/-- Plan admissibility predicate requiring every constituent regulation in $s$ to be admissible. -/
def IsAdmissible {V F : Type*} (s : RegulationPlan V F) : Prop := ∀ ρ ∈ s, ρ.IsAdmissible
end RegulationPlan

namespace TrafficSchedule

section SequentialPlan
variable {V F : Type*} [DecidableEq V] [LinearOrder F]
/-- Left-to-right sequential application of regulation plan $s$ via FPFS slot allocation. -/
def applyPlan (S : TrafficSchedule V F) (m : RegulationMargins)
    (s : RegulationPlan V F) : TrafficSchedule V F :=
  s.foldl (fun acc ρ ↦ acc.applyFlowRegulation ρ m) S
/-- Cumulative ground-delay shift accumulated by flight $f$ across sequential plan $s$. -/
def planCumulativeDelay (S : TrafficSchedule V F) (m : RegulationMargins) :
    RegulationPlan V F → F → ℝ
  | [], _ => 0
  | ρ :: s, f => S.fpfsFlightDelay ρ m f + (S.applyFlowRegulation ρ m).planCumulativeDelay m s f

variable (S : TrafficSchedule V F) (m : RegulationMargins)
@[simp, grind =] lemma applyPlan_nil : S.applyPlan m [] = S := rfl
@[simp, grind =] lemma applyPlan_cons (ρ : FlowRegulation V F) (s : RegulationPlan V F) :
    S.applyPlan m (ρ :: s) = (S.applyFlowRegulation ρ m).applyPlan m s := rfl
lemma applyPlan_append (s₁ s₂ : RegulationPlan V F) :
    S.applyPlan m (s₁ ++ s₂) = (S.applyPlan m s₁).applyPlan m s₂ := List.foldl_append
@[simp, grind =] lemma applyPlan_route (s : RegulationPlan V F) :
    (S.applyPlan m s).route = S.route := by induction s generalizing S <;> simp_all
@[simp, grind =] lemma applyPlan_footprint (s : RegulationPlan V F) (f : F) :
    (S.applyPlan m s).footprint f = S.footprint f := by induction s generalizing S <;> simp_all
@[simp, grind =] lemma planCumulativeDelay_nil (f : F) : S.planCumulativeDelay m [] f = 0 := rfl
@[simp, grind =] lemma planCumulativeDelay_cons (ρ : FlowRegulation V F) (s : RegulationPlan V F)
    (f : F) : S.planCumulativeDelay m (ρ :: s) f =
      S.fpfsFlightDelay ρ m f + (S.applyFlowRegulation ρ m).planCumulativeDelay m s f := rfl
theorem applyPlan_eq_shiftDelays (s : RegulationPlan V F) :
    S.applyPlan m s = S.shiftDelays (S.planCumulativeDelay m s) := by
  induction s generalizing S with
  | nil => exact S.shiftDelays_zero.symm
  | cons ρ s ih => rw [applyPlan_cons, ih, applyFlowRegulation, S.shiftDelays_shiftDelays]; rfl
theorem planCumulativeDelay_append (s₁ s₂ : RegulationPlan V F) (f : F) :
    S.planCumulativeDelay m (s₁ ++ s₂) f =
      S.planCumulativeDelay m s₁ f + (S.applyPlan m s₁).planCumulativeDelay m s₂ f := by
  induction s₁ generalizing S <;>
    simp_all [List.cons_append, planCumulativeDelay_cons, applyPlan_cons, add_assoc]
theorem planCumulativeDelay_nonneg {s : RegulationPlan V F} (hs : ∀ ρ ∈ s, 1 ≤ ρ.rate) (f : F) :
    0 ≤ S.planCumulativeDelay m s f := by
  induction s generalizing S with
  | nil => simp
  | cons ρ s ih =>
    exact add_nonneg (S.fpfsFlightDelay_nonneg (hs ρ List.mem_cons_self) m f)
      (ih _ fun r hr ↦ hs r (List.mem_cons_of_mem ρ hr))
end SequentialPlan

end TrafficSchedule

/-- Net flight delay $d_f^{(s)} = \max_{v \in \mathcal{V}(f)} (\hat{e}_{v,f}^{(s)} - e_{v,f})_+$
relative to baseline schedule `S₀` (`0` if `S₀.footprint f` is empty). -/
def netFlightDelay {V F : Type*} [DecidableEq V] (S₀ S_s : TrafficSchedule V F) (f : F) : ℝ :=
  if h : (S₀.footprint f).Nonempty then
    (S₀.footprint f).sup' h fun v ↦ max (S_s.entryTime v f - S₀.entryTime v f) 0 else 0

lemma netFlightDelay_nonneg {V F : Type*} [DecidableEq V] (S₀ S_s : TrafficSchedule V F) (f : F) :
    0 ≤ netFlightDelay S₀ S_s f := by
  dsimp only [netFlightDelay]; split_ifs with h
  · obtain ⟨v, hv⟩ := h; exact (le_max_right _ _).trans
      (Finset.le_sup' (fun u ↦ max (S_s.entryTime u f - S₀.entryTime u f) 0) hv)
  · exact le_rfl

theorem netFlightDelay_shiftDelays {V F : Type*} [DecidableEq V] (S₀ : TrafficSchedule V F)
    (d : F → ℝ) {f : F} (hd : 0 ≤ d f) (hf : (S₀.footprint f).Nonempty) :
    netFlightDelay S₀ (S₀.shiftDelays d) f = d f := by simp [netFlightDelay, hf, max_eq_left hd]

/-- Trade-off weights $(w_{\mathrm{DELAY}}, w_{\mathrm{REG}}, w_{\mathrm{TV}})$ for $J(s)$. -/
@[ext] structure ObjectiveWeights where
  /-- Weight $w_{\mathrm{DELAY}}$ penalizing total flight delay (minutes). -/
  wDelay : ℝ
  /-- Weight $w_{\mathrm{REG}}$ penalizing the number of issued regulations. -/
  wReg : ℝ
  /-- Weight $w_{\mathrm{TV}}$ penalizing within-bin entry-count total variation. -/
  wTV : ℝ

namespace ObjectiveWeights
/-- Nonnegativity condition $w_{\mathrm{DELAY}}, w_{\mathrm{REG}}, w_{\mathrm{TV}} \ge 0$. -/
def IsNonneg (w : ObjectiveWeights) : Prop := 0 ≤ w.wDelay ∧ 0 ≤ w.wReg ∧ 0 ≤ w.wTV
end ObjectiveWeights

section Objective
variable {V F : Type*} [DecidableEq V] [Fintype V] [Fintype F] [LinearOrder F]
/-- Regulation-count penalty $J_{\mathrm{REG}}(s) = |s|$. -/
def regPenalty {V F : Type*} (s : RegulationPlan V F) : ℝ := (s.length : ℝ)
/-- Total flight-delay penalty $J_{\mathrm{DELAY}}(s) = \sum_{f \in \mathcal{F}} d_f^{(s)}$. -/
def delayPenalty (S : TrafficSchedule V F) (m : RegulationMargins) (s : RegulationPlan V F) : ℝ :=
  ∑ f : F, netFlightDelay S (S.applyPlan m s) f
/-- Within-bin total-variation penalty $J_{\mathrm{TV}}(s)$ over bins $t \in [1, 95]$. -/
def tvPenalty (S : TrafficSchedule V F) (m : RegulationMargins) (s : RegulationPlan V F) : ℝ :=
  ∑ v : V, ∑ t ∈ Finset.Icc (1 : ℤ) 95,
    |((S.applyPlan m s).binEntryCount v t : ℝ) - ((S.applyPlan m s).binEntryCount v (t - 1) : ℝ)|

variable (S : TrafficSchedule V F) (C : V → ℤ → ℕ) (m : RegulationMargins)
/-- Capacity-exceedance penalty $J_{\mathrm{CAP}}(s)$ over all volumes and planning bins. -/
def capPenalty (s : RegulationPlan V F) : ℝ :=
  ∑ v : V, ∑ t ∈ planningBins, max ((S.applyPlan m s).excessDemand C v t : ℝ) 0
/-- Multi-criteria scalar planning objective $J(s)$. -/
def planObjective (w : ObjectiveWeights) (s : RegulationPlan V F) : ℝ :=
  capPenalty S C m s + w.wDelay * delayPenalty S m s +
    w.wReg * regPenalty s + w.wTV * tvPenalty S m s
theorem planObjective_nonneg {w : ObjectiveWeights} (hw : w.IsNonneg) (s : RegulationPlan V F) :
    0 ≤ planObjective S C m w s :=
  add_nonneg (add_nonneg (add_nonneg
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ le_max_right _ _)
    (mul_nonneg hw.1 (Finset.sum_nonneg fun f _ ↦ netFlightDelay_nonneg S _ f)))
    (mul_nonneg hw.2.1 (Nat.cast_nonneg _)))
    (mul_nonneg hw.2.2 (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))
theorem exists_optimal_plan_mem (w : ObjectiveWeights) {𝒜 : Finset (RegulationPlan V F)}
    (h𝒜 : 𝒜.Nonempty) :
    ∃ sStar ∈ 𝒜, ∀ s ∈ 𝒜, planObjective S C m w sStar ≤ planObjective S C m w s :=
  Finset.exists_min_image 𝒜 (planObjective S C m w) h𝒜
/-- Incremental objective improvement $\Delta J(s, \rho) = J(s) - J(s \mathbin{+\!\!+} [\rho])$. -/
def stepImprovement (w : ObjectiveWeights) (s : RegulationPlan V F) (ρ : FlowRegulation V F) : ℝ :=
  planObjective S C m w s - planObjective S C m w (s ++ [ρ])
private lemma sum_stepImprovement_from_eq (w : ObjectiveWeights) (s₀ s : RegulationPlan V F) :
    (∑ k : Fin s.length, stepImprovement S C m w (s₀ ++ s.take k.1) (s[k.1]'k.2)) =
      planObjective S C m w s₀ - planObjective S C m w (s₀ ++ s) := by
  induction s generalizing s₀ with
  | nil => simp
  | cons ρ s ih =>
    dsimp only [List.length_cons]; rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, List.take_zero, List.append_nil, List.getElem_cons_zero,
      Fin.val_succ, List.take_succ_cons, List.getElem_cons_succ]
    simp_rw [show ∀ k : Fin s.length, s₀ ++ (ρ :: s.take k.1) = (s₀ ++ [ρ]) ++ s.take k.1
      from fun _ ↦ by simp]
    rw [ih (s₀ ++ [ρ]), stepImprovement, List.append_assoc, List.singleton_append,
      sub_add_sub_cancel]
/-- Telescoping reward identity along a regulation plan $s$. -/
theorem sum_stepImprovement_eq (w : ObjectiveWeights) (s : RegulationPlan V F) :
    (∑ k : Fin s.length, stepImprovement S C m w (s.take k.1) (s[k.1]'k.2)) =
      planObjective S C m w [] - planObjective S C m w s := by
  simpa using sum_stepImprovement_from_eq S C m w [] s
end Objective

/-- Order-sensitivity and simultaneous-application divergence of cascading ATFM regulations across
three traffic volumes (`0 = TV A`, `1 = TV B`, `2 = TV C`). -/
theorem exists_regulation_cascading_order_sensitive :
    ∃ (S : TrafficSchedule (Fin 3) (Fin 2)) (C : Fin 3 → ℤ → ℕ) (m : RegulationMargins)
      (w : ObjectiveWeights) (ρ_A ρ_C : FlowRegulation (Fin 3) (Fin 2)),
      S.IsInitialDaySchedule ∧ w.IsNonneg ∧ ρ_A.IsAdmissible ∧ ρ_C.IsAdmissible ∧
        S.applyPlan m [ρ_A, ρ_C] ≠ S.applyPlan m [ρ_C, ρ_A] ∧
        planObjective S C m w [ρ_A, ρ_C] ≠ planObjective S C m w [ρ_C, ρ_A] ∧
        S.planCumulativeDelay m [ρ_A, ρ_C] ≠
          (fun f ↦ max (S.fpfsFlightDelay ρ_A m f) (S.fpfsFlightDelay ρ_C m f)) ∧
        S.planCumulativeDelay m [ρ_C, ρ_A] ≠
          (fun f ↦ max (S.fpfsFlightDelay ρ_A m f) (S.fpfsFlightDelay ρ_C m f)) := by
  let S : TrafficSchedule (Fin 3) (Fin 2) :=
    { route := fun f ↦ if f = 0 then [0, 2] else [1, 2]
      entryTime := fun v f ↦ if f = 0 then (if v = 0 then 170 else if v = 2 then 175 else 0)
        else (if v = 1 then 160 else if v = 2 then 176 else 0)
      exitTime := fun v f ↦ if f = 0 then (if v = 0 then 173 else if v = 2 then 180 else 0)
        else (if v = 1 then 170 else if v = 2 then 185 else 0)
      lt_exit := fun f v hv ↦ by fin_cases f <;> fin_cases v <;> simp at hv ⊢ <;> norm_num
      route_chain := fun f ↦ by fin_cases f <;> simp [List.isChain_cons_cons] <;> norm_num }
  let C : Fin 3 → ℤ → ℕ := fun v _ ↦ if v = 2 then 1 else 10
  let m : RegulationMargins := ⟨0, 1, by decide, by decide⟩
  let w : ObjectiveWeights := ⟨5, 1, 0⟩
  let rA : Regulation (Fin 3) := ⟨0, 10, 12, 2⟩
  let rC : Regulation (Fin 3) := ⟨2, 10, 10, 1⟩
  let ρ_A : FlowRegulation (Fin 3) (Fin 2) := rA.toFlowRegulation
  let ρ_C : FlowRegulation (Fin 3) (Fin 2) := rC.toFlowRegulation
  have hdA := delay_singleton S rA m 0 10
    (fun f ↦ by fin_cases f <;> simp [S, rA, m]; norm_num) (by simp [S, rA, m]; norm_num)
  set S₁ := S.applyFlowRegulation ρ_A m
  have hdAC := delay_singleton S₁ rC m 1 34
    (fun f ↦ by fin_cases f <;> simp [S₁, S, rC, m, ρ_A, hdA] <;> norm_num)
    (by simp [S₁, S, rC, m, ρ_A, hdA]; norm_num)
  have hordC : S.orderedRegulatedFlights ρ_C m = [0, 1] :=
    S.orderedRegulatedFlights_eq_of_pairwise ρ_C m (by decide)
      (fun f ↦ by fin_cases f <;> simp [ρ_C, rC, S, m, Regulation.effectiveWindow_def,
        Regulation.windowStart_def, Regulation.windowEnd_def, binWidth_def] <;> norm_num)
      (by simp [List.pairwise_cons, TrafficSchedule.entryOrder, S, ρ_C, rC]; norm_num)
  have hdC : ∀ f, S.fpfsFlightDelay ρ_C m f = if f = 0 then 35 else 94 := fun f ↦ by
    fin_cases f <;> simp [S.fpfsFlightDelay_of_ordered ρ_C m hordC,
      TrafficSchedule.fpfsSlotIndicesAux, TrafficSchedule.fpfsStepSlot, S, ρ_C, rC, m,
      Regulation.windowStart_def, binWidth_def, FlowRegulation.slotSpacing_def] <;> norm_num
  set S₂ := S.applyFlowRegulation ρ_C m
  have hdCA := delay_singleton S₂ rA m 0 5
    (fun f ↦ by fin_cases f <;> simp [S₂, S, rA, m, hdC]; norm_num)
    (by simp [S₂, S, rA, m, hdC]; norm_num)
  have hcumAC : ∀ f, S.planCumulativeDelay m [ρ_A, ρ_C] f = if f = 0 then 10 else 34 := fun f ↦ by
    fin_cases f <;> simp [S₁, ρ_A, ρ_C, hdA, hdAC]
  have hcumCA : ∀ f, S.planCumulativeDelay m [ρ_C, ρ_A] f = if f = 0 then 40 else 94 := fun f ↦ by
    fin_cases f <;> simp [S₂, ρ_A, ρ_C, hdC, hdCA]; norm_num
  refine ⟨S, C, m, w, ρ_A, ρ_C, fun f v hv ↦ by fin_cases f <;> fin_cases v <;>
    simp [S, TrafficSchedule.footprint_def, planningHorizon_def] at hv ⊢ <;> norm_num,
    ⟨by norm_num, by norm_num, by norm_num⟩,
    reg_admissible_of_bounds 0 (by decide), reg_admissible_of_bounds 2 (by decide), ?_, ?_, ?_, ?_⟩
  · intro heq; have hent := congrArg (fun T ↦ T.entryTime 2 1) heq
    rw [S.applyPlan_eq_shiftDelays m [ρ_A, ρ_C], S.applyPlan_eq_shiftDelays m [ρ_C, ρ_A]] at hent
    simp only [TrafficSchedule.shiftDelays_entryTime, hcumAC 1, hcumCA 1] at hent; norm_num at hent
  · have hfp : ∀ f : Fin 2, (S.footprint f).Nonempty := fun f ↦ by
      fin_cases f <;> simp [S, TrafficSchedule.footprint_def]
    have hdel : ∀ s, (∀ f, 0 ≤ S.planCumulativeDelay m s f) →
        delayPenalty S m s = S.planCumulativeDelay m s 0 + S.planCumulativeDelay m s 1 :=
      fun s hs ↦ by rw [delayPenalty, Fin.sum_univ_two, S.applyPlan_eq_shiftDelays m s,
        netFlightDelay_shiftDelays S _ (hs 0) (hfp 0),
        netFlightDelay_shiftDelays S _ (hs 1) (hfp 1)]
    have hdelAC : delayPenalty S m [ρ_A, ρ_C] = 44 := by
      rw [hdel _ (fun f ↦ by fin_cases f <;> simp [hcumAC]), hcumAC 0, hcumAC 1]; norm_num
    have hdelCA : delayPenalty S m [ρ_C, ρ_A] = 134 := by
      rw [hdel _ (fun f ↦ by fin_cases f <;> simp [hcumCA]), hcumCA 0, hcumCA 1]; norm_num
    have hex : ∀ (v : Fin 3) (t : ℤ),
        max (((S.applyPlan m [ρ_A, ρ_C]).excessDemand C v t : ℝ)) 0 ≤ 1 := fun v t ↦ by
      have hrd : (S.applyPlan m [ρ_A, ρ_C]).rollingDemand v t ≤ 2 := by
        classical rw [(S.applyPlan m [ρ_A, ρ_C]).rollingDemand_eq_card_rollingWindowInterval v t]
        exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin 2)
      have hc : 1 ≤ C v t := by fin_cases v <;> decide
      exact max_le (by exact_mod_cast (show (S.applyPlan m [ρ_A, ρ_C]).excessDemand C v t ≤ 1 by
        rw [TrafficSchedule.excessDemand_def]; omega)) (by norm_num)
    have hcapAC : capPenalty S C m [ρ_A, ρ_C] ≤ 288 :=
      (Finset.sum_le_sum fun v _ ↦ (Finset.sum_le_sum fun t _ ↦ hex v t).trans_eq
        (show (∑ _ ∈ planningBins, (1 : ℝ)) = 96 by simp)).trans_eq (by norm_num)
    have hcapCA : 0 ≤ capPenalty S C m [ρ_C, ρ_A] :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ le_max_right _ _
    refine ne_of_lt ?_; rw [planObjective, planObjective, hdelAC, hdelCA]
    simp only [w, regPenalty, List.length_cons, List.length_nil, zero_mul, add_zero]; linarith
  · intro heq; have h0 := congrFun heq 0
    simp [hcumAC 0, ρ_A, ρ_C, hdA 0, hdC 0] at h0; norm_num at h0
  · intro heq; have h0 := congrFun heq 0
    simp [hcumCA 0, ρ_A, ρ_C, hdA 0, hdC 0] at h0; norm_num at h0

end Papers.arxiv_2510_23402

end

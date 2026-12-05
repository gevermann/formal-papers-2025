module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Leoni Winschermann, Leander C. van der Bijl, Marco E. T. Gerards, and Johann Hurink,
"Carbon, Cost and Capacity: Multi-objective Charging of Electric Buses", arXiv:2504.06078 (v1,
submitted 2025-04-08), https://arxiv.org/abs/2504.06078. Original paper copyright (c) 2025 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical models, equivalences, and properties translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Combinatorics.SimpleGraph.Matching
public import TauCeti.Combinatorics.Hall.Deficiency
public import Papers.arxiv_2504_06078.Defs

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Bipartite Depot Bus-to-Line Matching and Uncontrolled Charging

Bipartite bus-to-line depot matching via `SimpleGraph.Subgraph.IsMatching` and Hall deficiency
(`TauCeti.Combinatorics.Hall.Deficiency`), induced day-ahead `ChargingInstance` construction
assigning next-day line departure times to matched buses and spare deadlines to unmatched buses,
and uncontrolled (greedy earliest-arrival) charging with a constructive feasibility criterion
(`arXiv:2504.06078v1`).

## Main declarations

- **Uncontrolled (greedy) charging and feasibility (`\label{eq:busMIP}`,
  `\label{fig:bus:powerprofiles_noglobalcal_greedy}`)**:
  `priorAvailCount`, `greedySchedule`, `greedySchedule_of_not_avail`, `greedySchedule_nonneg`,
  `greedySchedule_le_maxRate`, `sum_greedySchedule_eq_min`, `sum_greedySchedule_eq_energyReq`,
  `greedySchedule_isTightSchedule`, `tightSet_nonempty_iff_energyReq_le`,
  `feasibleSet_nonempty_iff_energyReq_le`.
- **Bipartite bus-to-line depot matching and Hall deficiency (`\label{sec:busData}`,
  `\label{tab:numberbusesperday}`)**:
  `compatLines`, `mem_compatLines_iff`, `matchedLine`, `matchedLine_eq_some_iff`,
  `matchedLine_injective`, `matchedLine_compat`, `matchedBuses`, `mem_matchedBuses_iff`,
  `card_matchedBuses_le_card_sub_hallDeficiency`, `matchingOfPartialInj`,
  `matchingOfPartialInj_verts`, `matchingOfPartialInj_adj`, `matchingOfPartialInj_isMatching`,
  `exists_max_depotMatching`, `inducedJob`, `inducedJob_def`, `inducedJob_arrival`,
  `inducedJob_energyReq`, `inducedJob_maxRate`, `inducedChargingInstance`,
  `inducedChargingInstance_def`, `inducedChargingInstance_avail`,
  `inducedChargingInstance_energyReq`, `inducedChargingInstance_maxRate`,
  `inducedJob_matched`, `inducedJob_unmatched`.
- **Sunday spare-bus matching witness (`\label{tab:numberbusesperday}`)**:
  `sundayBuses`, `sundayLines`, `sundayDepotWitness`.

## Source correspondence

Corresponds to `main.tex` (Sections 2.A, 2.B.1, and 3.A):
- `\label{eq:busMIP}`–`\label{eq:busMIPspeedlimit}`,
  `\label{fig:bus:powerprofiles_noglobalcal_greedy}`: `greedySchedule`,
  `greedySchedule_isTightSchedule`, `tightSet_nonempty_iff_energyReq_le`.
- `\label{sec:busData}`, `\label{tab:numberbusesperday}`: `compatLines`, `matchedLine`,
  `matchedBuses`, `card_matchedBuses_le_card_sub_hallDeficiency`, `exists_max_depotMatching`,
  `inducedJob`, `inducedChargingInstance`, `sundayDepotWitness`.
-/

@[expose] public section

namespace Papers.arxiv_2504_06078

/-! ### Uncontrolled (greedy) charging and constructive feasibility -/

section GreedySchedule

private lemma image_count_strictMonoOn {M : Type*} [LinearOrder M] {s : Finset M} :
    StrictMonoOn (fun x ↦ (s.filter (· < x)).card) s := by
  intro x hx y hy hxy
  refine Finset.card_lt_card ⟨?_, ?_⟩
  · intro z hz
    rw [Finset.mem_filter] at hz ⊢
    exact ⟨hz.1, hz.2.trans hxy⟩
  · intro hsub
    have hx_mem : x ∈ s.filter (· < y) := Finset.mem_filter.2 ⟨hx, hxy⟩
    exact lt_irrefl x (Finset.mem_filter.1 (hsub hx_mem)).2

private lemma sum_greedy_chunks (E L : ℝ) (hE : 0 ≤ E) (hL : 0 ≤ L) :
    ∀ k : ℕ, ∑ m ∈ Finset.range k, min L (max 0 (E - (m : ℝ) * L)) = min E ((k : ℝ) * L)
  | 0 => by simp [hE]
  | k + 1 => by
    rw [Finset.sum_range_succ, sum_greedy_chunks E L hE hL k, Nat.cast_add, Nat.cast_one]
    by_cases hle : E ≤ (k : ℝ) * L
    · have hmax : max 0 (E - (k : ℝ) * L) = 0 := max_eq_left (sub_nonpos.2 hle)
      have hmin1 : min E ((k : ℝ) * L) = E := min_eq_left hle
      have hmin2 : min E (((k : ℝ) + 1) * L) = E := min_eq_left (by linarith)
      rw [hmax, min_eq_right hL, add_zero, hmin1, hmin2]
    · push Not at hle
      have hmax : max 0 (E - (k : ℝ) * L) = E - (k : ℝ) * L := max_eq_right (sub_pos.2 hle).le
      have hmin1 : min E ((k : ℝ) * L) = (k : ℝ) * L := min_eq_right hle.le
      rw [hmax, hmin1]
      by_cases hle2 : E - (k : ℝ) * L ≤ L
      · rw [min_eq_right hle2, min_eq_left (by linarith)]
        ring
      · push Not at hle2
        rw [min_eq_left hle2.le, min_eq_right (by linarith)]
        ring

variable {M J : Type*} [Fintype M] [LinearOrder M]

/-- Number of intervals strictly preceding `i` in which job `j` is available. -/
noncomputable def priorAvailCount (inst : ChargingInstance M J) (i : M) (j : J) : ℕ :=
  ((inst.availableIntervals j).filter (· < i)).card

theorem priorAvailCount_def (inst : ChargingInstance M J) (i : M) (j : J) :
    priorAvailCount inst i j = ((inst.availableIntervals j).filter (· < i)).card := rfl

/-- Uncontrolled (greedy) charging schedule: in each available interval `i`, job `j` charges at its
maximum rate `inst.maxRate j` until its total requirement `inst.energyReq j` is met, and `0`
thereafter (or when unavailable). -/
noncomputable def greedySchedule (inst : ChargingInstance M J) : M → J → ℝ := by
  classical
  exact fun i j ↦
    if inst.avail i j then
      min (inst.maxRate j)
        (max 0 (inst.energyReq j - (priorAvailCount inst i j : ℝ) * inst.maxRate j))
    else 0

theorem greedySchedule_def (inst : ChargingInstance M J) :
    greedySchedule inst = by
      classical
      exact fun i j ↦
        if inst.avail i j then
          min (inst.maxRate j)
            (max 0 (inst.energyReq j - (priorAvailCount inst i j : ℝ) * inst.maxRate j))
        else 0 := rfl

@[simp, grind =] theorem greedySchedule_of_not_avail (inst : ChargingInstance M J) {i : M} {j : J}
    (h : ¬ inst.avail i j) : greedySchedule inst i j = 0 := by
  classical simp [greedySchedule, h]

theorem greedySchedule_of_avail (inst : ChargingInstance M J) {i : M} {j : J}
    (h : inst.avail i j) :
    greedySchedule inst i j =
      min (inst.maxRate j)
        (max 0 (inst.energyReq j - (priorAvailCount inst i j : ℝ) * inst.maxRate j)) := by
  classical simp [greedySchedule, h]

/-- Nonnegativity of `greedySchedule` when `0 ≤ inst.maxRate j`. -/
theorem greedySchedule_nonneg {inst : ChargingInstance M J} {j : J} (hrate : 0 ≤ inst.maxRate j)
    (i : M) : 0 ≤ greedySchedule inst i j := by
  by_cases h : inst.avail i j
  · rw [greedySchedule_of_avail inst h]
    exact le_min hrate (le_max_left 0 _)
  · simp [h]

/-- Charging-rate upper bound for `greedySchedule` on available intervals. -/
theorem greedySchedule_le_maxRate (inst : ChargingInstance M J) {i : M} {j : J}
    (h : inst.avail i j) : greedySchedule inst i j ≤ inst.maxRate j := by
  rw [greedySchedule_of_avail inst h]
  exact min_le_left _ _

private lemma image_priorAvailCount_eq_range (inst : ChargingInstance M J) (j : J) :
    (inst.availableIntervals j).image (fun i ↦ priorAvailCount inst i j) =
      Finset.range (inst.availableIntervals j).card := by
  set s := inst.availableIntervals j
  have hinj : Set.InjOn (fun x ↦ priorAvailCount inst x j) s :=
    image_count_strictMonoOn.injOn
  have hsub : s.image (fun x ↦ priorAvailCount inst x j) ⊆ Finset.range s.card := by
    intro k hk
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hk
    rw [Finset.mem_range, priorAvailCount_def]
    refine Finset.card_lt_card ⟨Finset.filter_subset _ _, ?_⟩
    intro hsub'
    exact lt_irrefl x (Finset.mem_filter.1 (hsub' hx)).2
  exact Finset.eq_of_subset_of_card_le hsub
    (by rw [Finset.card_image_of_injOn hinj, Finset.card_range])

/-- Closed-form total energy charged to job `j` under `greedySchedule`:
`min (inst.energyReq j) (#(inst.availableIntervals j) * inst.maxRate j)`. -/
theorem sum_greedySchedule_eq_min {inst : ChargingInstance M J} {j : J}
    (hreq : 0 ≤ inst.energyReq j) (hrate : 0 ≤ inst.maxRate j) :
    ∑ i ∈ inst.availableIntervals j, greedySchedule inst i j =
      min (inst.energyReq j) ((inst.availableIntervals j).card * inst.maxRate j) := by
  have hcongr : ∑ i ∈ inst.availableIntervals j, greedySchedule inst i j =
      ∑ i ∈ inst.availableIntervals j,
        min (inst.maxRate j)
          (max 0 (inst.energyReq j - (priorAvailCount inst i j : ℝ) * inst.maxRate j)) :=
    Finset.sum_congr rfl fun i hi ↦
      greedySchedule_of_avail inst (inst.mem_availableIntervals_iff.1 hi)
  rw [hcongr]
  have hinj : Set.InjOn (fun i ↦ priorAvailCount inst i j) (inst.availableIntervals j) :=
    image_count_strictMonoOn.injOn
  rw [← Finset.sum_image (f := fun m : ℕ ↦
      min (inst.maxRate j) (max 0 (inst.energyReq j - (m : ℝ) * inst.maxRate j))) hinj,
    image_priorAvailCount_eq_range]
  exact sum_greedy_chunks (inst.energyReq j) (inst.maxRate j) hreq hrate _

/-- When `inst.energyReq j ≤ #(inst.availableIntervals j) * inst.maxRate j`, `greedySchedule`
delivers exactly `inst.energyReq j` to job `j`. -/
theorem sum_greedySchedule_eq_energyReq {inst : ChargingInstance M J} {j : J}
    (hreq : 0 ≤ inst.energyReq j) (hrate : 0 ≤ inst.maxRate j)
    (hcap : inst.energyReq j ≤ (inst.availableIntervals j).card * inst.maxRate j) :
    ∑ i ∈ inst.availableIntervals j, greedySchedule inst i j = inst.energyReq j := by
  rw [sum_greedySchedule_eq_min hreq hrate, min_eq_left hcap]

/-- **Constructive tightness of uncontrolled charging**: when every job has nonnegative demand,
nonnegative rate limit, and sufficient available intervals
`inst.energyReq j ≤ #(inst.availableIntervals j) * inst.maxRate j`, `greedySchedule inst` is a
tight feasible schedule. -/
theorem greedySchedule_isTightSchedule {inst : ChargingInstance M J}
    (hreq : ∀ j, 0 ≤ inst.energyReq j) (hrate : ∀ j, 0 ≤ inst.maxRate j)
    (hcap : ∀ j, inst.energyReq j ≤ (inst.availableIntervals j).card * inst.maxRate j) :
    inst.IsTightSchedule (greedySchedule inst) := by
  have hsum : ∀ j, ∑ i ∈ inst.availableIntervals j, greedySchedule inst i j = inst.energyReq j :=
    fun j ↦ sum_greedySchedule_eq_energyReq (hreq j) (hrate j) (hcap j)
  refine ⟨⟨fun _ _ h ↦ greedySchedule_of_not_avail inst h, fun j ↦ (hsum j).ge,
    fun j i _ ↦ greedySchedule_nonneg (hrate j) i,
    fun j i hi ↦ greedySchedule_le_maxRate inst (inst.mem_availableIntervals_iff.1 hi)⟩, hsum⟩

/-- Necessary and sufficient condition for existence of a tight schedule on a linearly ordered
finite horizon (`0 ≤ energyReq`, `0 ≤ maxRate`). -/
theorem tightSet_nonempty_iff_energyReq_le {inst : ChargingInstance M J}
    (hreq : ∀ j, 0 ≤ inst.energyReq j) (hrate : ∀ j, 0 ≤ inst.maxRate j) :
    inst.tightSet.Nonempty ↔
      ∀ j, inst.energyReq j ≤ (inst.availableIntervals j).card * inst.maxRate j := by
  refine ⟨fun ⟨e, he⟩ j ↦ ?_, fun hcap ↦ ⟨greedySchedule inst,
    greedySchedule_isTightSchedule hreq hrate hcap⟩⟩
  calc
    inst.energyReq j = ∑ i ∈ inst.availableIntervals j, e i j := (he.sum_eq_energyReq j).symm
    _ ≤ ∑ _i ∈ inst.availableIntervals j, inst.maxRate j :=
      Finset.sum_le_sum fun i hi ↦
        he.isFeasible.le_maxRate_of_avail (inst.mem_availableIntervals_iff.1 hi)
    _ = (inst.availableIntervals j).card * inst.maxRate j := by simp

/-- Necessary and sufficient condition for existence of a feasible charging schedule on a linearly
ordered finite horizon (`0 ≤ energyReq`, `0 ≤ maxRate`). -/
theorem feasibleSet_nonempty_iff_energyReq_le {inst : ChargingInstance M J}
    (hreq : ∀ j, 0 ≤ inst.energyReq j) (hrate : ∀ j, 0 ≤ inst.maxRate j) :
    inst.feasibleSet.Nonempty ↔
      ∀ j, inst.energyReq j ≤ (inst.availableIntervals j).card * inst.maxRate j := by
  refine ⟨fun ⟨e, he⟩ j ↦ ?_, fun hcap ↦
    ⟨greedySchedule inst, (greedySchedule_isTightSchedule hreq hrate hcap).isFeasible⟩⟩
  calc
    inst.energyReq j ≤ ∑ i ∈ inst.availableIntervals j, e i j := he.energyReq_le_sum j
    _ ≤ ∑ _i ∈ inst.availableIntervals j, inst.maxRate j :=
      Finset.sum_le_sum fun i hi ↦ he.le_maxRate_of_avail (inst.mem_availableIntervals_iff.1 hi)
    _ = (inst.availableIntervals j).card * inst.maxRate j := by simp

end GreedySchedule

/-! ### Bipartite bus-to-line depot matching and Hall deficiency -/

section DepotMatchingModel

variable {B L : Type*}

/-- Finite set of compatible next-day lines for bus `b` in `depotCompatGraph rate buses lines`. -/
noncomputable def compatLines [Fintype L] (rate : ℝ) (buses : B → BusArrival)
    (lines : L → BusLine) (b : B) : Finset L := by
  classical
  exact Finset.univ.filter fun l ↦ (depotCompatGraph rate buses lines).Adj (.inl b) (.inr l)

@[simp, grind =] theorem mem_compatLines_iff [Fintype L] {rate : ℝ} {buses : B → BusArrival}
    {lines : L → BusLine} {b : B} {l : L} :
    l ∈ compatLines rate buses lines b ↔
      (buses b).arrival ≤ (lines l).startTime ∧
        (buses b).energyReq ≤ rate * ((lines l).startTime - (buses b).arrival) := by
  classical simp [compatLines]

/-- Every vertex adjacent to `.inl b` in a subgraph of `depotCompatGraph` is of the form
`Sum.inr l`. -/
theorem exists_inr_of_adj_inl {rate : ℝ} {buses : B → BusArrival} {lines : L → BusLine}
    {M : SimpleGraph.Subgraph (depotCompatGraph rate buses lines)}
    {b : B} {v : B ⊕ L} (h : M.Adj (.inl b) v) :
    ∃ l : L, v = .inr l := by
  have hadj := M.adj_sub h
  cases v with
  | inl b' => simp at hadj
  | inr l => exact ⟨l, rfl⟩

/-- Line assigned to bus `b` under a matching `hM : M.IsMatching` on
`depotCompatGraph rate buses lines`, returning `none` if `b` is unmatched. -/
noncomputable def matchedLine {rate : ℝ} {buses : B → BusArrival} {lines : L → BusLine}
    {M : SimpleGraph.Subgraph (depotCompatGraph rate buses lines)}
    (hM : M.IsMatching) (b : B) : Option L := by
  classical
  exact if hb : Sum.inl b ∈ M.verts then
    some (exists_inr_of_adj_inl (hM hb).choose_spec.1).choose
  else none

/-- Characterization of `matchedLine hM b = some l` directly via `M.Adj (.inl b) (.inr l)`. -/
@[simp, grind =] theorem matchedLine_eq_some_iff {rate : ℝ} {buses : B → BusArrival}
    {lines : L → BusLine} {M : SimpleGraph.Subgraph (depotCompatGraph rate buses lines)}
    (hM : M.IsMatching) (b : B) (l : L) :
    matchedLine hM b = some l ↔ M.Adj (.inl b) (.inr l) := by
  classical
  dsimp only [matchedLine]
  split_ifs with hb
  · simp only [Option.some.injEq]
    have hch := (hM hb).choose_spec.1
    have hl := (exists_inr_of_adj_inl hch).choose_spec
    constructor
    · rintro rfl
      exact hl ▸ hch
    · intro hadj
      have hv : (hM hb).choose = .inr l := ((hM hb).choose_spec.2 _ hadj).symm
      exact Sum.inr.inj (hl.symm.trans hv)
  · exact ⟨fun h ↦ (by nomatch h), fun hadj ↦ False.elim (hb (M.edge_vert hadj))⟩

@[simp, grind =] theorem matchedLine_eq_none_iff {rate : ℝ} {buses : B → BusArrival}
    {lines : L → BusLine} {M : SimpleGraph.Subgraph (depotCompatGraph rate buses lines)}
    (hM : M.IsMatching) (b : B) :
    matchedLine hM b = none ↔ Sum.inl b ∉ M.verts := by
  classical
  dsimp only [matchedLine]
  split_ifs with hb <;> simp [hb]

/-- Distinct matched buses are assigned to distinct next-day lines. -/
theorem matchedLine_injective {rate : ℝ} {buses : B → BusArrival} {lines : L → BusLine}
    {M : SimpleGraph.Subgraph (depotCompatGraph rate buses lines)} (hM : M.IsMatching)
    {b₁ b₂ : B} {l : L} (h₁ : matchedLine hM b₁ = some l) (h₂ : matchedLine hM b₂ = some l) :
    b₁ = b₂ := by
  rw [matchedLine_eq_some_iff] at h₁ h₂
  exact Sum.inl.inj (hM.eq_of_adj_right h₁ h₂)

/-- Every matched bus–line pair satisfies arrival ordering and dwell-time energy compatibility. -/
theorem matchedLine_compat {rate : ℝ} {buses : B → BusArrival} {lines : L → BusLine}
    {M : SimpleGraph.Subgraph (depotCompatGraph rate buses lines)} (hM : M.IsMatching)
    {b : B} {l : L} (h : matchedLine hM b = some l) :
    (buses b).arrival ≤ (lines l).startTime ∧
      (buses b).energyReq ≤ rate * ((lines l).startTime - (buses b).arrival) := by
  have hadj := M.adj_sub ((matchedLine_eq_some_iff hM b l).1 h)
  simpa using hadj

/-- Finite set of buses saturated by a subgraph `M` of `depotCompatGraph`. -/
noncomputable def matchedBuses [Fintype B] {rate : ℝ} {buses : B → BusArrival}
    {lines : L → BusLine}
    (M : SimpleGraph.Subgraph (depotCompatGraph rate buses lines)) : Finset B := by
  classical exact Finset.univ.filter fun b ↦ Sum.inl b ∈ M.verts

@[simp, grind =] theorem mem_matchedBuses_iff [Fintype B] {rate : ℝ} {buses : B → BusArrival}
    {lines : L → BusLine} {M : SimpleGraph.Subgraph (depotCompatGraph rate buses lines)} {b : B} :
    b ∈ matchedBuses M ↔ Sum.inl b ∈ M.verts := by
  classical simp [matchedBuses]

/-- **Hall deficiency upper bound on depot matchings**: for any matching `M` on
`depotCompatGraph rate buses lines`, the number of matched buses is at most
`Fintype.card B - Finset.hallDeficiency (compatLines rate buses lines)`. -/
theorem card_matchedBuses_le_card_sub_hallDeficiency [Fintype B] [Fintype L] [DecidableEq L]
    {rate : ℝ} {buses : B → BusArrival} {lines : L → BusLine}
    {M : SimpleGraph.Subgraph (depotCompatGraph rate buses lines)} (hM : M.IsMatching) :
    (matchedBuses M).card ≤
      Fintype.card B - Finset.hallDeficiency (compatLines rate buses lines) := by
  set D := matchedBuses M
  have hsome : ∀ b : D, ∃ l : L, matchedLine hM b.1 = some l := by
    intro b
    have hb : Sum.inl b.1 ∈ M.verts := mem_matchedBuses_iff.1 b.2
    cases h : matchedLine hM b.1 with
    | none => exact False.elim (((matchedLine_eq_none_iff hM b.1).1 h) hb)
    | some l => exact ⟨l, rfl⟩
  let f : D → L := fun b ↦ (hsome b).choose
  have hf_eq : ∀ b : D, matchedLine hM b.1 = some (f b) := fun b ↦ (hsome b).choose_spec
  have hfinj : Function.Injective f := by
    intro b₁ b₂ heq
    apply Subtype.ext
    exact matchedLine_injective hM (hf_eq b₁) (heq ▸ hf_eq b₂)
  have hft : ∀ b : D, f b ∈ compatLines rate buses lines b.1 :=
    fun b ↦ mem_compatLines_iff.2 (matchedLine_compat hM (hf_eq b))
  by_cases hd : Finset.hallDeficiency (compatLines rate buses lines) = 0
  · rw [hd, Nat.sub_zero]
    exact Finset.card_le_univ D
  · obtain ⟨S, hS⟩ := Finset.exists_card_sub_card_biUnion_eq_hallDeficiency
      (compatLines rate buses lines)
    have hweak := Finset.card_add_card_le_card_add_card_biUnion_of_partialInjective
      (compatLines rate buses lines) D S f hfinj hft
    omega

/-- Construct a subgraph of `depotCompatGraph rate buses lines` from a partial injective
compatible bus-to-line assignment `f : D → L` on `D : Finset B`. -/
def matchingOfPartialInj {rate : ℝ} {buses : B → BusArrival} {lines : L → BusLine}
    (D : Finset B) (f : D → L)
    (hcompat : ∀ b : D, (depotCompatGraph rate buses lines).Adj (.inl b.1) (.inr (f b))) :
    SimpleGraph.Subgraph (depotCompatGraph rate buses lines) where
  verts := {v | (∃ b : D, v = .inl b.1) ∨ (∃ b : D, v = .inr (f b))}
  Adj u v := (∃ b : D, u = .inl b.1 ∧ v = .inr (f b)) ∨
    (∃ b : D, u = .inr (f b) ∧ v = .inl b.1)
  adj_sub := by
    rintro u v (⟨b, rfl, rfl⟩ | ⟨b, rfl, rfl⟩)
    · exact hcompat b
    · exact (hcompat b).symm
  edge_vert := by
    rintro u v (⟨b, rfl, rfl⟩ | ⟨b, rfl, rfl⟩)
    · exact Or.inl ⟨b, rfl⟩
    · exact Or.inr ⟨b, rfl⟩
  symm := ⟨by
    rintro u v (⟨b, rfl, rfl⟩ | ⟨b, rfl, rfl⟩)
    · exact Or.inr ⟨b, rfl, rfl⟩
    · exact Or.inl ⟨b, rfl, rfl⟩⟩

@[simp, grind =] theorem matchingOfPartialInj_verts {rate : ℝ} {buses : B → BusArrival}
    {lines : L → BusLine} (D : Finset B) (f : D → L)
    (hcompat : ∀ b : D, (depotCompatGraph rate buses lines).Adj (.inl b.1) (.inr (f b))) :
    (matchingOfPartialInj D f hcompat).verts =
      {v | (∃ b : D, v = .inl b.1) ∨ (∃ b : D, v = .inr (f b))} := rfl

@[simp, grind =] theorem matchingOfPartialInj_adj {rate : ℝ} {buses : B → BusArrival}
    {lines : L → BusLine} (D : Finset B) (f : D → L)
    (hcompat : ∀ b : D, (depotCompatGraph rate buses lines).Adj (.inl b.1) (.inr (f b)))
    (u v : B ⊕ L) :
    (matchingOfPartialInj D f hcompat).Adj u v ↔
      (∃ b : D, u = .inl b.1 ∧ v = .inr (f b)) ∨
        (∃ b : D, u = .inr (f b) ∧ v = .inl b.1) := Iff.rfl

/-- `matchingOfPartialInj` is a valid `SimpleGraph.Subgraph.IsMatching` when `f` is injective. -/
theorem matchingOfPartialInj_isMatching {rate : ℝ} {buses : B → BusArrival} {lines : L → BusLine}
    {D : Finset B} {f : D → L} (hf : Function.Injective f)
    (hcompat : ∀ b : D, (depotCompatGraph rate buses lines).Adj (.inl b.1) (.inr (f b))) :
    (matchingOfPartialInj D f hcompat).IsMatching := by
  rintro v (⟨b, rfl⟩ | ⟨b, rfl⟩)
  · refine ⟨.inr (f b), Or.inl ⟨b, rfl, rfl⟩, ?_⟩
    rintro w (⟨b', hb', rfl⟩ | ⟨b', hb', _⟩)
    · have hbb' : b = b' := Subtype.ext (Sum.inl.inj hb')
      rw [hbb']
    · cases hb'
  · refine ⟨.inl b.1, Or.inr ⟨b, rfl, rfl⟩, ?_⟩
    rintro w (⟨b', hb', _⟩ | ⟨b', hb', rfl⟩)
    · cases hb'
    · have hbb' : b = b' := hf (Sum.inr.inj hb')
      rw [hbb']

/-- **Existence of a maximum depot bus-to-line matching**: there exists a matching `M` on
`depotCompatGraph rate buses lines` saturating
`Fintype.card B - Finset.hallDeficiency (compatLines rate buses lines)` buses (the maximum
possible over all matchings). -/
theorem exists_max_depotMatching [Fintype B] [Fintype L] [DecidableEq L]
    (rate : ℝ) (buses : B → BusArrival) (lines : L → BusLine) :
    ∃ M : SimpleGraph.Subgraph (depotCompatGraph rate buses lines),
      M.IsMatching ∧
      (matchedBuses M).card =
        Fintype.card B - Finset.hallDeficiency (compatLines rate buses lines) ∧
      ∀ M' : SimpleGraph.Subgraph (depotCompatGraph rate buses lines),
        M'.IsMatching → (matchedBuses M').card ≤ (matchedBuses M).card := by
  obtain ⟨D, _S, f, hf, hft, _, hDcard⟩ :=
    Finset.exists_partialInjective_card_add_card_eq_card_add_card_biUnion
      (compatLines rate buses lines)
  have hcompat : ∀ b : D, (depotCompatGraph rate buses lines).Adj (.inl b.1) (.inr (f b)) :=
    fun b ↦ mem_compatLines_iff.1 (hft b)
  let M := matchingOfPartialInj D f hcompat
  have hM : M.IsMatching := matchingOfPartialInj_isMatching hf hcompat
  have hset : matchedBuses M = D := by
    ext b
    simp only [mem_matchedBuses_iff, M, matchingOfPartialInj_verts, Set.mem_ofPred_eq]
    constructor
    · rintro (⟨b', hb'⟩ | ⟨b', hb'⟩)
      · exact (Sum.inl.inj hb') ▸ b'.2
      · cases hb'
    · intro hb
      exact Or.inl ⟨⟨b, hb⟩, rfl⟩
  refine ⟨M, hM, hset.symm ▸ hDcard, fun M' hM' ↦ ?_⟩
  rw [hset, hDcard]
  exact card_matchedBuses_le_card_sub_hallDeficiency hM'

/-- Day-ahead `ChargingJob` induced by a depot matching `hM`: matched buses receive their assigned
next-day line's `startTime` as departure deadline, while unmatched buses receive `spareDeadline`. -/
noncomputable def inducedJob {rate : ℝ} {buses : B → BusArrival} {lines : L → BusLine}
    {M : SimpleGraph.Subgraph (depotCompatGraph rate buses lines)} (hM : M.IsMatching)
    (spareDeadline : ℝ) (b : B) : ChargingJob where
  arrival := (buses b).arrival
  departure := match matchedLine hM b with
    | some l => (lines l).startTime
    | none => spareDeadline
  energyReq := (buses b).energyReq
  maxRate := rate

theorem inducedJob_def {rate : ℝ} {buses : B → BusArrival} {lines : L → BusLine}
    {M : SimpleGraph.Subgraph (depotCompatGraph rate buses lines)} (hM : M.IsMatching)
    (spareDeadline : ℝ) (b : B) :
    inducedJob hM spareDeadline b =
      ⟨(buses b).arrival,
       match matchedLine hM b with | some l => (lines l).startTime | none => spareDeadline,
       (buses b).energyReq, rate⟩ := rfl

@[simp, grind =] theorem inducedJob_arrival {rate : ℝ} {buses : B → BusArrival}
    {lines : L → BusLine} {M : SimpleGraph.Subgraph (depotCompatGraph rate buses lines)}
    (hM : M.IsMatching) (spareDeadline : ℝ) (b : B) :
    (inducedJob hM spareDeadline b).arrival = (buses b).arrival := rfl

@[simp, grind =] theorem inducedJob_energyReq {rate : ℝ} {buses : B → BusArrival}
    {lines : L → BusLine} {M : SimpleGraph.Subgraph (depotCompatGraph rate buses lines)}
    (hM : M.IsMatching) (spareDeadline : ℝ) (b : B) :
    (inducedJob hM spareDeadline b).energyReq = (buses b).energyReq := rfl

@[simp, grind =] theorem inducedJob_maxRate {rate : ℝ} {buses : B → BusArrival}
    {lines : L → BusLine} {M : SimpleGraph.Subgraph (depotCompatGraph rate buses lines)}
    (hM : M.IsMatching) (spareDeadline : ℝ) (b : B) :
    (inducedJob hM spareDeadline b).maxRate = rate := rfl

/-- Day-ahead `ChargingInstance` induced by a depot matching `hM` on time windows `windows`. -/
noncomputable def inducedChargingInstance {M_idx : Type*} (windows : M_idx → IntervalWindow)
    {rate : ℝ} {buses : B → BusArrival} {lines : L → BusLine}
    {M : SimpleGraph.Subgraph (depotCompatGraph rate buses lines)} (hM : M.IsMatching)
    (spareDeadline : ℝ) : ChargingInstance M_idx B :=
  ChargingInstance.ofWindows windows (inducedJob hM spareDeadline)

theorem inducedChargingInstance_def {M_idx : Type*} (windows : M_idx → IntervalWindow)
    {rate : ℝ} {buses : B → BusArrival} {lines : L → BusLine}
    {M : SimpleGraph.Subgraph (depotCompatGraph rate buses lines)} (hM : M.IsMatching)
    (spareDeadline : ℝ) :
    inducedChargingInstance windows hM spareDeadline =
      ChargingInstance.ofWindows windows (inducedJob hM spareDeadline) := rfl

@[simp, grind =] theorem inducedChargingInstance_avail {M_idx : Type*}
    (windows : M_idx → IntervalWindow) {rate : ℝ} {buses : B → BusArrival} {lines : L → BusLine}
    {M : SimpleGraph.Subgraph (depotCompatGraph rate buses lines)} (hM : M.IsMatching)
    (spareDeadline : ℝ) (i : M_idx) (b : B) :
    (inducedChargingInstance windows hM spareDeadline).avail i b ↔
      (buses b).arrival ≤ (windows i).startTime ∧
        (windows i).endTime ≤ (inducedJob hM spareDeadline b).departure := Iff.rfl

@[simp, grind =] theorem inducedChargingInstance_energyReq {M_idx : Type*}
    (windows : M_idx → IntervalWindow) {rate : ℝ} {buses : B → BusArrival} {lines : L → BusLine}
    {M : SimpleGraph.Subgraph (depotCompatGraph rate buses lines)} (hM : M.IsMatching)
    (spareDeadline : ℝ) (b : B) :
    (inducedChargingInstance windows hM spareDeadline).energyReq b = (buses b).energyReq := rfl

@[simp, grind =] theorem inducedChargingInstance_maxRate {M_idx : Type*}
    (windows : M_idx → IntervalWindow) {rate : ℝ} {buses : B → BusArrival} {lines : L → BusLine}
    {M : SimpleGraph.Subgraph (depotCompatGraph rate buses lines)} (hM : M.IsMatching)
    (spareDeadline : ℝ) (b : B) :
    (inducedChargingInstance windows hM spareDeadline).maxRate b = rate := rfl

/-- Departure deadline of a matched bus in `inducedJob` equals its assigned line's `startTime`. -/
theorem inducedJob_matched {rate : ℝ} {buses : B → BusArrival}
    {lines : L → BusLine} {M : SimpleGraph.Subgraph (depotCompatGraph rate buses lines)}
    (hM : M.IsMatching) (spareDeadline : ℝ) {b : B} {l : L}
    (h : matchedLine hM b = some l) :
    (inducedJob hM spareDeadline b).departure = (lines l).startTime := by
  simp [inducedJob, h]

/-- Departure deadline of an unmatched bus in `inducedJob` equals `spareDeadline`. -/
theorem inducedJob_unmatched {rate : ℝ} {buses : B → BusArrival}
    {lines : L → BusLine} {M : SimpleGraph.Subgraph (depotCompatGraph rate buses lines)}
    (hM : M.IsMatching) (spareDeadline : ℝ) {b : B}
    (h : matchedLine hM b = none) :
    (inducedJob hM spareDeadline b).departure = spareDeadline := by
  simp [inducedJob, h]

end DepotMatchingModel

/-! ### Sunday spare-bus depot matching witness -/

section SundayWitness

/-- Representative 3-bus depot arrival profile (`30` kW chargers, where two late-arriving
high-demand buses compete for a single late afternoon line, leaving one unmatched spare bus
assigned the end-of-next-day deadline `48`). -/
def sundayBuses : Fin 3 → BusArrival
  | 0 => ⟨18, 90⟩
  | 1 => ⟨22, 240⟩
  | 2 => ⟨23, 240⟩

/-- Next-day line start times `(24, 25, 32)` (in hours from day-0 midnight). -/
def sundayLines : Fin 3 → BusLine
  | 0 => ⟨24⟩
  | 1 => ⟨25⟩
  | 2 => ⟨32⟩

/-- In the `sundayBuses` / `sundayLines` instance at `30` kW charging rate, Hall deficiency is `1`,
so the maximum matching matches `2` of the `3` buses, assigns the remaining unmatched bus the
spare end-of-next-day deadline `48`, and yields a feasible `inducedChargingInstance` over the
48-hour horizon `Fin 48`. -/
theorem sundayDepotWitness :
    Finset.hallDeficiency (compatLines 30 sundayBuses sundayLines) = 1 ∧
    ∃ M : SimpleGraph.Subgraph (depotCompatGraph 30 sundayBuses sundayLines),
      ∃ hM : M.IsMatching,
        (matchedBuses M).card = 2 ∧
        (∀ M' : SimpleGraph.Subgraph (depotCompatGraph 30 sundayBuses sundayLines),
          M'.IsMatching → (matchedBuses M').card ≤ 2) ∧
        (∃ b_unmatched : Fin 3,
          (inducedJob hM 48 b_unmatched).departure = 48 ∧
          (inducedChargingInstance (fun i : Fin 48 ↦ unitWindow i.1) hM 48).avail
            ⟨47, by decide⟩ b_unmatched) := by
  have h1 : compatLines 30 sundayBuses sundayLines 1 = {2} := by
    ext l; fin_cases l <;> simp [sundayBuses, sundayLines] <;> norm_num
  have h2 : compatLines 30 sundayBuses sundayLines 2 = {2} := by
    ext l; fin_cases l <;> simp [sundayBuses, sundayLines] <;> norm_num
  have hdef_ge : 1 ≤ Finset.hallDeficiency (compatLines 30 sundayBuses sundayLines) := by
    let S : Finset (Fin 3) := {1, 2}
    have hbi : S.biUnion (compatLines 30 sundayBuses sundayLines) = {2} := by
      ext l
      simp [S, h1, h2]
    have hle := Finset.card_sub_card_biUnion_le_hallDeficiency
      (compatLines 30 sundayBuses sundayLines) S
    have hScard : S.card = 2 := by decide
    rw [hScard, hbi, Finset.card_singleton] at hle
    exact hle
  let D0 : Finset (Fin 3) := {0, 1}
  let f0 : D0 → Fin 3 := fun b ↦ if b.1 = 0 then 0 else 2
  have hfinj : Function.Injective f0 := by
    rintro ⟨b₁, hb₁⟩ ⟨b₂, hb₂⟩ heq
    have hb₁' : b₁ = 0 ∨ b₁ = 1 := by simpa [D0] using hb₁
    have hb₂' : b₂ = 0 ∨ b₂ = 1 := by simpa [D0] using hb₂
    apply Subtype.ext
    rcases hb₁' with rfl | rfl <;> rcases hb₂' with rfl | rfl <;> simp_all [f0]
  have hcompat0 : ∀ b : D0,
      (depotCompatGraph 30 sundayBuses sundayLines).Adj (.inl b.1) (.inr (f0 b)) := by
    rintro ⟨b, hb⟩
    have hb' : b = 0 ∨ b = 1 := by simpa [D0] using hb
    rcases hb' with rfl | rfl <;> simp [f0, sundayBuses, sundayLines] <;> norm_num
  let M0 := matchingOfPartialInj D0 f0 hcompat0
  have hM0 : M0.IsMatching := matchingOfPartialInj_isMatching hfinj hcompat0
  have hM0_card : (matchedBuses M0).card = 2 := by
    have hset : matchedBuses M0 = D0 := by
      ext b
      simp only [mem_matchedBuses_iff, M0, matchingOfPartialInj_verts, Set.mem_ofPred_eq]
      refine ⟨?_, fun hb ↦ Or.inl ⟨⟨b, hb⟩, rfl⟩⟩
      rintro (⟨b', hb'⟩ | ⟨b', hb'⟩)
      · exact (Sum.inl.inj hb') ▸ b'.2
      · cases hb'
    rw [hset]
    decide
  have hupper := card_matchedBuses_le_card_sub_hallDeficiency hM0
  rw [hM0_card, Fintype.card_fin] at hupper
  have hdef_eq : Finset.hallDeficiency (compatLines 30 sundayBuses sundayLines) = 1 := by omega
  obtain ⟨M, hM, hcard, hmax⟩ := exists_max_depotMatching 30 sundayBuses sundayLines
  rw [Fintype.card_fin, hdef_eq] at hcard
  have hunmatched : ∃ b : Fin 3, b ∉ matchedBuses M := by
    by_contra hall
    push Not at hall
    have heq : matchedBuses M = Finset.univ := Finset.eq_univ_iff_forall.2 hall
    have h3 : (matchedBuses M).card = 3 := by rw [heq]; simp
    omega
  obtain ⟨bu, hbu⟩ := hunmatched
  have hnone : matchedLine hM bu = none :=
    (matchedLine_eq_none_iff hM bu).2 (mem_matchedBuses_iff.not.1 hbu)
  have hdep : (inducedJob hM 48 bu).departure = 48 := inducedJob_unmatched hM 48 hnone
  have hav47 : (inducedChargingInstance (fun i : Fin 48 ↦ unitWindow i.1) hM 48).avail
      ⟨47, by decide⟩ bu := by
    rw [inducedChargingInstance_avail, hdep]
    fin_cases bu <;> simp [sundayBuses] <;> norm_num
  exact ⟨hdef_eq, M, hM, hcard, fun M' hM' ↦ (hmax M' hM').trans_eq hcard, bu, hdep, hav47⟩

end SundayWitness

end Papers.arxiv_2504_06078

module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Semih Kara, Yasin Sonmez, Can Kizilkale, Alex Kurzhanskiy, Nuno C. Martins, and Murat Arcak,
"Congestion Reduction in EV Charger Placement Using Traffic Equilibrium Models",
arXiv:2512.12081 (v1), https://arxiv.org/abs/2512.12081. Original paper copyright (c) 2025 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Finset.Card

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Queue-Based Mesoscopic Traffic Simulator: Link, Node, and Charging Station Models

Formalizes the discrete-time mesoscopic queue-based traffic simulator from Section III of
`2025_version.tex`
(`arXiv:2512.12081v1`): spatial-queuing road links (`fig:link`), non-signalized / roundabout
intersection movement admissibility, and 3-stage EV charging stations (`fig:charging_station`).

## Main declarations

- **Spatial-queuing link dynamics (`sec:queue-based-model`, `fig:link`)**:
  - `Papers.arxiv_2512_12081.SpatialLink`, `Papers.arxiv_2512_12081.SpatialLinkQueues`,
    `Papers.arxiv_2512_12081.SpatialLinkQueues.occupancy`,
    `Papers.arxiv_2512_12081.linkReleasedCount`, `Papers.arxiv_2512_12081.linkReleased`,
    `Papers.arxiv_2512_12081.linkRemainingExit`,
    `Papers.arxiv_2512_12081.linkProgressedRunning`,
    `Papers.arxiv_2512_12081.linkFinishedRunning`,
    `Papers.arxiv_2512_12081.linkPostProgressionExit`,
    `Papers.arxiv_2512_12081.linkAvailSpace`,
    `Papers.arxiv_2512_12081.linkAcceptedArrivals`,
    `Papers.arxiv_2512_12081.linkStep`, `Papers.arxiv_2512_12081.linkRun`,
    `Papers.arxiv_2512_12081.linkRun_const_eq_iterate`.
  - `Papers.arxiv_2512_12081.linkStep_occupancy_le`,
    `Papers.arxiv_2512_12081.linkRun_occupancy_le`,
    `Papers.arxiv_2512_12081.linkStep_iterate_occupancy_le`,
    `Papers.arxiv_2512_12081.linkStep_spillback_blocks_entry`,
    `Papers.arxiv_2512_12081.linkStep_exit_fifo`,
    `Papers.arxiv_2512_12081.linkStep_vehicle_conservation`,
    `Papers.arxiv_2512_12081.linkStep_freeFlow_delay_bound`,
    `Papers.arxiv_2512_12081.linkStep_freeFlow_reaches_exitQueue`.
- **Intersection / node movement admissibility (`sec:queue-based-model`)**:
  - `Papers.arxiv_2512_12081.IntersectionKind`,
    `Papers.arxiv_2512_12081.IntersectionMove`,
    `Papers.arxiv_2512_12081.IsAdmissibleIntersectionBatch`,
    `Papers.arxiv_2512_12081.roundabout_priority_dominates`.
- **3-stage charging station dynamics (`sec:queue-based-model`, `fig:charging_station`)**:
  - `Papers.arxiv_2512_12081.ChargingStation`, `Papers.arxiv_2512_12081.StationQueues`,
    `Papers.arxiv_2512_12081.StationQueues.totalVehicles`,
    `Papers.arxiv_2512_12081.stationReleasedCount`,
    `Papers.arxiv_2512_12081.stationReleased`,
    `Papers.arxiv_2512_12081.stationExitAfterRelease`,
    `Papers.arxiv_2512_12081.stationReadyPorts`,
    `Papers.arxiv_2512_12081.stationChargingPorts`,
    `Papers.arxiv_2512_12081.stationToExit`,
    `Papers.arxiv_2512_12081.stationActivePorts`,
    `Papers.arxiv_2512_12081.stationStep`, `Papers.arxiv_2512_12081.stationRun`,
    `Papers.arxiv_2512_12081.stationRun_const_eq_iterate`.
  - `Papers.arxiv_2512_12081.stationStep_ports_length_le`,
    `Papers.arxiv_2512_12081.stationRun_ports_length_le`,
    `Papers.arxiv_2512_12081.stationStep_iterate_ports_length_le`,
    `Papers.arxiv_2512_12081.stationStep_exitQueue_length_le`,
    `Papers.arxiv_2512_12081.stationRun_exitQueue_length_le`,
    `Papers.arxiv_2512_12081.stationStep_iterate_exitQueue_length_le`,
    `Papers.arxiv_2512_12081.stationStep_vehicle_conservation`,
    `Papers.arxiv_2512_12081.stationStep_iterate_vehicle_conservation`,
    `Papers.arxiv_2512_12081.stationStep_charging_steps_bound`.
- **Concrete multi-step witnesses**:
  - `Papers.arxiv_2512_12081.witnessLink_occupancy_le`,
    `Papers.arxiv_2512_12081.witnessLink_spillback`,
    `Papers.arxiv_2512_12081.witnessLink_fifo_and_delay`,
    `Papers.arxiv_2512_12081.witnessIntersection_conflict_and_roundabout`,
    `Papers.arxiv_2512_12081.witnessStation_bounds_and_conservation`,
    `Papers.arxiv_2512_12081.witnessStation_charging_steps`.

## Source correspondence

Corresponds to Section III (`\label{sec:queue-based-model}`, lines 433–566,
Figures `\label{fig:link}` and `\label{fig:charging_station}`) of
`2025_version.tex` (`arXiv:2512.12081v1`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2512_12081

private lemma length_filter_add_not {α : Type*} (p : α → Bool) :
    ∀ l : List α, (l.filter p).length + (l.filter (fun x ↦ !p x)).length = l.length
  | [] => rfl
  | x :: xs => by
    have ih := length_filter_add_not p xs
    cases hp : p x <;> simp [List.filter, hp] <;> omega

private lemma run_const_eq_iterate {α β γ : Type*} (step : α → β → γ → α)
    (run : (ℕ → β) → (ℕ → γ) → ℕ → α → α)
    (hZero : ∀ b g s, run b g 0 s = s)
    (hSucc : ∀ b g k s, run b g (k + 1) s = step (run b g k s) (b k) (g k))
    (b₀ : β) (g₀ : γ) (k : ℕ) (s : α) :
    run (fun _ ↦ b₀) (fun _ ↦ g₀) k s = (fun x ↦ step x b₀ g₀)^[k] s := by
  induction k with
  | zero => exact hZero _ _ s
  | succ k ih => rw [hSucc, Function.iterate_succ_apply', ih]

private lemma run_invariant {α β γ : Type*} (step : α → β → γ → α)
    (run : (ℕ → β) → (ℕ → γ) → ℕ → α → α) (inv : α → Prop)
    (hZero : ∀ b g s, run b g 0 s = s)
    (hSucc : ∀ b g k s, run b g (k + 1) s = step (run b g k s) (b k) (g k))
    (hStep : ∀ s b g, inv s → inv (step s b g))
    (b : ℕ → β) (g : ℕ → γ) (s : α) (hs : inv s) (k : ℕ) :
    inv (run b g k s) := by
  induction k with
  | zero => simpa [hZero] using hs
  | succ k ih => rw [hSucc]; exact hStep _ _ _ ih

/-! ### Section 1: Spatial-Queuing Link Dynamics -/

/-- Physical parameters of a spatial-queuing road link (`fig:link`, Section III). -/
@[ext]
structure SpatialLink where
  /-- Number of discrete timesteps required to traverse the running segment in free flow. -/
  freeFlowTime : ℕ
  /-- Maximum total vehicle occupancy permitted on the link before upstream spillback. -/
  lengthCap : ℕ
  /-- Maximum number of vehicles admitted into the link per timestep. -/
  inflowCap : ℕ
  /-- Maximum number of vehicles released from the exit queue per timestep. -/
  outflowCap : ℕ
deriving Repr, DecidableEq

/-- Discrete vehicle occupancy of a spatial-queuing link: `(vehicleId, remainingFreeFlowSteps)`
pairs in the running segment and FIFO `vehicleId` entries in the exit queue. -/
@[ext]
structure SpatialLinkQueues where
  /-- Vehicles currently traversing the link together with remaining free-flow timesteps. -/
  running : List (ℕ × ℕ)
  /-- Vehicle IDs waiting at the downstream end of the link in FIFO order. -/
  exitQueue : List ℕ
deriving Repr, DecidableEq

/-- Total number of vehicles occupying the link (running segment plus exit queue). -/
def SpatialLinkQueues.occupancy (st : SpatialLinkQueues) : ℕ :=
  st.running.length + st.exitQueue.length

/-- Number of vehicles released from the front of the exit queue in one timestep. -/
def linkReleasedCount (link : SpatialLink) (st : SpatialLinkQueues) (downstreamSpace : ℕ) : ℕ :=
  min link.outflowCap (min downstreamSpace st.exitQueue.length)

/-- Vehicles exiting the front of the exit queue in FIFO order during one timestep. -/
def linkReleased (link : SpatialLink) (st : SpatialLinkQueues) (downstreamSpace : ℕ) : List ℕ :=
  st.exitQueue.take (linkReleasedCount link st downstreamSpace)

/-- Vehicles remaining at the front of the exit queue after exit release. -/
def linkRemainingExit (link : SpatialLink) (st : SpatialLinkQueues) (downstreamSpace : ℕ) :
    List ℕ :=
  st.exitQueue.drop (linkReleasedCount link st downstreamSpace)

/-- Running-segment vehicles whose remaining free-flow time stays strictly positive after
decrementing by one step. -/
def linkProgressedRunning (st : SpatialLinkQueues) : List (ℕ × ℕ) :=
  (st.running.map (fun p ↦ (p.1, p.2 - 1))).filter (fun p ↦ 0 < p.2)

/-- Running-segment vehicles whose remaining free-flow time reaches `0`, preserving order. -/
def linkFinishedRunning (st : SpatialLinkQueues) : List ℕ :=
  ((st.running.map (fun p ↦ (p.1, p.2 - 1))).filter (fun p ↦ p.2 == 0)).map Prod.fst

/-- Exit queue after releasing front vehicles and appending newly finished running vehicles. -/
def linkPostProgressionExit (link : SpatialLink) (st : SpatialLinkQueues)
    (downstreamSpace : ℕ) : List ℕ :=
  linkRemainingExit link st downstreamSpace ++ linkFinishedRunning st

/-- Remaining vehicle space on the link after exit release and running progression. -/
def linkAvailSpace (link : SpatialLink) (st : SpatialLinkQueues) (downstreamSpace : ℕ) : ℕ :=
  link.lengthCap -
    ((linkProgressedRunning st).length + (linkPostProgressionExit link st downstreamSpace).length)

/-- Arriving vehicles admitted into the link subject to inflow capacity and spillback space. -/
def linkAcceptedArrivals (link : SpatialLink) (st : SpatialLinkQueues) (arrivals : List ℕ)
    (downstreamSpace : ℕ) : List ℕ :=
  arrivals.take (min link.inflowCap (linkAvailSpace link st downstreamSpace))

/-- Exact one-step state transition of a spatial-queuing link: (1) FIFO exit release, (2) running
segment free-flow countdown and transfer to exit queue, and (3) spillback-guarded entry. -/
def linkStep (link : SpatialLink) (st : SpatialLinkQueues) (arrivals : List ℕ)
    (downstreamSpace : ℕ) : SpatialLinkQueues :=
  let running' := linkProgressedRunning st
  let exitQueue' := linkPostProgressionExit link st downstreamSpace
  let accepted := linkAcceptedArrivals link st arrivals downstreamSpace
  if link.freeFlowTime = 0 then
    { running := running', exitQueue := exitQueue' ++ accepted }
  else
    { running := running' ++ accepted.map (fun vid ↦ (vid, link.freeFlowTime)),
      exitQueue := exitQueue' }

/-- Multi-step evolution of a spatial-queuing link over `k` timesteps. -/
def linkRun (link : SpatialLink) (arrSeq : ℕ → List ℕ) (dsSeq : ℕ → ℕ) :
    ℕ → SpatialLinkQueues → SpatialLinkQueues
  | 0, st => st
  | k + 1, st => linkStep link (linkRun link arrSeq dsSeq k st) (arrSeq k) (dsSeq k)

/-- Constant-input `linkRun` coincides with `Nat.iterate` of `linkStep`. -/
theorem linkRun_const_eq_iterate (link : SpatialLink) (arrivals : List ℕ)
    (downstreamSpace : ℕ) (k : ℕ) (st : SpatialLinkQueues) :
    linkRun link (fun _ ↦ arrivals) (fun _ ↦ downstreamSpace) k st =
      (fun s ↦ linkStep link s arrivals downstreamSpace)^[k] st :=
  run_const_eq_iterate (linkStep link) (linkRun link) (fun _ _ _ ↦ rfl) (fun _ _ _ _ ↦ rfl)
    arrivals downstreamSpace k st

private lemma linkProgressedRunning_length_add_finished (st : SpatialLinkQueues) :
    (linkProgressedRunning st).length + (linkFinishedRunning st).length = st.running.length := by
  unfold linkProgressedRunning linkFinishedRunning
  rw [List.length_map]
  have hPred : (fun p : ℕ × ℕ ↦ p.2 == 0) = (fun p : ℕ × ℕ ↦ !decide (0 < p.2)) := by
    funext p; cases hp : p.2 <;> simp
  rw [hPred, length_filter_add_not (fun p : ℕ × ℕ ↦ decide (0 < p.2)), List.length_map]

private lemma linkPostProgression_occupancy_le (link : SpatialLink) (st : SpatialLinkQueues)
    (downstreamSpace : ℕ) :
    (linkProgressedRunning st).length + (linkPostProgressionExit link st downstreamSpace).length ≤
      st.occupancy := by
  unfold linkPostProgressionExit linkRemainingExit SpatialLinkQueues.occupancy
  rw [List.length_append, List.length_drop]
  have hRun := linkProgressedRunning_length_add_finished st
  omega

/-- One-step link transition preserves `st.occupancy ≤ link.lengthCap`. -/
theorem linkStep_occupancy_le (link : SpatialLink) (st : SpatialLinkQueues) (arrivals : List ℕ)
    (downstreamSpace : ℕ) (hCap : st.occupancy ≤ link.lengthCap) :
    (linkStep link st arrivals downstreamSpace).occupancy ≤ link.lengthCap := by
  unfold linkStep SpatialLinkQueues.occupancy
  have hPost : (linkProgressedRunning st).length +
      (linkPostProgressionExit link st downstreamSpace).length ≤ link.lengthCap :=
    (linkPostProgression_occupancy_le link st downstreamSpace).trans hCap
  have hAcc : (linkAcceptedArrivals link st arrivals downstreamSpace).length ≤
      linkAvailSpace link st downstreamSpace := by
    unfold linkAcceptedArrivals; rw [List.length_take]; omega
  unfold linkAvailSpace at hAcc
  split_ifs <;> simp only [List.length_append, List.length_map] <;> omega

/-- Multi-step time-varying link evolution preserves `occupancy ≤ link.lengthCap`. -/
theorem linkRun_occupancy_le (link : SpatialLink) (arrSeq : ℕ → List ℕ) (dsSeq : ℕ → ℕ)
    (st : SpatialLinkQueues) (hCap : st.occupancy ≤ link.lengthCap) (k : ℕ) :
    (linkRun link arrSeq dsSeq k st).occupancy ≤ link.lengthCap :=
  run_invariant (linkStep link) (linkRun link) (fun s ↦ s.occupancy ≤ link.lengthCap)
    (fun _ _ _ ↦ rfl) (fun _ _ _ _ ↦ rfl) (linkStep_occupancy_le link) arrSeq dsSeq st hCap k

/-- Multi-step `Nat.iterate` of `linkStep` preserves `occupancy ≤ link.lengthCap`. -/
theorem linkStep_iterate_occupancy_le (link : SpatialLink) (st : SpatialLinkQueues)
    (arrivals : List ℕ) (downstreamSpace : ℕ) (hCap : st.occupancy ≤ link.lengthCap) (k : ℕ) :
    ((fun s ↦ linkStep link s arrivals downstreamSpace)^[k] st).occupancy ≤ link.lengthCap := by
  rw [← linkRun_const_eq_iterate]
  exact linkRun_occupancy_le link (fun _ ↦ arrivals) (fun _ ↦ downstreamSpace) st hCap k

/-- Spillback entry guard: when post-progression occupancy equals `link.lengthCap`, zero new
arrivals enter (`linkAcceptedArrivals = []`). -/
theorem linkStep_spillback_blocks_entry (link : SpatialLink) (st : SpatialLinkQueues)
    (arrivals : List ℕ) (downstreamSpace : ℕ)
    (hFull : (linkProgressedRunning st).length +
      (linkPostProgressionExit link st downstreamSpace).length = link.lengthCap) :
    linkAcceptedArrivals link st arrivals downstreamSpace = [] ∧
      linkStep link st arrivals downstreamSpace =
        { running := linkProgressedRunning st,
          exitQueue := linkPostProgressionExit link st downstreamSpace } := by
  have hAvail : linkAvailSpace link st downstreamSpace = 0 := by unfold linkAvailSpace; omega
  have hAcc : linkAcceptedArrivals link st arrivals downstreamSpace = [] := by
    simp [linkAcceptedArrivals, hAvail]
  refine ⟨hAcc, ?_⟩
  unfold linkStep; rw [hAcc]; split_ifs <;> simp

/-- Exit queue FIFO property: released vehicles form a prefix of `st.exitQueue` and remaining
vehicles stay at the front of the updated exit queue in exact relative order. -/
theorem linkStep_exit_fifo (link : SpatialLink) (st : SpatialLinkQueues) (arrivals : List ℕ)
    (downstreamSpace : ℕ) :
    linkReleased link st downstreamSpace ++ linkRemainingExit link st downstreamSpace =
      st.exitQueue ∧
    (∃ tail : List ℕ,
      (linkStep link st arrivals downstreamSpace).exitQueue =
        linkRemainingExit link st downstreamSpace ++ tail) ∧
    (linkRemainingExit link st downstreamSpace).Sublist st.exitQueue := by
  refine ⟨List.take_append_drop _ _, ?_, List.drop_sublist _ _⟩
  unfold linkStep linkPostProgressionExit
  split_ifs
  · exact ⟨linkFinishedRunning st ++ linkAcceptedArrivals link st arrivals downstreamSpace,
      by simp [List.append_assoc]⟩
  · exact ⟨linkFinishedRunning st, rfl⟩

/-- Exact vehicle conservation across one `linkStep`. -/
theorem linkStep_vehicle_conservation (link : SpatialLink) (st : SpatialLinkQueues)
    (arrivals : List ℕ) (downstreamSpace : ℕ) :
    (linkStep link st arrivals downstreamSpace).occupancy +
      (linkReleased link st downstreamSpace).length =
      st.occupancy + (linkAcceptedArrivals link st arrivals downstreamSpace).length := by
  unfold linkStep SpatialLinkQueues.occupancy linkPostProgressionExit
    linkReleased linkRemainingExit
  have hRun := linkProgressedRunning_length_add_finished st
  have hExit : (st.exitQueue.drop (linkReleasedCount link st downstreamSpace)).length +
      (st.exitQueue.take (linkReleasedCount link st downstreamSpace)).length =
      st.exitQueue.length := by
    rw [Nat.add_comm, ← List.length_append, List.take_append_drop]
  split_ifs <;> simp only [List.length_append, List.length_map] <;> omega

private lemma mem_linkProgressedRunning_iff (st : SpatialLinkQueues) (p : ℕ × ℕ) :
    p ∈ linkProgressedRunning st ↔
      ∃ rem : ℕ, (p.1, rem) ∈ st.running ∧ p.2 = rem - 1 ∧ 0 < p.2 := by
  unfold linkProgressedRunning
  simp only [List.mem_filter, List.mem_map, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨⟨v, rem⟩, hMem, rfl⟩, hPos⟩
    exact ⟨rem, hMem, rfl, hPos⟩
  · rintro ⟨rem, hMem, hEq, hPos⟩
    refine ⟨⟨(p.1, rem), hMem, ?_⟩, hPos⟩
    ext <;> simp [hEq]

private lemma mem_linkFinishedRunning_iff (st : SpatialLinkQueues) (vid : ℕ) :
    vid ∈ linkFinishedRunning st ↔ ∃ rem : ℕ, (vid, rem) ∈ st.running ∧ rem - 1 = 0 := by
  unfold linkFinishedRunning
  simp only [List.mem_map, List.mem_filter, beq_iff_eq]
  constructor
  · rintro ⟨⟨v, r⟩, ⟨⟨⟨v', rem⟩, hMem, hEq⟩, hr0⟩, rfl⟩; cases hEq; exact ⟨rem, hMem, hr0⟩
  · rintro ⟨rem, hMem, hr0⟩; exact ⟨(vid, 0), ⟨⟨(vid, rem), hMem, by simp [hr0]⟩, rfl⟩, rfl⟩

private lemma mem_linkStep_running_of_accepted (link : SpatialLink) (st : SpatialLinkQueues)
    (arrivals : List ℕ) (downstreamSpace : ℕ) (vid : ℕ) (hPos : 1 ≤ link.freeFlowTime)
    (hAdm : vid ∈ linkAcceptedArrivals link st arrivals downstreamSpace) :
    (vid, link.freeFlowTime) ∈ (linkStep link st arrivals downstreamSpace).running := by
  unfold linkStep; split_ifs with hZero
  · omega
  · exact List.mem_append_right _ (List.mem_map.2 ⟨vid, hAdm, rfl⟩)

private lemma linkStep_running_countdown (link : SpatialLink) (st : SpatialLinkQueues)
    (arrivals : List ℕ) (downstreamSpace : ℕ) (vid rem : ℕ) (hMem : (vid, rem) ∈ st.running)
    (hRem : 2 ≤ rem) :
    (vid, rem - 1) ∈ (linkStep link st arrivals downstreamSpace).running := by
  have hProg : (vid, rem - 1) ∈ linkProgressedRunning st :=
    (mem_linkProgressedRunning_iff st (vid, rem - 1)).2 ⟨rem, hMem, rfl, by omega⟩
  unfold linkStep; split_ifs
  · exact hProg
  · exact List.mem_append_left _ hProg

private lemma linkStep_not_mem_exitQueue_of_countdown (link : SpatialLink) (st : SpatialLinkQueues)
    (arrivals : List ℕ) (downstreamSpace : ℕ) (vid : ℕ) (hNotExit : vid ∉ st.exitQueue)
    (hRun : ∀ p ∈ st.running, p.1 = vid → 2 ≤ p.2) (hPos : 1 ≤ link.freeFlowTime) :
    vid ∉ (linkStep link st arrivals downstreamSpace).exitQueue := by
  unfold linkStep; split_ifs with hZero
  · omega
  · simp only [linkPostProgressionExit, linkRemainingExit, List.mem_append, not_or]
    refine ⟨fun hDrop ↦ hNotExit (List.mem_of_mem_drop hDrop), fun hFin ↦ ?_⟩
    rcases (mem_linkFinishedRunning_iff st vid).1 hFin with ⟨rem, hMem, hr0⟩
    have hGe := hRun (vid, rem) hMem rfl
    omega

private lemma linkRun_countdown_aux (link : SpatialLink) (arrSeq : ℕ → List ℕ) (dsSeq : ℕ → ℕ)
    (st : SpatialLinkQueues) (vid rem : ℕ) (hMem : (vid, rem) ∈ st.running) :
    ∀ k < rem, (vid, rem - k) ∈ (linkRun link arrSeq dsSeq k st).running := by
  intro k
  induction k with
  | zero => intro _; dsimp only [linkRun]; exact hMem
  | succ k ih =>
    intro hk
    have hStep := linkStep_running_countdown link (linkRun link arrSeq dsSeq k st) (arrSeq k)
      (dsSeq k) vid (rem - k) (ih (by omega)) (by omega)
    simpa [linkRun, Nat.sub_sub] using hStep

private lemma linkRun_not_exit_aux (link : SpatialLink) (arrSeq : ℕ → List ℕ) (dsSeq : ℕ → ℕ)
    (st : SpatialLinkQueues) (vid : ℕ) (hPos : 1 ≤ link.freeFlowTime)
    (hNotExit : vid ∉ st.exitQueue)
    (hRun : ∀ p ∈ st.running, p.1 = vid → link.freeFlowTime ≤ p.2) :
    ∀ k < link.freeFlowTime, vid ∉ (linkRun link arrSeq dsSeq k st).exitQueue ∧
      (∀ p ∈ (linkRun link arrSeq dsSeq k st).running,
        p.1 = vid → link.freeFlowTime - k ≤ p.2) := by
  intro k
  induction k with
  | zero => intro _; dsimp only [linkRun]; exact ⟨hNotExit, by simpa using hRun⟩
  | succ k ih =>
    intro hk
    rcases ih (by omega) with ⟨ihExit, ihRun⟩
    have hGeTwo : ∀ p ∈ (linkRun link arrSeq dsSeq k st).running, p.1 = vid → 2 ≤ p.2 :=
      fun p hp hp1 ↦ by have h1 := ihRun p hp hp1; omega
    refine ⟨linkStep_not_mem_exitQueue_of_countdown link _ (arrSeq k) (dsSeq k) vid ihExit
      hGeTwo hPos, fun p hp hp1 ↦ ?_⟩
    change p ∈ (linkStep link (linkRun link arrSeq dsSeq k st) (arrSeq k) (dsSeq k)).running at hp
    unfold linkStep at hp; split_ifs at hp with hZero
    · omega
    · simp only [List.mem_append, List.mem_map] at hp
      rcases hp with hpProg | ⟨v, _, rfl⟩
      · rcases (mem_linkProgressedRunning_iff _ p).1 hpProg with ⟨rem, hMem, hEq, _⟩
        have h1 := ihRun (p.1, rem) hMem hp1
        omega
      · simp only; omega

/-- Free-flow delay lower bound: a newly admitted vehicle with `1 ≤ link.freeFlowTime` remains
in `running` for at least `link.freeFlowTime` steps before reaching `exitQueue`. -/
theorem linkStep_freeFlow_delay_bound (link : SpatialLink) (st : SpatialLinkQueues)
    (arrivals arrivals' : List ℕ) (downstreamSpace downstreamSpace' : ℕ) (vid : ℕ)
    (hPos : 1 ≤ link.freeFlowTime)
    (hAdm : vid ∈ linkAcceptedArrivals link st arrivals downstreamSpace)
    (hNotExit : vid ∉ st.exitQueue) (hNotRun : ∀ p ∈ st.running, p.1 ≠ vid)
    (k : ℕ) (hk : k < link.freeFlowTime) :
    (vid, link.freeFlowTime - k) ∈
      ((fun s ↦ linkStep link s arrivals' downstreamSpace')^[k]
        (linkStep link st arrivals downstreamSpace)).running ∧
    vid ∉
      ((fun s ↦ linkStep link s arrivals' downstreamSpace')^[k]
        (linkStep link st arrivals downstreamSpace)).exitQueue := by
  rw [← linkRun_const_eq_iterate]
  let st₁ := linkStep link st arrivals downstreamSpace
  have hMem₁ := mem_linkStep_running_of_accepted link st arrivals downstreamSpace vid hPos hAdm
  have hNotExit₁ := linkStep_not_mem_exitQueue_of_countdown link st arrivals downstreamSpace vid
    hNotExit (fun p hp hp1 ↦ absurd hp1 (hNotRun p hp)) hPos
  have hRun₁ : ∀ p ∈ st₁.running, p.1 = vid → link.freeFlowTime ≤ p.2 := by
    intro p hp hp1
    dsimp only [st₁] at hp; unfold linkStep at hp; split_ifs at hp with hZero
    · omega
    · simp only [List.mem_append, List.mem_map] at hp
      rcases hp with hpProg | ⟨v, _, rfl⟩
      · rcases (mem_linkProgressedRunning_iff st p).1 hpProg with ⟨rem, hMem, _, _⟩
        exact absurd hp1 (hNotRun (p.1, rem) hMem)
      · simp
  exact ⟨linkRun_countdown_aux link (fun _ ↦ arrivals') (fun _ ↦ downstreamSpace') st₁ vid
    link.freeFlowTime hMem₁ k hk,
    (linkRun_not_exit_aux link (fun _ ↦ arrivals') (fun _ ↦ downstreamSpace') st₁ vid
      hPos hNotExit₁ hRun₁ k hk).1⟩

/-- Free-flow delay tightness: a newly admitted vehicle with `1 ≤ link.freeFlowTime` reaches the
exit queue after `link.freeFlowTime` subsequent steps. -/
theorem linkStep_freeFlow_reaches_exitQueue (link : SpatialLink) (st : SpatialLinkQueues)
    (arrivals arrivals' : List ℕ) (downstreamSpace downstreamSpace' : ℕ) (vid : ℕ)
    (hPos : 1 ≤ link.freeFlowTime)
    (hAdm : vid ∈ linkAcceptedArrivals link st arrivals downstreamSpace) :
    vid ∈
      ((fun s ↦ linkStep link s arrivals' downstreamSpace')^[link.freeFlowTime]
        (linkStep link st arrivals downstreamSpace)).exitQueue := by
  rw [← linkRun_const_eq_iterate]
  let st₁ := linkStep link st arrivals downstreamSpace
  have hMem₁ := mem_linkStep_running_of_accepted link st arrivals downstreamSpace vid hPos hAdm
  obtain ⟨m, hm⟩ : ∃ m : ℕ, link.freeFlowTime = m + 1 := ⟨link.freeFlowTime - 1, by omega⟩
  rw [hm]
  have hPrev := linkRun_countdown_aux link (fun _ ↦ arrivals') (fun _ ↦ downstreamSpace') st₁ vid
    link.freeFlowTime hMem₁ m (by omega)
  have hOne : link.freeFlowTime - m = 1 := by omega
  rw [hOne] at hPrev
  have hFin : vid ∈ linkFinishedRunning
      (linkRun link (fun _ ↦ arrivals') (fun _ ↦ downstreamSpace') m st₁) :=
    (mem_linkFinishedRunning_iff _ vid).2 ⟨1, hPrev, rfl⟩
  have hStep : vid ∈ (linkStep link
      (linkRun link (fun _ ↦ arrivals') (fun _ ↦ downstreamSpace') m st₁)
      arrivals' downstreamSpace').exitQueue := by
    unfold linkStep linkPostProgressionExit; split_ifs
    · exact List.mem_append_left _ (List.mem_append_right _ hFin)
    · exact List.mem_append_right _ hFin
  exact hStep

/-! ### Section 2: Intersection / Node Movement Admissibility -/

/-- Type of roadway intersection in the mesoscopic node model (Section III, line 507): standard
non-signalized equal-priority intersection or roundabout where circulating traffic has priority. -/
inductive IntersectionKind where
  | nonSignalized
  | roundabout
deriving DecidableEq, Repr

/-- A candidate vehicle transfer across an intersection from incoming link `inLink` to outgoing
link `outLink`, tagged with whether the vehicle is already circulating inside a roundabout. -/
@[ext]
structure IntersectionMove (L : Type*) where
  /-- Incoming link from whose exit queue the vehicle departs. -/
  inLink : L
  /-- Outgoing link into which the vehicle enters. -/
  outLink : L
  /-- Vehicle identifier at the front of `inLink`'s exit queue. -/
  vehicleId : ℕ
  /-- Whether the vehicle is already circulating on a roundabout ring. -/
  isRoundaboutCirculating : Bool
deriving DecidableEq, Repr

/-- Movement priority rank at an intersection: `1` for circulating vehicles in a roundabout and
`0` otherwise (equal priority at non-signalized intersections). -/
def IntersectionMove.priority {L : Type*} (kind : IntersectionKind) (m : IntersectionMove L) : ℕ :=
  match kind with
  | .nonSignalized => 0
  | .roundabout => if m.isRoundaboutCirculating then 1 else 0

/-- Admissibility of a batch `moves` of simultaneous vehicle movements across an intersection in
one timestep (Section III, lines 502–507):
1. Each incoming link releases at most `outflowCap l` vehicles and at most its exit-queue length.
2. Each outgoing link receives at most `inflowCap l` vehicles and at most its available space.
3. No two moved vehicles have conflicting turn-movements (`conflicts m₁ m₂`).
4. Roundabout circulating traffic is not blocked by lower-priority entering moves (`yields`). -/
def IsAdmissibleIntersectionBatch {L : Type*} [DecidableEq L]
    (kind : IntersectionKind)
    (outCap availExit availSpace inCap : L → ℕ)
    (conflicts : IntersectionMove L → IntersectionMove L → Prop)
    (yields : IntersectionMove L → IntersectionMove L → Prop)
    (moves : List (IntersectionMove L)) : Prop :=
  (∀ l : L, (moves.filter (fun m ↦ m.inLink = l)).length ≤ min (outCap l) (availExit l)) ∧
  (∀ l : L, (moves.filter (fun m ↦ m.outLink = l)).length ≤ min (inCap l) (availSpace l)) ∧
  (∀ m₁ ∈ moves, ∀ m₂ ∈ moves, m₁ ≠ m₂ → ¬ conflicts m₁ m₂) ∧
  (∀ m₁ ∈ moves, ∀ m₂ ∈ moves, m₁.priority kind < m₂.priority kind → ¬ yields m₂ m₁)

/-- At a roundabout, a circulating vehicle strictly dominates a non-circulating entering vehicle
in intersection priority (`0 < 1`), whereas at a non-signalized intersection all movements share
equal priority (`0 = 0`). -/
theorem roundabout_priority_dominates {L : Type*} (mCirc mEnter : IntersectionMove L)
    (hCirc : mCirc.isRoundaboutCirculating = true)
    (hEnter : mEnter.isRoundaboutCirculating = false) :
    mEnter.priority .roundabout < mCirc.priority .roundabout ∧
    mEnter.priority .nonSignalized = mCirc.priority .nonSignalized := by
  simp [IntersectionMove.priority, hCirc, hEnter]

/-! ### Section 3: 3-Stage EV Charging Station Dynamics -/

/-- Parameters of a 3-stage EV charging station (`fig:charging_station`, Section III). -/
@[ext]
structure ChargingStation where
  /-- Maximum number of vehicles that can simultaneously occupy charging ports. -/
  numPorts : ℕ
  /-- Battery charge increment added per timestep at an active charging port. -/
  chargeRate : ℝ
  /-- Target battery charge threshold required before leaving a charging port. -/
  targetCharge : ℝ
  /-- Maximum number of vehicles held in the station's downstream exit queue. -/
  exitCap : ℕ

/-- Discrete vehicle queues of a 3-stage charging station: entrance queue, charging ports, and
FIFO exit queue. -/
@[ext]
structure StationQueues where
  /-- Vehicles `(vehicleId, charge)` waiting in FIFO order for a free charging port. -/
  entranceQueue : List (ℕ × ℝ)
  /-- Vehicles `(vehicleId, charge)` currently occupying charging ports. -/
  ports : List (ℕ × ℝ)
  /-- Vehicle IDs that completed charging and are queued to exit in FIFO order. -/
  exitQueue : List ℕ

/-- Total number of vehicles currently inside the charging station across all three stages. -/
def StationQueues.totalVehicles (st : StationQueues) : ℕ :=
  st.entranceQueue.length + st.ports.length + st.exitQueue.length

/-- Number of vehicles leaving the front of the station's exit queue in one timestep. -/
def stationReleasedCount (st : StationQueues) (downstreamSpace : ℕ) : ℕ :=
  min downstreamSpace st.exitQueue.length

/-- Vehicles released FIFO from the station's exit queue in one timestep. -/
def stationReleased (st : StationQueues) (downstreamSpace : ℕ) : List ℕ :=
  st.exitQueue.take (stationReleasedCount st downstreamSpace)

/-- Vehicles remaining in the station's exit queue after front release. -/
def stationExitAfterRelease (st : StationQueues) (downstreamSpace : ℕ) : List ℕ :=
  st.exitQueue.drop (stationReleasedCount st downstreamSpace)

/-- Vehicles at charging ports that have reached or exceeded `station.targetCharge`. -/
noncomputable def stationReadyPorts (station : ChargingStation) (st : StationQueues) :
    List (ℕ × ℝ) := by
  classical
  exact st.ports.filter (fun p ↦ decide (station.targetCharge ≤ p.2))

/-- Vehicles at charging ports whose charge is strictly below `station.targetCharge`. -/
noncomputable def stationChargingPorts (station : ChargingStation) (st : StationQueues) :
    List (ℕ × ℝ) := by
  classical
  exact st.ports.filter (fun p ↦ decide (¬ station.targetCharge ≤ p.2))

/-- Ready vehicles admitted from charging ports into the exit queue up to available space. -/
noncomputable def stationToExit (station : ChargingStation) (st : StationQueues)
    (downstreamSpace : ℕ) : List (ℕ × ℝ) :=
  (stationReadyPorts station st).take
    (station.exitCap - (stationExitAfterRelease st downstreamSpace).length)

/-- Vehicles remaining at charging ports after completed vehicles exit and incomplete vehicles
increment charge by `station.chargeRate`. -/
noncomputable def stationActivePorts (station : ChargingStation) (st : StationQueues)
    (downstreamSpace : ℕ) : List (ℕ × ℝ) :=
  (stationReadyPorts station st).drop
      (station.exitCap - (stationExitAfterRelease st downstreamSpace).length) ++
    (stationChargingPorts station st).map (fun p ↦ (p.1, p.2 + station.chargeRate))

/-- Exact one-step state transition of a 3-stage EV charging station. -/
noncomputable def stationStep (station : ChargingStation) (st : StationQueues)
    (arrivals : List (ℕ × ℝ)) (downstreamSpace : ℕ) : StationQueues :=
  let exitAfter := stationExitAfterRelease st downstreamSpace
  let toExit := stationToExit station st downstreamSpace
  let active := stationActivePorts station st downstreamSpace
  let portAvail := station.numPorts - active.length
  { entranceQueue := st.entranceQueue.drop portAvail ++ arrivals,
    ports := active ++ st.entranceQueue.take portAvail,
    exitQueue := exitAfter ++ toExit.map Prod.fst }

/-- Multi-step evolution of a charging station over `k` timesteps. -/
noncomputable def stationRun (station : ChargingStation) (arrSeq : ℕ → List (ℕ × ℝ))
    (dsSeq : ℕ → ℕ) : ℕ → StationQueues → StationQueues
  | 0, st => st
  | k + 1, st => stationStep station (stationRun station arrSeq dsSeq k st) (arrSeq k) (dsSeq k)

/-- Constant-input `stationRun` coincides with `Nat.iterate` of `stationStep`. -/
theorem stationRun_const_eq_iterate (station : ChargingStation) (arrivals : List (ℕ × ℝ))
    (downstreamSpace : ℕ) (k : ℕ) (st : StationQueues) :
    stationRun station (fun _ ↦ arrivals) (fun _ ↦ downstreamSpace) k st =
      (fun s ↦ stationStep station s arrivals downstreamSpace)^[k] st :=
  run_const_eq_iterate (stationStep station) (stationRun station) (fun _ _ _ ↦ rfl)
    (fun _ _ _ _ ↦ rfl) arrivals downstreamSpace k st

private lemma stationReady_length_add_charging (station : ChargingStation)
    (st : StationQueues) :
    (stationReadyPorts station st).length + (stationChargingPorts station st).length =
      st.ports.length := by
  classical
  unfold stationReadyPorts stationChargingPorts
  have hPred : (fun p : ℕ × ℝ ↦ decide (¬ station.targetCharge ≤ p.2)) =
      (fun p : ℕ × ℝ ↦ !decide (station.targetCharge ≤ p.2)) := by
    funext p; by_cases hp : station.targetCharge ≤ p.2 <;> simp [hp]
  rw [hPred]
  exact length_filter_add_not (fun p : ℕ × ℝ ↦ decide (station.targetCharge ≤ p.2)) st.ports

private lemma stationActivePorts_length_le_ports (station : ChargingStation)
    (st : StationQueues) (downstreamSpace : ℕ) :
    (stationActivePorts station st downstreamSpace).length ≤ st.ports.length := by
  unfold stationActivePorts
  rw [List.length_append, List.length_drop, List.length_map]
  have hSplit := stationReady_length_add_charging station st
  omega

/-- One-step charging station transition preserves `st.ports.length ≤ station.numPorts`. -/
theorem stationStep_ports_length_le (station : ChargingStation) (st : StationQueues)
    (arrivals : List (ℕ × ℝ)) (downstreamSpace : ℕ)
    (hPorts : st.ports.length ≤ station.numPorts) :
    (stationStep station st arrivals downstreamSpace).ports.length ≤ station.numPorts := by
  unfold stationStep; simp only [List.length_append, List.length_take]
  have hAct := (stationActivePorts_length_le_ports station st downstreamSpace).trans hPorts
  omega

/-- Multi-step time-varying charging station evolution preserves
`ports.length ≤ station.numPorts`. -/
theorem stationRun_ports_length_le (station : ChargingStation) (arrSeq : ℕ → List (ℕ × ℝ))
    (dsSeq : ℕ → ℕ) (st : StationQueues) (hPorts : st.ports.length ≤ station.numPorts)
    (k : ℕ) :
    (stationRun station arrSeq dsSeq k st).ports.length ≤ station.numPorts :=
  run_invariant (stationStep station) (stationRun station)
    (fun s ↦ s.ports.length ≤ station.numPorts) (fun _ _ _ ↦ rfl) (fun _ _ _ _ ↦ rfl)
    (stationStep_ports_length_le station) arrSeq dsSeq st hPorts k

/-- Multi-step `Nat.iterate` of `stationStep` preserves `ports.length ≤ station.numPorts`. -/
theorem stationStep_iterate_ports_length_le (station : ChargingStation)
    (st : StationQueues) (arrivals : List (ℕ × ℝ)) (downstreamSpace : ℕ)
    (hPorts : st.ports.length ≤ station.numPorts) (k : ℕ) :
    ((fun s ↦ stationStep station s arrivals downstreamSpace)^[k] st).ports.length ≤
      station.numPorts := by
  rw [← stationRun_const_eq_iterate]
  exact stationRun_ports_length_le station (fun _ ↦ arrivals) (fun _ ↦ downstreamSpace) st
    hPorts k

/-- One-step charging station transition preserves `st.exitQueue.length ≤ station.exitCap`. -/
theorem stationStep_exitQueue_length_le (station : ChargingStation) (st : StationQueues)
    (arrivals : List (ℕ × ℝ)) (downstreamSpace : ℕ)
    (hExit : st.exitQueue.length ≤ station.exitCap) :
    (stationStep station st arrivals downstreamSpace).exitQueue.length ≤ station.exitCap := by
  unfold stationStep stationToExit stationExitAfterRelease
  simp only [List.length_append, List.length_map, List.length_take, List.length_drop]
  omega

/-- Multi-step time-varying charging station evolution preserves
`exitQueue.length ≤ station.exitCap`. -/
theorem stationRun_exitQueue_length_le (station : ChargingStation) (arrSeq : ℕ → List (ℕ × ℝ))
    (dsSeq : ℕ → ℕ) (st : StationQueues) (hExit : st.exitQueue.length ≤ station.exitCap)
    (k : ℕ) :
    (stationRun station arrSeq dsSeq k st).exitQueue.length ≤ station.exitCap :=
  run_invariant (stationStep station) (stationRun station)
    (fun s ↦ s.exitQueue.length ≤ station.exitCap) (fun _ _ _ ↦ rfl) (fun _ _ _ _ ↦ rfl)
    (stationStep_exitQueue_length_le station) arrSeq dsSeq st hExit k

/-- Multi-step `Nat.iterate` of `stationStep` preserves `exitQueue.length ≤ station.exitCap`. -/
theorem stationStep_iterate_exitQueue_length_le (station : ChargingStation)
    (st : StationQueues) (arrivals : List (ℕ × ℝ)) (downstreamSpace : ℕ)
    (hExit : st.exitQueue.length ≤ station.exitCap) (k : ℕ) :
    ((fun s ↦ stationStep station s arrivals downstreamSpace)^[k] st).exitQueue.length ≤
      station.exitCap := by
  rw [← stationRun_const_eq_iterate]
  exact stationRun_exitQueue_length_le station (fun _ ↦ arrivals) (fun _ ↦ downstreamSpace) st
    hExit k

/-- Exact vehicle conservation across one `stationStep`. -/
theorem stationStep_vehicle_conservation (station : ChargingStation) (st : StationQueues)
    (arrivals : List (ℕ × ℝ)) (downstreamSpace : ℕ) :
    (stationStep station st arrivals downstreamSpace).totalVehicles +
      (stationReleased st downstreamSpace).length =
      st.totalVehicles + arrivals.length := by
  unfold stationStep StationQueues.totalVehicles stationReleased
    stationExitAfterRelease stationToExit stationActivePorts
  simp only [List.length_append, List.length_map, List.length_take, List.length_drop]
  have hPorts := stationReady_length_add_charging station st
  omega

/-- Multi-step vehicle conservation over `k` constant-input `stationStep` transitions. -/
theorem stationStep_iterate_vehicle_conservation (station : ChargingStation)
    (st : StationQueues) (arrivals : List (ℕ × ℝ)) (downstreamSpace : ℕ) (k : ℕ) :
    ((fun s ↦ stationStep station s arrivals downstreamSpace)^[k] st).totalVehicles +
      ∑ i ∈ Finset.range k,
        (stationReleased ((fun s ↦ stationStep station s arrivals downstreamSpace)^[i] st)
          downstreamSpace).length =
      st.totalVehicles + k * arrivals.length := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', Finset.sum_range_succ]
    have hStep := stationStep_vehicle_conservation station
      ((fun s ↦ stationStep station s arrivals downstreamSpace)^[k] st) arrivals downstreamSpace
    have hMul : (k + 1) * arrivals.length = k * arrivals.length + arrivals.length := by ring
    omega

private lemma stationStep_port_charge_step (station : ChargingStation) (st : StationQueues)
    (arrivals : List (ℕ × ℝ)) (downstreamSpace : ℕ) (vid : ℕ) (c : ℝ)
    (hMem : (vid, c) ∈ st.ports) (hLt : c < station.targetCharge) :
    (vid, c + station.chargeRate) ∈ (stationStep station st arrivals downstreamSpace).ports := by
  classical
  have hChg : (vid, c) ∈ stationChargingPorts station st := by
    unfold stationChargingPorts
    simp [hMem, hLt]
  have hMap : (vid, c + station.chargeRate) ∈
      (stationChargingPorts station st).map (fun p ↦ (p.1, p.2 + station.chargeRate)) :=
    List.mem_map.2 ⟨(vid, c), hChg, rfl⟩
  unfold stationStep stationActivePorts
  exact List.mem_append_left _ (List.mem_append_right _ hMap)

private lemma stationRun_port_charge_aux (station : ChargingStation)
    (arrSeq : ℕ → List (ℕ × ℝ)) (dsSeq : ℕ → ℕ) (st : StationQueues) (vid : ℕ) (c₀ : ℝ)
    (hRate : 0 < station.chargeRate) (hMem : (vid, c₀) ∈ st.ports) :
    ∀ k < Nat.ceil ((station.targetCharge - c₀) / station.chargeRate),
      c₀ + (k : ℝ) * station.chargeRate < station.targetCharge ∧
        (vid, c₀ + (k : ℝ) * station.chargeRate) ∈
          (stationRun station arrSeq dsSeq k st).ports := by
  intro k
  induction k with
  | zero =>
    intro hk
    have hMulLt : ((0 : ℕ) : ℝ) * station.chargeRate < station.targetCharge - c₀ :=
      (lt_div_iff₀ hRate).1 (Nat.lt_ceil.1 hk)
    dsimp only [stationRun]
    exact ⟨by linarith, by simpa using hMem⟩
  | succ k ih =>
    intro hk
    have hMulLt : ((k + 1 : ℕ) : ℝ) * station.chargeRate < station.targetCharge - c₀ :=
      (lt_div_iff₀ hRate).1 (Nat.lt_ceil.1 hk)
    rcases ih (by omega) with ⟨hPrevLt, hPrevMem⟩
    have hNext := stationStep_port_charge_step station (stationRun station arrSeq dsSeq k st)
      (arrSeq k) (dsSeq k) vid (c₀ + (k : ℝ) * station.chargeRate) hPrevMem hPrevLt
    have hEq : c₀ + (k : ℝ) * station.chargeRate + station.chargeRate =
        c₀ + ((k + 1 : ℕ) : ℝ) * station.chargeRate := by push_cast; ring
    refine ⟨by linarith, ?_⟩
    change (vid, c₀ + ((k + 1 : ℕ) : ℝ) * station.chargeRate) ∈
      (stationStep station (stationRun station arrSeq dsSeq k st) (arrSeq k) (dsSeq k)).ports
    rwa [← hEq]

/-- Charging duration lower bound and target attainment: a vehicle at a port with initial charge
`c₀ < station.targetCharge` requires at least
`N := Nat.ceil ((station.targetCharge - c₀) / station.chargeRate)` charging steps to reach
`station.targetCharge`. -/
theorem stationStep_charging_steps_bound (station : ChargingStation) (st : StationQueues)
    (arrivals : List (ℕ × ℝ)) (downstreamSpace : ℕ) (vid : ℕ) (c₀ : ℝ)
    (hRate : 0 < station.chargeRate) (hLt : c₀ < station.targetCharge)
    (hMem : (vid, c₀) ∈ st.ports) :
    let N := Nat.ceil ((station.targetCharge - c₀) / station.chargeRate)
    1 ≤ N ∧
    (∀ k < N,
      c₀ + (k : ℝ) * station.chargeRate < station.targetCharge ∧
      (vid, c₀ + (k : ℝ) * station.chargeRate) ∈
        ((fun s ↦ stationStep station s arrivals downstreamSpace)^[k] st).ports) ∧
    (station.targetCharge ≤ c₀ + (N : ℝ) * station.chargeRate ∧
      (vid, c₀ + (N : ℝ) * station.chargeRate) ∈
        ((fun s ↦ stationStep station s arrivals downstreamSpace)^[N] st).ports) := by
  dsimp only
  set N := Nat.ceil ((station.targetCharge - c₀) / station.chargeRate)
  have hPos : 0 < N := Nat.ceil_pos.mpr (div_pos (sub_pos.mpr hLt) hRate)
  have hBound : ∀ k < N,
      c₀ + (k : ℝ) * station.chargeRate < station.targetCharge ∧
      (vid, c₀ + (k : ℝ) * station.chargeRate) ∈
        ((fun s ↦ stationStep station s arrivals downstreamSpace)^[k] st).ports := by
    intro k hk; rw [← stationRun_const_eq_iterate]
    exact stationRun_port_charge_aux station (fun _ ↦ arrivals) (fun _ ↦ downstreamSpace) st
      vid c₀ hRate hMem k hk
  refine ⟨hPos, hBound, ?_, ?_⟩
  · have hLe : (station.targetCharge - c₀) / station.chargeRate ≤ (N : ℝ) := Nat.le_ceil _
    have hMul : station.targetCharge - c₀ ≤ (N : ℝ) * station.chargeRate :=
      (div_le_iff₀ hRate).1 hLe
    linarith
  · obtain ⟨m, hm⟩ : ∃ m : ℕ, N = m + 1 := ⟨N - 1, by omega⟩
    rcases hBound m (by omega) with ⟨hPrevLt, hPrevMem⟩
    rw [hm, Function.iterate_succ_apply']
    have hNext := stationStep_port_charge_step station
      ((fun s ↦ stationStep station s arrivals downstreamSpace)^[m] st)
      arrivals downstreamSpace vid (c₀ + (m : ℝ) * station.chargeRate) hPrevMem hPrevLt
    have hEq : c₀ + (m : ℝ) * station.chargeRate + station.chargeRate =
        c₀ + ((m + 1 : ℕ) : ℝ) * station.chargeRate := by push_cast; ring
    rwa [← hEq]

/-! ### Section 4: Concrete Multi-Step Physical Simulator Witnesses -/

/-- Concrete spatial-queuing road link parameters for the multi-step witness. -/
def witnessLink : SpatialLink :=
  { freeFlowTime := 2, lengthCap := 3, inflowCap := 2, outflowCap := 1 }

/-- Four-step evolution of `witnessLink` starting from an empty link. -/
def witnessLinkQueues4 : SpatialLinkQueues :=
  let s0 : SpatialLinkQueues := { running := [], exitQueue := [] }
  let s1 := linkStep witnessLink s0 [101, 102, 103] 1
  let s2 := linkStep witnessLink s1 [103] 0
  let s3 := linkStep witnessLink s2 [104] 0
  linkStep witnessLink s3 [104] 2

/-- The concrete 4-step link witness satisfies the capacity bound. -/
theorem witnessLink_occupancy_le :
    witnessLinkQueues4 = { running := [(104, 2)], exitQueue := [102, 103] } ∧
    witnessLinkQueues4.occupancy ≤ witnessLink.lengthCap := by
  decide

/-- Full occupancy at step 3 of the concrete link witness blocks `[104]` via spillback. -/
theorem witnessLink_spillback :
    let s0 : SpatialLinkQueues := { running := [], exitQueue := [] }
    let s1 := linkStep witnessLink s0 [101, 102, 103] 1
    let s2 := linkStep witnessLink s1 [103] 0
    linkAcceptedArrivals witnessLink s2 [104] 0 = [] := by
  decide

/-- Vehicle `101` spends `freeFlowTime = 2` steps in `running` and exits FIFO ahead of `102`. -/
theorem witnessLink_fifo_and_delay :
    let s0 : SpatialLinkQueues := { running := [], exitQueue := [] }
    let s1 := linkStep witnessLink s0 [101, 102, 103] 1
    let s2 := linkStep witnessLink s1 [103] 0
    let s3 := linkStep witnessLink s2 [104] 0
    (101, 2) ∈ s1.running ∧ (101, 1) ∈ s2.running ∧ 101 ∈ s3.exitQueue ∧
      linkReleased witnessLink s3 2 = [101] := by
  decide

/-- Concrete 4-arm intersection witness illustrating perpendicular turn conflict exclusion and
roundabout priority dominance. -/
theorem witnessIntersection_conflict_and_roundabout :
    let mNS : IntersectionMove (Fin 4) :=
      { inLink := 0, outLink := 2, vehicleId := 1, isRoundaboutCirculating := true }
    let mEW : IntersectionMove (Fin 4) :=
      { inLink := 1, outLink := 3, vehicleId := 2, isRoundaboutCirculating := false }
    let conflicts : IntersectionMove (Fin 4) → IntersectionMove (Fin 4) → Prop :=
      fun a b ↦ a.inLink ≠ b.inLink ∧ a.outLink ≠ b.outLink
    let yields : IntersectionMove (Fin 4) → IntersectionMove (Fin 4) → Prop :=
      fun a b ↦ a.outLink = b.inLink
    IsAdmissibleIntersectionBatch .nonSignalized
      (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1) conflicts yields [mNS] ∧
    ¬ IsAdmissibleIntersectionBatch .nonSignalized
      (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1) conflicts yields [mNS, mEW] ∧
    mEW.priority .roundabout < mNS.priority .roundabout := by
  intro mNS mEW conflicts yields
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨fun l ↦ (List.length_filter_le _ _).trans (by simp),
      fun l ↦ (List.length_filter_le _ _).trans (by simp), ?_, ?_⟩
    · intro m₁ hm₁ m₂ hm₂ hne
      simp only [List.mem_singleton] at hm₁ hm₂
      exact False.elim (hne (hm₁.trans hm₂.symm))
    · intro m₁ hm₁ m₂ hm₂ hlt
      simp only [List.mem_singleton] at hm₁ hm₂
      subst hm₁ hm₂; exact False.elim (lt_irrefl _ hlt)
  · intro hAdm
    exact hAdm.2.2.1 mNS (by simp [mNS]) mEW (by simp [mEW]) (by decide) ⟨by decide, by decide⟩
  · exact (roundabout_priority_dominates mNS mEW rfl rfl).1

/-- Concrete 3-stage charging station parameters for the multi-step witness. -/
def witnessStation : ChargingStation :=
  { numPorts := 2, chargeRate := 3, targetCharge := 5, exitCap := 2 }

/-- Initial 3-stage charging station queues with three waiting EVs. -/
def witnessStationInit : StationQueues :=
  { entranceQueue := [(201, 0), (202, 1), (203, 0)], ports := [], exitQueue := [] }

/-- On the concrete charging station state, `stationStep` respects capacities and conserves
vehicles. -/
theorem witnessStation_bounds_and_conservation :
    let st1 := stationStep witnessStation witnessStationInit [(204, 2)] 1
    st1.ports.length ≤ witnessStation.numPorts ∧
    st1.exitQueue.length ≤ witnessStation.exitCap ∧
    st1.totalVehicles + (stationReleased witnessStationInit 1).length =
      witnessStationInit.totalVehicles + ([(204, 2)] : List (ℕ × ℝ)).length := by
  refine ⟨?_, ?_, ?_⟩
  · exact stationStep_ports_length_le witnessStation witnessStationInit [(204, 2)] 1
      (by simp [witnessStationInit, witnessStation])
  · exact stationStep_exitQueue_length_le witnessStation witnessStationInit [(204, 2)] 1
      (by simp [witnessStationInit, witnessStation])
  · exact stationStep_vehicle_conservation witnessStation witnessStationInit [(204, 2)] 1

/-- Vehicle `(201, 0)` at a port requires `Nat.ceil ((5 - 0) / 3) = 2` charging steps. -/
theorem witnessStation_charging_steps :
    let stPort : StationQueues :=
      { entranceQueue := [], ports := [(201, 0)], exitQueue := [] }
    Nat.ceil ((witnessStation.targetCharge - 0) / witnessStation.chargeRate) = 2 ∧
    (201, 0 + (1 : ℝ) * witnessStation.chargeRate) ∈
      ((fun s ↦ stationStep witnessStation s [] 1)^[1] stPort).ports ∧
    witnessStation.targetCharge ≤ 0 + (2 : ℝ) * witnessStation.chargeRate := by
  have hRate : 0 < witnessStation.chargeRate := by norm_num [witnessStation]
  have hLt : (0 : ℝ) < witnessStation.targetCharge := by norm_num [witnessStation]
  have hCeil : Nat.ceil ((witnessStation.targetCharge - 0) / witnessStation.chargeRate) =
      2 := by
    rw [Nat.ceil_eq_iff (by norm_num)]; constructor <;> norm_num [witnessStation]
  rcases stationStep_charging_steps_bound witnessStation
      { entranceQueue := [], ports := [(201, 0)], exitQueue := [] } [] 1 201 0 hRate hLt (by simp)
    with ⟨_, hStep, hReach, _⟩
  refine ⟨hCeil, by simpa using (hStep 1 (by omega)).2, ?_⟩
  rwa [hCeil] at hReach

end Papers.arxiv_2512_12081

module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lucas Kletzander, Tommaso Mannelli Mazzoli,
   Nysret Musliu, Pascal Van Hentenryck, "Integrating Column Generation and Large Neighborhood
   Search for Bus Driver Scheduling with Complex Break Constraints", arXiv:2505.02485v1,
   https://arxiv.org/abs/2505.02485v1, DOI: https://doi.org/10.1613/jair.1.19027. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Powerset
public import Mathlib.Order.Hom.Basic
public import Papers.arxiv_2505_02485.MasterBranchPrice

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Large Neighborhood Search and Column Generation Integration for BDSP

This module formalizes the Adaptive Large Neighborhood Search (ALNS) framework, induced BDSP
sub-instances, destroy-and-repair schedule recombination, dynamic sub-problem sizing, adaptive
operator weight updates, tight Column Generation integration via persistent column storage and a
global background MIP solver, the seven LNS integration variants, greedy initial shift construction,
and the relative optimality gap metric of `arXiv:2505.02485v1` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2505_02485.subInstance`, `subLegToFull`, `liftSubShift`, `restrictShiftToSub`:
  Induced BDSP sub-instance on `L' : Finset I.legs`, canonical order-preserving leg embedding, and
  shift lifting/restriction preserving `shiftLegList`, `shiftConsecPairs`, `IsFeasibleShift`, and
  `shiftCost`.
* `Papers.arxiv_2505_02485.destroyedLegs`, `destroyedToSubSolution`, `repairRecombine`,
  `lnsAccept`, `lnsTrajectory`: Sub-instance projection of destroyed shifts, full-schedule
  recombination `(S.parts \ destroyed) ∪ E_star.parts.image (liftSubShift ...)` with feasibility
  preservation and additive objective identity `objective_repairRecombine_sub_objective`, and
  strict-improvement LNS trajectories.
* `Papers.arxiv_2505_02485.uniformDestroyPool`, `weightedDestroyCount`, `uniformRemainderCount`,
  `shiftCostWeightProb`, `shiftsSharingTour`, `tourRemover`, `greedyAssignChoice`:
  Uniform, cost-weighted/uniform split, and iterative tour-sharing destroy mechanisms (with a
  concrete feasible witness `tourRemover_strictly_exceeds_k_witness`), plus the `500`-cost greedy
  new-shift assignment threshold.
* `Papers.arxiv_2505_02485.stepSubproblemSize`, `runSubproblemSize`, `initOperatorWeights`,
  `rouletteProb`, `alnsPerfRatio`, `alnsUpdateWeight`, `alnsWeightSeq`:
  Dynamic sub-problem size controller, roulette-wheel probabilities, and adaptive weight updates.
* `Papers.arxiv_2505_02485.StorageSelectMode`, `selectColumns`, `updateColumnStorage`,
  `initSubproblemColumns`, `initSubproblemSubPool`, `backgroundBestUpdate`, `storageTrajectory`,
  `LNSVariantConfig`, `allLNSVariants`, `relativeGap`:
  Column storage, sub-problem column reuse, 3-way background `argmin` update, warm-start IP
  monotonicity, full-vs-best storage dominance (and strict separation witness), the seven LNS
  integration variants, and the relative `GAP` metric.

## Source correspondence

* Section 5, Algorithm 2: `lnsAccept`, `lnsTrajectory`,
  `isFeasibleSolution_lnsAccept`, `objective_lnsTrajectory_le_init`.
* Section 5.1 (lines 770–778): `uniformDestroyPool`, `weightedDestroyCount`,
  `uniformRemainderCount`, `shiftCostWeightProb`, `shiftsSharingTour`, `tourRemover`,
  `tourRemover_subset_parts`, `card_tourRemover_ge_of_covers_activeTours`,
  `tourRemover_strictly_exceeds_k_witness`.
* Section 5.2 (lines 779–791): `subInstance`, `subLegToFull`, `liftSubShift`, `restrictShiftToSub`,
  `isFeasibleShift_liftSubShift_iff`, `shiftCost_liftSubShift`, `destroyedLegs`, `repairRecombine`,
  `isFeasibleSolution_repairRecombine`, `objective_repairRecombine_sub_objective`,
  `objective_repairRecombine_lt_iff`.
* Section 5.3 & 7.2.2–7.2.3 (lines 792–799, 993–1040): `defaultMinDestroySize`,
  `defaultInitialDestroySize`, `defaultMaxDestroySize`, `defaultMaxNoImpIters`,
  `stepSubproblemSize`, `stepSubproblemSize_bounds`, `runSubproblemSize_replicate_false`.
* Section 5.4, Equations (26)–(27): `initOperatorWeights`,
  `rouletteProb`, `sum_rouletteProb`, `alnsPerfRatio`, `alnsUpdateWeight`, `alnsWeightSeq`.
* Section 6.1–6.3, Equations (28)–(29): `StorageSelectMode`, `selectColumns`, `updateColumnStorage`,
  `initSubproblemColumns`, `initSubproblemSubPool`, `backgroundBestUpdate`,
  `background_warm_start_step`, `background_warm_start_multi_cycle`, `storageTrajectory`,
  `full_storage_dominates_best_storage`, `full_storage_strict_advantage_witness`.
* Section 7, Equation (30), Greedy construction (lines 896–898), and Table 2: `relativeGap`,
  `greedyNewShiftThreshold`, `greedyAssignChoice`,
  `LNSVariantConfig`, `lnsPlain`–`lnsRBF`, `allLNSVariants`, `mem_allLNSVariants_iff_isWellFormed`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2505_02485

/-! ### 1. Induced Sub-Instances and Order-Preserving Shift Lifting/Restriction -/

/-- Induced `BDSPInstance` on `L' : Finset I.legs`, retaining `I`'s positions, `dist`, `startWork`,
and `endWork`. -/
noncomputable def subInstance (I : BDSPInstance) (L' : Finset I.legs) : BDSPInstance where
  positions := I.positions
  dist := I.dist
  startWork := I.startWork
  endWork := I.endWork
  legs := L'.map ⟨Subtype.val, Subtype.val_injective⟩
  startPos_mem := by
    intro b hb; obtain ⟨l, _, rfl⟩ := Finset.mem_map.mp hb; exact I.startPos_mem _ l.2
  endPos_mem := by
    intro b hb; obtain ⟨l, _, rfl⟩ := Finset.mem_map.mp hb; exact I.endPos_mem _ l.2
  startTime_lt_endTime := by
    intro b hb; obtain ⟨l, _, rfl⟩ := Finset.mem_map.mp hb; exact I.startTime_lt_endTime _ l.2
  same_tour_disjoint := by
    intro b₁ hb₁ b₂ hb₂ hne htour
    obtain ⟨l₁, _, rfl⟩ := Finset.mem_map.mp hb₁; obtain ⟨l₂, _, rfl⟩ := Finset.mem_map.mp hb₂
    exact I.same_tour_disjoint l₁.1 l₁.2 l₂.1 l₂.2 hne htour
  startWork_nonneg := by exact I.startWork_nonneg
  endWork_nonneg := by exact I.endWork_nonneg
  dist_nonneg := by exact I.dist_nonneg

@[simp, grind =] theorem subInstance_positions (I : BDSPInstance) (L' : Finset I.legs) :
    (subInstance I L').positions = I.positions := rfl
@[simp, grind =] theorem subInstance_dist (I : BDSPInstance) (L' : Finset I.legs) :
    (subInstance I L').dist = I.dist := rfl
@[simp, grind =] theorem subInstance_startWork (I : BDSPInstance) (L' : Finset I.legs) :
    (subInstance I L').startWork = I.startWork := rfl
@[simp, grind =] theorem subInstance_endWork (I : BDSPInstance) (L' : Finset I.legs) :
    (subInstance I L').endWork = I.endWork := rfl
theorem subInstance_legs_def (I : BDSPInstance) (L' : Finset I.legs) :
    (subInstance I L').legs = L'.map ⟨Subtype.val, Subtype.val_injective⟩ := rfl
@[simp, grind =] theorem mem_subInstance_legs_iff {I : BDSPInstance} {L' : Finset I.legs}
    {b : BusLeg} : b ∈ (subInstance I L').legs ↔ ∃ l ∈ L', l.1 = b := by
  rw [subInstance_legs_def, Finset.mem_map]; rfl
/-- Every bus leg in `(subInstance I L').legs` belongs to the ambient leg set `I.legs`. -/
theorem subInstance_legs_subset (I : BDSPInstance) (L' : Finset I.legs) :
    (subInstance I L').legs ⊆ I.legs := fun _ hb =>
  let ⟨l, _, heq⟩ := mem_subInstance_legs_iff.mp hb; heq ▸ l.2
@[simp] theorem card_subInstance_legs (I : BDSPInstance) (L' : Finset I.legs) :
    (subInstance I L').legs.card = L'.card := Finset.card_map _

/-- Canonical order-preserving embedding from legs of `subInstance I L'` into `I.legs`. -/
noncomputable def subLegToFull (I : BDSPInstance) (L' : Finset I.legs) :
    (subInstance I L').legs ↪o I.legs where
  toFun x := ⟨x.1, subInstance_legs_subset I L' x.2⟩
  inj' := by intro x y h; exact Subtype.ext (congrArg (Subtype.val : I.legs → BusLeg) h)
  map_rel_iff' := by intro _ _; exact Iff.rfl
@[simp, grind =] theorem coe_subLegToFull (I : BDSPInstance) (L' : Finset I.legs)
    (x : (subInstance I L').legs) : (subLegToFull I L' x : BusLeg) = x.1 := rfl
theorem subLegToFull_def (I : BDSPInstance) (L' : Finset I.legs) (x : (subInstance I L').legs) :
    subLegToFull I L' x = ⟨x.1, subInstance_legs_subset I L' x.2⟩ := rfl
theorem subLegToFull_mem (I : BDSPInstance) (L' : Finset I.legs) (x : (subInstance I L').legs) :
    subLegToFull I L' x ∈ L' :=
  let ⟨l, hl, heq⟩ := mem_subInstance_legs_iff.mp x.2
  (Subtype.ext heq : l = subLegToFull I L' x) ▸ hl

/-- Inverse constructor sending `l : I.legs` with `hl : l ∈ L'` to `(subInstance I L').legs`. -/
noncomputable def fullLegToSub (I : BDSPInstance) (L' : Finset I.legs)
    (l : I.legs) (hl : l ∈ L') : (subInstance I L').legs :=
  ⟨l.1, mem_subInstance_legs_iff.mpr ⟨l, hl, rfl⟩⟩
theorem fullLegToSub_def (I : BDSPInstance) (L' : Finset I.legs) (l : I.legs) (hl : l ∈ L') :
    fullLegToSub I L' l hl = ⟨l.1, mem_subInstance_legs_iff.mpr ⟨l, hl, rfl⟩⟩ := rfl
@[simp, grind =] theorem coe_fullLegToSub (I : BDSPInstance) (L' : Finset I.legs)
    (l : I.legs) (hl : l ∈ L') : (fullLegToSub I L' l hl : BusLeg) = l.1 := rfl
@[simp] theorem subLegToFull_fullLegToSub (I : BDSPInstance) (L' : Finset I.legs)
    (l : I.legs) (hl : l ∈ L') : subLegToFull I L' (fullLegToSub I L' l hl) = l := Subtype.ext rfl
@[simp] theorem fullLegToSub_subLegToFull (I : BDSPInstance) (L' : Finset I.legs)
    (x : (subInstance I L').legs) :
    fullLegToSub I L' (subLegToFull I L' x) (subLegToFull_mem I L' x) = x := Subtype.ext rfl
theorem map_univ_subLegToFull (I : BDSPInstance) (L' : Finset I.legs) :
    (Finset.univ : Finset (subInstance I L').legs).map (subLegToFull I L').toEmbedding = L' := by
  ext l; simp only [Finset.mem_map, Finset.mem_univ, true_and]
  exact ⟨fun ⟨x, hx⟩ => hx ▸ subLegToFull_mem I L' x,
    fun hl => ⟨fullLegToSub I L' l hl, subLegToFull_fullLegToSub I L' l hl⟩⟩

/-- Lifts a sub-instance shift `s` to `Finset I.legs` along `subLegToFull I L'`. -/
noncomputable def liftSubShift (I : BDSPInstance) (L' : Finset I.legs)
    (s : Finset (subInstance I L').legs) : Finset I.legs := s.map (subLegToFull I L').toEmbedding
theorem liftSubShift_def (I : BDSPInstance) (L' : Finset I.legs)
    (s : Finset (subInstance I L').legs) :
    liftSubShift I L' s = s.map (subLegToFull I L').toEmbedding := rfl
@[simp, grind =] theorem mem_liftSubShift_iff {I : BDSPInstance} {L' : Finset I.legs}
    {s : Finset (subInstance I L').legs} {l : I.legs} :
    l ∈ liftSubShift I L' s ↔ ∃ x ∈ s, subLegToFull I L' x = l := by
  rw [liftSubShift_def, Finset.mem_map]; rfl
theorem liftSubShift_subset (I : BDSPInstance) (L' : Finset I.legs)
    (s : Finset (subInstance I L').legs) : liftSubShift I L' s ⊆ L' := fun _ hl =>
  let ⟨x, _, heq⟩ := mem_liftSubShift_iff.mp hl; heq ▸ subLegToFull_mem I L' x
@[simp] theorem liftSubShift_empty (I : BDSPInstance) (L' : Finset I.legs) :
    liftSubShift I L' ∅ = ∅ := by simp [liftSubShift]
@[simp] theorem liftSubShift_nonempty_iff (I : BDSPInstance) (L' : Finset I.legs)
    (s : Finset (subInstance I L').legs) : (liftSubShift I L' s).Nonempty ↔ s.Nonempty :=
  Finset.map_nonempty
@[simp] theorem card_liftSubShift (I : BDSPInstance) (L' : Finset I.legs)
    (s : Finset (subInstance I L').legs) : (liftSubShift I L' s).card = s.card := Finset.card_map _

/-- Restricts a full-instance shift `s : Finset I.legs` to `Finset (subInstance I L').legs`. -/
noncomputable def restrictShiftToSub (I : BDSPInstance) (L' : Finset I.legs)
    (s : Finset I.legs) : Finset (subInstance I L').legs :=
  s.preimage (subLegToFull I L') (subLegToFull I L').injective.injOn
theorem restrictShiftToSub_def (I : BDSPInstance) (L' : Finset I.legs) (s : Finset I.legs) :
    restrictShiftToSub I L' s =
      s.preimage (subLegToFull I L') (subLegToFull I L').injective.injOn := rfl
@[simp, grind =] theorem mem_restrictShiftToSub_iff {I : BDSPInstance} {L' : Finset I.legs}
    {s : Finset I.legs} {x : (subInstance I L').legs} :
    x ∈ restrictShiftToSub I L' s ↔ subLegToFull I L' x ∈ s := Finset.mem_preimage
@[simp] theorem restrictShiftToSub_liftSubShift (I : BDSPInstance) (L' : Finset I.legs)
    (s : Finset (subInstance I L').legs) : restrictShiftToSub I L' (liftSubShift I L' s) = s := by
  ext x; rw [mem_restrictShiftToSub_iff, mem_liftSubShift_iff]
  exact ⟨fun ⟨y, hy, heq⟩ => (subLegToFull I L').injective heq ▸ hy, fun hx => ⟨x, hx, rfl⟩⟩
theorem liftSubShift_injective (I : BDSPInstance) (L' : Finset I.legs) :
    Function.Injective (liftSubShift I L') := fun _ _ h => by
  simpa using congrArg (restrictShiftToSub I L') h
/-- Any full-instance shift `s ⊆ L'` is recovered identically after restricting and lifting. -/
@[simp] theorem liftSubShift_restrictShiftToSub (I : BDSPInstance) (L' : Finset I.legs)
    {s : Finset I.legs} (hs : s ⊆ L') : liftSubShift I L' (restrictShiftToSub I L' s) = s := by
  ext l; rw [mem_liftSubShift_iff]
  refine ⟨fun ⟨x, hx, heq⟩ => heq ▸ mem_restrictShiftToSub_iff.mp hx, fun hl => ?_⟩
  refine ⟨fullLegToSub I L' l (hs hl), ?_, subLegToFull_fullLegToSub I L' l (hs hl)⟩
  rw [mem_restrictShiftToSub_iff, subLegToFull_fullLegToSub]; exact hl
theorem restrictShiftToSub_injOn (I : BDSPInstance) (L' : Finset I.legs)
    {s₁ s₂ : Finset I.legs} (hs₁ : s₁ ⊆ L') (hs₂ : s₂ ⊆ L')
    (heq : restrictShiftToSub I L' s₁ = restrictShiftToSub I L' s₂) : s₁ = s₂ := by
  rw [← liftSubShift_restrictShiftToSub I L' hs₁, ← liftSubShift_restrictShiftToSub I L' hs₂, heq]

/-- Lifting a sub-instance shift maps its sorted `shiftLegList` along `subLegToFull`. -/
theorem shiftLegList_liftSubShift (I : BDSPInstance) (L' : Finset I.legs)
    (s : Finset (subInstance I L').legs) :
    shiftLegList I (liftSubShift I L' s) =
      (shiftLegList (subInstance I L') s).map (subLegToFull I L') := by
  let e := subLegToFull I L'; let xs := shiftLegList (subInstance I L') s
  have hnd : (xs.map e).Nodup := (shiftLegList_nodup (subInstance I L') s).map e.injective
  have hto : (xs.map e).toFinset = liftSubShift I L' s := by
    ext l; simp only [List.mem_toFinset, List.mem_map, xs, mem_shiftLegList_iff,
      mem_liftSubShift_iff, e]
  have hpw : (xs.map e).Pairwise (· ≤ ·) := List.pairwise_map.mpr <|
    (shiftLegList_pairwise_lt (subInstance I L') s).imp fun hlt => le_of_lt (e.lt_iff_lt.mpr hlt)
  rw [shiftLegList_def, ← hto]; exact (List.toFinset_sort (· ≤ ·) hnd).mpr hpw

private theorem zip_tail_map {α β : Type*} (f : α → β) :
    ∀ xs : List α, (xs.map f).zip (xs.map f).tail = (xs.zip xs.tail).map (Prod.map f f)
  | [] => rfl | _ :: _ => List.zip_map

/-- Lifting a sub-instance shift maps `shiftConsecPairs` componentwise along `subLegToFull`. -/
theorem shiftConsecPairs_liftSubShift (I : BDSPInstance) (L' : Finset I.legs)
    (s : Finset (subInstance I L').legs) :
    shiftConsecPairs I (liftSubShift I L' s) =
      (shiftConsecPairs (subInstance I L') s).map
        (Prod.map (subLegToFull I L') (subLegToFull I L')) := by
  rw [shiftConsecPairs_def, shiftConsecPairs_def, shiftLegList_liftSubShift]
  exact zip_tail_map (subLegToFull I L') (shiftLegList (subInstance I L') s)

@[simp, grind =] theorem areConsecutiveInShift_liftSubShift_iff (I : BDSPInstance)
    (L' : Finset I.legs) (s : Finset (subInstance I L').legs) (x y : (subInstance I L').legs) :
    AreConsecutiveInShift I (liftSubShift I L' s) (subLegToFull I L' x) (subLegToFull I L' y) ↔
      AreConsecutiveInShift (subInstance I L') s x y := by
  rw [areConsecutiveInShift_def, areConsecutiveInShift_def, shiftConsecPairs_liftSubShift,
    List.mem_map]
  refine ⟨fun ⟨⟨a, b⟩, hp, heq⟩ => ?_, fun hp => ⟨(x, y), hp, rfl⟩⟩
  obtain ⟨ha, hb⟩ := Prod.mk.inj heq
  rwa [(subLegToFull I L').injective ha, (subLegToFull I L').injective hb] at hp

private theorem shiftFirstLeg_val (J : BDSPInstance) (t : Finset J.legs) (ht : t.Nonempty) :
    shiftFirstLeg J t ht = t.min' ht := rfl
private theorem shiftLastLeg_val (J : BDSPInstance) (t : Finset J.legs) (ht : t.Nonempty) :
    shiftLastLeg J t ht = t.max' ht := rfl
private theorem shiftStartTime_val (J : BDSPInstance) (t : Finset J.legs) :
    shiftStartTime J t = if ht : t.Nonempty then
      (shiftFirstLeg J t ht).1.startTime - J.startWork (shiftFirstLeg J t ht).1.startPos else 0 :=
  rfl
private theorem shiftLastLegEnd_val (J : BDSPInstance) (t : Finset J.legs) :
    shiftLastLegEnd J t = if ht : t.Nonempty then (shiftLastLeg J t ht).1.endTime else 0 := rfl
private theorem shiftPairTrimmedRest2h_val (J : BDSPInstance) (t : Finset J.legs)
    (p : J.legs × J.legs) : shiftPairTrimmedRest2h J t p =
      windowTrimmedRest 120 (p.1.1.endTime - shiftStartTime J t) p.1.1.endTime
        (legRest J p.1.1 p.2.1) (shiftLastLegEnd J t) := rfl
private theorem shiftPairTrimmedRest3h_val (J : BDSPInstance) (t : Finset J.legs)
    (p : J.legs × J.legs) : shiftPairTrimmedRest3h J t p =
      windowTrimmedRest 180 (p.1.1.endTime - shiftStartTime J t) p.1.1.endTime
        (legRest J p.1.1 p.2.1) (shiftLastLegEnd J t) := rfl
private theorem unpaidCap_val (J : BDSPInstance) (t : Finset J.legs) : unpaidCap J t =
    by classical exact if ¬ hasRest30 J t then 0 else if hasCenteredRest30 J t then 90 else 60 :=
  rfl
private theorem rawUnpaidRest_val (J : BDSPInstance) (t : Finset J.legs) : rawUnpaidRest J t =
    ((shiftConsecPairs J t).map fun p => unpaidStep (shiftPairTrimmedRest2h J t p)).sum := rfl
private theorem shiftGrossWork_val (J : BDSPInstance) (t : Finset J.legs) :
    shiftGrossWork J t = if ht : t.Nonempty then
      J.startWork (shiftFirstLeg J t ht).1.startPos + (∑ l ∈ t, l.1.duration) +
        ((shiftConsecPairs J t).map
          (fun p => legRemain J p.1.1 p.2.1 + legPassiveRide J p.1.1 p.2.1)).sum +
        J.endWork (shiftLastLeg J t ht).1.endPos else 0 := rfl
private theorem validPrefixRestAux_cons_val (J : BDSPInstance) (t : Finset J.legs) (cap : ℝ)
    (prev : J.legs) (w u r : ℝ) (next : J.legs) (rest : List J.legs) :
    validPrefixRestAux J t cap prev w u r (next :: rest) ↔ (restThreshold1 ≤ w → 15 ≤ r) ∧
      let r' := shiftPairTrimmedRest2h J t (prev, next)
      let u' := min (u + unpaidStep r') cap
      validPrefixRestAux J t cap next (w + u - u' + legRemain J prev.1 next.1 +
        legPassiveRide J prev.1 next.1 + next.1.duration) u'
        (min (r + legRest J prev.1 next.1) 45) rest := Iff.rfl
private theorem validRestRegulations_val (J : BDSPInstance) (t : Finset J.legs) :
    ValidRestRegulations J t ↔
      (match shiftLegList J t with
        | [] => True
        | l₀ :: rest => validPrefixRestAux J t (unpaidCap J t) l₀
            (J.startWork l₀.1.startPos + l₀.1.duration) 0 0 rest) ∧
        (restThreshold1 ≤ shiftWorkTime J t → hasRest30 J t ∧ 30 ≤ shiftTotalRest J t) ∧
        (restThreshold2 < shiftWorkTime J t → 45 ≤ shiftTotalRest J t) := Iff.rfl

private theorem shiftFirstLast_liftSubShift (I : BDSPInstance) (L' : Finset I.legs)
    {s : Finset (subInstance I L').legs} (hs : s.Nonempty) :
    shiftFirstLeg I (liftSubShift I L' s) ((liftSubShift_nonempty_iff I L' s).mpr hs) =
        subLegToFull I L' (shiftFirstLeg (subInstance I L') s hs) ∧
      shiftLastLeg I (liftSubShift I L' s) ((liftSubShift_nonempty_iff I L' s).mpr hs) =
        subLegToFull I L' (shiftLastLeg (subInstance I L') s hs) := by
  rw [shiftFirstLeg_val, shiftFirstLeg_val, shiftLastLeg_val, shiftLastLeg_val]
  refine ⟨le_antisymm (Finset.min'_le _ _ (mem_liftSubShift_iff.mpr ⟨_, Finset.min'_mem s hs, rfl⟩))
    (Finset.le_min' _ _ _ fun l hl => ?_), le_antisymm (Finset.max'_le _ _ _ fun l hl => ?_)
      (Finset.le_max' _ _ (mem_liftSubShift_iff.mpr ⟨_, Finset.max'_mem s hs, rfl⟩))⟩
  · obtain ⟨x, hx, rfl⟩ := mem_liftSubShift_iff.mp hl
    exact (subLegToFull I L').map_rel_iff.mpr (Finset.min'_le s x hx)
  · obtain ⟨x, hx, rfl⟩ := mem_liftSubShift_iff.mp hl
    exact (subLegToFull I L').map_rel_iff.mpr (Finset.le_max' s x hx)

private theorem shiftBounds_liftSubShift (I : BDSPInstance) (L' : Finset I.legs)
    (s : Finset (subInstance I L').legs) :
    shiftStartTime I (liftSubShift I L' s) = shiftStartTime (subInstance I L') s ∧
      shiftLastLegEnd I (liftSubShift I L' s) = shiftLastLegEnd (subInstance I L') s ∧
      shiftDriveTime I (liftSubShift I L' s) = shiftDriveTime (subInstance I L') s ∧
      shiftSpan I (liftSubShift I L' s) = shiftSpan (subInstance I L') s := by
  have hdrv : shiftDriveTime I (liftSubShift I L' s) = shiftDriveTime (subInstance I L') s := by
    rw [shiftDriveTime_def, shiftDriveTime_def, liftSubShift_def, Finset.sum_map]; rfl
  rw [shiftStartTime_val, shiftStartTime_val, shiftLastLegEnd_val, shiftLastLegEnd_val,
    shiftSpan_def, shiftSpan_def]
  by_cases hs : s.Nonempty
  · have hs' : (liftSubShift I L' s).Nonempty := (liftSubShift_nonempty_iff I L' s).mpr hs
    obtain ⟨hf, hl⟩ := shiftFirstLast_liftSubShift I L' hs
    rw [dite_eq_left hs', dite_eq_left hs, dite_eq_left hs', dite_eq_left hs,
      dite_eq_left hs', dite_eq_left hs, hf, hl]; exact ⟨rfl, rfl, hdrv, rfl⟩
  · have hs' : ¬ (liftSubShift I L' s).Nonempty := by rwa [liftSubShift_nonempty_iff]
    rw [dite_eq_right hs', dite_eq_right hs, dite_eq_right hs', dite_eq_right hs,
      dite_eq_right hs', dite_eq_right hs]; exact ⟨rfl, rfl, hdrv, rfl⟩

private theorem shiftPairTrimmedRest_liftSubShift (I : BDSPInstance) (L' : Finset I.legs)
    (s : Finset (subInstance I L').legs) (p : (subInstance I L').legs × (subInstance I L').legs) :
    shiftPairTrimmedRest2h I (liftSubShift I L' s)
        (Prod.map (subLegToFull I L') (subLegToFull I L') p) =
      shiftPairTrimmedRest2h (subInstance I L') s p ∧
    shiftPairTrimmedRest3h I (liftSubShift I L' s)
        (Prod.map (subLegToFull I L') (subLegToFull I L') p) =
      shiftPairTrimmedRest3h (subInstance I L') s p := by
  obtain ⟨hst, hle, _, _⟩ := shiftBounds_liftSubShift I L' s
  rw [shiftPairTrimmedRest2h_val, shiftPairTrimmedRest2h_val, shiftPairTrimmedRest3h_val,
    shiftPairTrimmedRest3h_val, hst, hle]; exact ⟨rfl, rfl⟩

private theorem shiftRestAndWork_liftSubShift (I : BDSPInstance) (L' : Finset I.legs)
    (s : Finset (subInstance I L').legs) :
    hasRest30 I (liftSubShift I L' s) = hasRest30 (subInstance I L') s ∧
      shiftTotalRest I (liftSubShift I L' s) = shiftTotalRest (subInstance I L') s ∧
      unpaidCap I (liftSubShift I L' s) = unpaidCap (subInstance I L') s ∧
      shiftWorkTime I (liftSubShift I L' s) = shiftWorkTime (subInstance I L') s ∧
      shiftPaidWorkTime I (liftSubShift I L' s) = shiftPaidWorkTime (subInstance I L') s := by
  let pm := Prod.map (subLegToFull I L') (subLegToFull I L')
  have hr30 : hasRest30 I (liftSubShift I L' s) ↔ hasRest30 (subInstance I L') s := by
    rw [hasRest30_def, hasRest30_def, shiftConsecPairs_liftSubShift]
    refine ⟨fun ⟨_, hp_m, h30⟩ => ?_, fun ⟨q, hq, h30⟩ => ⟨pm q, List.mem_map_of_mem hq, h30⟩⟩
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp_m; exact ⟨q, hq, h30⟩
  have hcr30 : hasCenteredRest30 I (liftSubShift I L' s) ↔
      hasCenteredRest30 (subInstance I L') s := by
    rw [hasCenteredRest30_def, hasCenteredRest30_def, shiftConsecPairs_liftSubShift]
    refine ⟨fun ⟨_, hp_m, h30⟩ => ?_, fun ⟨q, hq, h30⟩ =>
      ⟨pm q, List.mem_map_of_mem hq, by rwa [(shiftPairTrimmedRest_liftSubShift I L' s q).2]⟩⟩
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp_m
    exact ⟨q, hq, by rwa [(shiftPairTrimmedRest_liftSubShift I L' s q).2] at h30⟩
  have htot : shiftTotalRest I (liftSubShift I L' s) = shiftTotalRest (subInstance I L') s := by
    rw [shiftTotalRest_def, shiftTotalRest_def, shiftConsecPairs_liftSubShift, List.map_map]; rfl
  have hcap : unpaidCap I (liftSubShift I L' s) = unpaidCap (subInstance I L') s := by
    classical rw [unpaidCap_val, unpaidCap_val]; simp only [hr30, hcr30]
  have hunp : shiftUnpaidRest I (liftSubShift I L' s) = shiftUnpaidRest (subInstance I L') s := by
    rw [shiftUnpaidRest_def, shiftUnpaidRest_def, hcap, rawUnpaidRest_val, rawUnpaidRest_val,
      shiftConsecPairs_liftSubShift, List.map_map]
    have hfn : (fun p => unpaidStep (shiftPairTrimmedRest2h I (liftSubShift I L' s) (pm p))) =
        fun p => unpaidStep (shiftPairTrimmedRest2h (subInstance I L') s p) :=
      funext fun p => by rw [(shiftPairTrimmedRest_liftSubShift I L' s p).1]
    rw [Function.comp_def, hfn]
  have hgross : shiftGrossWork I (liftSubShift I L' s) = shiftGrossWork (subInstance I L') s := by
    rw [shiftGrossWork_val, shiftGrossWork_val]
    by_cases hs : s.Nonempty
    · have hs' : (liftSubShift I L' s).Nonempty := (liftSubShift_nonempty_iff I L' s).mpr hs
      obtain ⟨hf, hl⟩ := shiftFirstLast_liftSubShift I L' hs
      obtain ⟨_, _, hdrv, _⟩ := shiftBounds_liftSubShift I L' s
      rw [dite_eq_left hs', dite_eq_left hs, hf, hl, shiftConsecPairs_liftSubShift, List.map_map]
      have hsum : (∑ l ∈ liftSubShift I L' s, l.1.duration) = ∑ x ∈ s, x.1.duration := hdrv
      rw [hsum]; rfl
    · have hs' : ¬ (liftSubShift I L' s).Nonempty := by rwa [liftSubShift_nonempty_iff]
      rw [dite_eq_right hs', dite_eq_right hs]
  have hwk : shiftWorkTime I (liftSubShift I L' s) = shiftWorkTime (subInstance I L') s := by
    rw [shiftWorkTime_def, shiftWorkTime_def, hgross, hunp]
  exact ⟨propext hr30, htot, hcap, hwk, by rw [shiftPaidWorkTime_def, shiftPaidWorkTime_def, hwk]⟩

private theorem validPrefixRestAux_liftSubShift (I : BDSPInstance) (L' : Finset I.legs)
    (s : Finset (subInstance I L').legs) (cap : ℝ) :
    ∀ (prev : (subInstance I L').legs) (w u r : ℝ) (xs : List (subInstance I L').legs),
      validPrefixRestAux I (liftSubShift I L' s) cap (subLegToFull I L' prev) w u r
          (xs.map (subLegToFull I L')) ↔ validPrefixRestAux (subInstance I L') s cap prev w u r xs
  | _, _, _, _, [] => Iff.rfl
  | prev, w, u, r, next :: rest => by
    rw [List.map_cons, validPrefixRestAux_cons_val, validPrefixRestAux_cons_val]
    have htrim : shiftPairTrimmedRest2h I (liftSubShift I L' s)
        (subLegToFull I L' prev, subLegToFull I L' next) =
        shiftPairTrimmedRest2h (subInstance I L') s (prev, next) :=
      (shiftPairTrimmedRest_liftSubShift I L' s (prev, next)).1
    dsimp only; rw [htrim]
    exact and_congr_right fun _ => validPrefixRestAux_liftSubShift I L' s cap next _ _ _ rest

/-- Pushing a sub-instance shift forward along `subLegToFull` preserves `IsFeasibleShift`. -/
@[simp, grind =] theorem isFeasibleShift_liftSubShift_iff (I : BDSPInstance) (L' : Finset I.legs)
    (s : Finset (subInstance I L').legs) :
    IsFeasibleShift I (liftSubShift I L' s) ↔ IsFeasibleShift (subInstance I L') s := by
  obtain ⟨_, _, hdrv, hspan⟩ := shiftBounds_liftSubShift I L' s
  obtain ⟨hr30, htot, hcap, hwk, _⟩ := shiftRestAndWork_liftSubShift I L' s
  have hreg : ValidRestRegulations I (liftSubShift I L' s) ↔
      ValidRestRegulations (subInstance I L') s := by
    rw [validRestRegulations_val, validRestRegulations_val, shiftLegList_liftSubShift,
      hcap, hwk, hr30, htot]; refine and_congr_left fun _ => ?_
    cases shiftLegList (subInstance I L') s with
    | nil => exact Iff.rfl
    | cons l₀ rest =>
      exact validPrefixRestAux_liftSubShift I L' s (unpaidCap (subInstance I L') s) l₀ _ 0 0 rest
  have hchain : (∀ p ∈ shiftConsecPairs I (liftSubShift I L' s), CanChainLegs I p.1.1 p.2.1) ↔
      ∀ q ∈ shiftConsecPairs (subInstance I L') s, CanChainLegs (subInstance I L') q.1.1 q.2.1 := by
    rw [shiftConsecPairs_liftSubShift]
    refine ⟨fun h q hq => h _ (List.mem_map_of_mem hq), fun h p hp => ?_⟩
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp; exact h q hq
  have hval : (Subtype.val ∘ ⇑(subLegToFull I L')) = Subtype.val := rfl
  rw [isFeasibleShift_def, isFeasibleShift_def, liftSubShift_nonempty_iff, hchain, hdrv, hspan,
    hwk, hreg, shiftLegList_liftSubShift, List.map_map, hval]

/-- Pushing a sub-instance shift forward along `subLegToFull` preserves `shiftCost` identically. -/
@[simp, grind =] theorem shiftCost_liftSubShift (I : BDSPInstance) (L' : Finset I.legs)
    (s : Finset (subInstance I L').legs) :
    shiftCost I (liftSubShift I L' s) = shiftCost (subInstance I L') s := by
  obtain ⟨_, _, _, hspan⟩ := shiftBounds_liftSubShift I L' s
  obtain ⟨_, _, _, _, hpaid⟩ := shiftRestAndWork_liftSubShift I L' s
  have hride : shiftPassiveRide I (liftSubShift I L' s) = shiftPassiveRide (subInstance I L') s :=
    by rw [shiftPassiveRide_def, shiftPassiveRide_def, shiftConsecPairs_liftSubShift, List.map_map]
       rfl
  have hchg : shiftTourChanges I (liftSubShift I L' s) = shiftTourChanges (subInstance I L') s := by
    rw [shiftTourChanges_def, shiftTourChanges_def, shiftConsecPairs_liftSubShift, List.map_map]
    rfl
  have hspl : shiftSplits I (liftSubShift I L' s) = shiftSplits (subInstance I L') s := by
    rw [shiftSplits_def, shiftSplits_def, shiftConsecPairs_liftSubShift, List.map_map]; rfl
  rw [shiftCost_def, shiftCost_def, hpaid, hspan, hride, hchg, hspl]

/-- Restricting any full-instance shift `s ⊆ L'` to `subInstance I L'` preserves `IsFeasibleShift`.
-/
theorem isFeasibleShift_restrictShiftToSub_iff (I : BDSPInstance) (L' : Finset I.legs)
    {s : Finset I.legs} (hs : s ⊆ L') :
    IsFeasibleShift (subInstance I L') (restrictShiftToSub I L' s) ↔ IsFeasibleShift I s := by
  rw [← isFeasibleShift_liftSubShift_iff I L', liftSubShift_restrictShiftToSub I L' hs]
/-- Restricting any full-instance shift `s ⊆ L'` to `subInstance I L'` preserves `shiftCost`. -/
theorem shiftCost_restrictShiftToSub (I : BDSPInstance) (L' : Finset I.legs)
    {s : Finset I.legs} (hs : s ⊆ L') :
    shiftCost (subInstance I L') (restrictShiftToSub I L' s) = shiftCost I s := by
  rw [← shiftCost_liftSubShift I L', liftSubShift_restrictShiftToSub I L' hs]

/-! ### 2. Destroy-and-Repair Recombination and LNS Acceptance -/

/-- Union of all bus legs covered by a selected subset of destroyed shifts `destroyed`. -/
noncomputable def destroyedLegs (I : BDSPInstance)
    (destroyed : Finset (Finset I.legs)) : Finset I.legs := destroyed.biUnion id

theorem destroyedLegs_def (I : BDSPInstance) (destroyed : Finset (Finset I.legs)) :
    destroyedLegs I destroyed = destroyed.biUnion id := rfl
@[simp, grind =] theorem mem_destroyedLegs_iff {I : BDSPInstance}
    {destroyed : Finset (Finset I.legs)} {l : I.legs} :
    l ∈ destroyedLegs I destroyed ↔ ∃ e ∈ destroyed, l ∈ e := by
  rw [destroyedLegs_def, Finset.mem_biUnion]; rfl
@[simp] theorem destroyedLegs_empty (I : BDSPInstance) :
    destroyedLegs I ∅ = ∅ := by simp [destroyedLegs]
theorem subset_destroyedLegs_of_mem {I : BDSPInstance} {destroyed : Finset (Finset I.legs)}
    {e : Finset I.legs} (he : e ∈ destroyed) : e ⊆ destroyedLegs I destroyed :=
  fun _ hl => mem_destroyedLegs_iff.mpr ⟨e, he, hl⟩
theorem destroyedLegs_mono {I : BDSPInstance} {d₁ d₂ : Finset (Finset I.legs)} (h : d₁ ⊆ d₂) :
    destroyedLegs I d₁ ⊆ destroyedLegs I d₂ :=
  fun _ hl => let ⟨e, he, hle⟩ := mem_destroyedLegs_iff.mp hl
    mem_destroyedLegs_iff.mpr ⟨e, h he, hle⟩

/-- Restricting `destroyed ⊆ S.parts` to `subInstance I (destroyedLegs I destroyed)` yields a
baseline `Solution` of the sub-instance. -/
noncomputable def destroyedToSubSolution (I : BDSPInstance) (S : Solution I)
    (destroyed : Finset (Finset I.legs)) (hsub : destroyed ⊆ S.parts) :
    Solution (subInstance I (destroyedLegs I destroyed)) :=
  Finpartition.ofExistsUnique (destroyed.image (restrictShiftToSub I (destroyedLegs I destroyed)))
    (fun _ _ => Finset.subset_univ _)
    (fun x _ => by
      obtain ⟨e₀, he₀_d, hl_e₀⟩ :=
        mem_destroyedLegs_iff.mp (subLegToFull_mem I (destroyedLegs I destroyed) x)
      refine ⟨restrictShiftToSub I (destroyedLegs I destroyed) e₀,
        ⟨Finset.mem_image_of_mem _ he₀_d, mem_restrictShiftToSub_iff.mpr hl_e₀⟩, ?_⟩
      rintro t ⟨ht_im, hxt⟩; obtain ⟨e₁, he₁_d, rfl⟩ := Finset.mem_image.mp ht_im
      rw [S.eq_of_mem_parts (hsub he₁_d) (hsub he₀_d) (mem_restrictShiftToSub_iff.mp hxt) hl_e₀])
    (fun hemp => by
      obtain ⟨e, he_d, he_emp⟩ := Finset.mem_image.mp hemp
      have hlift : e = ∅ := by
        rw [← liftSubShift_restrictShiftToSub I _ (subset_destroyedLegs_of_mem he_d), he_emp,
          liftSubShift_empty]
      exact (S.nonempty_of_mem_parts (hsub he_d)).ne_empty hlift)

theorem destroyedToSubSolution_parts (I : BDSPInstance) (S : Solution I)
    (destroyed : Finset (Finset I.legs)) (hsub : destroyed ⊆ S.parts) :
    (destroyedToSubSolution I S destroyed hsub).parts =
      destroyed.image (restrictShiftToSub I (destroyedLegs I destroyed)) :=
  Finpartition.ofExistsUnique_parts _ _ _ _
theorem isFeasibleSolution_destroyedToSubSolution {I : BDSPInstance} {S : Solution I}
    (hS : IsFeasibleSolution I S) {destroyed : Finset (Finset I.legs)}
    (hsub : destroyed ⊆ S.parts) :
    IsFeasibleSolution (subInstance I (destroyedLegs I destroyed))
      (destroyedToSubSolution I S destroyed hsub) := by
  rw [isFeasibleSolution_def, destroyedToSubSolution_parts]; intro t ht
  obtain ⟨e, he_d, rfl⟩ := Finset.mem_image.mp ht
  exact (isFeasibleShift_restrictShiftToSub_iff I _ (subset_destroyedLegs_of_mem he_d)).mpr
    ((isFeasibleSolution_def I S).mp hS e (hsub he_d))
/-- The sub-instance objective of `destroyedToSubSolution` equals `∑ e ∈ destroyed, shiftCost I e`.
-/
theorem objective_destroyedToSubSolution (I : BDSPInstance) (S : Solution I)
    (destroyed : Finset (Finset I.legs)) (hsub : destroyed ⊆ S.parts) :
    objective (subInstance I (destroyedLegs I destroyed))
      (destroyedToSubSolution I S destroyed hsub) = ∑ e ∈ destroyed, shiftCost I e := by
  rw [objective_def, destroyedToSubSolution_parts, Finset.sum_image]
  · exact Finset.sum_congr rfl fun e he =>
      shiftCost_restrictShiftToSub I _ (subset_destroyedLegs_of_mem he)
  · intro _ he₁ _ he₂ heq
    exact restrictShiftToSub_injOn I _ (subset_destroyedLegs_of_mem he₁)
      (subset_destroyedLegs_of_mem he₂) heq

/-- Retained shifts `S.parts \ destroyed` and lifted repair shifts are disjoint. -/
theorem disjoint_sdiff_destroyed_image_liftSubShift (I : BDSPInstance) (S : Solution I)
    (destroyed : Finset (Finset I.legs)) (hsub : destroyed ⊆ S.parts)
    (E_star : Solution (subInstance I (destroyedLegs I destroyed))) :
    Disjoint (S.parts \ destroyed)
      (E_star.parts.image (liftSubShift I (destroyedLegs I destroyed))) := by
  rw [Finset.disjoint_left]; intro t ht_sdiff ht_im
  obtain ⟨ht_parts, ht_not_d⟩ := Finset.mem_sdiff.mp ht_sdiff
  obtain ⟨s_sub, hs_sub, rfl⟩ := Finset.mem_image.mp ht_im
  obtain ⟨l, hl⟩ := (liftSubShift_nonempty_iff I (destroyedLegs I destroyed) s_sub).mpr
    (E_star.nonempty_of_mem_parts hs_sub)
  obtain ⟨e, he_d, hl_e⟩ :=
    mem_destroyedLegs_iff.mp (liftSubShift_subset I (destroyedLegs I destroyed) s_sub hl)
  exact ht_not_d (S.eq_of_mem_parts ht_parts (hsub he_d) hl hl_e ▸ he_d)

/-- Recombines schedule `S : Solution I` with sub-instance repair schedule `E_star` by replacing
`destroyed` with the lifted shifts of `E_star`, forming `(S.parts \ destroyed) ∪ E^*`. -/
noncomputable def repairRecombine (I : BDSPInstance) (S : Solution I)
    (destroyed : Finset (Finset I.legs)) (hsub : destroyed ⊆ S.parts)
    (E_star : Solution (subInstance I (destroyedLegs I destroyed))) : Solution I :=
  Finpartition.ofExistsUnique
    ((S.parts \ destroyed) ∪ E_star.parts.image (liftSubShift I (destroyedLegs I destroyed)))
    (fun _ _ => Finset.subset_univ _)
    (fun l _ => by
      let L' := destroyedLegs I destroyed
      by_cases hl : l ∈ L'
      · let x := fullLegToSub I L' l hl
        obtain ⟨s₀, ⟨hs₀_p, hx_s₀⟩, hs₀_u⟩ := E_star.existsUnique_mem (Finset.mem_univ x)
        refine ⟨liftSubShift I L' s₀, ⟨Finset.mem_union_right _ (Finset.mem_image_of_mem _ hs₀_p),
          mem_liftSubShift_iff.mpr ⟨x, hx_s₀, subLegToFull_fullLegToSub I L' l hl⟩⟩, ?_⟩
        rintro t ⟨ht_u, hlt⟩; rcases Finset.mem_union.mp ht_u with ht_sd | ht_im
        · obtain ⟨ht_p, ht_nd⟩ := Finset.mem_sdiff.mp ht_sd
          obtain ⟨e, he_d, hl_e⟩ := mem_destroyedLegs_iff.mp hl
          exact absurd (S.eq_of_mem_parts ht_p (hsub he_d) hlt hl_e ▸ he_d) ht_nd
        · obtain ⟨s₁, hs₁_p, rfl⟩ := Finset.mem_image.mp ht_im
          obtain ⟨y, hy_s₁, hy_eq⟩ := mem_liftSubShift_iff.mp hlt
          have hyx : y = x := (subLegToFull I L').injective
            (hy_eq.trans (subLegToFull_fullLegToSub I L' l hl).symm)
          exact congrArg (liftSubShift I L') (hs₀_u s₁ ⟨hs₁_p, hyx ▸ hy_s₁⟩)
      · obtain ⟨e₀, ⟨he₀_p, hl_e₀⟩, he₀_u⟩ := S.existsUnique_mem (Finset.mem_univ l)
        have he₀_nd : e₀ ∉ destroyed := fun hd => hl (mem_destroyedLegs_iff.mpr ⟨e₀, hd, hl_e₀⟩)
        refine ⟨e₀, ⟨Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨he₀_p, he₀_nd⟩), hl_e₀⟩, ?_⟩
        rintro t ⟨ht_u, hlt⟩; rcases Finset.mem_union.mp ht_u with ht_sd | ht_im
        · exact he₀_u t ⟨(Finset.mem_sdiff.mp ht_sd).1, hlt⟩
        · obtain ⟨s₁, _, rfl⟩ := Finset.mem_image.mp ht_im
          exact absurd (liftSubShift_subset I L' s₁ hlt) hl)
    (fun hemp => by
      rcases Finset.mem_union.mp hemp with hsd | him
      · exact (S.nonempty_of_mem_parts (Finset.mem_sdiff.mp hsd).1).ne_empty rfl
      · obtain ⟨s₀, hs₀_p, hs₀_emp⟩ := Finset.mem_image.mp him
        exact ((liftSubShift_nonempty_iff I _ s₀).mpr
          (E_star.nonempty_of_mem_parts hs₀_p)).ne_empty hs₀_emp)

@[simp, grind =] theorem repairRecombine_parts (I : BDSPInstance) (S : Solution I)
    (destroyed : Finset (Finset I.legs)) (hsub : destroyed ⊆ S.parts)
    (E_star : Solution (subInstance I (destroyedLegs I destroyed))) :
    (repairRecombine I S destroyed hsub E_star).parts =
      (S.parts \ destroyed) ∪ E_star.parts.image (liftSubShift I (destroyedLegs I destroyed)) :=
  Finpartition.ofExistsUnique_parts _ _ _ _
theorem card_repairRecombine_parts (I : BDSPInstance) (S : Solution I)
    (destroyed : Finset (Finset I.legs)) (hsub : destroyed ⊆ S.parts)
    (E_star : Solution (subInstance I (destroyedLegs I destroyed))) :
    (repairRecombine I S destroyed hsub E_star).parts.card =
      S.parts.card - destroyed.card + E_star.parts.card := by
  rw [repairRecombine_parts, Finset.card_union_of_disjoint
    (disjoint_sdiff_destroyed_image_liftSubShift I S destroyed hsub E_star),
    Finset.card_sdiff, Finset.inter_eq_left.mpr hsub,
    Finset.card_image_of_injective _ (liftSubShift_injective I (destroyedLegs I destroyed))]
/-- Feasibility preservation of destroy-and-repair recombination. -/
theorem isFeasibleSolution_repairRecombine {I : BDSPInstance} {S : Solution I}
    {destroyed : Finset (Finset I.legs)} (hsub : destroyed ⊆ S.parts)
    {E_star : Solution (subInstance I (destroyedLegs I destroyed))} (hS : IsFeasibleSolution I S)
    (hE : IsFeasibleSolution (subInstance I (destroyedLegs I destroyed)) E_star) :
    IsFeasibleSolution I (repairRecombine I S destroyed hsub E_star) := by
  rw [isFeasibleSolution_def, repairRecombine_parts]; intro t ht
  rcases Finset.mem_union.mp ht with ht_sd | ht_im
  · exact (isFeasibleSolution_def I S).mp hS t (Finset.mem_sdiff.mp ht_sd).1
  · obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp ht_im
    exact (isFeasibleShift_liftSubShift_iff I _ s).mpr
      ((isFeasibleSolution_def _ E_star).mp hE s hs)

/-- Exact additive objective difference identity for destroy-and-repair recombination. -/
theorem objective_repairRecombine_sub_objective (I : BDSPInstance) (S : Solution I)
    (destroyed : Finset (Finset I.legs)) (hsub : destroyed ⊆ S.parts)
    (E_star : Solution (subInstance I (destroyedLegs I destroyed))) :
    objective I (repairRecombine I S destroyed hsub E_star) - objective I S =
      objective (subInstance I (destroyedLegs I destroyed)) E_star -
        ∑ e ∈ destroyed, shiftCost I e := by
  let L' := destroyedLegs I destroyed
  have hsum_rep : objective I (repairRecombine I S destroyed hsub E_star) =
      (∑ e ∈ S.parts \ destroyed, shiftCost I e) + objective (subInstance I L') E_star := by
    rw [objective_def, repairRecombine_parts,
      Finset.sum_union (disjoint_sdiff_destroyed_image_liftSubShift I S destroyed hsub E_star),
      Finset.sum_image (fun _ _ _ _ h => liftSubShift_injective I L' h), objective_def]
    exact congrArg _ (Finset.sum_congr rfl fun s _ => shiftCost_liftSubShift I L' s)
  have hsum_S : (∑ e ∈ S.parts \ destroyed, shiftCost I e) + (∑ e ∈ destroyed, shiftCost I e) =
      objective I S := by rw [objective_def, Finset.sum_sdiff hsub]
  linarith
/-- Strict global objective improvement holds iff `E_star` strictly improves the sum of shift costs
across `destroyed`. -/
theorem objective_repairRecombine_lt_iff (I : BDSPInstance) (S : Solution I)
    (destroyed : Finset (Finset I.legs)) (hsub : destroyed ⊆ S.parts)
    (E_star : Solution (subInstance I (destroyedLegs I destroyed))) :
    objective I (repairRecombine I S destroyed hsub E_star) < objective I S ↔
      objective (subInstance I (destroyedLegs I destroyed)) E_star <
        ∑ e ∈ destroyed, shiftCost I e := by
  have hdiff := objective_repairRecombine_sub_objective I S destroyed hsub E_star
  constructor <;> intro h <;> linarith
/-- Any exact sub-instance repair `E_star` never worsens the full-instance objective of `S`. -/
theorem objective_repairRecombine_le_of_subOptimal {I : BDSPInstance} {S : Solution I}
    (hS : IsFeasibleSolution I S) {destroyed : Finset (Finset I.legs)} (hsub : destroyed ⊆ S.parts)
    {E_star : Solution (subInstance I (destroyedLegs I destroyed))}
    (hopt : ∀ E : Solution (subInstance I (destroyedLegs I destroyed)),
      IsFeasibleSolution (subInstance I (destroyedLegs I destroyed)) E →
      objective (subInstance I (destroyedLegs I destroyed)) E_star ≤
        objective (subInstance I (destroyedLegs I destroyed)) E) :
    objective I (repairRecombine I S destroyed hsub E_star) ≤ objective I S := by
  have hle := hopt (destroyedToSubSolution I S destroyed hsub)
    (isFeasibleSolution_destroyedToSubSolution hS hsub)
  rw [objective_destroyedToSubSolution] at hle
  linarith [objective_repairRecombine_sub_objective I S destroyed hsub E_star]

/-- Strict-improvement LNS acceptance rule: replaces `S_bsf` with `S'` iff
`objective I S' < objective I S_bsf`. -/
noncomputable def lnsAccept (I : BDSPInstance) (S_bsf S' : Solution I) : Solution I :=
  by classical exact if objective I S' < objective I S_bsf then S' else S_bsf
theorem lnsAccept_def (I : BDSPInstance) (S_bsf S' : Solution I) : lnsAccept I S_bsf S' =
    by classical exact if objective I S' < objective I S_bsf then S' else S_bsf := rfl
theorem isFeasibleSolution_lnsAccept {I : BDSPInstance} {S_bsf S' : Solution I}
    (hbsf : IsFeasibleSolution I S_bsf) (hS' : IsFeasibleSolution I S') :
    IsFeasibleSolution I (lnsAccept I S_bsf S') := by
  classical rw [lnsAccept_def]; split_ifs <;> assumption
@[simp] theorem objective_lnsAccept (I : BDSPInstance) (S_bsf S' : Solution I) :
    objective I (lnsAccept I S_bsf S') = min (objective I S') (objective I S_bsf) := by
  classical rw [lnsAccept_def]; split_ifs with hlt
  · exact (min_eq_left (le_of_lt hlt)).symm
  · exact (min_eq_right (not_lt.mp hlt)).symm
theorem objective_lnsAccept_le_bsf (I : BDSPInstance) (S_bsf S' : Solution I) :
    objective I (lnsAccept I S_bsf S') ≤ objective I S_bsf := by
  rw [objective_lnsAccept]; exact min_le_right _ _
theorem objective_lnsAccept_le_candidate (I : BDSPInstance) (S_bsf S' : Solution I) :
    objective I (lnsAccept I S_bsf S') ≤ objective I S' := by
  rw [objective_lnsAccept]; exact min_le_left _ _

/-- Multi-step LNS incumbent trajectory folding `lnsAccept I` across `candidates`. -/
noncomputable def lnsTrajectory (I : BDSPInstance) (S₀ : Solution I)
    (candidates : List (Solution I)) : Solution I := candidates.foldl (lnsAccept I) S₀
theorem lnsTrajectory_def (I : BDSPInstance) (S₀ : Solution I) (candidates : List (Solution I)) :
    lnsTrajectory I S₀ candidates = candidates.foldl (lnsAccept I) S₀ := rfl
theorem isFeasibleSolution_lnsTrajectory {I : BDSPInstance} {S₀ : Solution I}
    (hS₀ : IsFeasibleSolution I S₀) {candidates : List (Solution I)}
    (hcand : ∀ S' ∈ candidates, IsFeasibleSolution I S') :
    IsFeasibleSolution I (lnsTrajectory I S₀ candidates) := by
  induction candidates generalizing S₀ with
  | nil => exact hS₀
  | cons S' rest ih =>
    exact ih (isFeasibleSolution_lnsAccept hS₀ (hcand S' List.mem_cons_self))
      fun T hT => hcand T (List.mem_cons_of_mem S' hT)
theorem objective_lnsTrajectory_le_init (I : BDSPInstance) (S₀ : Solution I)
    (cs : List (Solution I)) : objective I (lnsTrajectory I S₀ cs) ≤ objective I S₀ := by
  induction cs generalizing S₀ with
  | nil => exact le_rfl
  | cons S' rest ih => exact (ih (lnsAccept I S₀ S')).trans (objective_lnsAccept_le_bsf I S₀ S')
theorem objective_lnsTrajectory_le_mem (I : BDSPInstance) (S₀ : Solution I)
    {candidates : List (Solution I)} {S' : Solution I} (hmem : S' ∈ candidates) :
    objective I (lnsTrajectory I S₀ candidates) ≤ objective I S' := by
  induction candidates generalizing S₀ with
  | nil => cases hmem
  | cons head rest ih =>
    rcases List.mem_cons.mp hmem with rfl | hrest
    · exact (objective_lnsTrajectory_le_init I (lnsAccept I S₀ S') rest).trans
        (objective_lnsAccept_le_candidate I S₀ S')
    · exact ih (lnsAccept I S₀ head) hrest

/-! ### 3. Destroy Operators and Greedy Initial Assignment Rule -/

/-- Family of all uniform size-`k` shift subsets `E' ⊆ S.parts` selectable by the uniform employee
destroy operator. -/
noncomputable def uniformDestroyPool (I : BDSPInstance) (S : Solution I) (k : ℕ) :
    Finset (Finset (Finset I.legs)) := S.parts.powersetCard k

theorem uniformDestroyPool_def (I : BDSPInstance) (S : Solution I) (k : ℕ) :
    uniformDestroyPool I S k = S.parts.powersetCard k := rfl
@[simp, grind =] theorem mem_uniformDestroyPool_iff {I : BDSPInstance} {S : Solution I} {k : ℕ}
    {E' : Finset (Finset I.legs)} :
    E' ∈ uniformDestroyPool I S k ↔ E' ⊆ S.parts ∧ E'.card = k := Finset.mem_powersetCard
@[simp] theorem uniformDestroyPool_nonempty_iff (I : BDSPInstance) (S : Solution I) (k : ℕ) :
    (uniformDestroyPool I S k).Nonempty ↔ k ≤ S.parts.card := Finset.powersetCard_nonempty
@[simp] theorem card_uniformDestroyPool (I : BDSPInstance) (S : Solution I) (k : ℕ) :
    (uniformDestroyPool I S k).card = Nat.choose S.parts.card k :=
  Finset.card_powersetCard k S.parts

/-- Number `⌊k / 2⌋` of employees selected with cost-proportional weights. -/
def weightedDestroyCount (k : ℕ) : ℕ := k / 2
theorem weightedDestroyCount_def (k : ℕ) : weightedDestroyCount k = k / 2 := rfl
/-- Complementary number `k - ⌊k / 2⌋` of employees selected uniformly. -/
def uniformRemainderCount (k : ℕ) : ℕ := k - k / 2
theorem uniformRemainderCount_def (k : ℕ) : uniformRemainderCount k = k - k / 2 := rfl
@[simp] theorem weightedDestroyCount_add_uniformRemainderCount (k : ℕ) :
    weightedDestroyCount k + uniformRemainderCount k = k := by
  rw [weightedDestroyCount_def, uniformRemainderCount_def]; omega
theorem weightedDestroyCount_le_uniformRemainderCount (k : ℕ) :
    weightedDestroyCount k ≤ uniformRemainderCount k := by
  rw [weightedDestroyCount_def, uniformRemainderCount_def]; omega

/-- Combining disjoint cost-weighted `E_w` of card `⌊k / 2⌋` and uniform `E_u` of card `k - ⌊k / 2⌋`
in `S.parts` yields a subset `E_w ∪ E_u ⊆ S.parts` of exact cardinality `k`. -/
theorem weightedUniformDestroyCombine_subset_and_card {I : BDSPInstance} {S : Solution I} {k : ℕ}
    {E_w E_u : Finset (Finset I.legs)} (hw_sub : E_w ⊆ S.parts)
    (hw_card : E_w.card = weightedDestroyCount k)
    (hu_mem : E_u ∈ (S.parts \ E_w).powersetCard (uniformRemainderCount k)) :
    Disjoint E_w E_u ∧ E_w ∪ E_u ⊆ S.parts ∧ (E_w ∪ E_u).card = k := by
  obtain ⟨hu_sub_sdiff, hu_card⟩ := Finset.mem_powersetCard.mp hu_mem
  have hdisj : Disjoint E_w E_u :=
    Finset.disjoint_left.mpr fun _ hew heu => (Finset.mem_sdiff.mp (hu_sub_sdiff heu)).2 hew
  have hu_sub : E_u ⊆ S.parts := fun _ he => (Finset.mem_sdiff.mp (hu_sub_sdiff he)).1
  refine ⟨hdisj, Finset.union_subset hw_sub hu_sub, ?_⟩
  rw [Finset.card_union_of_disjoint hdisj, hw_card, hu_card,
    weightedDestroyCount_add_uniformRemainderCount]

/-- Cost-proportional selection probability `shiftCost I e / ∑ s ∈ pool, shiftCost I s`. -/
noncomputable def shiftCostWeightProb (I : BDSPInstance) (pool : Finset (Finset I.legs))
    (e : Finset I.legs) : ℝ := shiftCost I e / ∑ s ∈ pool, shiftCost I s

theorem shiftCostWeightProb_def (I : BDSPInstance) (pool : Finset (Finset I.legs))
    (e : Finset I.legs) :
    shiftCostWeightProb I pool e = shiftCost I e / ∑ s ∈ pool, shiftCost I s := rfl
theorem shiftCostWeightProb_pos {I : BDSPInstance} {pool : Finset (Finset I.legs)}
    (hpool : IsFeasibleColumnPool I pool) {e : Finset I.legs} (he : e ∈ pool) :
    0 < shiftCostWeightProb I pool e := by
  have he_pos := shiftCost_pos_of_isFeasibleShift (isFeasibleColumnPool_iff.mp hpool e he)
  exact div_pos he_pos (lt_of_lt_of_le he_pos (Finset.single_le_sum (fun s hs =>
    le_of_lt (shiftCost_pos_of_isFeasibleShift (isFeasibleColumnPool_iff.mp hpool s hs))) he))
theorem sum_shiftCostWeightProb {I : BDSPInstance} {pool : Finset (Finset I.legs)}
    (hpool : IsFeasibleColumnPool I pool) (hne : pool.Nonempty) :
    ∑ e ∈ pool, shiftCostWeightProb I pool e = 1 := by
  obtain ⟨e₀, he₀⟩ := hne
  have hsum_pos : 0 < ∑ s ∈ pool, shiftCost I s :=
    lt_of_lt_of_le (shiftCost_pos_of_isFeasibleShift (isFeasibleColumnPool_iff.mp hpool e₀ he₀))
      (Finset.single_le_sum (fun s hs => le_of_lt
        (shiftCost_pos_of_isFeasibleShift (isFeasibleColumnPool_iff.mp hpool s hs))) he₀)
  simp only [shiftCostWeightProb_def, div_eq_mul_inv, ← Finset.sum_mul]
  exact mul_inv_cancel₀ (ne_of_gt hsum_pos)

/-- All shifts in `S.parts` that contain at least one bus leg belonging to vehicle tour `t`. -/
noncomputable def shiftsSharingTour (I : BDSPInstance) (S : Solution I) (t : ℕ) :
    Finset (Finset I.legs) := {s ∈ S.parts | ∃ l ∈ s, l.1.tour = t}

theorem shiftsSharingTour_def (I : BDSPInstance) (S : Solution I) (t : ℕ) :
    shiftsSharingTour I S t = {s ∈ S.parts | ∃ l ∈ s, l.1.tour = t} := rfl
@[simp, grind =] theorem mem_shiftsSharingTour_iff {I : BDSPInstance} {S : Solution I} {t : ℕ}
    {s : Finset I.legs} :
    s ∈ shiftsSharingTour I S t ↔ s ∈ S.parts ∧ ∃ l ∈ s, l.1.tour = t := Finset.mem_filter
theorem shiftsSharingTour_subset_parts (I : BDSPInstance) (S : Solution I) (t : ℕ) :
    shiftsSharingTour I S t ⊆ S.parts := Finset.filter_subset _ _

/-- Finite set of all vehicle tour identifiers appearing among the bus legs of `I`. -/
noncomputable def activeTours (I : BDSPInstance) : Finset ℕ :=
  (Finset.univ : Finset I.legs).image fun l => l.1.tour
theorem activeTours_def (I : BDSPInstance) :
    activeTours I = (Finset.univ : Finset I.legs).image fun l => l.1.tour := rfl
@[simp, grind =] theorem mem_activeTours_iff {I : BDSPInstance} {t : ℕ} :
    t ∈ activeTours I ↔ ∃ l : I.legs, l.1.tour = t := by simp [activeTours]

/-- Tail-recursive accumulator loop for the tour-remover destroy operator. -/
noncomputable def tourRemoverAux (I : BDSPInstance) (S : Solution I) (k : ℕ)
    (acc : Finset (Finset I.legs)) : List ℕ → Finset (Finset I.legs)
  | [] => acc
  | t :: ts =>
      if k ≤ acc.card then acc else tourRemoverAux I S k (acc ∪ shiftsSharingTour I S t) ts

/-- Iterative tour-remover destroy operator accumulating shifts sharing sampled tours until at least
`k` shifts have been selected (or `tours` is exhausted). -/
noncomputable def tourRemover (I : BDSPInstance) (S : Solution I) (k : ℕ)
    (tours : List ℕ) : Finset (Finset I.legs) := tourRemoverAux I S k ∅ tours

theorem tourRemover_def (I : BDSPInstance) (S : Solution I) (k : ℕ) (tours : List ℕ) :
    tourRemover I S k tours = tourRemoverAux I S k ∅ tours := rfl
@[simp] theorem tourRemover_nil (I : BDSPInstance) (S : Solution I) (k : ℕ) :
    tourRemover I S k [] = ∅ := rfl

private theorem tourRemoverAux_subset_parts (I : BDSPInstance) (S : Solution I) (k : ℕ) :
    ∀ (acc : Finset (Finset I.legs)), acc ⊆ S.parts →
      ∀ ts : List ℕ, tourRemoverAux I S k acc ts ⊆ S.parts
  | _, hacc, [] => hacc
  | acc, hacc, t :: ts => by
    dsimp only [tourRemoverAux]; split_ifs
    · exact hacc
    · exact tourRemoverAux_subset_parts I S k _
        (Finset.union_subset hacc (shiftsSharingTour_subset_parts I S t)) ts

/-- Every shift selected by `tourRemover` belongs to `S.parts`. -/
theorem tourRemover_subset_parts (I : BDSPInstance) (S : Solution I) (k : ℕ) (tours : List ℕ) :
    tourRemover I S k tours ⊆ S.parts :=
  tourRemoverAux_subset_parts I S k ∅ (Finset.empty_subset _) tours

private theorem tourRemoverAux_card_ge_or_eq_union (I : BDSPInstance) (S : Solution I) (k : ℕ) :
    ∀ (acc : Finset (Finset I.legs)) (ts : List ℕ),
      k ≤ (tourRemoverAux I S k acc ts).card ∨
        tourRemoverAux I S k acc ts = acc ∪ ts.foldr (fun t u => shiftsSharingTour I S t ∪ u) ∅
  | acc, [] => Or.inr (Finset.union_empty acc).symm
  | acc, t :: ts => by
    dsimp only [tourRemoverAux, List.foldr_cons]; split_ifs with hk
    · exact Or.inl hk
    · exact (tourRemoverAux_card_ge_or_eq_union I S k (acc ∪ shiftsSharingTour I S t) ts).imp_right
        fun heq => heq.trans (Finset.union_assoc _ _ _)

private theorem mem_foldr_shiftsSharingTour_of_mem {I : BDSPInstance} {S : Solution I}
    {s : Finset I.legs} {t₀ : ℕ} (hs : s ∈ shiftsSharingTour I S t₀) :
    ∀ {ts : List ℕ}, t₀ ∈ ts → s ∈ ts.foldr (fun t u => shiftsSharingTour I S t ∪ u) ∅
  | [], hmem => by cases hmem
  | _ :: _, hmem => (List.mem_cons.mp hmem).elim (fun h => h ▸ Finset.mem_union_left _ hs)
      fun hr => Finset.mem_union_right _ (mem_foldr_shiftsSharingTour_of_mem hs hr)

/-- Whenever `tours` covers all active tours of `I` and `k ≤ S.parts.card`, `tourRemover` selects
at least `k` shifts. -/
theorem card_tourRemover_ge_of_covers_activeTours (I : BDSPInstance) (S : Solution I)
    {k : ℕ} {tours : List ℕ} (hcov : ∀ t ∈ activeTours I, t ∈ tours) (hk : k ≤ S.parts.card) :
    k ≤ (tourRemover I S k tours).card := by
  rw [tourRemover_def]
  rcases tourRemoverAux_card_ge_or_eq_union I S k ∅ tours with hge | heq
  · exact hge
  · refine hk.trans (Finset.card_le_card fun s hs => ?_)
    rw [heq, Finset.empty_union]; obtain ⟨l, hl⟩ := S.nonempty_of_mem_parts hs
    exact mem_foldr_shiftsSharingTour_of_mem (mem_shiftsSharingTour_iff.mpr ⟨hs, l, hl, rfl⟩)
      (hcov l.1.tour (mem_activeTours_iff.mpr ⟨l, rfl⟩))

/-- Witness on `benchmarkToyInstance` showing `tourRemover` can strictly exceed `k` (`2 > 1`). -/
theorem tourRemover_strictly_exceeds_k_witness :
    IsFeasibleSolution benchmarkToyInstance benchmarkToySolution ∧
      (tourRemover benchmarkToyInstance benchmarkToySolution 1 [1]).card = 2 ∧
      1 < (tourRemover benchmarkToyInstance benchmarkToySolution 1 [1]).card := by
  have hparts : benchmarkToySolution.parts = {benchmarkMultiLegShift, benchmarkSingleLegShift} :=
    Finpartition.ofExistsUnique_parts _ _ _ _
  have hb1_m : benchItem1 ∈ benchmarkMultiLegShift :=
    Finset.mem_insert_self benchItem1 {benchItem2, benchItem3}
  have h14_ne : benchItem1 ≠ benchItem4 := fun h => by
    have hs : (360 : ℝ) = 550 := congrArg (fun x : benchmarkToyInstance.legs => x.1.startTime) h
    norm_num at hs
  have hshifts_ne : benchmarkMultiLegShift ≠ benchmarkSingleLegShift := fun h => by
    have hm : benchItem1 ∈ benchmarkSingleLegShift := h ▸ hb1_m
    exact h14_ne (Finset.mem_singleton.mp hm)
  have hshare : shiftsSharingTour benchmarkToyInstance benchmarkToySolution 1 =
      {benchmarkMultiLegShift, benchmarkSingleLegShift} := by
    ext s; rw [mem_shiftsSharingTour_iff, hparts]; refine ⟨fun ⟨hs, _⟩ => hs, fun hs => ⟨hs, ?_⟩⟩
    rcases Finset.mem_insert.mp hs with rfl | hs'
    · exact ⟨benchItem1, hb1_m, rfl⟩
    · rw [Finset.mem_singleton.mp hs']; exact ⟨benchItem4, Finset.mem_singleton_self _, rfl⟩
  have htr : tourRemover benchmarkToyInstance benchmarkToySolution 1 [1] =
      {benchmarkMultiLegShift, benchmarkSingleLegShift} := by
    change (if 1 ≤ (∅ : Finset (Finset benchmarkToyInstance.legs)).card then ∅
      else ∅ ∪ shiftsSharingTour benchmarkToyInstance benchmarkToySolution 1) = _
    rw [Finset.card_empty, Finset.empty_union, hshare]; rfl
  have hcard : (tourRemover benchmarkToyInstance benchmarkToySolution 1 [1]).card = 2 := by
    rw [htr, Finset.card_pair hshifts_ne]
  exact ⟨isFeasibleSolution_benchmarkToySolution, hcard, by omega⟩
/-- Extra-cost threshold (`500`) for opening a new shift in the greedy initial heuristic. -/
def greedyNewShiftThreshold : ℝ := 500
theorem greedyNewShiftThreshold_def : greedyNewShiftThreshold = 500 := rfl
/-- Greedy initial assignment rule: opens a new shift (`true`) iff `deltaNew ≤ deltaExist + 500`. -/
noncomputable def greedyAssignChoice (deltaExist deltaNew : ℝ) : Bool :=
  by classical exact decide (deltaNew ≤ deltaExist + 500)
theorem greedyAssignChoice_def (deltaExist deltaNew : ℝ) : greedyAssignChoice deltaExist deltaNew =
    by classical exact decide (deltaNew ≤ deltaExist + 500) := rfl
@[simp, grind =] theorem greedyAssignChoice_eq_true_iff (deltaExist deltaNew : ℝ) :
    greedyAssignChoice deltaExist deltaNew = true ↔ deltaNew ≤ deltaExist + 500 := by
  classical rw [greedyAssignChoice_def, decide_eq_true_eq]
@[simp, grind =] theorem greedyAssignChoice_eq_false_iff (deltaExist deltaNew : ℝ) :
    greedyAssignChoice deltaExist deltaNew = false ↔ deltaExist + 500 < deltaNew := by
  classical rw [greedyAssignChoice_def, decide_eq_false_iff_not, not_le]
/-- Resulting incremental cost incurred by `greedyAssignChoice`. -/
noncomputable def greedyChosenDelta (deltaExist deltaNew : ℝ) : ℝ :=
  if greedyAssignChoice deltaExist deltaNew then deltaNew else deltaExist
theorem greedyChosenDelta_def (deltaExist deltaNew : ℝ) : greedyChosenDelta deltaExist deltaNew =
    if greedyAssignChoice deltaExist deltaNew then deltaNew else deltaExist := rfl
theorem greedyChosenDelta_le_exist_add_threshold (deltaExist deltaNew : ℝ) :
    greedyChosenDelta deltaExist deltaNew ≤ deltaExist + 500 := by
  rw [greedyChosenDelta_def]; split_ifs with h
  · exact (greedyAssignChoice_eq_true_iff deltaExist deltaNew).mp h
  · linarith
theorem min_le_greedyChosenDelta (deltaExist deltaNew : ℝ) :
    min deltaExist deltaNew ≤ greedyChosenDelta deltaExist deltaNew := by
  rw [greedyChosenDelta_def]; split_ifs
  · exact min_le_right _ _
  · exact min_le_left _ _

/-! ### 4. Dynamic Sub-Problem Size and ALNS Adaptive Weights -/

/-- Smallest sub-problem destruction size `k = 5` considered in LNS. -/
def defaultMinDestroySize : ℕ := 5
theorem defaultMinDestroySize_def : defaultMinDestroySize = 5 := rfl
/-- Default initial destruction size `k₀ = 10` selected for LNS. -/
def defaultInitialDestroySize : ℕ := 10
theorem defaultInitialDestroySize_def : defaultInitialDestroySize = 10 := rfl
/-- Upper bound `k_max = 20` on the dynamic sub-problem destruction size. -/
def defaultMaxDestroySize : ℕ := 20
theorem defaultMaxDestroySize_def : defaultMaxDestroySize = 20 := rfl
/-- Default patience parameter `n_max = 50` (non-improving iterations before incrementing `k`). -/
def defaultMaxNoImpIters : ℕ := 50
theorem defaultMaxNoImpIters_def : defaultMaxNoImpIters = 50 := rfl

/-- Single-iteration transition of `(k, noImpCount)` for dynamic sub-problem sizing. -/
def stepSubproblemSize (k₀ k_max n_max k noImpCount : ℕ) (improved : Bool) : ℕ × ℕ :=
  if improved then (k₀, 0)
  else if n_max ≤ noImpCount + 1 then (min (k + 1) k_max, 0) else (k, noImpCount + 1)
theorem stepSubproblemSize_def (k₀ k_max n_max k noImpCount : ℕ) (improved : Bool) :
    stepSubproblemSize k₀ k_max n_max k noImpCount improved = if improved then (k₀, 0)
      else if n_max ≤ noImpCount + 1 then (min (k + 1) k_max, 0) else (k, noImpCount + 1) := rfl
@[simp, grind =] theorem stepSubproblemSize_true (k₀ k_max n_max k noImpCount : ℕ) :
    stepSubproblemSize k₀ k_max n_max k noImpCount true = (k₀, 0) := rfl
theorem stepSubproblemSize_false_lt (k₀ k_max n_max k c : ℕ) (hlt : c + 1 < n_max) :
    stepSubproblemSize k₀ k_max n_max k c false = (k, c + 1) := by
  rw [stepSubproblemSize_def]; simp [not_le_of_gt hlt]
theorem stepSubproblemSize_false_ge (k₀ k_max n_max k c : ℕ) (hge : n_max ≤ c + 1) :
    stepSubproblemSize k₀ k_max n_max k c false = (min (k + 1) k_max, 0) := by
  rw [stepSubproblemSize_def]; simp [hge]
/-- Interval invariant `k₀ ≤ k ≤ k_max` is preserved across every `stepSubproblemSize` update. -/
theorem stepSubproblemSize_bounds {k₀ k_max n_max k noImpCount : ℕ} (improved : Bool)
    (hk : k₀ ≤ k ∧ k ≤ k_max) :
    k₀ ≤ (stepSubproblemSize k₀ k_max n_max k noImpCount improved).1 ∧
      (stepSubproblemSize k₀ k_max n_max k noImpCount improved).1 ≤ k_max := by
  rw [stepSubproblemSize_def]; cases improved <;> split_ifs <;> omega

/-- Multi-iteration execution of `stepSubproblemSize` across a sequence of improvement flags. -/
def runSubproblemSize (k₀ k_max n_max : ℕ) (init : ℕ × ℕ) (flags : List Bool) : ℕ × ℕ :=
  flags.foldl (fun st imp => stepSubproblemSize k₀ k_max n_max st.1 st.2 imp) init
theorem runSubproblemSize_def (k₀ k_max n_max : ℕ) (init : ℕ × ℕ) (flags : List Bool) :
    runSubproblemSize k₀ k_max n_max init flags =
      flags.foldl (fun st imp => stepSubproblemSize k₀ k_max n_max st.1 st.2 imp) init := rfl
/-- Multi-step interval invariant: `k₀ ≤ k ≤ k_max` holds along any iteration sequence. -/
theorem runSubproblemSize_bounds {k₀ k_max n_max : ℕ} (init : ℕ × ℕ) (flags : List Bool)
    (hk : k₀ ≤ init.1 ∧ init.1 ≤ k_max) :
    k₀ ≤ (runSubproblemSize k₀ k_max n_max init flags).1 ∧
      (runSubproblemSize k₀ k_max n_max init flags).1 ≤ k_max := by
  induction flags generalizing init with
  | nil => exact hk
  | cons imp rest ih =>
    exact ih (stepSubproblemSize k₀ k_max n_max init.1 init.2 imp)
      (stepSubproblemSize_bounds imp hk)

private theorem runSubproblemSize_replicate_false_aux (k₀ k_max n_max k : ℕ) :
    ∀ (m c : ℕ), c + m < n_max →
      runSubproblemSize k₀ k_max n_max (k, c) (List.replicate m false) = (k, c + m)
  | 0, c, _ => by simp [runSubproblemSize]
  | m + 1, c, _ => by
    rw [List.replicate_succ, runSubproblemSize_def, List.foldl_cons,
      stepSubproblemSize_false_lt k₀ k_max n_max k c (by omega), ← runSubproblemSize_def,
      runSubproblemSize_replicate_false_aux k₀ k_max n_max k m (c + 1) (by omega)]
    exact Prod.ext rfl (by omega)

/-- Starting from `(k, 0)` with `0 < n_max`, `n_max` consecutive non-improving iterations advance
the state to `(min (k + 1) k_max, 0)`. -/
theorem runSubproblemSize_replicate_false (k₀ k_max : ℕ) {n_max : ℕ} (hn : 0 < n_max) (k : ℕ) :
    runSubproblemSize k₀ k_max n_max (k, 0) (List.replicate n_max false) = (min (k + 1) k_max, 0) :=
  by obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one.mpr hn
     have haux := runSubproblemSize_replicate_false_aux k₀ k_max (m + 1) k m 0 (by omega)
     rw [runSubproblemSize_def, Nat.zero_add] at haux
     rw [List.replicate_succ', runSubproblemSize_def, List.foldl_append, haux,
       List.foldl_cons, List.foldl_nil, stepSubproblemSize_false_ge k₀ k_max (m + 1) k m le_rfl]

/-- Uniform initial ALNS operator weight vector assigning `1 / m` to each of `m` operators. -/
noncomputable def initOperatorWeights (m : ℕ) (_ : Fin m) : ℝ := 1 / (m : ℝ)
theorem initOperatorWeights_def (m : ℕ) (i : Fin m) : initOperatorWeights m i = 1 / (m : ℝ) := rfl
@[simp, grind =] theorem initOperatorWeights_apply (m : ℕ) (i : Fin m) :
    initOperatorWeights m i = 1 / (m : ℝ) := rfl
theorem initOperatorWeights_pos {m : ℕ} (i : Fin m) : 0 < initOperatorWeights m i :=
  div_pos one_pos (Nat.cast_pos.mpr (Nat.zero_lt_of_lt i.isLt))
theorem sum_initOperatorWeights {m : ℕ} (hm : 0 < m) :
    ∑ i : Fin m, initOperatorWeights m i = 1 := by
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hm); simp [hm_ne]

/-- Roulette-wheel selection probability `ρ i / ∑ j, ρ j` of selecting the `i`-th destroy operator.
-/
noncomputable def rouletteProb {m : ℕ} (ρ : Fin m → ℝ) (i : Fin m) : ℝ := ρ i / ∑ j : Fin m, ρ j
theorem rouletteProb_def {m : ℕ} (ρ : Fin m → ℝ) (i : Fin m) :
    rouletteProb ρ i = ρ i / ∑ j : Fin m, ρ j := rfl
theorem rouletteProb_nonneg {m : ℕ} {ρ : Fin m → ℝ} (hnn : ∀ j : Fin m, 0 ≤ ρ j)
    (hsum : 0 < ∑ j : Fin m, ρ j) (i : Fin m) : 0 ≤ rouletteProb ρ i :=
  div_nonneg (hnn i) (le_of_lt hsum)
theorem rouletteProb_le_one {m : ℕ} {ρ : Fin m → ℝ} (hnn : ∀ j : Fin m, 0 ≤ ρ j)
    (hsum : 0 < ∑ j : Fin m, ρ j) (i : Fin m) : rouletteProb ρ i ≤ 1 := by
  rw [rouletteProb_def, div_le_one hsum]; exact Finset.single_le_sum (fun j _ => hnn j) (by simp)
theorem sum_rouletteProb {m : ℕ} {ρ : Fin m → ℝ} (hsum : 0 < ∑ j : Fin m, ρ j) :
    ∑ i : Fin m, rouletteProb ρ i = 1 := by
  simp only [rouletteProb_def, div_eq_mul_inv, ← Finset.sum_mul]; exact mul_inv_cancel₀ hsum.ne'
@[simp] theorem rouletteProb_initOperatorWeights {m : ℕ} (i : Fin m) :
    rouletteProb (initOperatorWeights m) i = 1 / (m : ℝ) := by
  rw [rouletteProb_def, sum_initOperatorWeights (Nat.zero_lt_of_lt i.isLt), div_one,
    initOperatorWeights_def]
theorem rouletteProb_smul {m : ℕ} {c : ℝ} (hc : c ≠ 0) (ρ : Fin m → ℝ) (i : Fin m) :
    rouletteProb (fun j => c * ρ j) i = rouletteProb ρ i := by
  rw [rouletteProb_def, rouletteProb_def, ← Finset.mul_sum, mul_div_mul_left _ _ hc]

/-- ALNS empirical performance ratio `successSum / timeSum`, set to `0` when `timeSum = 0`. -/
noncomputable def alnsPerfRatio (successSum timeSum : ℝ) : ℝ :=
  if timeSum = 0 then 0 else successSum / timeSum
theorem alnsPerfRatio_def (successSum timeSum : ℝ) :
    alnsPerfRatio successSum timeSum = if timeSum = 0 then 0 else successSum / timeSum := rfl
@[simp, grind =] theorem alnsPerfRatio_zero_right (successSum : ℝ) :
    alnsPerfRatio successSum 0 = 0 := by simp [alnsPerfRatio]
theorem alnsPerfRatio_of_ne_zero {successSum timeSum : ℝ} (ht : timeSum ≠ 0) :
    alnsPerfRatio successSum timeSum = successSum / timeSum := by simp [alnsPerfRatio, ht]
theorem alnsPerfRatio_nonneg {successSum timeSum : ℝ} (hs : 0 ≤ successSum) (ht : 0 ≤ timeSum) :
    0 ≤ alnsPerfRatio successSum timeSum := by
  rw [alnsPerfRatio_def]; split_ifs
  · exact le_rfl
  · exact div_nonneg hs ht

/-- Single-iteration ALNS operator weight update at iteration `n`. -/
noncomputable def alnsUpdateWeight (lam ρ_cur : ℝ) (σ τ : ℕ → ℝ) (n : ℕ) : ℝ :=
  lam * ρ_cur +
    (1 - lam) * alnsPerfRatio (∑ j ∈ Finset.range (n + 1), σ j) (∑ j ∈ Finset.range (n + 1), τ j)
theorem alnsUpdateWeight_def (lam ρ_cur : ℝ) (σ τ : ℕ → ℝ) (n : ℕ) :
    alnsUpdateWeight lam ρ_cur σ τ n = lam * ρ_cur + (1 - lam) *
      alnsPerfRatio (∑ j ∈ Finset.range (n + 1), σ j) (∑ j ∈ Finset.range (n + 1), τ j) := rfl
theorem alnsUpdateWeight_of_timeSum_eq_zero (lam ρ_cur : ℝ) (σ τ : ℕ → ℝ) {n : ℕ}
    (ht : ∑ j ∈ Finset.range (n + 1), τ j = 0) : alnsUpdateWeight lam ρ_cur σ τ n = lam * ρ_cur :=
  by rw [alnsUpdateWeight_def, ht, alnsPerfRatio_zero_right, mul_zero, add_zero]
theorem alnsUpdateWeight_of_unselected (lam ρ_cur : ℝ) (σ τ : ℕ → ℝ) {n : ℕ}
    (hunsel : ∀ j ≤ n, τ j = 0) : alnsUpdateWeight lam ρ_cur σ τ n = lam * ρ_cur :=
  alnsUpdateWeight_of_timeSum_eq_zero lam ρ_cur σ τ <|
    Finset.sum_eq_zero fun j hj => hunsel j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
theorem alnsUpdateWeight_nonneg {lam ρ_cur : ℝ} {σ τ : ℕ → ℝ} (n : ℕ)
    (hlam : 0 ≤ lam ∧ lam ≤ 1) (hρ : 0 ≤ ρ_cur) (hσ : ∀ j, 0 ≤ σ j) (hτ : ∀ j, 0 ≤ τ j) :
    0 ≤ alnsUpdateWeight lam ρ_cur σ τ n := by
  rw [alnsUpdateWeight_def]
  exact add_nonneg (mul_nonneg hlam.1 hρ) (mul_nonneg (by linarith [hlam.2])
    (alnsPerfRatio_nonneg (Finset.sum_nonneg fun j _ => hσ j) (Finset.sum_nonneg fun j _ => hτ j)))
theorem alnsUpdateWeight_pos {lam ρ_cur : ℝ} {σ τ : ℕ → ℝ} (n : ℕ) (hlam_pos : 0 < lam)
    (hlam_le : lam ≤ 1) (hρ_pos : 0 < ρ_cur) (hσ : ∀ j, 0 ≤ σ j) (hτ : ∀ j, 0 ≤ τ j) :
    0 < alnsUpdateWeight lam ρ_cur σ τ n := by
  rw [alnsUpdateWeight_def]
  exact add_pos_of_pos_of_nonneg (mul_pos hlam_pos hρ_pos) (mul_nonneg (by linarith)
    (alnsPerfRatio_nonneg (Finset.sum_nonneg fun j _ => hσ j) (Finset.sum_nonneg fun j _ => hτ j)))
@[simp] theorem alnsUpdateWeight_one (ρ_cur : ℝ) (σ τ : ℕ → ℝ) (n : ℕ) :
    alnsUpdateWeight 1 ρ_cur σ τ n = ρ_cur := by rw [alnsUpdateWeight_def]; ring
@[simp] theorem alnsUpdateWeight_zero (ρ_cur : ℝ) (σ τ : ℕ → ℝ) (n : ℕ) :
    alnsUpdateWeight 0 ρ_cur σ τ n =
      alnsPerfRatio (∑ j ∈ Finset.range (n + 1), σ j) (∑ j ∈ Finset.range (n + 1), τ j) := by
  rw [alnsUpdateWeight_def]; ring

/-- Multi-iteration ALNS weight sequence starting from initial weight `ρ₀`. -/
noncomputable def alnsWeightSeq (lam ρ₀ : ℝ) (σ τ : ℕ → ℝ) : ℕ → ℝ
  | 0 => ρ₀ | n + 1 => alnsUpdateWeight lam (alnsWeightSeq lam ρ₀ σ τ n) σ τ n
@[simp] theorem alnsWeightSeq_zero (lam ρ₀ : ℝ) (σ τ : ℕ → ℝ) : alnsWeightSeq lam ρ₀ σ τ 0 = ρ₀ :=
  rfl
@[simp] theorem alnsWeightSeq_succ (lam ρ₀ : ℝ) (σ τ : ℕ → ℝ) (n : ℕ) :
    alnsWeightSeq lam ρ₀ σ τ (n + 1) = alnsUpdateWeight lam (alnsWeightSeq lam ρ₀ σ τ n) σ τ n :=
  rfl
@[simp] theorem alnsWeightSeq_one (ρ₀ : ℝ) (σ τ : ℕ → ℝ) (n : ℕ) : alnsWeightSeq 1 ρ₀ σ τ n = ρ₀ :=
  by induction n with | zero => rfl | succ _ ih => rw [alnsWeightSeq_succ, alnsUpdateWeight_one, ih]
theorem alnsWeightSeq_pos {lam ρ₀ : ℝ} {σ τ : ℕ → ℝ} (hlam_pos : 0 < lam) (hlam_le : lam ≤ 1)
    (hρ₀ : 0 < ρ₀) (hσ : ∀ j, 0 ≤ σ j) (hτ : ∀ j, 0 ≤ τ j) (n : ℕ) :
    0 < alnsWeightSeq lam ρ₀ σ τ n := by
  induction n with
  | zero => exact hρ₀
  | succ k ih => exact alnsUpdateWeight_pos k hlam_pos hlam_le ih hσ hτ

/-! ### 5. Integration of CG and LNS, Variant Taxonomy, and Relative Gap Metric -/

/-- Policy governing which newly generated sub-problem columns enter persistent storage `\hat{S}`:
`none` (`-`), `best` (`(b)`), or `full` (`(f)`). -/
inductive StorageSelectMode | none | best | full deriving DecidableEq, Repr

/-- Column selection operator mapping `(S_gen, S_best)` to the subset added to storage. -/
def selectColumns {I : BDSPInstance} (mode : StorageSelectMode)
    (S_gen S_best : Finset (Finset I.legs)) : Finset (Finset I.legs) :=
  match mode with | .none => ∅ | .best => S_best | .full => S_gen
theorem selectColumns_def {I : BDSPInstance} (mode : StorageSelectMode)
    (S_gen S_best : Finset (Finset I.legs)) : selectColumns mode S_gen S_best =
      match mode with | .none => ∅ | .best => S_best | .full => S_gen := rfl
@[simp, grind =] theorem selectColumns_none {I : BDSPInstance}
    (S_gen S_best : Finset (Finset I.legs)) : selectColumns .none S_gen S_best = ∅ := rfl
@[simp, grind =] theorem selectColumns_best {I : BDSPInstance}
    (S_gen S_best : Finset (Finset I.legs)) : selectColumns .best S_gen S_best = S_best := rfl
@[simp, grind =] theorem selectColumns_full {I : BDSPInstance}
    (S_gen S_best : Finset (Finset I.legs)) : selectColumns .full S_gen S_best = S_gen := rfl
theorem selectColumns_subset_gen {I : BDSPInstance} (mode : StorageSelectMode)
    {S_gen S_best : Finset (Finset I.legs)} (hbest : S_best ⊆ S_gen) :
    selectColumns mode S_gen S_best ⊆ S_gen := by
  cases mode
  · exact Finset.empty_subset _
  · exact hbest
  · exact Finset.Subset.refl _
theorem selectColumns_best_subset_full {I : BDSPInstance}
    {S_gen S_best : Finset (Finset I.legs)} (hbest : S_best ⊆ S_gen) :
    selectColumns .best S_gen S_best ⊆ selectColumns .full S_gen S_best := hbest

/-- Persistent column-storage update `\hat{S} ← \hat{S} ∪ selected`. -/
noncomputable def updateColumnStorage {I : BDSPInstance}
    (S_hat selected : Finset (Finset I.legs)) : Finset (Finset I.legs) := S_hat ∪ selected
theorem updateColumnStorage_def {I : BDSPInstance} (S_hat selected : Finset (Finset I.legs)) :
    updateColumnStorage S_hat selected = S_hat ∪ selected := rfl
@[simp, grind =] theorem mem_updateColumnStorage_iff {I : BDSPInstance}
    {S_hat selected : Finset (Finset I.legs)} {s : Finset I.legs} :
    s ∈ updateColumnStorage S_hat selected ↔ s ∈ S_hat ∨ s ∈ selected := Finset.mem_union
theorem subset_updateColumnStorage_left {I : BDSPInstance}
    (S_hat selected : Finset (Finset I.legs)) : S_hat ⊆ updateColumnStorage S_hat selected :=
  Finset.subset_union_left
theorem subset_updateColumnStorage_right {I : BDSPInstance}
    (S_hat selected : Finset (Finset I.legs)) : selected ⊆ updateColumnStorage S_hat selected :=
  Finset.subset_union_right
theorem IsFeasibleColumnPool.updateColumnStorage {I : BDSPInstance}
    {S_hat selected : Finset (Finset I.legs)}
    (hhat : IsFeasibleColumnPool I S_hat) (hsel : IsFeasibleColumnPool I selected) :
    IsFeasibleColumnPool I (updateColumnStorage S_hat selected) := by
  rw [isFeasibleColumnPool_iff] at hhat hsel ⊢
  exact fun s hs => (mem_updateColumnStorage_iff.mp hs).elim (hhat s) (hsel s)

/-- Sub-problem column reuse filter `{s ∈ S_hat | s ⊆ L_i}` (`+r`). -/
noncomputable def initSubproblemColumns (I : BDSPInstance)
    (S_hat : Finset (Finset I.legs)) (L_i : Finset I.legs) : Finset (Finset I.legs) :=
  {s ∈ S_hat | s ⊆ L_i}
theorem initSubproblemColumns_def (I : BDSPInstance)
    (S_hat : Finset (Finset I.legs)) (L_i : Finset I.legs) :
    initSubproblemColumns I S_hat L_i = {s ∈ S_hat | s ⊆ L_i} := rfl
@[simp, grind =] theorem mem_initSubproblemColumns_iff {I : BDSPInstance}
    {S_hat : Finset (Finset I.legs)} {L_i : Finset I.legs} {s : Finset I.legs} :
    s ∈ initSubproblemColumns I S_hat L_i ↔ s ∈ S_hat ∧ s ⊆ L_i := Finset.mem_filter
theorem mem_initSubproblemColumns_iff_forall {I : BDSPInstance}
    {S_hat : Finset (Finset I.legs)} {L_i : Finset I.legs} {s : Finset I.legs} :
    s ∈ initSubproblemColumns I S_hat L_i ↔ s ∈ S_hat ∧ ∀ l ∈ s, l ∈ L_i := by
  rw [mem_initSubproblemColumns_iff, Finset.subset_iff]
theorem initSubproblemColumns_subset (I : BDSPInstance)
    (S_hat : Finset (Finset I.legs)) (L_i : Finset I.legs) :
    initSubproblemColumns I S_hat L_i ⊆ S_hat := Finset.filter_subset _ _
theorem initSubproblemColumns_mono_storage {I : BDSPInstance}
    {S_hat₁ S_hat₂ : Finset (Finset I.legs)} (hsub : S_hat₁ ⊆ S_hat₂) (L_i : Finset I.legs) :
    initSubproblemColumns I S_hat₁ L_i ⊆ initSubproblemColumns I S_hat₂ L_i :=
  fun _ hs => mem_initSubproblemColumns_iff.mpr
    ⟨hsub (mem_initSubproblemColumns_iff.mp hs).1, (mem_initSubproblemColumns_iff.mp hs).2⟩

/-- Projection of `initSubproblemColumns I S_hat L_i` into shifts of `subInstance I L_i`. -/
noncomputable def initSubproblemSubPool (I : BDSPInstance)
    (S_hat : Finset (Finset I.legs)) (L_i : Finset I.legs) :
    Finset (Finset (subInstance I L_i).legs) :=
  (initSubproblemColumns I S_hat L_i).image (restrictShiftToSub I L_i)
theorem initSubproblemSubPool_def (I : BDSPInstance)
    (S_hat : Finset (Finset I.legs)) (L_i : Finset I.legs) : initSubproblemSubPool I S_hat L_i =
      (initSubproblemColumns I S_hat L_i).image (restrictShiftToSub I L_i) := rfl
@[simp, grind =] theorem mem_initSubproblemSubPool_iff {I : BDSPInstance}
    {S_hat : Finset (Finset I.legs)} {L_i : Finset I.legs}
    {s_sub : Finset (subInstance I L_i).legs} :
    s_sub ∈ initSubproblemSubPool I S_hat L_i ↔ liftSubShift I L_i s_sub ∈ S_hat := by
  rw [initSubproblemSubPool_def, Finset.mem_image]
  refine ⟨fun ⟨s, hs, heq⟩ => ?_, fun hmem => ⟨liftSubShift I L_i s_sub,
    mem_initSubproblemColumns_iff.mpr ⟨hmem, liftSubShift_subset I L_i s_sub⟩,
    restrictShiftToSub_liftSubShift I L_i s_sub⟩⟩
  subst heq; obtain ⟨hs_hat, hs_sub⟩ := mem_initSubproblemColumns_iff.mp hs
  rwa [liftSubShift_restrictShiftToSub I L_i hs_sub]
theorem initSubproblemSubPool_mono_storage {I : BDSPInstance}
    {S_hat₁ S_hat₂ : Finset (Finset I.legs)} (hsub : S_hat₁ ⊆ S_hat₂) (L_i : Finset I.legs) :
    initSubproblemSubPool I S_hat₁ L_i ⊆ initSubproblemSubPool I S_hat₂ L_i :=
  Finset.image_subset_image (initSubproblemColumns_mono_storage hsub L_i)
/-- Whenever `S_hat` is a feasible column pool of `I`, `initSubproblemSubPool I S_hat L_i` is a
feasible column pool of `subInstance I L_i`. -/
theorem isFeasibleColumnPool_initSubproblemSubPool {I : BDSPInstance}
    {S_hat : Finset (Finset I.legs)} (hpool : IsFeasibleColumnPool I S_hat) (L_i : Finset I.legs) :
    IsFeasibleColumnPool (subInstance I L_i) (initSubproblemSubPool I S_hat L_i) := by
  rw [isFeasibleColumnPool_iff]; intro s_sub hs_sub; rw [← isFeasibleShift_liftSubShift_iff I L_i]
  exact isFeasibleColumnPool_iff.mp hpool _ (mem_initSubproblemSubPool_iff.mp hs_sub)
theorem destroyed_subset_initSubproblemColumns {I : BDSPInstance}
    {S_hat destroyed : Finset (Finset I.legs)} (hd : destroyed ⊆ S_hat) :
    destroyed ⊆ initSubproblemColumns I S_hat (destroyedLegs I destroyed) :=
  fun _ he => mem_initSubproblemColumns_iff.mpr ⟨hd he, subset_destroyedLegs_of_mem he⟩
theorem initSubproblemColumns_covers_destroyedLegs {I : BDSPInstance}
    {S_hat destroyed : Finset (Finset I.legs)} (hd : destroyed ⊆ S_hat)
    {l : I.legs} (hl : l ∈ destroyedLegs I destroyed) :
    ∃ s ∈ initSubproblemColumns I S_hat (destroyedLegs I destroyed), l ∈ s :=
  let ⟨e, he, hle⟩ := mem_destroyedLegs_iff.mp hl
  ⟨e, destroyed_subset_initSubproblemColumns hd he, hle⟩

/-- When `destroyed ⊆ S_hat`, `initSubproblemSubPool` admits an immediate integer-feasible initial
master solution of objective `∑ e ∈ destroyed, shiftCost I e`. -/
theorem exists_isMasterIPFeasible_initSubproblemSubPool {I : BDSPInstance} (S : Solution I)
    {S_hat destroyed : Finset (Finset I.legs)} (hsub : destroyed ⊆ S.parts)
    (hd : destroyed ⊆ S_hat) :
    ∃ x₀ : Finset (subInstance I (destroyedLegs I destroyed)).legs → ℝ,
      IsMasterIPFeasible (subInstance I (destroyedLegs I destroyed))
        (initSubproblemSubPool I S_hat (destroyedLegs I destroyed)) x₀ ∧
      masterObj (subInstance I (destroyedLegs I destroyed))
        (initSubproblemSubPool I S_hat (destroyedLegs I destroyed)) x₀ =
        ∑ e ∈ destroyed, shiftCost I e := by
  let L' := destroyedLegs I destroyed; let E₀ := destroyedToSubSolution I S destroyed hsub
  have hparts_sub : E₀.parts ⊆ initSubproblemSubPool I S_hat L' := by
    rw [destroyedToSubSolution_parts, initSubproblemSubPool_def]
    exact Finset.image_subset_image (destroyed_subset_initSubproblemColumns hd)
  refine ⟨solutionToMasterVec (subInstance I L') E₀,
    isMasterIPFeasible_solutionToMasterVec E₀ hparts_sub, ?_⟩
  rw [masterObj_solutionToMasterVec E₀ hparts_sub, objective_destroyedToSubSolution]

/-- Three-way best-so-far update `s_bsf ← argmin(z(s_repair), z(s_bsf), z(s_bg))` (`+b`). -/
noncomputable def backgroundBestUpdate (I : BDSPInstance) (s_repair s_bsf s_bg : Solution I) :
    Solution I := lnsAccept I (lnsAccept I s_bsf s_repair) s_bg
theorem backgroundBestUpdate_def (I : BDSPInstance) (s_repair s_bsf s_bg : Solution I) :
    backgroundBestUpdate I s_repair s_bsf s_bg = lnsAccept I (lnsAccept I s_bsf s_repair) s_bg :=
  rfl
theorem backgroundBestUpdate_mem_three (I : BDSPInstance) (s_repair s_bsf s_bg : Solution I) :
    backgroundBestUpdate I s_repair s_bsf s_bg = s_repair ∨
      backgroundBestUpdate I s_repair s_bsf s_bg = s_bsf ∨
      backgroundBestUpdate I s_repair s_bsf s_bg = s_bg := by
  classical rw [backgroundBestUpdate_def, lnsAccept_def, lnsAccept_def]; split_ifs <;> simp
theorem isFeasibleSolution_backgroundBestUpdate {I : BDSPInstance}
    {s_repair s_bsf s_bg : Solution I} (hrep : IsFeasibleSolution I s_repair)
    (hbsf : IsFeasibleSolution I s_bsf) (hbg : IsFeasibleSolution I s_bg) :
    IsFeasibleSolution I (backgroundBestUpdate I s_repair s_bsf s_bg) :=
  isFeasibleSolution_lnsAccept (isFeasibleSolution_lnsAccept hbsf hrep) hbg
@[simp] theorem objective_backgroundBestUpdate (I : BDSPInstance)
    (s_repair s_bsf s_bg : Solution I) :
    objective I (backgroundBestUpdate I s_repair s_bsf s_bg) =
      min (objective I s_repair) (min (objective I s_bsf) (objective I s_bg)) := by
  rw [backgroundBestUpdate_def, objective_lnsAccept, objective_lnsAccept,
    min_comm (objective I s_bg), min_assoc]
theorem objective_backgroundBestUpdate_le (I : BDSPInstance) (s_repair s_bsf s_bg : Solution I) :
    objective I (backgroundBestUpdate I s_repair s_bsf s_bg) ≤ objective I s_repair ∧
      objective I (backgroundBestUpdate I s_repair s_bsf s_bg) ≤ objective I s_bsf ∧
      objective I (backgroundBestUpdate I s_repair s_bsf s_bg) ≤ objective I s_bg := by
  rw [objective_backgroundBestUpdate]
  exact ⟨min_le_left _ _, (min_le_right _ _).trans (min_le_left _ _),
    (min_le_right _ _).trans (min_le_right _ _)⟩

/-- Background MIP warm-start validity across a single storage update. -/
theorem background_warm_start_step {I : BDSPInstance}
    {S_hat selected : Finset (Finset I.legs)} {x : Finset I.legs → ℝ}
    (hx : IsMasterIPFeasible I S_hat x) :
    IsMasterIPFeasible I (updateColumnStorage S_hat selected) x ∧
      masterObj I (updateColumnStorage S_hat selected) x = masterObj I S_hat x :=
  ⟨hx.mono (subset_updateColumnStorage_left S_hat selected),
    masterObj_eq_of_subset_of_zero_outside (subset_updateColumnStorage_left S_hat selected) hx.2.2⟩
/-- Multi-cycle background MIP warm-start monotonicity along any growing column-storage sequence. -/
theorem background_warm_start_multi_cycle {I : BDSPInstance}
    {S_hat : ℕ → Finset (Finset I.legs)} (hgrow : ∀ t : ℕ, S_hat t ⊆ S_hat (t + 1))
    {t₁ t₂ : ℕ} (hle : t₁ ≤ t₂) {x : Finset I.legs → ℝ} (hx : IsMasterIPFeasible I (S_hat t₁) x) :
    IsMasterIPFeasible I (S_hat t₂) x ∧ masterObj I (S_hat t₂) x = masterObj I (S_hat t₁) x := by
  have hsub : S_hat t₁ ⊆ S_hat t₂ := by
    induction hle with | refl => exact Finset.Subset.refl _ | step _ ih => exact ih.trans (hgrow _)
  exact ⟨hx.mono hsub, masterObj_eq_of_subset_of_zero_outside hsub hx.2.2⟩

/-- Cumulative column storage pool `\hat{S}_n` after `n` sub-problems under policy `mode`. -/
noncomputable def storageTrajectory {I : BDSPInstance} (mode : StorageSelectMode)
    (S_init : Finset (Finset I.legs))
    (S_gen S_best : ℕ → Finset (Finset I.legs)) : ℕ → Finset (Finset I.legs)
  | 0 => S_init
  | n + 1 => updateColumnStorage (storageTrajectory mode S_init S_gen S_best n)
      (selectColumns mode (S_gen n) (S_best n))
@[simp] theorem storageTrajectory_zero {I : BDSPInstance} (mode : StorageSelectMode)
    (S_init : Finset (Finset I.legs)) (S_gen S_best : ℕ → Finset (Finset I.legs)) :
    storageTrajectory mode S_init S_gen S_best 0 = S_init := rfl
@[simp] theorem storageTrajectory_succ {I : BDSPInstance} (mode : StorageSelectMode)
    (S_init : Finset (Finset I.legs)) (S_gen S_best : ℕ → Finset (Finset I.legs)) (n : ℕ) :
    storageTrajectory mode S_init S_gen S_best (n + 1) =
      updateColumnStorage (storageTrajectory mode S_init S_gen S_best n)
        (selectColumns mode (S_gen n) (S_best n)) := rfl
theorem storageTrajectory_mono_step {I : BDSPInstance} (mode : StorageSelectMode)
    (S_init : Finset (Finset I.legs)) (S_gen S_best : ℕ → Finset (Finset I.legs)) (n : ℕ) :
    storageTrajectory mode S_init S_gen S_best n ⊆
      storageTrajectory mode S_init S_gen S_best (n + 1) := subset_updateColumnStorage_left _ _
theorem isFeasibleColumnPool_storageTrajectory {I : BDSPInstance} (mode : StorageSelectMode)
    {S_init : Finset (Finset I.legs)} {S_gen S_best : ℕ → Finset (Finset I.legs)}
    (hinit : IsFeasibleColumnPool I S_init) (hgen : ∀ k : ℕ, IsFeasibleColumnPool I (S_gen k))
    (hbest : ∀ k : ℕ, S_best k ⊆ S_gen k) (n : ℕ) :
    IsFeasibleColumnPool I (storageTrajectory mode S_init S_gen S_best n) := by
  induction n with
  | zero => exact hinit
  | succ k ih =>
    exact ih.updateColumnStorage ((selectColumns_subset_gen mode (hbest k)).trans (hgen k))
/-- Inductive containment of `(b)` storage inside `(f)` storage whenever `S_best k ⊆ S_gen k`. -/
theorem storageTrajectory_best_subset_full {I : BDSPInstance}
    (S_init : Finset (Finset I.legs)) {S_gen S_best : ℕ → Finset (Finset I.legs)}
    (hbest : ∀ k : ℕ, S_best k ⊆ S_gen k) (n : ℕ) :
    storageTrajectory .best S_init S_gen S_best n ⊆ storageTrajectory .full S_init S_gen S_best n :=
  by induction n with
     | zero => exact Finset.Subset.refl _
     | succ k ih => exact Finset.union_subset_union ih (hbest k)

/-- Full `(f)` vs Best `(b)` Storage Dominance Theorem: at every step `n`, both accumulated pools
are feasible, `S_hat_best n ⊆ S_hat_full n`, sub-problem reuse pools under `(b)` embed into those
under `(f)`, every background IP-feasible solution over `(b)` remains IP-feasible over `(f)` with
identical `masterObj`, and the optimal background IP objective over `(f)` is at most that over
`(b)`. -/
theorem full_storage_dominates_best_storage {I : BDSPInstance}
    {S_init : Finset (Finset I.legs)} {S_gen S_best : ℕ → Finset (Finset I.legs)}
    (hinit : IsFeasibleColumnPool I S_init) (hgen : ∀ k : ℕ, IsFeasibleColumnPool I (S_gen k))
    (hbest : ∀ k : ℕ, S_best k ⊆ S_gen k) (n : ℕ) :
    let poolB := storageTrajectory .best S_init S_gen S_best n
    let poolF := storageTrajectory .full S_init S_gen S_best n
    IsFeasibleColumnPool I poolB ∧ IsFeasibleColumnPool I poolF ∧ poolB ⊆ poolF ∧
      (∀ L_i : Finset I.legs,
        initSubproblemSubPool I poolB L_i ⊆ initSubproblemSubPool I poolF L_i) ∧
      (∀ x : Finset I.legs → ℝ, IsMasterIPFeasible I poolB x →
        IsMasterIPFeasible I poolF x ∧ masterObj I poolF x = masterObj I poolB x) ∧
      (∀ x_full x_best : Finset I.legs → ℝ,
        (∀ y : Finset I.legs → ℝ, IsMasterIPFeasible I poolF y →
          masterObj I poolF x_full ≤ masterObj I poolF y) →
        IsMasterIPFeasible I poolB x_best →
        masterObj I poolF x_full ≤ masterObj I poolB x_best) := by
  intro poolB poolF
  have hsub : poolB ⊆ poolF := storageTrajectory_best_subset_full S_init hbest n
  have hlift : ∀ x : Finset I.legs → ℝ, IsMasterIPFeasible I poolB x →
      IsMasterIPFeasible I poolF x ∧ masterObj I poolF x = masterObj I poolB x :=
    fun x hx => ⟨hx.mono hsub, masterObj_eq_of_subset_of_zero_outside hsub hx.2.2⟩
  refine ⟨isFeasibleColumnPool_storageTrajectory .best hinit hgen hbest n,
    isFeasibleColumnPool_storageTrajectory .full hinit hgen hbest n,
    hsub, fun L_i => initSubproblemSubPool_mono_storage hsub L_i, hlift, ?_⟩
  intro x_full x_best hopt hx_best
  exact (hopt x_best (hlift x_best hx_best).1).trans_eq (hlift x_best hx_best).2

/-- Strict separation witness on `lagrangianNuanceInstance`: after solving the two 2-leg
sub-problems `{lagItem1, lagItem2}` and `{lagItem2, lagItem3}`, best-only storage `(b)` has zero
integer-feasible global covers whereas full storage `(f)` achieves the globally optimal objective
`1875`. -/
theorem full_storage_strict_advantage_witness :
    let I := lagrangianNuanceInstance
    let S_gen : ℕ → Finset (Finset I.legs)
      | 0 => {lagShift12, {lagItem1}, {lagItem2}}
      | 1 => {lagShift23, {lagItem2}, {lagItem3}} | _ => ∅
    let S_best : ℕ → Finset (Finset I.legs) | 0 => {lagShift12} | 1 => {lagShift23} | _ => ∅
    (∀ k : ℕ, S_best k ⊆ S_gen k) ∧
      (¬ ∃ x : Finset I.legs → ℝ,
        IsMasterIPFeasible I (storageTrajectory .best ∅ S_gen S_best 2) x) ∧
      (∃ x_opt : Finset I.legs → ℝ,
        IsMasterIPFeasible I (storageTrajectory .full ∅ S_gen S_best 2) x_opt ∧
          masterObj I (storageTrajectory .full ∅ S_gen S_best 2) x_opt = 1875) := by
  intro I S_gen S_best
  have hs12 : lagShift12 = {lagItem1, lagItem2} := rfl
  have hs23 : lagShift23 = {lagItem2, lagItem3} := rfl
  have h12_ne : lagItem1 ≠ lagItem2 := fun h => by
    have hs : (100 : ℝ) = 195 := congrArg (fun x : I.legs => x.1.startTime) h; norm_num at hs
  have h13_ne : lagItem1 ≠ lagItem3 := fun h => by
    have hs : (100 : ℝ) = 290 := congrArg (fun x : I.legs => x.1.startTime) h; norm_num at hs
  have h23_ne : lagItem2 ≠ lagItem3 := fun h => by
    have hs : (195 : ℝ) = 290 := congrArg (fun x : I.legs => x.1.startTime) h; norm_num at hs
  have hshifts_ne : lagShift12 ≠ lagShift23 := fun h => by
    have hm : lagItem1 ∈ lagShift23 := h ▸ (hs12 ▸ Finset.mem_insert_self _ _)
    rw [hs23, Finset.mem_insert, Finset.mem_singleton] at hm; exact hm.elim h12_ne h13_ne
  have hbest_sub : ∀ k : ℕ, S_best k ⊆ S_gen k
    | 0 => fun _ hs => Finset.mem_singleton.mp hs ▸ Finset.mem_insert_self _ _
    | 1 => fun _ hs => Finset.mem_singleton.mp hs ▸ Finset.mem_insert_self _ _
    | _ + 2 => Finset.empty_subset _
  have hpoolB_eq : storageTrajectory .best ∅ S_gen S_best 2 = {lagShift12, lagShift23} := by
    ext s; simp only [storageTrajectory_succ, storageTrajectory_zero, updateColumnStorage_def,
      selectColumns_best, S_best, Finset.empty_union, Finset.mem_union, Finset.mem_insert,
      Finset.mem_singleton]
  refine ⟨hbest_sub, ?_, ?_⟩
  · rintro ⟨x, hx⟩; rw [hpoolB_eq] at hx
    have hcov1 := hx.1 lagItem1; have hcov2 := hx.1 lagItem2; have hcov3 := hx.1 lagItem3
    rw [Finset.sum_pair hshifts_ne] at hcov1 hcov2 hcov3
    rw [coverInd_of_mem (by simp [hs12]), coverInd_of_notMem (by simp [hs23, h12_ne, h13_ne])]
      at hcov1
    rw [coverInd_of_notMem (by simp [hs12, h13_ne.symm, h23_ne.symm]),
      coverInd_of_mem (by simp [hs23])] at hcov3
    rw [coverInd_of_mem (by simp [hs12]), coverInd_of_mem (by simp [hs23])] at hcov2; linarith
  · have hopt_parts : lagrangianNuanceOptSolution.parts = {lagShift12, {lagItem3}} :=
      Finpartition.ofExistsUnique_parts _ _ _ _
    have hopt_sub : lagrangianNuanceOptSolution.parts ⊆
        storageTrajectory .full ∅ S_gen S_best 2 := by
      rw [hopt_parts]; intro s hs
      simp only [storageTrajectory_succ, storageTrajectory_zero, updateColumnStorage_def,
        selectColumns_full, S_gen, Finset.empty_union, Finset.mem_union,
        Finset.mem_insert, Finset.mem_singleton] at hs ⊢
      exact hs.elim (fun h => Or.inl (Or.inl h)) (fun h => Or.inr (Or.inr (Or.inr h)))
    refine ⟨solutionToMasterVec I lagrangianNuanceOptSolution,
      isMasterIPFeasible_solutionToMasterVec lagrangianNuanceOptSolution hopt_sub, ?_⟩
    rw [masterObj_solutionToMasterVec lagrangianNuanceOptSolution hopt_sub]
    exact lagrangianNuance_kappa_lt_card_and_bound_valid.2.2.2.2.2.2.2.1

/-- Configuration triple describing an LNS-CG integration variant (`+r`, `+b`, `selectMode`). -/
@[ext]
structure LNSVariantConfig where
  /-- Whether stored columns initialize future sub-problems (`+r`). -/
  reuseColumns : Bool
  /-- Whether a background thread solves the global integer master problem (`+b`). -/
  useBackgroundSolver : Bool
  /-- Storage selection policy (`none`, `best`, or `full`). -/
  selectMode : StorageSelectMode
  deriving DecidableEq, Repr

/-- Well-formedness condition characterizing the seven LNS integration variants. -/
def LNSVariantConfig.IsWellFormed (cfg : LNSVariantConfig) : Prop :=
  (cfg.reuseColumns = true ∨ cfg.useBackgroundSolver = true) ↔ cfg.selectMode ≠ .none
theorem LNSVariantConfig.isWellFormed_def (cfg : LNSVariantConfig) : cfg.IsWellFormed ↔
    ((cfg.reuseColumns = true ∨ cfg.useBackgroundSolver = true) ↔ cfg.selectMode ≠ .none) :=
  Iff.rfl

/-- Plain black-box LNS without column reuse or background solver (`LNS`). -/
def lnsPlain : LNSVariantConfig := ⟨false, false, .none⟩
/-- LNS with column reuse from best sub-problem columns (`LNS+R(b)`). -/
def lnsRB : LNSVariantConfig := ⟨true, false, .best⟩
/-- LNS with column reuse from full sub-problem column pools (`LNS+R(f)`). -/
def lnsRF : LNSVariantConfig := ⟨true, false, .full⟩
/-- LNS with global background solver over best sub-problem columns (`LNS+B(b)`). -/
def lnsBB : LNSVariantConfig := ⟨false, true, .best⟩
/-- LNS with global background solver over full sub-problem column pools (`LNS+B(f)`). -/
def lnsBF : LNSVariantConfig := ⟨false, true, .full⟩
/-- LNS with both column reuse and global background solver over best columns (`LNS+RB(b)`). -/
def lnsRBB : LNSVariantConfig := ⟨true, true, .best⟩
/-- LNS with both column reuse and global background solver over full column pools (`LNS+RB(f)`). -/
def lnsRBF : LNSVariantConfig := ⟨true, true, .full⟩

/-- Complete list of the seven LNS-CG integration configurations evaluated in the paper. -/
def allLNSVariants : List LNSVariantConfig :=
  [lnsPlain, lnsRB, lnsRF, lnsBB, lnsBF, lnsRBB, lnsRBF]
theorem allLNSVariants_def :
    allLNSVariants = [lnsPlain, lnsRB, lnsRF, lnsBB, lnsBF, lnsRBB, lnsRBF] := rfl
@[simp] theorem length_allLNSVariants : allLNSVariants.length = 7 := rfl
theorem allLNSVariants_nodup : allLNSVariants.Nodup := by decide
@[simp] theorem card_allLNSVariants_toFinset : allLNSVariants.toFinset.card = 7 := by decide
theorem mem_allLNSVariants_iff_isWellFormed (cfg : LNSVariantConfig) :
    cfg ∈ allLNSVariants ↔ cfg.IsWellFormed := by
  rcases cfg with ⟨r, b, m⟩; rw [LNSVariantConfig.isWellFormed_def]
  cases r <;> cases b <;> cases m <;> decide

/-- On any nonempty `BDSPInstance`, every feasible schedule `S` has strictly positive objective. -/
theorem objective_pos_of_isFeasibleSolution {I : BDSPInstance} (hne : I.legs.Nonempty)
    {S : Solution I} (hS : IsFeasibleSolution I S) : 0 < objective I S := by
  obtain ⟨l₀, hl₀⟩ := hne; obtain ⟨s₀, hs₀, _⟩ := S.exists_mem (Finset.mem_univ ⟨l₀, hl₀⟩)
  exact lt_of_lt_of_le (mul_pos (Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨s₀, hs₀⟩))
    (minShiftCost_pos I)) (card_mul_minShiftCost_le_objective hS)

/-- Dimensionless relative percentage gap `(objective I S - objective I S_bks) / objective I S_bks *
100` comparing `S` against a best-known reference schedule `S_bks`. -/
noncomputable def relativeGap (I : BDSPInstance) (S S_bks : Solution I) : ℝ :=
  (objective I S - objective I S_bks) / objective I S_bks * 100
theorem relativeGap_def (I : BDSPInstance) (S S_bks : Solution I) :
    relativeGap I S S_bks = (objective I S - objective I S_bks) / objective I S_bks * 100 := rfl
@[simp] theorem relativeGap_self (I : BDSPInstance) (S_bks : Solution I) :
    relativeGap I S_bks S_bks = 0 := by rw [relativeGap_def, sub_self, zero_div, zero_mul]
theorem relativeGap_nonneg_iff {I : BDSPInstance} {S S_bks : Solution I}
    (hbks : 0 < objective I S_bks) :
    0 ≤ relativeGap I S S_bks ↔ objective I S_bks ≤ objective I S := by
  rw [relativeGap_def, mul_nonneg_iff_of_pos_right (by norm_num : (0 : ℝ) < 100), div_nonneg_iff]
  refine ⟨fun h => ?_, fun h => Or.inl ⟨sub_nonneg.mpr h, le_of_lt hbks⟩⟩
  rcases h with ⟨hnum, _⟩ | ⟨_, hden⟩ <;> linarith
theorem relativeGap_eq_zero_iff {I : BDSPInstance} {S S_bks : Solution I}
    (hbks : 0 < objective I S_bks) :
    relativeGap I S S_bks = 0 ↔ objective I S = objective I S_bks := by
  rw [relativeGap_def, mul_eq_zero, or_iff_left (by norm_num : (100 : ℝ) ≠ 0),
    div_eq_zero_iff, or_iff_left (ne_of_gt hbks), sub_eq_zero]
theorem relativeGap_lt_iff {I : BDSPInstance} {S₁ S₂ S_bks : Solution I}
    (hbks : 0 < objective I S_bks) :
    relativeGap I S₁ S_bks < relativeGap I S₂ S_bks ↔ objective I S₁ < objective I S₂ := by
  rw [relativeGap_def, relativeGap_def, mul_lt_mul_iff_left₀ (by norm_num : (0 : ℝ) < 100),
    div_lt_div_iff_of_pos_right hbks, sub_lt_sub_iff_right]
theorem relativeGap_le_iff {I : BDSPInstance} {S₁ S₂ S_bks : Solution I}
    (hbks : 0 < objective I S_bks) :
    relativeGap I S₁ S_bks ≤ relativeGap I S₂ S_bks ↔ objective I S₁ ≤ objective I S₂ := by
  rw [relativeGap_def, relativeGap_def, mul_le_mul_iff_left₀ (by norm_num : (0 : ℝ) < 100),
    div_le_div_iff_of_pos_right hbks, sub_le_sub_iff_right]
theorem relativeGap_lnsAccept_le {I : BDSPInstance} {S_bsf S' S_bks : Solution I}
    (hbks : 0 < objective I S_bks) :
    relativeGap I (lnsAccept I S_bsf S') S_bks ≤ relativeGap I S_bsf S_bks :=
  (relativeGap_le_iff hbks).mpr (objective_lnsAccept_le_bsf I S_bsf S')
theorem relativeGap_backgroundBestUpdate_le {I : BDSPInstance}
    {s' s_bsf s_bg S_bks : Solution I} (hbks : 0 < objective I S_bks) :
    relativeGap I (backgroundBestUpdate I s' s_bsf s_bg) S_bks ≤ relativeGap I s_bsf S_bks :=
  (relativeGap_le_iff hbks).mpr (objective_backgroundBestUpdate_le I s' s_bsf s_bg).2.1

end Papers.arxiv_2505_02485

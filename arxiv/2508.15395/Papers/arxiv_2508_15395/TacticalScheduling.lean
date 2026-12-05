module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yingqi Liu, Tianlu Pan, Jingjun Tan, Renxin
   Zhong, Can Chen, "Integrated Take-off Management and Trajectory Optimization for Merging
   Control in Urban Air Mobility Corridors", arXiv:2508.15395v1, https://arxiv.org/abs/2508.15395v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_15395.MergingPairValidity
public import Papers.arxiv_2508_15395.VerticalTakeOff

/-!
# Tactical Merging-Pair Scheduling Algorithm and Dynamic Merging Point Insertion

Formalization of the sequential candidate-pair selection predicate, two-mode tactical scheduling
and take-off delay relation (Algorithm 1), dynamic merging point kinematics, and virtual merged
agent insertion from Section 3.2 of Liu, Pan, Tan, Zhong,
and Chen (`arXiv:2508.15395v1`), proved under standard Lean axioms.

## Main declarations

- **Adjacent candidate pairs**: `adjacentPairs`, `adjacentPairs_def`, `adjacentPairs_length`,
  `adjacentPairs_getElem`.
- **First safe and valid pair selection**: `IsFirstSafeValidIndex`, `isFirstSafeValidIndex_def`,
  `isFirstSafeValidIndex_iff_adjacentPairs`, `isFirstSafeValidIndex_unique`,
  `isFirstSafeValidIndex_sound`, `isFirstSafeValidIndex_sound_of_init`.
- **Tactical scheduling relation**: `IsAlgorithm1Step`, `IsAlgorithm1Output`,
  `isAlgorithm1Output_def`, `isAlgorithm1Step_delay_nonneg`, `isAlgorithm1Output_delay_nonneg`,
  `isAlgorithm1Step_sound`, `isAlgorithm1Output_sound`, `isAlgorithm1Step_unique`,
  `isAlgorithm1Output_unique`.
- **Dynamic merging point and virtual agent insertion**: `dynamicMergePoint`,
  `dynamicMergePoint_def`, `dynamicMergePoint_eq`, `virtualMergedAgent`, `virtualMergedAgent_def`,
  `virtualMergedAgent_x_eq`, `virtualMergedAgent_z_eq`, `virtualMergedAgent_cruising`,
  `virtualMergedAgent_preserves_separation`.
-/

public section

namespace Papers.arxiv_2508_15395

section TacticalScheduling

/-- Adjacent consecutive pairs `(a_k, a_{k+1})` extracted from a list. -/
@[expose] def adjacentPairs {α : Type*} : List α → List (α × α)
  | [] => []
  | [_] => []
  | a :: b :: rest => (a, b) :: adjacentPairs (b :: rest)

/-- Definitional characterization of `adjacentPairs`. -/
theorem adjacentPairs_def {α : Type*} (l : List α) :
    adjacentPairs l = match l with
      | [] => []
      | [_] => []
      | a :: b :: rest => (a, b) :: adjacentPairs (b :: rest) := by
  cases l with | nil => rfl | cons _ t => cases t <;> rfl

/-- Length of `adjacentPairs l` is `l.length - 1`. -/
@[simp, grind =]
theorem adjacentPairs_length {α : Type*} (l : List α) :
    (adjacentPairs l).length = l.length - 1 := by
  match l with
  | [] => rfl
  | [_] => rfl
  | _ :: b :: rest =>
      simp only [adjacentPairs, List.length_cons, adjacentPairs_length (b :: rest)]; omega

/-- Indexing into `adjacentPairs l` recovers consecutive pairs `(l[k], l[k + 1])`. -/
@[simp, grind =]
theorem adjacentPairs_getElem {α : Type*} (l : List α) {k : ℕ}
    (hk : k < (adjacentPairs l).length) :
    (adjacentPairs l)[k] =
      (l[k]'(by rw [adjacentPairs_length] at hk; omega),
        l[k + 1]'(by rw [adjacentPairs_length] at hk; omega)) := by
  match l, k with
  | _ :: _ :: _, 0 => rfl
  | _ :: b :: rest, k + 1 =>
      simp only [adjacentPairs, List.getElem_cons_succ]
      exact adjacentPairs_getElem (b :: rest)
        (Nat.lt_of_succ_lt_succ (by simpa [adjacentPairs] using hk))

/-- Predicate asserting that `k` is the first index in `He := extendedObsList G v_c_min t_q H`
whose candidate pair `(He[k], He[k+1])` passes terminal safety and farthest-merge reachability. -/
@[expose] def IsFirstSafeValidIndex (G : CorridorGeometry) (E : EvtolVehicle)
    (obsPos : List (ℝ → EuclideanSpace ℝ (Fin 2)))
    (v_c_min t_v t_q : ℝ) (H : List CorridorAircraft) (k : ℕ) : Prop :=
  ∃ (hk : k + 1 < (extendedObsList G v_c_min t_q H).length),
    PassesTerminalSafety G (extendedObsList G v_c_min t_q H)[k]
      (extendedObsList G v_c_min t_q H)[k + 1] ∧
    ReachesFarthestMergeInTime G E (extendedObsList G v_c_min t_q H)[k]
      (extendedObsList G v_c_min t_q H)[k + 1] obsPos t_v t_q ∧
    ∀ (j : ℕ) (hj : j < k), ¬ (PassesTerminalSafety G
        ((extendedObsList G v_c_min t_q H)[j]'(Nat.lt_trans hj (Nat.lt_of_succ_lt hk)))
        ((extendedObsList G v_c_min t_q H)[j + 1]'(Nat.lt_trans (Nat.succ_lt_succ hj) hk)) ∧
      ReachesFarthestMergeInTime G E
        ((extendedObsList G v_c_min t_q H)[j]'(Nat.lt_trans hj (Nat.lt_of_succ_lt hk)))
        ((extendedObsList G v_c_min t_q H)[j + 1]'(Nat.lt_trans (Nat.succ_lt_succ hj) hk))
        obsPos t_v t_q)

/-- Definitional expansion of `IsFirstSafeValidIndex`. -/
theorem isFirstSafeValidIndex_def (G : CorridorGeometry) (E : EvtolVehicle)
    (obsPos : List (ℝ → EuclideanSpace ℝ (Fin 2)))
    (v_c_min t_v t_q : ℝ) (H : List CorridorAircraft) (k : ℕ) :
    IsFirstSafeValidIndex G E obsPos v_c_min t_v t_q H k ↔
      ∃ (hk : k + 1 < (extendedObsList G v_c_min t_q H).length),
        PassesTerminalSafety G (extendedObsList G v_c_min t_q H)[k]
          (extendedObsList G v_c_min t_q H)[k + 1] ∧
        ReachesFarthestMergeInTime G E (extendedObsList G v_c_min t_q H)[k]
          (extendedObsList G v_c_min t_q H)[k + 1] obsPos t_v t_q ∧
        ∀ (j : ℕ) (hj : j < k), ¬ (PassesTerminalSafety G
            ((extendedObsList G v_c_min t_q H)[j]'(Nat.lt_trans hj (Nat.lt_of_succ_lt hk)))
            ((extendedObsList G v_c_min t_q H)[j + 1]'(Nat.lt_trans (Nat.succ_lt_succ hj) hk)) ∧
          ReachesFarthestMergeInTime G E
            ((extendedObsList G v_c_min t_q H)[j]'(Nat.lt_trans hj (Nat.lt_of_succ_lt hk)))
            ((extendedObsList G v_c_min t_q H)[j + 1]'(Nat.lt_trans (Nat.succ_lt_succ hj) hk))
            obsPos t_v t_q) := Iff.rfl

/-- Characterization of `IsFirstSafeValidIndex` in terms of the consecutive-pair list
`adjacentPairs (extendedObsList G v_c_min t_q H)`. -/
theorem isFirstSafeValidIndex_iff_adjacentPairs (G : CorridorGeometry) (E : EvtolVehicle)
    (obsPos : List (ℝ → EuclideanSpace ℝ (Fin 2)))
    (v_c_min t_v t_q : ℝ) (H : List CorridorAircraft) (k : ℕ) :
    let P := adjacentPairs (extendedObsList G v_c_min t_q H)
    IsFirstSafeValidIndex G E obsPos v_c_min t_v t_q H k ↔
      ∃ (hk : k < P.length),
        PassesTerminalSafety G P[k].1 P[k].2 ∧
        ReachesFarthestMergeInTime G E P[k].1 P[k].2 obsPos t_v t_q ∧
        ∀ (j : ℕ) (hj : j < k),
          ¬ (PassesTerminalSafety G (P[j]'(Nat.lt_trans hj hk)).1
              (P[j]'(Nat.lt_trans hj hk)).2 ∧
            ReachesFarthestMergeInTime G E (P[j]'(Nat.lt_trans hj hk)).1
              (P[j]'(Nat.lt_trans hj hk)).2 obsPos t_v t_q) := by
  intro P
  rw [isFirstSafeValidIndex_def]
  constructor
  · rintro ⟨hk, hpass, hreach, hmin⟩
    have hkP : k < P.length := by dsimp only [P]; rw [adjacentPairs_length]; omega
    refine ⟨hkP, ?_, ?_, fun j hj ↦ ?_⟩
    · simpa only [P, adjacentPairs_getElem] using hpass
    · simpa only [P, adjacentPairs_getElem] using hreach
    · simpa only [P, adjacentPairs_getElem] using hmin j hj
  · rintro ⟨hkP, hpass, hreach, hmin⟩
    have hk : k + 1 < (extendedObsList G v_c_min t_q H).length := by
      dsimp only [P] at hkP; rw [adjacentPairs_length] at hkP; omega
    refine ⟨hk, ?_, ?_, fun j hj ↦ ?_⟩
    · simpa only [P, adjacentPairs_getElem] using hpass
    · simpa only [P, adjacentPairs_getElem] using hreach
    · simpa only [P, adjacentPairs_getElem] using hmin j hj

/-- At most one candidate pair index satisfies `IsFirstSafeValidIndex`. -/
theorem isFirstSafeValidIndex_unique {G : CorridorGeometry} {E : EvtolVehicle}
    {obsPos : List (ℝ → EuclideanSpace ℝ (Fin 2))}
    {v_c_min t_v t_q : ℝ} {H : List CorridorAircraft} {k₁ k₂ : ℕ}
    (h₁ : IsFirstSafeValidIndex G E obsPos v_c_min t_v t_q H k₁)
    (h₂ : IsFirstSafeValidIndex G E obsPos v_c_min t_v t_q H k₂) : k₁ = k₂ := by
  rcases h₁ with ⟨_, hp₁, hr₁, hmin₁⟩; rcases h₂ with ⟨_, hp₂, hr₂, hmin₂⟩
  rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
  · exact absurd ⟨hp₁, hr₁⟩ (hmin₂ k₁ hlt)
  · rfl
  · exact absurd ⟨hp₂, hr₂⟩ (hmin₁ k₂ hgt)

/-- **Soundness of first safe and valid pair selection**: when `0 ≤ G.L_m` and the pair is in
the non-increasing pair-length regime (`He[k].vx ≤ He[k+1].vx`), any index `k` satisfying
`IsFirstSafeValidIndex` yields a pair `(He[k], He[k+1])` satisfying both the safety principle (for
all `t_f`) and the merging-pair validity principle. -/
theorem isFirstSafeValidIndex_sound {G : CorridorGeometry} {E : EvtolVehicle}
    {obsPos : List (ℝ → EuclideanSpace ℝ (Fin 2))}
    {v_c_min t_v t_q : ℝ} {H : List CorridorAircraft} {k : ℕ}
    (hfirst : IsFirstSafeValidIndex G E obsPos v_c_min t_v t_q H k)
    (hLm : 0 ≤ G.L_m)
    (hv_anti : ((extendedObsList G v_c_min t_q H)[k]'(Nat.lt_of_succ_lt hfirst.1)).vx ≤
      ((extendedObsList G v_c_min t_q H)[k + 1]'hfirst.1).vx) :
    let He := extendedObsList G v_c_min t_q H
    have hk : k + 1 < He.length := hfirst.1
    (∀ t_f : ℝ, IsSafePair G He[k] He[k + 1] t_f) ∧
      MeetsValidityPrinciple G E He[k] He[k + 1] obsPos t_v t_q := by
  rcases hfirst with ⟨_, hpass, hreach, _⟩
  exact ⟨fun _ ↦ isSafePair_of_passesTerminalSafety hv_anti hpass,
    meetsValidityPrinciple_of_reachesFarthestMergeInTime hLm hreach⟩

/-- **Soundness in the non-decreasing pair-length regime**: when `0 ≤ G.L_m` and
`He[k+1].vx ≤ He[k].vx`, any index `k` satisfying `IsFirstSafeValidIndex` yields a pair
`(He[k], He[k+1])` satisfying `IsSafePair` at every merge time `t_f` where either the initial gap
satisfies `2 * G.L_s ≤ pairLength He[k] He[k + 1] t_f` or `t_f = exitTime G He[k] He[k].t0`,
together with `MeetsValidityPrinciple`. -/
theorem isFirstSafeValidIndex_sound_of_init {G : CorridorGeometry} {E : EvtolVehicle}
    {obsPos : List (ℝ → EuclideanSpace ℝ (Fin 2))}
    {v_c_min t_v t_q : ℝ} {H : List CorridorAircraft} {k : ℕ}
    (hfirst : IsFirstSafeValidIndex G E obsPos v_c_min t_v t_q H k)
    (hLm : 0 ≤ G.L_m)
    (hv_mono : ((extendedObsList G v_c_min t_q H)[k + 1]'hfirst.1).vx ≤
      ((extendedObsList G v_c_min t_q H)[k]'(Nat.lt_of_succ_lt hfirst.1)).vx) :
    let He := extendedObsList G v_c_min t_q H
    have hk : k + 1 < He.length := hfirst.1
    (∀ t_f : ℝ,
      (2 * G.L_s ≤ pairLength He[k] He[k + 1] t_f ∨ t_f = exitTime G He[k] He[k].t0) →
      IsSafePair G He[k] He[k + 1] t_f) ∧
      MeetsValidityPrinciple G E He[k] He[k + 1] obsPos t_v t_q := by
  rcases hfirst with ⟨_, _, hreach, _⟩
  refine ⟨fun t_f ht ↦ ?_, meetsValidityPrinciple_of_reachesFarthestMergeInTime hLm hreach⟩
  rcases ht with hinit | rfl
  · exact isSafePair_of_le_of_init hv_mono hinit
  · exact isSafePair_at_exitTime G _ _

private def IsAlgorithm1StepAt (G : CorridorGeometry) (E : EvtolVehicle)
    (obsPos : List (ℝ → EuclideanSpace ℝ (Fin 2)))
    (v_c_min Δt : ℝ) (K : List CorridorAircraft) :
    ℕ → Bool → ℝ → ℝ → TacticalScheduleResult → Prop
  | 0, true, t_0, t_q, res =>
      ∃ (k : ℕ) (hk : k + 1 < (extendedObsList G v_c_min t_q (obsZoneList G K t_q)).length),
        IsFirstSafeValidIndex G E obsPos v_c_min
          (verticalTakeOffEndTime G E t_0) t_q (obsZoneList G K t_q) k ∧
        res =
          ⟨(extendedObsList G v_c_min t_q (obsZoneList G K t_q))[k]'(Nat.lt_of_succ_lt hk),
           (extendedObsList G v_c_min t_q (obsZoneList G K t_q))[k + 1]'hk,
           k, t_0, t_q⟩
  | 0, false, _, _, _ => False
  | n + 1, true, t_0, t_q, res =>
      (∀ k, ¬ IsFirstSafeValidIndex G E obsPos v_c_min
        (verticalTakeOffEndTime G E t_0) t_q (obsZoneList G K t_q) k) ∧
      IsAlgorithm1StepAt G E obsPos v_c_min Δt K n false t_0 t_q res
  | n + 1, false, t_0, t_q, res =>
      let hasNew := ∃ a_old a_new,
        (extendedObsList G v_c_min t_q (obsZoneList G K t_q)).getLast? = some a_old ∧
        (extendedObsList G v_c_min (t_q + Δt)
          (obsZoneList G K (t_q + Δt))).getLast? = some a_new ∧
        a_new.x (t_q + Δt) < a_old.x (t_q + Δt)
      (hasNew ∧ IsAlgorithm1StepAt G E obsPos v_c_min Δt K n true (t_0 + Δt) (t_q + Δt) res) ∨
      (¬ hasNew ∧ IsAlgorithm1StepAt G E obsPos v_c_min Δt K n false (t_0 + Δt) (t_q + Δt) res)

/-- Two-mode relation modeling the tactical merging-pair selection and take-off delay
loop (`searchMode = true` evaluates candidate pairs sequentially; `searchMode = false` increments
`(t_0, t_q)` by `Δt` and checks whether a new trailing agent has entered upstream via
`a_new.x (t_q + Δt) < a_old.x (t_q + Δt)`). -/
def IsAlgorithm1Step (G : CorridorGeometry) (E : EvtolVehicle)
    (obsPos : List (ℝ → EuclideanSpace ℝ (Fin 2)))
    (v_c_min Δt : ℝ) (K : List CorridorAircraft)
    (searchMode : Bool) (t_0 t_q : ℝ) (res : TacticalScheduleResult) : Prop :=
  ∃ n : ℕ, IsAlgorithm1StepAt G E obsPos v_c_min Δt K n searchMode t_0 t_q res

/-- Selection transition of `IsAlgorithm1Step` when `k` is the first safe and valid pair index. -/
theorem IsAlgorithm1Step.select {G : CorridorGeometry} {E : EvtolVehicle}
    {obsPos : List (ℝ → EuclideanSpace ℝ (Fin 2))}
    {v_c_min Δt : ℝ} {K : List CorridorAircraft}
    (t_0 t_q : ℝ) (k : ℕ)
    (hk : k + 1 < (extendedObsList G v_c_min t_q (obsZoneList G K t_q)).length)
    (hfirst : IsFirstSafeValidIndex G E obsPos v_c_min
      (verticalTakeOffEndTime G E t_0) t_q (obsZoneList G K t_q) k) :
    IsAlgorithm1Step G E obsPos v_c_min Δt K true t_0 t_q
      ⟨(extendedObsList G v_c_min t_q (obsZoneList G K t_q))[k]'(Nat.lt_of_succ_lt hk),
       (extendedObsList G v_c_min t_q (obsZoneList G K t_q))[k + 1]'hk,
       k, t_0, t_q⟩ :=
  ⟨0, k, hk, hfirst, rfl⟩

/-- Transition from search mode to delay mode when no candidate pair is safe and valid. -/
theorem IsAlgorithm1Step.delay_search {G : CorridorGeometry} {E : EvtolVehicle}
    {obsPos : List (ℝ → EuclideanSpace ℝ (Fin 2))}
    {v_c_min Δt : ℝ} {K : List CorridorAircraft}
    (t_0 t_q : ℝ) (res : TacticalScheduleResult)
    (hnone : ∀ k, ¬ IsFirstSafeValidIndex G E obsPos v_c_min
      (verticalTakeOffEndTime G E t_0) t_q (obsZoneList G K t_q) k)
    (hnext : IsAlgorithm1Step G E obsPos v_c_min Δt K false t_0 t_q res) :
    IsAlgorithm1Step G E obsPos v_c_min Δt K true t_0 t_q res := by
  rcases hnext with ⟨n, hn⟩
  exact ⟨n + 1, hnone, hn⟩

/-- Delay transition re-entering search mode when a new trailing aircraft enters upstream. -/
theorem IsAlgorithm1Step.delay_reenter {G : CorridorGeometry} {E : EvtolVehicle}
    {obsPos : List (ℝ → EuclideanSpace ℝ (Fin 2))}
    {v_c_min Δt : ℝ} {K : List CorridorAircraft}
    (t_0 t_q : ℝ) (res : TacticalScheduleResult)
    (hcond : ∃ a_old a_new,
      (extendedObsList G v_c_min t_q (obsZoneList G K t_q)).getLast? = some a_old ∧
      (extendedObsList G v_c_min (t_q + Δt)
        (obsZoneList G K (t_q + Δt))).getLast? = some a_new ∧
      a_new.x (t_q + Δt) < a_old.x (t_q + Δt))
    (hnext : IsAlgorithm1Step G E obsPos v_c_min Δt K true (t_0 + Δt) (t_q + Δt) res) :
    IsAlgorithm1Step G E obsPos v_c_min Δt K false t_0 t_q res := by
  rcases hnext with ⟨n, hn⟩
  exact ⟨n + 1, Or.inl ⟨hcond, hn⟩⟩

/-- Delay transition remaining in delay mode when no new trailing aircraft enters upstream. -/
theorem IsAlgorithm1Step.delay_repeat {G : CorridorGeometry} {E : EvtolVehicle}
    {obsPos : List (ℝ → EuclideanSpace ℝ (Fin 2))}
    {v_c_min Δt : ℝ} {K : List CorridorAircraft}
    (t_0 t_q : ℝ) (res : TacticalScheduleResult)
    (hnot : ¬ ∃ a_old a_new,
      (extendedObsList G v_c_min t_q (obsZoneList G K t_q)).getLast? = some a_old ∧
      (extendedObsList G v_c_min (t_q + Δt)
        (obsZoneList G K (t_q + Δt))).getLast? = some a_new ∧
      a_new.x (t_q + Δt) < a_old.x (t_q + Δt))
    (hnext : IsAlgorithm1Step G E obsPos v_c_min Δt K false (t_0 + Δt) (t_q + Δt) res) :
    IsAlgorithm1Step G E obsPos v_c_min Δt K false t_0 t_q res := by
  rcases hnext with ⟨n, hn⟩
  exact ⟨n + 1, Or.inr ⟨hnot, hn⟩⟩

/-- Relation modeling the full tactical scheduling loop starting in search mode
(`searchMode = true`) from initial `(t_0, t_q)`. -/
@[expose] def IsAlgorithm1Output (G : CorridorGeometry) (E : EvtolVehicle)
    (obsPos : List (ℝ → EuclideanSpace ℝ (Fin 2)))
    (v_c_min Δt : ℝ) (K : List CorridorAircraft)
    (t_0 t_q : ℝ) (res : TacticalScheduleResult) : Prop :=
  IsAlgorithm1Step G E obsPos v_c_min Δt K true t_0 t_q res

/-- Definitional characterization of `IsAlgorithm1Output`. -/
theorem isAlgorithm1Output_def (G : CorridorGeometry) (E : EvtolVehicle)
    (obsPos : List (ℝ → EuclideanSpace ℝ (Fin 2)))
    (v_c_min Δt : ℝ) (K : List CorridorAircraft)
    (t_0 t_q : ℝ) (res : TacticalScheduleResult) :
    IsAlgorithm1Output G E obsPos v_c_min Δt K t_0 t_q res ↔
      IsAlgorithm1Step G E obsPos v_c_min Δt K true t_0 t_q res := Iff.rfl

private lemma isAlgorithm1StepAt_delay_nonneg {G : CorridorGeometry} {E : EvtolVehicle}
    {obsPos : List (ℝ → EuclideanSpace ℝ (Fin 2))}
    {v_c_min Δt : ℝ} {K : List CorridorAircraft} (hΔ : 0 ≤ Δt) :
    ∀ {n : ℕ} {searchMode : Bool} {t_0 t_q : ℝ} {res : TacticalScheduleResult},
      IsAlgorithm1StepAt G E obsPos v_c_min Δt K n searchMode t_0 t_q res →
      t_0 ≤ res.actualTakeOffTime ∧ t_q ≤ res.actualRequestTime ∧
        ∃ m : ℕ, res.actualTakeOffTime = t_0 + m * Δt ∧ res.actualRequestTime = t_q + m * Δt
  | 0, true, _, _, _, ⟨_, _, _, rfl⟩ => ⟨le_rfl, le_rfl, 0, by simp, by simp⟩
  | 0, false, _, _, _, h => False.elim h
  | n + 1, true, _, _, _, ⟨_, hnext⟩ => isAlgorithm1StepAt_delay_nonneg hΔ hnext
  | n + 1, false, t_0, t_q, res, h => by
      rcases h with ⟨_, hnext⟩ | ⟨_, hnext⟩ <;>
      · rcases isAlgorithm1StepAt_delay_nonneg hΔ hnext with ⟨ht0, htq, m, hm0, hmq⟩
        exact ⟨le_trans (le_add_of_nonneg_right hΔ) ht0,
          le_trans (le_add_of_nonneg_right hΔ) htq, m + 1,
          by rw [hm0]; push_cast; ring, by rw [hmq]; push_cast; ring⟩

/-- Every derivation of `IsAlgorithm1Step` delays take-off by an integer multiple `n * Δt ≥ 0` and
preserves the planning horizon `actualTakeOffTime - actualRequestTime = t_0 - t_q`. -/
theorem isAlgorithm1Step_delay_nonneg {G : CorridorGeometry} {E : EvtolVehicle}
    {obsPos : List (ℝ → EuclideanSpace ℝ (Fin 2))}
    {v_c_min Δt : ℝ} {K : List CorridorAircraft} {searchMode : Bool} {t_0 t_q : ℝ}
    {res : TacticalScheduleResult} (hΔ : 0 ≤ Δt)
    (hout : IsAlgorithm1Step G E obsPos v_c_min Δt K searchMode t_0 t_q res) :
    t_0 ≤ res.actualTakeOffTime ∧ t_q ≤ res.actualRequestTime ∧
      ∃ n : ℕ, res.actualTakeOffTime = t_0 + n * Δt ∧ res.actualRequestTime = t_q + n * Δt :=
  let ⟨_, hn⟩ := hout
  isAlgorithm1StepAt_delay_nonneg hΔ hn

/-- Every tactical schedule output delays take-off by an integer multiple `n * Δt ≥ 0` and
preserves the planning horizon `actualTakeOffTime - actualRequestTime = t_0 - t_q`. -/
theorem isAlgorithm1Output_delay_nonneg {G : CorridorGeometry} {E : EvtolVehicle}
    {obsPos : List (ℝ → EuclideanSpace ℝ (Fin 2))}
    {v_c_min Δt : ℝ} {K : List CorridorAircraft} {t_0 t_q : ℝ} {res : TacticalScheduleResult}
    (hΔ : 0 ≤ Δt) (hout : IsAlgorithm1Output G E obsPos v_c_min Δt K t_0 t_q res) :
    t_0 ≤ res.actualTakeOffTime ∧ t_q ≤ res.actualRequestTime ∧
      ∃ n : ℕ, res.actualTakeOffTime = t_0 + n * Δt ∧ res.actualRequestTime = t_q + n * Δt :=
  isAlgorithm1Step_delay_nonneg hΔ hout

private lemma isAlgorithm1StepAt_sound {G : CorridorGeometry} {E : EvtolVehicle}
    {obsPos : List (ℝ → EuclideanSpace ℝ (Fin 2))}
    {v_c_min Δt : ℝ} {K : List CorridorAircraft} :
    ∀ {n : ℕ} {searchMode : Bool} {t_0 t_q : ℝ} {res : TacticalScheduleResult},
      IsAlgorithm1StepAt G E obsPos v_c_min Δt K n searchMode t_0 t_q res →
      IsFirstSafeValidIndex G E obsPos v_c_min (verticalTakeOffEndTime G E res.actualTakeOffTime)
        res.actualRequestTime (obsZoneList G K res.actualRequestTime) res.pairIndex ∧
        ∃ (hk : res.pairIndex + 1 < (extendedObsList G v_c_min res.actualRequestTime
              (obsZoneList G K res.actualRequestTime)).length),
          let He := extendedObsList G v_c_min res.actualRequestTime
            (obsZoneList G K res.actualRequestTime)
          res.targetLead = He[res.pairIndex] ∧ res.targetTrail = He[res.pairIndex + 1]
  | 0, true, _, _, _, ⟨_, hk, hfirst, rfl⟩ => ⟨hfirst, hk, rfl, rfl⟩
  | 0, false, _, _, _, h => False.elim h
  | n + 1, true, _, _, _, ⟨_, hnext⟩ => isAlgorithm1StepAt_sound hnext
  | n + 1, false, _, _, _, h => by
      rcases h with ⟨_, hnext⟩ | ⟨_, hnext⟩ <;> exact isAlgorithm1StepAt_sound hnext

/-- Every derivation of `IsAlgorithm1Step` produces an index and pair satisfying
`IsFirstSafeValidIndex` at `(res.actualTakeOffTime, res.actualRequestTime)`. -/
theorem isAlgorithm1Step_sound {G : CorridorGeometry} {E : EvtolVehicle}
    {obsPos : List (ℝ → EuclideanSpace ℝ (Fin 2))}
    {v_c_min Δt : ℝ} {K : List CorridorAircraft} {searchMode : Bool} {t_0 t_q : ℝ}
    {res : TacticalScheduleResult}
    (hout : IsAlgorithm1Step G E obsPos v_c_min Δt K searchMode t_0 t_q res) :
    IsFirstSafeValidIndex G E obsPos v_c_min (verticalTakeOffEndTime G E res.actualTakeOffTime)
      res.actualRequestTime (obsZoneList G K res.actualRequestTime) res.pairIndex ∧
      ∃ (hk : res.pairIndex + 1 < (extendedObsList G v_c_min res.actualRequestTime
            (obsZoneList G K res.actualRequestTime)).length),
        let He := extendedObsList G v_c_min res.actualRequestTime
          (obsZoneList G K res.actualRequestTime)
        res.targetLead = He[res.pairIndex] ∧ res.targetTrail = He[res.pairIndex + 1] :=
  let ⟨_, hn⟩ := hout
  isAlgorithm1StepAt_sound hn

/-- Every tactical schedule output produces an index and pair satisfying `IsFirstSafeValidIndex` at
the scheduled `(res.actualTakeOffTime, res.actualRequestTime)`. -/
theorem isAlgorithm1Output_sound {G : CorridorGeometry} {E : EvtolVehicle}
    {obsPos : List (ℝ → EuclideanSpace ℝ (Fin 2))}
    {v_c_min Δt : ℝ} {K : List CorridorAircraft} {t_0 t_q : ℝ} {res : TacticalScheduleResult}
    (hout : IsAlgorithm1Output G E obsPos v_c_min Δt K t_0 t_q res) :
    IsFirstSafeValidIndex G E obsPos v_c_min (verticalTakeOffEndTime G E res.actualTakeOffTime)
      res.actualRequestTime (obsZoneList G K res.actualRequestTime) res.pairIndex ∧
      ∃ (hk : res.pairIndex + 1 < (extendedObsList G v_c_min res.actualRequestTime
            (obsZoneList G K res.actualRequestTime)).length),
        let He := extendedObsList G v_c_min res.actualRequestTime
          (obsZoneList G K res.actualRequestTime)
        res.targetLead = He[res.pairIndex] ∧ res.targetTrail = He[res.pairIndex + 1] :=
  isAlgorithm1Step_sound hout

private lemma isAlgorithm1StepAt_unique {G : CorridorGeometry} {E : EvtolVehicle}
    {obsPos : List (ℝ → EuclideanSpace ℝ (Fin 2))}
    {v_c_min Δt : ℝ} {K : List CorridorAircraft} :
    ∀ {n₁ n₂ : ℕ} {searchMode : Bool} {t_0 t_q : ℝ} {res₁ res₂ : TacticalScheduleResult},
      IsAlgorithm1StepAt G E obsPos v_c_min Δt K n₁ searchMode t_0 t_q res₁ →
      IsAlgorithm1StepAt G E obsPos v_c_min Δt K n₂ searchMode t_0 t_q res₂ →
      res₁ = res₂
  | 0, 0, true, _, _, _, _, ⟨k₁, _, hf₁, rfl⟩, ⟨k₂, _, hf₂, rfl⟩ => by
      have hkeq := isFirstSafeValidIndex_unique hf₁ hf₂; subst hkeq; rfl
  | 0, _ + 1, true, _, _, _, _, ⟨k₁, _, hf₁, _⟩, ⟨hnone, _⟩ => absurd hf₁ (hnone k₁)
  | _ + 1, 0, true, _, _, _, _, ⟨hnone, _⟩, ⟨k₂, _, hf₂, _⟩ => absurd hf₂ (hnone k₂)
  | _ + 1, _ + 1, true, _, _, _, _, ⟨_, hn₁⟩, ⟨_, hn₂⟩ => isAlgorithm1StepAt_unique hn₁ hn₂
  | 0, _, false, _, _, _, _, h₁, _ => False.elim h₁
  | _, 0, false, _, _, _, _, _, h₂ => False.elim h₂
  | _ + 1, _ + 1, false, _, _, _, _, h₁, h₂ => by
      rcases h₁ with ⟨hc₁, hn₁⟩ | ⟨hnc₁, hn₁⟩ <;> rcases h₂ with ⟨hc₂, hn₂⟩ | ⟨hnc₂, hn₂⟩
      · exact isAlgorithm1StepAt_unique hn₁ hn₂
      · exact absurd hc₁ hnc₂
      · exact absurd hc₂ hnc₁
      · exact isAlgorithm1StepAt_unique hn₁ hn₂

/-- The two-mode `IsAlgorithm1Step` relation produces at most one `TacticalScheduleResult` from any
mode and state `(searchMode, t_0, t_q)`. -/
theorem isAlgorithm1Step_unique {G : CorridorGeometry} {E : EvtolVehicle}
    {obsPos : List (ℝ → EuclideanSpace ℝ (Fin 2))}
    {v_c_min Δt : ℝ} {K : List CorridorAircraft} {searchMode : Bool} {t_0 t_q : ℝ}
    {res₁ res₂ : TacticalScheduleResult}
    (h₁ : IsAlgorithm1Step G E obsPos v_c_min Δt K searchMode t_0 t_q res₁)
    (h₂ : IsAlgorithm1Step G E obsPos v_c_min Δt K searchMode t_0 t_q res₂) :
    res₁ = res₂ :=
  let ⟨_, hn₁⟩ := h₁
  let ⟨_, hn₂⟩ := h₂
  isAlgorithm1StepAt_unique hn₁ hn₂

/-- The tactical scheduling relation produces at most one `TacticalScheduleResult` from any initial
`(t_0, t_q)`. -/
theorem isAlgorithm1Output_unique {G : CorridorGeometry} {E : EvtolVehicle}
    {obsPos : List (ℝ → EuclideanSpace ℝ (Fin 2))}
    {v_c_min Δt : ℝ} {K : List CorridorAircraft} {t_0 t_q : ℝ}
    {res₁ res₂ : TacticalScheduleResult}
    (h₁ : IsAlgorithm1Output G E obsPos v_c_min Δt K t_0 t_q res₁)
    (h₂ : IsAlgorithm1Output G E obsPos v_c_min Δt K t_0 t_q res₂) : res₁ = res₂ :=
  isAlgorithm1Step_unique h₁ h₂

/-- Planar dynamic merging point `P^d(t) = [h_d.x t - G.L_s, G.corridorTopZ]`. -/
@[expose] noncomputable def dynamicMergePoint (G : CorridorGeometry) (h_d : CorridorAircraft)
    (t : ℝ) : Fin 2 → ℝ := ![h_d.x t - G.L_s, G.corridorTopZ]

/-- Definitional expansion of `dynamicMergePoint`. -/
theorem dynamicMergePoint_def (G : CorridorGeometry) (h_d : CorridorAircraft) (t : ℝ) :
    dynamicMergePoint G h_d t = ![h_d.x t - G.L_s, G.corridorTopZ] := rfl

/-- Prediction formula for `dynamicMergePoint` at time `t` from request time `t_q`. -/
theorem dynamicMergePoint_eq (G : CorridorGeometry) (h_d : CorridorAircraft) (t t_q : ℝ) :
    dynamicMergePoint G h_d t = ![h_d.x t_q + h_d.vx * (t - t_q) - G.L_s, G.corridorTopZ] := by
  rw [dynamicMergePoint_def]
  have hx : h_d.x t = h_d.x t_q + h_d.vx * (t - t_q) := by linarith [h_d.x_sub_x t t_q]
  rw [hx]

/-- Virtual corridor agent placed at `dynamicMergePoint G h_d` cruising at speed `h_d.vx`. -/
@[expose] noncomputable def virtualMergedAgent (G : CorridorGeometry) (h_d : CorridorAircraft) :
    CorridorAircraft := ⟨h_d.x0 - G.L_s, G.corridorTopZ, h_d.vx, 0, h_d.t0⟩

/-- Definitional expansion of `virtualMergedAgent`. -/
theorem virtualMergedAgent_def (G : CorridorGeometry) (h_d : CorridorAircraft) :
    virtualMergedAgent G h_d = ⟨h_d.x0 - G.L_s, G.corridorTopZ, h_d.vx, 0, h_d.t0⟩ := rfl

/-- Longitudinal position of `virtualMergedAgent G h_d` equals `dynamicMergePoint G h_d t 0`. -/
theorem virtualMergedAgent_x_eq (G : CorridorGeometry) (h_d : CorridorAircraft) (t : ℝ) :
    (virtualMergedAgent G h_d).x t = dynamicMergePoint G h_d t 0 := by
  simp only [virtualMergedAgent_def, CorridorAircraft.x_def, dynamicMergePoint_def,
    Matrix.cons_val_zero]; ring

/-- Planar vertical position of `virtualMergedAgent G h_d` equals `G.corridorTopZ`. -/
theorem virtualMergedAgent_z_eq (G : CorridorGeometry) (h_d : CorridorAircraft) (t : ℝ) :
    (virtualMergedAgent G h_d).z t = G.corridorTopZ := by
  simp [virtualMergedAgent_def, CorridorAircraft.z_def]

/-- Whenever `0 < h_d.vx`, `virtualMergedAgent G h_d` is a cruising corridor aircraft. -/
theorem virtualMergedAgent_cruising (G : CorridorGeometry) {h_d : CorridorAircraft}
    (hv : 0 < h_d.vx) : IsCorridorCruising G (virtualMergedAgent G h_d) :=
  (isCorridorCruising_iff G (virtualMergedAgent G h_d)).mpr ⟨rfl, rfl, hv⟩

/-- Inserting `virtualMergedAgent G h_d` preserves longitudinal separation `≥ G.L_s` from both
`h_d` and `h_next` whenever `pairLength h_d h_next t ≥ 2 * G.L_s`. -/
theorem virtualMergedAgent_preserves_separation {G : CorridorGeometry}
    {h_d h_next : CorridorAircraft} {t : ℝ} (hpair : 2 * G.L_s ≤ pairLength h_d h_next t) :
    G.L_s ≤ h_d.x t - (virtualMergedAgent G h_d).x t ∧
      G.L_s ≤ (virtualMergedAgent G h_d).x t - h_next.x t := by
  have hx : (virtualMergedAgent G h_d).x t = h_d.x t - G.L_s := by
    simp [virtualMergedAgent_def, CorridorAircraft.x_def]; ring
  rw [hx]; rw [pairLength_def] at hpair; exact ⟨by linarith, by linarith⟩

end TacticalScheduling

end Papers.arxiv_2508_15395

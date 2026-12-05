module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stephen Arndt, Benjamin Moseley, Kirk
   Pruhs, Marc Uetz, "Competitive Online Transportation Simplified", arXiv:2508.08381,
   https://arxiv.org/abs/2508.08381. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2508_08381.CarRoute
public import Papers.arxiv_2508_08381.Defs
public import Papers.arxiv_2508_08381.TreeMetric
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Algorithm A Micro-Step Machine and Invariants (Section 2.1)

Formalizes the deterministic micro-step execution of Algorithm `A` on a power-of-two tree metric
`T` (`main.tex`, Section 2.1 / `subsec:alg_A`), together with its core structural, occupancy-delta,
ejection-chain triangle-inequality, and route-cost telescoping invariants.

## Main definitions

* `Papers.arxiv_2508_08381.StepCarOut`: output of processing one arriving car (updated route
  indices `pos`, atomic tree moves `moves`, and unique newly filled slot garage `parkedGar`).
* `Papers.arxiv_2508_08381.stepCarAux`, `stepCar`: fuel-bounded deterministic micro-step loop
  implementing Algorithm `A`'s priority-ejection rule.
* `Papers.arxiv_2508_08381.InvActive`, `InvDone`, `FullAtMostActive`, `FullAtMostDone`:
  monotonicity and visited-garage invariants preserved across micro-steps and car arrivals.
* `Papers.arxiv_2508_08381.runAlgAPrefix`, `runAlgA`, `algALevel`, `algAAssign`, `algACost`:
  full sequential execution of Algorithm `A`, final walk levels `ℓ(t)`, final garage assignment,
  and cumulative tree-metric movement cost `A(J)`.

## Main results

* `Papers.arxiv_2508_08381.stepCarAux_spec`, `stepCar_spec`: complete inductive specification of
  Algorithm `A`'s single-car processing step (fuel adequacy, `InvDone`, exact `+1` occupancy delta
  at `parkedGar`, triangle inequality along the ejection chain, and route-cost telescoping).
* `Papers.arxiv_2508_08381.runAlgA_invDone`: `runAlgA` maintains `InvDone` on every arrival
  sequence of length at most `∑ g, cap g`.
* `Papers.arxiv_2508_08381.stepCar_occupancy_delta`: uniqueness of the garage receiving `+1`
  occupancy upon each arrival (`main.tex`, Section 3).
-/

public section

namespace Papers.arxiv_2508_08381

universe u

variable {m : ℕ} (T : PowerOfTwoTree m) (tours : TourFamily T)

/-- Output of processing a single arriving car in Algorithm `A`. -/
structure StepCarOut (t m : ℕ) where
  /-- Updated route index for each of the `t + 1` arrived cars. -/
  pos : Fin (t + 1) → ℕ
  /-- Atomic `(car, destGarage)` steps executed during this arrival. -/
  moves : List (Fin (t + 1) × Fin m)
  /-- Unique previously unfull garage whose occupancy increased by `1`. -/
  parkedGar : Fin m

/-- Route entry `(level, garage)` of car `u` at route index `pos u`. -/
def carEntry {n : ℕ} (a : Fin n → Fin m) (pos : Fin n → ℕ) (u : Fin n) : ℕ × Fin m :=
  (carRoute T tours (a u)).getD (pos u) (0, a u)

/-- Current walk level of car `u`. -/
def carLvl {n : ℕ} (a : Fin n → Fin m) (pos : Fin n → ℕ) (u : Fin n) : ℕ :=
  (carEntry T tours a pos u).1

/-- Current garage of car `u`. -/
def carGar {n : ℕ} (a : Fin n → Fin m) (pos : Fin n → ℕ) (u : Fin n) : Fin m :=
  (carEntry T tours a pos u).2

lemma carEntry_of_lt {n : ℕ} (a : Fin n → Fin m) (pos : Fin n → ℕ) (u : Fin n)
    (hp : pos u < (carRoute T tours (a u)).length) :
    carEntry T tours a pos u = (carRoute T tours (a u))[pos u]'hp := by
  simp only [carEntry, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hp, Option.getD_some]

lemma carEntry_zero {n : ℕ} (a : Fin n → Fin m) (pos : Fin n → ℕ) (u : Fin n) (h0 : pos u = 0) :
    carEntry T tours a pos u = (0, a u) := by
  rw [carEntry_of_lt T tours a pos u (h0 ▸ carRoute_length_pos T tours (a u))]
  simp only [h0, carRoute_getElem_zero]

lemma carLvl_eq_fst {n : ℕ} (a : Fin n → Fin m) (pos : Fin n → ℕ) (u : Fin n) :
    carLvl T tours a pos u = (carEntry T tours a pos u).1 := by
  rfl

lemma carGar_eq_snd {n : ℕ} (a : Fin n → Fin m) (pos : Fin n → ℕ) (u : Fin n) :
    carGar T tours a pos u = (carEntry T tours a pos u).2 := by
  rfl

lemma carEntry_congr {n₁ n₂ : ℕ} {a₁ : Fin n₁ → Fin m} {pos₁ : Fin n₁ → ℕ} {u₁ : Fin n₁}
    {a₂ : Fin n₂ → Fin m} {pos₂ : Fin n₂ → ℕ} {u₂ : Fin n₂}
    (ha : a₁ u₁ = a₂ u₂) (hp : pos₁ u₁ = pos₂ u₂) :
    carEntry T tours a₁ pos₁ u₁ = carEntry T tours a₂ pos₂ u₂ := by
  simp only [carEntry, ha, hp]

lemma carLvl_congr {n₁ n₂ : ℕ} {a₁ : Fin n₁ → Fin m} {pos₁ : Fin n₁ → ℕ} {u₁ : Fin n₁}
    {a₂ : Fin n₂ → Fin m} {pos₂ : Fin n₂ → ℕ} {u₂ : Fin n₂}
    (ha : a₁ u₁ = a₂ u₂) (hp : pos₁ u₁ = pos₂ u₂) :
    carLvl T tours a₁ pos₁ u₁ = carLvl T tours a₂ pos₂ u₂ := by
  rw [carLvl_eq_fst, carLvl_eq_fst, carEntry_congr T tours ha hp]

lemma carGar_congr {n₁ n₂ : ℕ} {a₁ : Fin n₁ → Fin m} {pos₁ : Fin n₁ → ℕ} {u₁ : Fin n₁}
    {a₂ : Fin n₂ → Fin m} {pos₂ : Fin n₂ → ℕ} {u₂ : Fin n₂}
    (ha : a₁ u₁ = a₂ u₂) (hp : pos₁ u₁ = pos₂ u₂) :
    carGar T tours a₁ pos₁ u₁ = carGar T tours a₂ pos₂ u₂ := by
  rw [carGar_eq_snd, carGar_eq_snd, carEntry_congr T tours ha hp]

/-- Set of cars (other than active car `act`) currently parked in garage `h`. -/
def parkedIn {n : ℕ} (a : Fin n → Fin m) (pos : Fin n → ℕ) (act : Fin n) (h : Fin m) :
    Finset (Fin n) :=
  Finset.univ.filter (fun u ↦ u ≠ act ∧ carGar T tours a pos u = h)

lemma mem_parkedIn {n : ℕ} (a : Fin n → Fin m) (pos : Fin n → ℕ) (act : Fin n) (h : Fin m)
    (u : Fin n) :
    u ∈ parkedIn T tours a pos act h ↔ u ≠ act ∧ carGar T tours a pos u = h := by
  simp [parkedIn]

/-- Deterministic selection of a car in nonempty finset `P` attaining the maximum walk level. -/
def maxLevelCar {n : ℕ} (lvl : Fin n → ℕ) (P : Finset (Fin n)) (hP : P.Nonempty) : Fin n :=
  let maxL := P.sup lvl
  have hne : (P.filter (fun u ↦ lvl u = maxL)).Nonempty := by
    obtain ⟨u, hu, hmax⟩ := Finset.exists_mem_eq_sup P hP lvl
    exact ⟨u, Finset.mem_filter.mpr ⟨hu, hmax.symm⟩⟩
  (P.filter (fun u ↦ lvl u = maxL)).min' hne

lemma maxLevelCar_mem {n : ℕ} (lvl : Fin n → ℕ) (P : Finset (Fin n)) (hP : P.Nonempty) :
    maxLevelCar lvl P hP ∈ P := by
  unfold maxLevelCar
  exact (Finset.mem_filter.mp (Finset.min'_mem (P.filter (fun u ↦ lvl u = P.sup lvl)) _)).1

lemma le_lvl_maxLevelCar {n : ℕ} (lvl : Fin n → ℕ) (P : Finset (Fin n)) (hP : P.Nonempty)
    {u : Fin n} (hu : u ∈ P) :
    lvl u ≤ lvl (maxLevelCar lvl P hP) := by
  have heq : lvl (maxLevelCar lvl P hP) = P.sup lvl := by
    unfold maxLevelCar
    exact (Finset.mem_filter.mp (Finset.min'_mem (P.filter (fun u ↦ lvl u = P.sup lvl)) _)).2
  rw [heq]
  exact Finset.le_sup hu

/-- Fuel-bounded micro-step execution of Algorithm `A` handling a single arriving car. -/
def stepCarAux (cap : Fin m → ℕ) (hcap : ∀ i, 0 < cap i) {t : ℕ} (a : Fin (t + 1) → Fin m) :
    ℕ → (Fin (t + 1) → ℕ) → Fin (t + 1) → StepCarOut t m
  | fuel, pos, act =>
    let h := carGar T tours a pos act
    let j := carLvl T tours a pos act
    let P := parkedIn T tours a pos act h
    if hlt : P.card < cap h then
      ⟨pos, [], h⟩
    else
      match fuel with
      | 0 => ⟨pos, [], h⟩
      | fuel' + 1 =>
        have hP : P.Nonempty :=
          Finset.card_pos.mp (lt_of_lt_of_le (hcap h) (Nat.le_of_not_lt hlt))
        let v := maxLevelCar (carLvl T tours a pos) P hP
        let b := carLvl T tours a pos v
        if j < b then
          let pos' := Function.update pos v (pos v + 1)
          let nextGar := carGar T tours a pos' v
          let res := stepCarAux cap hcap a fuel' pos' v
          ⟨res.pos, (v, nextGar) :: res.moves, res.parkedGar⟩
        else
          let pos' := Function.update pos act (pos act + 1)
          let nextGar := carGar T tours a pos' act
          let res := stepCarAux cap hcap a fuel' pos' act
          ⟨res.pos, (act, nextGar) :: res.moves, res.parkedGar⟩

lemma stepCarAux_of_lt (cap : Fin m → ℕ) (hcap : ∀ i, 0 < cap i) {t : ℕ}
    (a : Fin (t + 1) → Fin m) (fuel : ℕ) (pos : Fin (t + 1) → ℕ) (act : Fin (t + 1))
    (hlt : (parkedIn T tours a pos act (carGar T tours a pos act)).card <
      cap (carGar T tours a pos act)) :
    stepCarAux T tours cap hcap a fuel pos act = ⟨pos, [], carGar T tours a pos act⟩ := by
  unfold stepCarAux
  exact dite_eq_left hlt

lemma stepCarAux_succ_eject (cap : Fin m → ℕ) (hcap : ∀ i, 0 < cap i) {t : ℕ}
    (a : Fin (t + 1) → Fin m) (fuel' : ℕ) (pos : Fin (t + 1) → ℕ) (act : Fin (t + 1))
    (hfull : ¬ (parkedIn T tours a pos act (carGar T tours a pos act)).card <
      cap (carGar T tours a pos act))
    (hP : (parkedIn T tours a pos act (carGar T tours a pos act)).Nonempty)
    (hjb : carLvl T tours a pos act <
      carLvl T tours a pos
        (maxLevelCar (carLvl T tours a pos)
          (parkedIn T tours a pos act (carGar T tours a pos act)) hP)) :
    let v := maxLevelCar (carLvl T tours a pos)
      (parkedIn T tours a pos act (carGar T tours a pos act)) hP
    let pos' := Function.update pos v (pos v + 1)
    let res := stepCarAux T tours cap hcap a fuel' pos' v
    stepCarAux T tours cap hcap a (fuel' + 1) pos act =
      ⟨res.pos, (v, carGar T tours a pos' v) :: res.moves, res.parkedGar⟩ := by
  intro v pos' res
  conv_lhs => unfold stepCarAux
  dsimp only
  rw [dite_eq_right hfull]
  split_ifs with hc
  · rfl
  · exact absurd hjb hc

lemma stepCarAux_succ_cont (cap : Fin m → ℕ) (hcap : ∀ i, 0 < cap i) {t : ℕ}
    (a : Fin (t + 1) → Fin m) (fuel' : ℕ) (pos : Fin (t + 1) → ℕ) (act : Fin (t + 1))
    (hfull : ¬ (parkedIn T tours a pos act (carGar T tours a pos act)).card <
      cap (carGar T tours a pos act))
    (hP : (parkedIn T tours a pos act (carGar T tours a pos act)).Nonempty)
    (hjb : ¬ carLvl T tours a pos act <
      carLvl T tours a pos
        (maxLevelCar (carLvl T tours a pos)
          (parkedIn T tours a pos act (carGar T tours a pos act)) hP)) :
    let pos' := Function.update pos act (pos act + 1)
    let res := stepCarAux T tours cap hcap a fuel' pos' act
    stepCarAux T tours cap hcap a (fuel' + 1) pos act =
      ⟨res.pos, (act, carGar T tours a pos' act) :: res.moves, res.parkedGar⟩ := by
  intro pos' res
  conv_lhs => unfold stepCarAux
  dsimp only
  rw [dite_eq_right hfull]
  split_ifs with hc
  · exact absurd hc hjb
  · rfl

/-- Standard fuel bound `∑ u, (carRoute (a u)).length` for processing a car arrival. -/
def stepFuel {t : ℕ} (a : Fin (t + 1) → Fin m) : ℕ :=
  ∑ u : Fin (t + 1), (carRoute T tours (a u)).length

lemma stepFuel_eq_sum {t : ℕ} (a : Fin (t + 1) → Fin m) :
    stepFuel T tours a = ∑ u : Fin (t + 1), (carRoute T tours (a u)).length := by
  rfl

/-- Process the arrival of car `t` (starting at index `0` of its route) from prior positions
`prevPos : Fin t → ℕ`. -/
def stepCar (cap : Fin m → ℕ) (hcap : ∀ i, 0 < cap i) {t : ℕ}
    (a : Fin (t + 1) → Fin m) (prevPos : Fin t → ℕ) : StepCarOut t m :=
  let initPos : Fin (t + 1) → ℕ := Fin.snoc (α := fun _ ↦ ℕ) prevPos 0
  stepCarAux T tours cap hcap a (stepFuel T tours a) initPos (Fin.last t)

lemma stepCar_eq_stepCarAux (cap : Fin m → ℕ) (hcap : ∀ i, 0 < cap i) {t : ℕ}
    (a : Fin (t + 1) → Fin m) (prevPos : Fin t → ℕ) :
    stepCar T tours cap hcap a prevPos =
      stepCarAux T tours cap hcap a (stepFuel T tours a)
        (Fin.snoc (α := fun _ ↦ ℕ) prevPos 0) (Fin.last t) := by
  rfl

/-! ### Core Invariants and Inductive Specifications -/

/-- Garage `h` is full and every parked car (other than active `act`) has walk level `≤ L`. -/
def FullAtMostActive (cap : Fin m → ℕ) {n : ℕ} (a : Fin n → Fin m) (pos : Fin n → ℕ)
    (act : Fin n) (h : Fin m) (L : ℕ) : Prop :=
  (parkedIn T tours a pos act h).card = cap h ∧
  ∀ w ∈ parkedIn T tours a pos act h, carLvl T tours a pos w ≤ L

/-- Garage `h` is full and every parked car (among all `n` cars) has walk level `≤ L`. -/
def FullAtMostDone (cap : Fin m → ℕ) {n : ℕ} (a : Fin n → Fin m) (pos : Fin n → ℕ)
    (h : Fin m) (L : ℕ) : Prop :=
  assignedCount (carGar T tours a pos) h = cap h ∧
  ∀ w : Fin n, carGar T tours a pos w = h → carLvl T tours a pos w ≤ L

lemma fullAtMostDone_iff (cap : Fin m → ℕ) {n : ℕ} (a : Fin n → Fin m) (pos : Fin n → ℕ)
    (h : Fin m) (L : ℕ) :
    FullAtMostDone T tours cap a pos h L ↔
      assignedCount (carGar T tours a pos) h = cap h ∧
      ∀ w : Fin n, carGar T tours a pos w = h → carLvl T tours a pos w ≤ L := by
  rfl

/-- Micro-step invariant while car `act` is active. -/
structure InvActive (cap : Fin m → ℕ) {n : ℕ} (a : Fin n → Fin m) (pos : Fin n → ℕ)
    (act : Fin n) : Prop where
  /-- Every car is at a valid index along its route. -/
  pos_lt : ∀ u : Fin n, pos u < (carRoute T tours (a u)).length
  /-- Parked cars respect all garage capacities. -/
  cap_le : ∀ h : Fin m, (parkedIn T tours a pos act h).card ≤ cap h
  /-- Every earlier visited `(j, h)` on any car's route is permanently full at level `≤ j`. -/
  visited_full : ∀ (u : Fin n) (q : ℕ) (hq : q < pos u),
    let step := (carRoute T tours (a u))[q]'(lt_trans hq (pos_lt u))
    FullAtMostActive T tours cap a pos act step.2 step.1

/-- Between-arrival invariant when all `n` arrived cars are parked. -/
structure InvDone (cap : Fin m → ℕ) {n : ℕ} (a : Fin n → Fin m) (pos : Fin n → ℕ) : Prop where
  /-- Every car is at a valid index along its route. -/
  pos_lt : ∀ u : Fin n, pos u < (carRoute T tours (a u)).length
  /-- All parked cars respect garage capacities. -/
  cap_le : IsCapFeasible cap (carGar T tours a pos)
  /-- Every earlier visited `(j, h)` on any car's route is permanently full at level `≤ j`. -/
  visited_full : ∀ (u : Fin n) (q : ℕ) (hq : q < pos u),
    let step := (carRoute T tours (a u))[q]'(lt_trans hq (pos_lt u))
    FullAtMostDone T tours cap a pos step.2 step.1

/-- Combinatorial specification of `stepCarAux` (universe-free). -/
structure StepCarSpec (cap : Fin m → ℕ) {t : ℕ} (a : Fin (t + 1) → Fin m)
    (pos : Fin (t + 1) → ℕ) (act : Fin (t + 1)) (res : StepCarOut t m) : Prop where
  /-- Final positions satisfy `InvDone`. -/
  invDone : InvDone T tours cap a res.pos
  /-- Every car's route index is non-decreasing. -/
  pos_mono : ∀ u : Fin (t + 1), pos u ≤ res.pos u
  /-- The newly filled garage `res.parkedGar` was strictly below capacity before this step. -/
  parkedGar_unfull : (parkedIn T tours a pos act res.parkedGar).card < cap res.parkedGar
  /-- `res.parkedGar` gains exactly `+1` parked car. -/
  parkedGar_inc : assignedCount (carGar T tours a res.pos) res.parkedGar =
    (parkedIn T tours a pos act res.parkedGar).card + 1
  /-- Every other garage keeps the exact same occupancy. -/
  other_unchanged : ∀ g : Fin m, g ≠ res.parkedGar →
    assignedCount (carGar T tours a res.pos) g = (parkedIn T tours a pos act g).card

/-- Metric-space specification of `stepCarAux` for an embedding `cfg : GarageConfig X m`. -/
structure StepCarMetricSpec {X : Type u} [MetricSpace X] (cfg : GarageConfig X m)
    {t : ℕ} (a : Fin (t + 1) → Fin m)
    (pos : Fin (t + 1) → ℕ) (act : Fin (t + 1)) (res : StepCarOut t m) : Prop where
  /-- Applying `res.moves` leaves every car at its `res.pos` garage. -/
  apply_loc : ∀ (loc : Fin (t + 1) → X),
    (∀ u, loc u = cfg.garage (carGar T tours a pos u)) →
    (applyMoves cfg loc res.moves).1 = (fun u ↦ cfg.garage (carGar T tours a res.pos u))
  /-- Ejection-chain triangle inequality (`main.tex`, Theorem 7 / `thm:otp_main`). -/
  apply_triangle : ∀ (loc : Fin (t + 1) → X),
    (∀ u, loc u = cfg.garage (carGar T tours a pos u)) →
    dist (cfg.garage (carGar T tours a pos act)) (cfg.garage res.parkedGar) ≤
      (applyMoves cfg loc res.moves).2
  /-- Move cost dominated by `δ` times the total route prefix-cost increment. -/
  apply_cost_le : ∀ (loc : Fin (t + 1) → X),
    (∀ u, loc u = cfg.garage (carGar T tours a pos u)) →
    ∀ δ : ℝ, 0 ≤ δ →
      (∀ u v : Fin m, T.graph.Adj u v →
        dist (cfg.garage u) (cfg.garage v) ≤ δ * T.edgeWeight s(u, v)) →
      (applyMoves cfg loc res.moves).2 ≤
        δ * ∑ u : Fin (t + 1),
          (routePrefixCost T tours (a u) (res.pos u) - routePrefixCost T tours (a u) (pos u))
  /-- Exact move cost equality when `cfg` embeds `T`'s tree metric isometrically. -/
  apply_cost_tree_eq : ∀ (loc : Fin (t + 1) → X),
    (∀ u, loc u = cfg.garage (carGar T tours a pos u)) →
    (∀ u v : Fin m, dist (cfg.garage u) (cfg.garage v) = T.toWeightedTree.treeDist u v) →
    (applyMoves cfg loc res.moves).2 =
      ∑ u : Fin (t + 1),
        (routePrefixCost T tours (a u) (res.pos u) - routePrefixCost T tours (a u) (pos u))

private lemma sum_card_parkedIn {n : ℕ} (a : Fin n → Fin m) (pos : Fin n → ℕ) (act : Fin n) :
    ∑ h : Fin m, (parkedIn T tours a pos act h).card = n - 1 := by
  simp only [parkedIn]
  rw [← Finset.card_biUnion]
  · have huniv : Finset.univ.biUnion (fun h : Fin m ↦
        Finset.univ.filter (fun u : Fin n ↦ u ≠ act ∧ carGar T tours a pos u = h)) =
        Finset.univ.erase act := by
      ext u
      simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and,
        Finset.mem_erase, and_true]
      constructor
      · rintro ⟨_, hne, _⟩; exact hne
      · intro hne; exact ⟨carGar T tours a pos u, hne, rfl⟩
    rw [huniv, Finset.card_erase_of_mem (Finset.mem_univ act), Finset.card_univ, Fintype.card_fin]
  · intro h₁ _ h₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro u hu₁ hu₂
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu₁ hu₂
    exact hne (hu₁.2.symm.trans hu₂.2)

private lemma pos_succ_lt_of_visited_full {cap : Fin m → ℕ} {t : ℕ} (ht : t < ∑ g : Fin m, cap g)
    {a : Fin (t + 1) → Fin m} {pos : Fin (t + 1) → ℕ} {w : Fin (t + 1)}
    (hpos_lt : pos w < (carRoute T tours (a w)).length)
    (hfull : ∀ (q : ℕ) (hq : q < pos w + 1),
      (parkedIn T tours a (Function.update pos w (pos w + 1)) w
        ((carRoute T tours (a w))[q]'(lt_of_lt_of_le hq hpos_lt)).2).card =
      cap ((carRoute T tours (a w))[q]'(lt_of_lt_of_le hq hpos_lt)).2) :
    pos w + 1 < (carRoute T tours (a w)).length := by
  by_contra hge
  have heq : pos w + 1 = (carRoute T tours (a w)).length := by omega
  have hall : ∀ h : Fin m,
      (parkedIn T tours a (Function.update pos w (pos w + 1)) w h).card = cap h := by
    intro h
    obtain ⟨q, hq, hstep⟩ := carRoute_visits_all T tours (a w) h
    have hq' : q < pos w + 1 := heq ▸ hq
    have hcard := hfull q hq'
    simpa [hstep] using hcard
  have hsum := sum_card_parkedIn T tours a (Function.update pos w (pos w + 1)) w
  simp_rw [hall] at hsum
  omega

private lemma stepCarSpec_lift_advance {cap : Fin m → ℕ} {t : ℕ} {a : Fin (t + 1) → Fin m}
    {pos : Fin (t + 1) → ℕ} {act w : Fin (t + 1)} {res : StepCarOut t m}
    (hcard_eq : ∀ g : Fin m,
      (parkedIn T tours a (Function.update pos w (pos w + 1)) w g).card =
        (parkedIn T tours a pos act g).card)
    (hspec : StepCarSpec T tours cap a (Function.update pos w (pos w + 1)) w res) :
    let pos' := Function.update pos w (pos w + 1)
    let nextGar := carGar T tours a pos' w
    StepCarSpec T tours cap a pos act ⟨res.pos, (w, nextGar) :: res.moves, res.parkedGar⟩ := by
  intro pos' nextGar
  refine
    { invDone := hspec.invDone
      pos_mono := fun u ↦ by
        by_cases huw : u = w
        · rw [huw]
          exact le_trans (Nat.le_succ _) (by simpa [pos'] using hspec.pos_mono w)
        · have hne : pos' u = pos u := Function.update_of_ne huw _ _
          rw [← hne]
          exact hspec.pos_mono u
      parkedGar_unfull := by rw [← hcard_eq]; exact hspec.parkedGar_unfull
      parkedGar_inc := by rw [← hcard_eq]; exact hspec.parkedGar_inc
      other_unchanged := fun g hg ↦ by rw [← hcard_eq]; exact hspec.other_unchanged g hg }

private lemma stepCarMetricSpec_lift_advance {X : Type u} [MetricSpace X] (cfg : GarageConfig X m)
    {t : ℕ} {a : Fin (t + 1) → Fin m} {pos : Fin (t + 1) → ℕ} {act w : Fin (t + 1)}
    {res : StepCarOut t m}
    (hw_gar : carGar T tours a pos w = carGar T tours a pos act)
    (hw_lt : pos w + 1 < (carRoute T tours (a w)).length)
    (hspec : StepCarMetricSpec T tours cfg a (Function.update pos w (pos w + 1)) w res) :
    let pos' := Function.update pos w (pos w + 1)
    let nextGar := carGar T tours a pos' w
    StepCarMetricSpec T tours cfg a pos act
      ⟨res.pos, (w, nextGar) :: res.moves, res.parkedGar⟩ := by
  intro pos' nextGar
  have hpos'_ne : ∀ x : Fin (t + 1), x ≠ w → pos' x = pos x := fun x hx ↦
    Function.update_of_ne hx _ _
  have hgar'_ne : ∀ x : Fin (t + 1), x ≠ w →
      carGar T tours a pos' x = carGar T tours a pos x := fun x hx ↦ by
    simp [carGar, carEntry, hpos'_ne x hx]
  have hpos_w_lt : pos w < (carRoute T tours (a w)).length := by omega
  have hgar_w0 : carGar T tours a pos w = ((carRoute T tours (a w))[pos w]'hpos_w_lt).2 := by
    simp [carGar, carEntry_of_lt T tours a pos w hpos_w_lt]
  have hgar_w1 : nextGar = ((carRoute T tours (a w))[pos w + 1]'hw_lt).2 := by
    have hlt' : pos' w < (carRoute T tours (a w)).length := by simpa [pos'] using hw_lt
    have hent := carEntry_of_lt T tours a pos' w hlt'
    have hidx : pos' w = pos w + 1 := Function.update_self w _ _
    simp only [nextGar, carGar, hent, hidx]
  have hdelta_sum :
      ∑ x : Fin (t + 1),
        (routePrefixCost T tours (a x) (res.pos x) - routePrefixCost T tours (a x) (pos x)) =
      routeStepCost T tours (a w) (pos w) +
      ∑ x : Fin (t + 1),
        (routePrefixCost T tours (a x) (res.pos x) - routePrefixCost T tours (a x) (pos' x)) := by
    have hterm : ∀ x : Fin (t + 1),
        routePrefixCost T tours (a x) (res.pos x) - routePrefixCost T tours (a x) (pos x) =
        (if x = w then routeStepCost T tours (a w) (pos w) else 0) +
        (routePrefixCost T tours (a x) (res.pos x) - routePrefixCost T tours (a x) (pos' x)) := by
      intro x
      by_cases hxw : x = w
      · rw [hxw]
        simp only [ite_true, pos', Function.update_self, routePrefixCost_succ]
        ring
      · simp only [hxw, ite_false, zero_add, hpos'_ne x hxw]
    simp_rw [hterm]
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ w]
    simp
  have mk_loc' : ∀ (loc : Fin (t + 1) → X),
      (∀ x, loc x = cfg.garage (carGar T tours a pos x)) →
      ∀ x, Function.update loc w (cfg.garage nextGar) x = cfg.garage (carGar T tours a pos' x) := by
    intro loc hloc x
    by_cases hxw : x = w
    · rw [hxw]; simp [nextGar]
    · rw [Function.update_of_ne hxw, hloc x, hgar'_ne x hxw]
  refine
    { apply_loc := fun loc hloc ↦ by
        rw [applyMoves_cons]
        exact hspec.apply_loc _ (mk_loc' loc hloc)
      apply_triangle := fun loc hloc ↦ by
        rw [applyMoves_cons, hloc w, hw_gar]
        have htri := hspec.apply_triangle _ (mk_loc' loc hloc)
        dsimp only
        calc
          dist (cfg.garage (carGar T tours a pos act)) (cfg.garage res.parkedGar)
              ≤ dist (cfg.garage (carGar T tours a pos act)) (cfg.garage nextGar) +
                dist (cfg.garage nextGar) (cfg.garage res.parkedGar) := dist_triangle _ _ _
          _ ≤ dist (cfg.garage (carGar T tours a pos act)) (cfg.garage nextGar) +
                (applyMoves cfg (Function.update loc w (cfg.garage nextGar)) res.moves).2 := by
            gcongr
      apply_cost_le := fun loc hloc δ hδ hadj ↦ by
        rw [applyMoves_cons, hloc w]
        have hstep_le : dist (cfg.garage (carGar T tours a pos w)) (cfg.garage nextGar) ≤
            δ * routeStepCost T tours (a w) (pos w) := by
          rw [routeStepCost_of_lt T tours (a w) hw_lt, hgar_w0, hgar_w1]
          rcases carRoute_step_eq_or_adj T tours (a w) hw_lt with heq | hadj'
          · rw [heq, dist_self, T.toWeightedTree.treeDist_self, mul_zero]
          · rw [T.toWeightedTree.treeDist_adj hadj']
            exact hadj _ _ hadj'
        have hrest_le := hspec.apply_cost_le _ (mk_loc' loc hloc) δ hδ hadj
        rw [hdelta_sum, mul_add]
        dsimp only
        linarith
      apply_cost_tree_eq := fun loc hloc htree_eq ↦ by
        rw [applyMoves_cons, hloc w]
        have hstep_eq : dist (cfg.garage (carGar T tours a pos w)) (cfg.garage nextGar) =
            routeStepCost T tours (a w) (pos w) := by
          rw [routeStepCost_of_lt T tours (a w) hw_lt, hgar_w0, hgar_w1, htree_eq]
        have hrest_eq := hspec.apply_cost_tree_eq _ (mk_loc' loc hloc) htree_eq
        dsimp only
        rw [hdelta_sum, hstep_eq, hrest_eq] }

private lemma fuel_drop_update {t : ℕ} {a : Fin (t + 1) → Fin m} {pos : Fin (t + 1) → ℕ}
    {w : Fin (t + 1)} {fuel' : ℕ}
    (hw : pos w < (carRoute T tours (a w)).length)
    (hfuel : ∑ x : Fin (t + 1), ((carRoute T tours (a x)).length - pos x) ≤ fuel' + 1) :
    ∑ x : Fin (t + 1),
      ((carRoute T tours (a x)).length - Function.update pos w (pos w + 1) x) ≤ fuel' := by
  let pos' := Function.update pos w (pos w + 1)
  have hsplit1 := Finset.add_sum_erase Finset.univ
    (fun x : Fin (t + 1) ↦ (carRoute T tours (a x)).length - pos' x) (Finset.mem_univ w)
  have hsplit2 := Finset.add_sum_erase Finset.univ
    (fun x : Fin (t + 1) ↦ (carRoute T tours (a x)).length - pos x) (Finset.mem_univ w)
  have hrest :
      ∑ x ∈ Finset.univ.erase w, ((carRoute T tours (a x)).length - pos' x) =
      ∑ x ∈ Finset.univ.erase w, ((carRoute T tours (a x)).length - pos x) := by
    apply Finset.sum_congr rfl
    intro x hx
    simp only [pos', Function.update_of_ne (Finset.mem_erase.mp hx).1]
  have hw_eq : pos' w = pos w + 1 := Function.update_self w _ _
  have hw_sub : (carRoute T tours (a w)).length - pos' w + 1 =
      (carRoute T tours (a w)).length - pos w := by
    rw [hw_eq]; omega
  change ∑ x : Fin (t + 1), ((carRoute T tours (a x)).length - pos' x) ≤ fuel'
  omega

/-- Combined inductive specification of `stepCarAux` for a given metric embedding `cfg`. -/
theorem stepCarAux_spec_with_metric {X : Type u} [MetricSpace X] (cfg : GarageConfig X m)
    {t : ℕ} (ht : t < ∑ g : Fin m, cfg.cap g) (a : Fin (t + 1) → Fin m) :
    ∀ (fuel : ℕ) (pos : Fin (t + 1) → ℕ) (act : Fin (t + 1)),
      InvActive T tours cfg.cap a pos act →
      ∑ x : Fin (t + 1), ((carRoute T tours (a x)).length - pos x) ≤ fuel →
      StepCarSpec T tours cfg.cap a pos act
        (stepCarAux T tours cfg.cap cfg.cap_pos a fuel pos act) ∧
      StepCarMetricSpec T tours cfg a pos act
        (stepCarAux T tours cfg.cap cfg.cap_pos a fuel pos act) := by
  intro fuel
  induction fuel with
  | zero =>
    intro pos act hinv hfuel
    have hpos_act : pos act < (carRoute T tours (a act)).length := hinv.pos_lt act
    have hgt : 0 < ∑ x : Fin (t + 1), ((carRoute T tours (a x)).length - pos x) :=
      lt_of_lt_of_le (Nat.sub_pos_of_lt hpos_act)
        (Finset.single_le_sum
          (f := fun x : Fin (t + 1) ↦ (carRoute T tours (a x)).length - pos x)
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ act))
    omega
  | succ fuel' ih =>
    intro pos act hinv hfuel
    let h := carGar T tours a pos act
    let j := carLvl T tours a pos act
    let P := parkedIn T tours a pos act h
    by_cases hlt : P.card < cfg.cap h
    · -- Case 1: Garage `h` is unfull; `act` parks immediately
      rw [stepCarAux_of_lt T tours cfg.cap cfg.cap_pos a (fuel' + 1) pos act hlt]
      have hcount_eq : ∀ g : Fin m,
          assignedCount (carGar T tours a pos) g =
            (parkedIn T tours a pos act g).card + if g = h then 1 else 0 := by
        intro g
        rw [assignedCount_eq_card_filter]
        simp only [parkedIn]
        have hpart : Finset.univ.filter (fun x : Fin (t + 1) ↦ carGar T tours a pos x = g) =
            Finset.univ.filter (fun x : Fin (t + 1) ↦ x ≠ act ∧ carGar T tours a pos x = g) ∪
            (if g = h then {act} else ∅) := by
          ext x
          by_cases hx : x = act
          · rw [hx]
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
              ne_eq, not_true_eq_false, false_and, false_or]
            split_ifs with hgh
            · rw [hgh]; simp [h]
            · simp [h, Ne.symm hgh]
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
            split_ifs <;> simp [hx]
        rw [hpart, Finset.card_union_of_disjoint]
        · split_ifs <;> simp
        · rw [Finset.disjoint_right]
          intro x hx
          split_ifs at hx with hgh
          · simp only [Finset.mem_singleton] at hx
            rw [hx]
            simp
          · simp at hx
      have hinv_done : InvDone T tours cfg.cap a pos := by
        refine ⟨hinv.pos_lt, (isCapFeasible_iff cfg.cap _).mpr fun g ↦ ?_, fun x q hq ↦ ?_⟩
        · rw [hcount_eq g]
          split_ifs with hgh
          · rw [hgh]; exact Nat.succ_le_of_lt hlt
          · simpa using hinv.cap_le g
        · have hfa := hinv.visited_full x q hq
          dsimp only at hfa ⊢
          have hne : ((carRoute T tours (a x))[q]'(lt_trans hq (hinv.pos_lt x))).2 ≠ h := by
            intro heq
            have hcard_eq : P.card = cfg.cap h := by simpa [P, heq] using hfa.1
            omega
          refine ⟨by rw [hcount_eq, ite_eq_right (fun hc ↦ absurd hc hne), add_zero]; exact hfa.1,
            ?_⟩
          intro w hw
          have hw_ne : w ≠ act := by
            intro hwa
            rw [hwa] at hw
            exact hne hw.symm
          exact hfa.2 w ((mem_parkedIn T tours a pos act _ w).mpr ⟨hw_ne, hw⟩)
      refine ⟨
        { invDone := hinv_done
          pos_mono := fun _ ↦ le_rfl
          parkedGar_unfull := hlt
          parkedGar_inc := by simpa using hcount_eq h
          other_unchanged := fun g hg ↦ by
            rw [hcount_eq g, ite_eq_right (fun hc ↦ absurd hc hg), add_zero] },
        { apply_loc := fun loc hloc ↦ by rw [applyMoves_nil]; funext x; exact hloc x
          apply_triangle := fun _ _ ↦ by rw [applyMoves_nil]; simp
          apply_cost_le := fun _ _ _ _ _ ↦ by rw [applyMoves_nil]; simp
          apply_cost_tree_eq := fun _ _ _ ↦ by rw [applyMoves_nil]; simp }⟩
    · -- Case 2: Garage `h` is full; compare `j` against max level `b` parked in `h`
      have hP : P.Nonempty :=
        Finset.card_pos.mp (lt_of_lt_of_le (cfg.cap_pos h) (Nat.le_of_not_lt hlt))
      have hP_card : P.card = cfg.cap h := le_antisymm (hinv.cap_le h) (Nat.le_of_not_lt hlt)
      let v := maxLevelCar (carLvl T tours a pos) P hP
      let b := carLvl T tours a pos v
      have hv_mem : v ∈ P := maxLevelCar_mem _ P hP
      have hv_ne : v ≠ act := ((mem_parkedIn T tours a pos act h v).mp hv_mem).1
      have hv_gar : carGar T tours a pos v = h := ((mem_parkedIn T tours a pos act h v).mp hv_mem).2
      have hmax_b : ∀ w ∈ P, carLvl T tours a pos w ≤ b := fun _ hw ↦
        le_lvl_maxLevelCar _ P hP hw
      by_cases hjb : j < b
      · -- Subcase 2a: `j < b` — `act` parks at `h`, ejects `v`, and `v` advances
        let pos' := Function.update pos v (pos v + 1)
        have hpos'_ne : ∀ x : Fin (t + 1), x ≠ v → pos' x = pos x := fun x hx ↦
          Function.update_of_ne hx _ _
        have hgar'_ne : ∀ x : Fin (t + 1), x ≠ v →
            carGar T tours a pos' x = carGar T tours a pos x := fun x hx ↦ by
          simp [carGar, carEntry, hpos'_ne x hx]
        have hlvl'_ne : ∀ x : Fin (t + 1), x ≠ v →
            carLvl T tours a pos' x = carLvl T tours a pos x := fun x hx ↦ by
          simp [carLvl, carEntry, hpos'_ne x hx]
        have hparked_ne : ∀ g : Fin m, g ≠ h →
            parkedIn T tours a pos' v g = parkedIn T tours a pos act g := by
          intro g hgh
          ext x
          simp only [mem_parkedIn]
          by_cases hxv : x = v
          · rw [hxv]; simp [hv_gar, Ne.symm hgh]
          · by_cases hxa : x = act
            · rw [hxa]; simp [h, hgar'_ne act hv_ne.symm, Ne.symm hgh]
            · simp [hxv, hxa, hgar'_ne x hxv]
        have hparked_h : parkedIn T tours a pos' v h = insert act (P.erase v) := by
          ext x
          simp only [mem_parkedIn, P, Finset.mem_insert, Finset.mem_erase]
          by_cases hxa : x = act
          · rw [hxa]; simp [hv_ne.symm, hgar'_ne act hv_ne.symm, h]
          · by_cases hxv : x = v
            · rw [hxv]; simp [hv_ne]
            · simp [hxa, hxv, hgar'_ne x hxv]
        have hcard_eq : ∀ g : Fin m,
            (parkedIn T tours a pos' v g).card = (parkedIn T tours a pos act g).card := by
          intro g
          by_cases hgh : g = h
          · rw [hgh, hparked_h, Finset.card_insert_of_notMem (by simp [P, mem_parkedIn]),
              Finset.card_erase_of_mem hv_mem]
            have : 0 < P.card := Finset.card_pos.mpr hP
            change P.card - 1 + 1 = P.card
            omega
          · rw [hparked_ne g hgh]
        have hfull_pres : ∀ (g : Fin m) (L : ℕ),
            FullAtMostActive T tours cfg.cap a pos act g L →
            FullAtMostActive T tours cfg.cap a pos' v g L := by
          intro g L ⟨hcg, hlg⟩
          refine ⟨by rw [hcard_eq g]; exact hcg, ?_⟩
          intro w hw
          by_cases hgh : g = h
          · rw [hgh, hparked_h, Finset.mem_insert, Finset.mem_erase] at hw
            rcases hw with hwa | ⟨hwv, hwP⟩
            · rw [hwa, hlvl'_ne act hv_ne.symm]
              have hbL : b ≤ L := hlg v (hgh ▸ hv_mem)
              change j ≤ L
              omega
            · rw [hlvl'_ne w hwv]
              exact hlg w (hgh ▸ hwP)
          · rw [hparked_ne g hgh] at hw
            have hwv : w ≠ v := by
              intro hEq; rw [hEq] at hw
              exact hgh (((mem_parkedIn T tours a pos act g v).mp hw).2.symm.trans hv_gar)
            rw [hlvl'_ne w hwv]
            exact hlg w hw
        have hfull_new : FullAtMostActive T tours cfg.cap a pos' v h b := by
          refine ⟨by rw [hcard_eq h]; exact hP_card, ?_⟩
          intro w hw
          rw [hparked_h, Finset.mem_insert, Finset.mem_erase] at hw
          rcases hw with hwa | ⟨hwv, hwP⟩
          · rw [hwa, hlvl'_ne act hv_ne.symm]
            change j ≤ b
            omega
          · rw [hlvl'_ne w hwv]
            exact hmax_b w hwP
        have hpos_v_lt : pos v + 1 < (carRoute T tours (a v)).length := by
          apply pos_succ_lt_of_visited_full T tours ht (hinv.pos_lt v)
          intro q hq
          by_cases hql : q < pos v
          · exact (hfull_pres _ _ (hinv.visited_full v q hql)).1
          · have hqeq : q = pos v := by omega
            subst hqeq
            have hent := carEntry_of_lt T tours a pos v (hinv.pos_lt v)
            have hgar_eq : ((carRoute T tours (a v))[pos v]'(hinv.pos_lt v)).2 = h := by
              simpa [carGar, hent] using hv_gar
            rw [hgar_eq]
            exact hfull_new.1
        have hinv' : InvActive T tours cfg.cap a pos' v := by
          refine ⟨fun x ↦ ?_, fun g ↦ by rw [hcard_eq g]; exact hinv.cap_le g, fun x q hq ↦ ?_⟩
          · by_cases hxv : x = v
            · rw [hxv]; simpa [pos'] using hpos_v_lt
            · rw [hpos'_ne x hxv]; exact hinv.pos_lt x
          · by_cases hxv : x = v
            · subst hxv
              have hq' : q < pos v + 1 := by simpa [pos'] using hq
              by_cases hql : q < pos v
              · exact hfull_pres _ _ (hinv.visited_full v q hql)
              · have hqeq : q = pos v := by omega
                subst hqeq
                have hent := carEntry_of_lt T tours a pos v (hinv.pos_lt v)
                have hgar_eq : ((carRoute T tours (a v))[pos v]'(hinv.pos_lt v)).2 = h := by
                  simpa [carGar, hent] using hv_gar
                have hlvl_eq : ((carRoute T tours (a v))[pos v]'(hinv.pos_lt v)).1 = b := by
                  simp [b, carLvl, hent]
                dsimp only
                rw [hgar_eq, hlvl_eq]
                exact hfull_new
            · have hq' : q < pos x := by simpa [pos', hxv] using hq
              exact hfull_pres _ _ (hinv.visited_full x q hq')
        obtain ⟨hspec', hmet'⟩ := ih pos' v hinv' (fuel_drop_update T tours (hinv.pos_lt v) hfuel)
        rw [stepCarAux_succ_eject T tours cfg.cap cfg.cap_pos a fuel' pos act hlt hP hjb]
        exact ⟨stepCarSpec_lift_advance T tours hcard_eq hspec',
          stepCarMetricSpec_lift_advance T tours cfg hv_gar hpos_v_lt hmet'⟩
      · -- Subcase 2b: `b ≤ j` — `act` continues and advances
        let pos' := Function.update pos act (pos act + 1)
        have hpos'_ne : ∀ x : Fin (t + 1), x ≠ act → pos' x = pos x := fun x hx ↦
          Function.update_of_ne hx _ _
        have hgar'_ne : ∀ x : Fin (t + 1), x ≠ act →
            carGar T tours a pos' x = carGar T tours a pos x := fun x hx ↦ by
          simp [carGar, carEntry, hpos'_ne x hx]
        have hlvl'_ne : ∀ x : Fin (t + 1), x ≠ act →
            carLvl T tours a pos' x = carLvl T tours a pos x := fun x hx ↦ by
          simp [carLvl, carEntry, hpos'_ne x hx]
        have hparked_eq : ∀ g : Fin m,
            parkedIn T tours a pos' act g = parkedIn T tours a pos act g := by
          intro g
          ext x
          simp only [mem_parkedIn]
          by_cases hxa : x = act
          · rw [hxa]; simp
          · simp [hxa, hgar'_ne x hxa]
        have hcard_eq : ∀ g : Fin m,
            (parkedIn T tours a pos' act g).card = (parkedIn T tours a pos act g).card := fun g ↦
          congrArg Finset.card (hparked_eq g)
        have hfull_pres : ∀ (g : Fin m) (L : ℕ),
            FullAtMostActive T tours cfg.cap a pos act g L →
            FullAtMostActive T tours cfg.cap a pos' act g L := by
          intro g L ⟨hcg, hlg⟩
          refine ⟨by rw [hparked_eq g]; exact hcg, ?_⟩
          intro w hw
          rw [hparked_eq g] at hw
          rw [hlvl'_ne w ((mem_parkedIn T tours a pos act g w).mp hw).1]
          exact hlg w hw
        have hfull_new : FullAtMostActive T tours cfg.cap a pos' act h j := by
          refine ⟨by rw [hparked_eq h]; exact hP_card, ?_⟩
          intro w hw
          rw [hparked_eq h] at hw
          rw [hlvl'_ne w ((mem_parkedIn T tours a pos act h w).mp hw).1]
          exact le_trans (hmax_b w hw) (Nat.le_of_not_lt hjb)
        have hpos_act_lt : pos act + 1 < (carRoute T tours (a act)).length := by
          apply pos_succ_lt_of_visited_full T tours ht (hinv.pos_lt act)
          intro q hq
          by_cases hql : q < pos act
          · exact (hfull_pres _ _ (hinv.visited_full act q hql)).1
          · have hqeq : q = pos act := by omega
            subst hqeq
            have hent := carEntry_of_lt T tours a pos act (hinv.pos_lt act)
            have hgar_eq : ((carRoute T tours (a act))[pos act]'(hinv.pos_lt act)).2 = h := by
              simp [h, carGar, hent]
            rw [hgar_eq]
            exact hfull_new.1
        have hinv' : InvActive T tours cfg.cap a pos' act := by
          refine ⟨fun x ↦ ?_, fun g ↦ by rw [hparked_eq g]; exact hinv.cap_le g, fun x q hq ↦ ?_⟩
          · by_cases hxa : x = act
            · rw [hxa]; simpa [pos'] using hpos_act_lt
            · rw [hpos'_ne x hxa]; exact hinv.pos_lt x
          · by_cases hxa : x = act
            · have hq' : q < pos act + 1 := by
                have := hq
                rw [hxa] at this
                simpa [pos'] using this
              by_cases hql : q < pos act
              · have hstep_eq :
                    (carRoute T tours (a x))[q]'(lt_trans hq (by
                      rw [hxa]; simpa [pos'] using hpos_act_lt)) =
                    (carRoute T tours (a act))[q]'(lt_trans hql (hinv.pos_lt act)) := by
                  cases hxa; rfl
                dsimp only
                rw [hstep_eq]
                exact hfull_pres _ _ (hinv.visited_full act q hql)
              · have hqeq : q = pos act := by omega
                have hstep_eq :
                    (carRoute T tours (a x))[q]'(lt_trans hq (by
                      rw [hxa]; simpa [pos'] using hpos_act_lt)) =
                    (carRoute T tours (a act))[pos act]'(hinv.pos_lt act) := by
                  cases hxa; cases hqeq; rfl
                have hent := carEntry_of_lt T tours a pos act (hinv.pos_lt act)
                have hgar_eq : ((carRoute T tours (a act))[pos act]'(hinv.pos_lt act)).2 = h := by
                  rw [← hent]; rfl
                have hlvl_eq : ((carRoute T tours (a act))[pos act]'(hinv.pos_lt act)).1 = j := by
                  rw [← hent]; rfl
                dsimp only
                rw [hstep_eq, hgar_eq, hlvl_eq]
                exact hfull_new
            · have hq' : q < pos x := by simpa [pos', hxa] using hq
              exact hfull_pres _ _ (hinv.visited_full x q hq')
        obtain ⟨hspec', hmet'⟩ :=
          ih pos' act hinv' (fuel_drop_update T tours (hinv.pos_lt act) hfuel)
        rw [stepCarAux_succ_cont T tours cfg.cap cfg.cap_pos a fuel' pos act hlt hP hjb]
        exact ⟨stepCarSpec_lift_advance T tours hcard_eq hspec',
          stepCarMetricSpec_lift_advance T tours cfg rfl hpos_act_lt hmet'⟩

/-- Pure combinatorial specification of `stepCarAux` (independent of any ambient metric space). -/
theorem stepCarAux_spec (cap : Fin m → ℕ) (hcap : ∀ i, 0 < cap i) {t : ℕ}
    (ht : t < ∑ g : Fin m, cap g) (a : Fin (t + 1) → Fin m)
    (fuel : ℕ) (pos : Fin (t + 1) → ℕ) (act : Fin (t + 1))
    (hinv : InvActive T tours cap a pos act)
    (hfuel : ∑ x : Fin (t + 1), ((carRoute T tours (a x)).length - pos x) ≤ fuel) :
    StepCarSpec T tours cap a pos act (stepCarAux T tours cap hcap a fuel pos act) := by
  let hpos : ∀ e ∈ T.toWeightedTree.graph.edgeSet, 0 < T.toWeightedTree.weight e :=
    fun e _ ↦ T.edgeWeight_pos e
  let cfg : GarageConfig (TreeMetricPoint T.toWeightedTree hpos) m := ⟨fun i ↦ ⟨i⟩, cap, hcap⟩
  exact (stepCarAux_spec_with_metric T tours cfg ht a fuel pos act hinv hfuel).1

/-- Extending an `InvDone` state on `t` cars by a new arriving car at index `0` satisfies
`InvActive`. -/
lemma invDone_to_invActive (cap : Fin m → ℕ) {t : ℕ} (a : Fin (t + 1) → Fin m)
    (prevPos : Fin t → ℕ)
    (hdone : InvDone T tours cap (fun x : Fin t ↦ a (Fin.castSucc x)) prevPos) :
    InvActive T tours cap a (Fin.snoc (α := fun _ ↦ ℕ) prevPos 0) (Fin.last t) := by
  let pos0 : Fin (t + 1) → ℕ := Fin.snoc (α := fun _ ↦ ℕ) prevPos 0
  have hparked_card : ∀ g : Fin m,
      (parkedIn T tours a pos0 (Fin.last t) g).card =
        assignedCount (carGar T tours (fun x : Fin t ↦ a (Fin.castSucc x)) prevPos) g := by
    intro g
    rw [assignedCount_eq_card_filter]
    refine Finset.card_bij (fun x hx ↦ ⟨x.val, by
        have hne : x ≠ Fin.last t := ((mem_parkedIn T tours a pos0 (Fin.last t) g x).mp hx).1
        have : x.val ≠ t := fun h ↦ hne (Fin.ext h)
        omega⟩) ?_ ?_ ?_
    · intro x hx
      have hmem := (mem_parkedIn T tours a pos0 (Fin.last t) g x).mp hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      let x' : Fin t := ⟨x.val, by
        have : x.val ≠ t := fun h ↦ hmem.1 (Fin.ext h)
        omega⟩
      have hcast : Fin.castSucc x' = x := by ext; rfl
      have h2 : carGar T tours a pos0 (Fin.castSucc x') = g := by rw [hcast]; exact hmem.2
      have hpos_x' : pos0 (Fin.castSucc x') = prevPos x' := by simp [pos0]
      change carGar T tours (fun z : Fin t ↦ a (Fin.castSucc z)) prevPos x' = g
      simpa [carGar, carEntry, hpos_x'] using h2
    · intro x₁ _ x₂ _ h
      exact Fin.ext (by simpa using congrArg Fin.val h)
    · intro s hs
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
      refine ⟨Fin.castSucc s, (mem_parkedIn T tours a pos0 (Fin.last t) g _).mpr ?_, by ext; rfl⟩
      exact ⟨Fin.castSucc_ne_last s, by simpa [carGar, carEntry, pos0] using hs⟩
  have hpos_lt : ∀ x : Fin (t + 1), pos0 x < (carRoute T tours (a x)).length := by
    intro x
    refine Fin.lastCases ?_ ?_ x
    · simpa [pos0] using carRoute_length_pos T tours (a (Fin.last t))
    · intro s; simpa [pos0] using hdone.pos_lt s
  refine ⟨hpos_lt, fun g ↦ by
      rw [hparked_card g]
      exact (isCapFeasible_iff cap _).mp hdone.cap_le g, fun x q hq ↦ ?_⟩
  refine Fin.lastCases (motive := fun x ↦ ∀ q, (hq : q < pos0 x) →
      FullAtMostActive T tours cap a pos0 (Fin.last t)
        ((carRoute T tours (a x))[q]'(lt_trans hq (hpos_lt x))).2
        ((carRoute T tours (a x))[q]'(lt_trans hq (hpos_lt x))).1) ?_ ?_ x q hq
  · intro q hq
    simp [pos0] at hq
  · intro s q hq
    have hqs : q < prevPos s := by simpa [pos0] using hq
    have hfd := hdone.visited_full s q hqs
    dsimp only at hfd ⊢
    refine ⟨by rw [hparked_card]; exact hfd.1, ?_⟩
    intro w hw
    have hmem := (mem_parkedIn T tours a pos0 (Fin.last t) _ w).mp hw
    let w' : Fin t := ⟨w.val, by
      have : w.val ≠ t := fun h ↦ hmem.1 (Fin.ext h)
      omega⟩
    have hcast : Fin.castSucc w' = w := by ext; rfl
    have hw2 := hmem.2
    rw [← hcast] at hw2
    have hgar : carGar T tours (fun x : Fin t ↦ a (Fin.castSucc x)) prevPos w' =
        ((carRoute T tours (a (Fin.castSucc s)))[q]'(lt_trans hqs (hdone.pos_lt s))).2 := by
      simpa [carGar, carEntry, pos0] using hw2
    have hlvl := hfd.2 w' hgar
    rw [← hcast]
    simpa [carLvl, carEntry, pos0] using hlvl

/-- Specialization of `stepCarAux_spec` to `stepCar`. -/
theorem stepCar_spec (cap : Fin m → ℕ) (hcap : ∀ i, 0 < cap i) {t : ℕ}
    (ht : t < ∑ g : Fin m, cap g) (a : Fin (t + 1) → Fin m) (prevPos : Fin t → ℕ)
    (hdone : InvDone T tours cap (fun x : Fin t ↦ a (Fin.castSucc x)) prevPos) :
    StepCarSpec T tours cap a (Fin.snoc (α := fun _ ↦ ℕ) prevPos 0) (Fin.last t)
      (stepCar T tours cap hcap a prevPos) := by
  have hact := invDone_to_invActive T tours cap a prevPos hdone
  have hfuel : ∑ x : Fin (t + 1),
      ((carRoute T tours (a x)).length - Fin.snoc (α := fun _ ↦ ℕ) prevPos 0 x) ≤
      stepFuel T tours a :=
    Finset.sum_le_sum fun x _ ↦ Nat.sub_le _ _
  exact stepCarAux_spec T tours cap hcap ht a (stepFuel T tours a) _ _ hact hfuel

/-- Metric-space specialization of `stepCarAux_spec_with_metric` to `stepCar`. -/
theorem stepCar_metricSpec {X : Type u} [MetricSpace X] (cfg : GarageConfig X m) {t : ℕ}
    (ht : t < ∑ g : Fin m, cfg.cap g) (a : Fin (t + 1) → Fin m) (prevPos : Fin t → ℕ)
    (hdone : InvDone T tours cfg.cap (fun x : Fin t ↦ a (Fin.castSucc x)) prevPos) :
    StepCarMetricSpec T tours cfg a (Fin.snoc (α := fun _ ↦ ℕ) prevPos 0) (Fin.last t)
      (stepCar T tours cfg.cap cfg.cap_pos a prevPos) := by
  have hact := invDone_to_invActive T tours cfg.cap a prevPos hdone
  have hfuel : ∑ x : Fin (t + 1),
      ((carRoute T tours (a x)).length - Fin.snoc (α := fun _ ↦ ℕ) prevPos 0 x) ≤
      stepFuel T tours a :=
    Finset.sum_le_sum fun x _ ↦ Nat.sub_le _ _
  exact (stepCarAux_spec_with_metric T tours cfg ht a (stepFuel T tours a) _ _ hact hfuel).2

/-! ### Full Sequential Execution `runAlgA` -/

/-- Sequential execution of Algorithm `A` on the first `k` cars of arrival list `arr`. -/
def runAlgAPrefix (cap : Fin m → ℕ) (hcap : ∀ i, 0 < cap i) (arr : List (Fin m)) :
    (k : ℕ) → k ≤ arr.length → (Fin k → ℕ)
  | 0, _ => fun x ↦ Fin.elim0 x
  | k + 1, hk =>
    let prevPos := runAlgAPrefix cap hcap arr k (Nat.le_of_succ_le hk)
    let a : Fin (k + 1) → Fin m := fun x ↦ arr[x.val]'(lt_of_lt_of_le x.isLt hk)
    (stepCar T tours cap hcap a prevPos).pos

/-- Final route index vector of Algorithm `A` after processing all cars in `arr`. -/
def runAlgA (cap : Fin m → ℕ) (hcap : ∀ i, 0 < cap i) (arr : List (Fin m)) :
    Fin arr.length → ℕ :=
  runAlgAPrefix T tours cap hcap arr arr.length le_rfl

/-- Final walk level `ℓ(t)` reached by car `t` in Algorithm `A` (`main.tex`, Section 2.2). -/
def algALevel (cap : Fin m → ℕ) (hcap : ∀ i, 0 < cap i) (arr : List (Fin m))
    (t : Fin arr.length) : ℕ :=
  carLvl T tours arr.get (runAlgA T tours cap hcap arr) t

/-- Final parked garage of car `t` in Algorithm `A`. -/
def algAAssign (cap : Fin m → ℕ) (hcap : ∀ i, 0 < cap i) (arr : List (Fin m))
    (t : Fin arr.length) : Fin m :=
  carGar T tours arr.get (runAlgA T tours cap hcap arr) t

/-- Total tree-metric movement cost `A(J)` of Algorithm `A` on arrival sequence `arr`. -/
noncomputable def algACost (cap : Fin m → ℕ) (hcap : ∀ i, 0 < cap i) (arr : List (Fin m)) : ℝ :=
  ∑ t : Fin arr.length, routePrefixCost T tours (arr.get t) (runAlgA T tours cap hcap arr t)

lemma algACost_nil (cap : Fin m → ℕ) (hcap : ∀ i, 0 < cap i) :
    algACost T tours cap hcap [] = 0 := by
  simp [algACost]

lemma algACost_eq_sum (cap : Fin m → ℕ) (hcap : ∀ i, 0 < cap i) (arr : List (Fin m)) :
    algACost T tours cap hcap arr =
      ∑ t : Fin arr.length,
        routePrefixCost T tours (arr.get t) (runAlgA T tours cap hcap arr t) := by
  rfl

lemma algALevel_eq (cap : Fin m → ℕ) (hcap : ∀ i, 0 < cap i) (arr : List (Fin m))
    (t : Fin arr.length) :
    algALevel T tours cap hcap arr t =
      carLvl T tours arr.get (runAlgA T tours cap hcap arr) t := by
  rfl

lemma algAAssign_eq (cap : Fin m → ℕ) (hcap : ∀ i, 0 < cap i) (arr : List (Fin m))
    (t : Fin arr.length) :
    algAAssign T tours cap hcap arr t =
      carGar T tours arr.get (runAlgA T tours cap hcap arr) t := by
  rfl

private lemma runAlgAPrefix_congr (cap : Fin m → ℕ) (hcap : ∀ i, 0 < cap i)
    {arr₁ arr₂ : List (Fin m)} (k : ℕ) (hk₁ : k ≤ arr₁.length) (hk₂ : k ≤ arr₂.length)
    (hagree : ∀ i (hi : i < k),
      arr₁[i]'(lt_of_lt_of_le hi hk₁) = arr₂[i]'(lt_of_lt_of_le hi hk₂)) :
    runAlgAPrefix T tours cap hcap arr₁ k hk₁ = runAlgAPrefix T tours cap hcap arr₂ k hk₂ := by
  induction k with
  | zero => funext x; exact Fin.elim0 x
  | succ k ih =>
    have hprev := ih (Nat.le_of_succ_le hk₁) (Nat.le_of_succ_le hk₂)
      (fun i hi ↦ hagree i (Nat.lt_succ_of_lt hi))
    have ha : (fun x : Fin (k + 1) ↦ arr₁[x.val]'(lt_of_lt_of_le x.isLt hk₁)) =
        (fun x : Fin (k + 1) ↦ arr₂[x.val]'(lt_of_lt_of_le x.isLt hk₂)) := by
      funext x
      exact hagree x.val x.isLt
    simp only [runAlgAPrefix, hprev, ha]

lemma runAlgA_concat_eq_stepCar (cap : Fin m → ℕ) (hcap : ∀ i, 0 < cap i)
    (prev : List (Fin m)) (cur : Fin m) :
    let a : Fin (prev.length + 1) → Fin m := Fin.snoc (α := fun _ ↦ Fin m) prev.get cur
    runAlgA T tours cap hcap (prev ++ [cur]) ∘ Fin.cast (by simp) =
      (stepCar T tours cap hcap a (runAlgA T tours cap hcap prev)).pos := by
  intro a
  have hlen : (prev ++ [cur]).length = prev.length + 1 := by simp
  have hpref :
      runAlgAPrefix T tours cap hcap (prev ++ [cur]) prev.length (by omega) =
      runAlgA T tours cap hcap prev := by
    apply runAlgAPrefix_congr
    intro i hi
    exact List.getElem_append_left hi
  have ha_eq :
      (fun x : Fin (prev.length + 1) ↦ (prev ++ [cur])[x.val]'(by omega)) = a := by
    funext x
    refine Fin.lastCases ?_ ?_ x
    · simp [a]
    · intro s
      simp [a, List.getElem_append_left s.isLt, List.get_eq_getElem]
  funext x
  simp only [Function.comp_apply]
  have hcast_pref : ∀ (n₁ n₂ : ℕ) (hn : n₁ = n₂) (h₁ : n₁ ≤ (prev ++ [cur]).length)
      (h₂ : n₂ ≤ (prev ++ [cur]).length) (z : Fin n₂),
      runAlgAPrefix T tours cap hcap (prev ++ [cur]) n₁ h₁ (Fin.cast hn.symm z) =
      runAlgAPrefix T tours cap hcap (prev ++ [cur]) n₂ h₂ z := by
    rintro _ _ rfl _ _ z; rfl
  change runAlgAPrefix T tours cap hcap (prev ++ [cur]) (prev ++ [cur]).length le_rfl
    (Fin.cast hlen.symm x) = _
  rw [hcast_pref (prev ++ [cur]).length (prev.length + 1) hlen le_rfl (by omega) x]
  simp only [runAlgAPrefix, hpref, ha_eq]

/-- `runAlgAPrefix` preserves `InvDone` at every prefix length `k ≤ ∑ g, cap g`. -/
theorem runAlgAPrefix_invDone (cap : Fin m → ℕ) (hcap : ∀ i, 0 < cap i) (arr : List (Fin m))
    (k : ℕ) (hk : k ≤ arr.length) (hcap_k : k ≤ ∑ g : Fin m, cap g) :
    InvDone T tours cap (fun x : Fin k ↦ arr[x.val]'(lt_of_lt_of_le x.isLt hk))
      (runAlgAPrefix T tours cap hcap arr k hk) := by
  induction k with
  | zero =>
    refine ⟨fun x ↦ Fin.elim0 x,
      (isCapFeasible_iff cap _).mpr fun g ↦ by rw [assignedCount_eq_card_filter]; simp,
      fun x ↦ Fin.elim0 x⟩
  | succ k ih =>
    have hprev := ih (Nat.le_of_succ_le hk) (Nat.le_of_succ_le hcap_k)
    let a : Fin (k + 1) → Fin m := fun x ↦ arr[x.val]'(lt_of_lt_of_le x.isLt hk)
    exact (stepCar_spec T tours cap hcap (by omega) a _ hprev).invDone

/-- `runAlgA` satisfies `InvDone` for every arrival sequence of length at most `∑ g, cap g`. -/
theorem runAlgA_invDone (cap : Fin m → ℕ) (hcap : ∀ i, 0 < cap i) (arr : List (Fin m))
    (hlen : arr.length ≤ ∑ g : Fin m, cap g) :
    InvDone T tours cap arr.get (runAlgA T tours cap hcap arr) := by
  have h := runAlgAPrefix_invDone T tours cap hcap arr arr.length le_rfl hlen
  have hget : (fun x : Fin arr.length ↦ arr[x.val]'x.isLt) = arr.get := by
    funext x; simp [List.get_eq_getElem]
  rw [hget] at h
  exact h

/-- Key occupancy-delta corollary for `stepCar`: when `cur` arrives after `prev`,
`stepCar.parkedGar` is the unique garage whose occupancy increases by `1`, and every other garage
keeps its exact previous occupancy (`main.tex`, Section 3 / `thm:otp_main`). -/
theorem stepCar_occupancy_delta (cap : Fin m → ℕ) (hcap : ∀ i, 0 < cap i)
    (prev : List (Fin m)) (cur : Fin m) (hlen : prev.length + 1 ≤ ∑ g : Fin m, cap g) :
    let a : Fin (prev.length + 1) → Fin m := Fin.snoc (α := fun _ ↦ Fin m) prev.get cur
    let out := stepCar T tours cap hcap a (runAlgA T tours cap hcap prev)
    assignedCount (algAAssign T tours cap hcap prev) out.parkedGar < cap out.parkedGar ∧
    assignedCount (algAAssign T tours cap hcap (prev ++ [cur])) out.parkedGar =
      assignedCount (algAAssign T tours cap hcap prev) out.parkedGar + 1 ∧
    ∀ g : Fin m, g ≠ out.parkedGar →
      assignedCount (algAAssign T tours cap hcap (prev ++ [cur])) g =
        assignedCount (algAAssign T tours cap hcap prev) g := by
  intro a out
  have hprev_done : InvDone T tours cap (fun x : Fin prev.length ↦ a (Fin.castSucc x))
      (runAlgA T tours cap hcap prev) := by
    have h := runAlgA_invDone T tours cap hcap prev (by omega)
    have ha : (fun x : Fin prev.length ↦ a (Fin.castSucc x)) = prev.get := by
      funext x; simp [a]
    rw [ha]
    exact h
  have hspec :=
    stepCar_spec T tours cap hcap (by omega) a (runAlgA T tours cap hcap prev) hprev_done
  have hparked_eq : ∀ g : Fin m,
      (parkedIn T tours a (Fin.snoc (α := fun _ ↦ ℕ) (runAlgA T tours cap hcap prev) 0)
        (Fin.last prev.length) g).card =
      assignedCount (algAAssign T tours cap hcap prev) g := by
    intro g
    rw [assignedCount_eq_card_filter]
    refine Finset.card_bij (fun x hx ↦ ⟨x.val, by
        have hne := ((mem_parkedIn T tours a _ (Fin.last prev.length) g x).mp hx).1
        have : x.val ≠ prev.length := fun h ↦ hne (Fin.ext h)
        omega⟩) ?_ ?_ ?_
    · intro x hx
      have hmem := (mem_parkedIn T tours a _ (Fin.last prev.length) g x).mp hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      let x' : Fin prev.length := ⟨x.val, by
        have : x.val ≠ prev.length := fun h ↦ hmem.1 (Fin.ext h)
        omega⟩
      have hcast : Fin.castSucc x' = x := by ext; rfl
      have h2 : carGar T tours a (Fin.snoc (α := fun _ ↦ ℕ) (runAlgA T tours cap hcap prev) 0)
          (Fin.castSucc x') = g := by rw [hcast]; exact hmem.2
      have ha_x' : a (Fin.castSucc x') = prev.get x' := by simp [a]
      have hp_x' : Fin.snoc (α := fun _ ↦ ℕ) (runAlgA T tours cap hcap prev) 0 (Fin.castSucc x') =
          runAlgA T tours cap hcap prev x' := by simp
      simpa [algAAssign, carGar, carEntry, ha_x', hp_x'] using h2
    · intro x₁ _ x₂ _ h
      exact Fin.ext (by simpa using congrArg Fin.val h)
    · intro s hs
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
      refine ⟨Fin.castSucc s, (mem_parkedIn T tours a _ (Fin.last prev.length) g _).mpr ?_,
        by ext; rfl⟩
      exact ⟨Fin.castSucc_ne_last s, by simpa [algAAssign, carGar, carEntry, a] using hs⟩
  have hafter_eq : ∀ g : Fin m,
      assignedCount (algAAssign T tours cap hcap (prev ++ [cur])) g =
      assignedCount (carGar T tours a out.pos) g := by
    intro g
    have hstep := runAlgA_concat_eq_stepCar T tours cap hcap prev cur
    have hcard := assignedCount_comp_cast (by simp : prev.length + 1 = (prev ++ [cur]).length)
      (algAAssign T tours cap hcap (prev ++ [cur])) g
    rw [← hcard]
    congr 1
    funext x
    have hpos_x : runAlgA T tours cap hcap (prev ++ [cur]) (Fin.cast (by simp) x) = out.pos x :=
      congrFun hstep x
    have hgar_x : (prev ++ [cur]).get (Fin.cast (by simp) x) = a x := by
      refine Fin.lastCases ?_ ?_ x
      · simp [a, List.get_eq_getElem]
      · intro s; simp [a, List.get_eq_getElem, List.getElem_append_left s.isLt]
    simp only [algAAssign, carGar, carEntry, hpos_x, hgar_x]
  refine ⟨?_, ?_, ?_⟩
  · rw [← hparked_eq out.parkedGar]; exact hspec.parkedGar_unfull
  · rw [hafter_eq out.parkedGar, ← hparked_eq out.parkedGar]; exact hspec.parkedGar_inc
  · intro g hg
    rw [hafter_eq g, ← hparked_eq g]
    exact hspec.other_unchanged g hg

end Papers.arxiv_2508_08381

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anjan Bellamkonda, Laksh Bharani,
   Harivatsan Selvam, "AbsInf: A Lightweight Object to Represent float('inf') in Dijkstra's
   Algorithm", arXiv:2504.04302, https://arxiv.org/abs/2504.04302. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.Dijkstra.ListInstance
public import CslibFrontier.Algorithms.Lean.Dijkstra.Client
public import Mathlib.Algebra.Order.Monoid.Unbundled.WithTop
public import Papers.arxiv_2504_04302.AbsInf

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.Nodup
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Operational Semantics, Behavioral Equivalence, and Correctness of `dijkstra_abs`

This module formalizes Section 2.2 (`main.tex:169-204`) of `arXiv:2504.04302`: the integration of
`AbsInf` into Dijkstra's algorithm (`dijkstra_basic` vs. `dijkstra_abs`).

## Main definitions

* `Papers.arxiv_2504_04302.pickMinAux`: exact model of Python's
  `min((node for node in unvisited), key=lambda node: distances[node])` (`main.tex:180, 196`).
* `Papers.arxiv_2504_04302.dijkstraBasicLiteral`,
  `Papers.arxiv_2504_04302.dijkstraAbsLiteral`: exact operational models of the literal Python
  listings in `main.tex:174-203` (including the inverted relaxation check
  `if distances[neighbor] < new_distance:` at `main.tex:183, 199`).
* `Papers.arxiv_2504_04302.dijkstraBasic`, `Papers.arxiv_2504_04302.dijkstraAbs`,
  `Papers.arxiv_2504_04302.dijkstraAbsWith`: repaired Dijkstra implementations with standard
  relaxation `if new_distance < distances[neighbor]:`.
* `Papers.arxiv_2504_04302.dijkstraVisitedOrderBasic`,
  `Papers.arxiv_2504_04302.dijkstraVisitedOrderAbs`: exact sequences of vertices extracted by
  `min(unvisited, key=distances)`.
* `Papers.arxiv_2504_04302.dijkstraComparisons`, `Papers.arxiv_2504_04302.dijkstraRunCoercions`:
  exact comparison-count and float-coercion instrumentation over an execution trace.

## Main results

* `Papers.arxiv_2504_04302.dijkstraAbsLiteral_eq_absInf_of_ne_source`,
  `Papers.arxiv_2504_04302.dijkstraBasicLiteral_eq_top_of_ne_source`: Formalization Note
  disproof showing that under the literal inverted test `distances[neighbor] < new_distance` at
  `main.tex:183, 199`, every non-source vertex remains permanently at infinity.
* `Papers.arxiv_2504_04302.dijkstraAbs_equiv_dijkstraBasic` and
  `Papers.arxiv_2504_04302.dijkstraVisitedOrderAbs_eq_basic`: exact behavioral equivalence and
  visit-order trace bisimulation between `dijkstra_abs` and `dijkstra_basic` over any linearly
  ordered additive monoid of weights.
* `Papers.arxiv_2504_04302.dijkstraAbsWith_eq_dijkstraAbs`: invariance of `dijkstra_abs` to the
  `AbsInf_richcompare` `>`/`<=`/`>=`/`==`/`!=` edge cases.
* `Papers.arxiv_2504_04302.dijkstraAbs_correct` and
  `Papers.arxiv_2504_04302.dijkstraAbs_eq_cslib_dijkstra_client`: full shortest-path
  correctness of `dijkstra_abs` on every `Cslib.Algorithms.Dijkstra.ListInstance` via
  `CslibFrontier.Algorithms.Dijkstra.Invariant` and exact agreement with
  `Cslib.Algorithms.Lean.Dijkstra.dijkstra`.
* `Papers.arxiv_2504_04302.dijkstraComparisons_eq`,
  `Papers.arxiv_2504_04302.dijkstraRunCoercions_absInf`,
  `Papers.arxiv_2504_04302.dijkstraRunCoercions_floatInf_pos`: exact comparison count
  `n * (n - 1) / 2 + m` and strict elimination of `int`-to-`float` coercions.
-/

public section

namespace Papers.arxiv_2504_04302

open Cslib.Algorithms.Dijkstra

universe u v

/-- Exact model of Python's left-to-right `min(best :: xs, key=dist)` scan using strict
comparator `lt` (`main.tex:180, 196`): keeps `best` unless a later element `y` satisfies
`lt (dist y) (dist best) = true`. -/
def pickMinAux {V : Type u} {D : Type v} (lt : D → D → Bool) (dist : V → D) :
    V → List V → V
  | best, [] => best
  | best, y :: ys =>
    pickMinAux lt dist (if lt (dist y) (dist best) then y else best) ys

/-- `pickMinAux` on a singleton returns its element. -/
@[simp]
theorem pickMinAux_nil {V : Type u} {D : Type v} (lt : D → D → Bool) (dist : V → D) (best : V) :
    pickMinAux lt dist best [] = best := by rfl

/-- `pickMinAux` on a cons step updates `best` iff `lt (dist y) (dist best) = true`. -/
@[simp]
theorem pickMinAux_cons {V : Type u} {D : Type v} (lt : D → D → Bool) (dist : V → D)
    (best y : V) (ys : List V) :
    pickMinAux lt dist best (y :: ys) =
      pickMinAux lt dist (if lt (dist y) (dist best) then y else best) ys := by rfl

/-- The vertex returned by `pickMinAux` always belongs to `best :: xs`. -/
theorem pickMinAux_mem {V : Type u} {D : Type v} (lt : D → D → Bool) (dist : V → D)
    (best : V) (xs : List V) :
    pickMinAux lt dist best xs ∈ best :: xs := by
  induction xs generalizing best with
  | nil => simp only [pickMinAux_nil, List.mem_singleton]
  | cons y ys ih =>
    simp only [pickMinAux_cons]
    split_ifs
    · exact List.mem_cons_of_mem best (ih y)
    · have h := ih best
      rcases List.mem_cons.mp h with heq | hys
      · rw [heq]
        exact List.mem_cons_self
      · exact List.mem_cons_of_mem best (List.mem_cons_of_mem y hys)

/-- Two `pickMinAux` scans with pointwise-equal strict comparisons return the exact same vertex
(including identical tie-breaking). -/
theorem pickMinAux_congr {V : Type u} {D₁ D₂ : Type*}
    {lt₁ : D₁ → D₁ → Bool} {lt₂ : D₂ → D₂ → Bool}
    {d₁ : V → D₁} {d₂ : V → D₂}
    (h : ∀ a b, lt₁ (d₁ a) (d₁ b) = lt₂ (d₂ a) (d₂ b))
    (best : V) (xs : List V) :
    pickMinAux lt₁ d₁ best xs = pickMinAux lt₂ d₂ best xs := by
  induction xs generalizing best with
  | nil => rfl
  | cons y ys ih =>
    simp only [pickMinAux_cons, h y best]
    exact ih _

/-- For a linear order with strict comparator `decide (· < ·)`, `pickMinAux` achieves the minimum
distance across `best :: xs`. -/
theorem pickMinAux_min {V : Type u} {D : Type v} [LinearOrder D] (dist : V → D)
    (best : V) (xs : List V) :
    ∀ y ∈ best :: xs,
      dist (pickMinAux (fun a b ↦ decide (a < b)) dist best xs) ≤ dist y := by
  induction xs generalizing best with
  | nil =>
    intro y hy
    rcases List.mem_singleton.mp hy with rfl
    exact le_rfl
  | cons z zs ih =>
    intro y hy
    simp only [pickMinAux_cons]
    set best' := if decide (dist z < dist best) then z else best
    have hbest'_le_best : dist best' ≤ dist best := by
      dsimp only [best']
      split_ifs with hlt
      · exact le_of_lt (of_decide_eq_true hlt)
      · exact le_rfl
    have hbest'_le_z : dist best' ≤ dist z := by
      dsimp only [best']
      split_ifs with hlt
      · exact le_rfl
      · exact le_of_not_gt (by simpa only [decide_eq_true_eq] using hlt)
    have hih := ih best'
    rcases List.mem_cons.mp hy with rfl | hy'
    · exact (hih best' List.mem_cons_self).trans hbest'_le_best
    · rcases List.mem_cons.mp hy' with rfl | hzs
      · exact (hih best' List.mem_cons_self).trans hbest'_le_z
      · exact hih y (List.mem_cons_of_mem best' hzs)

/-! ### Edge Relaxation and Main Loop -/

/-- Standard (repaired) edge relaxation loop over `es : List (Fin n × W)` from vertex `u`,
updating `dist v` when `newDist < dist v` (`main.tex:181-184, 197-200`, with standard relaxation
orientation). -/
def relaxEdgesWith {n : ℕ} {W : Type u} {D : Type v}
    (lt : D → D → Bool) (addW : D → W → D)
    (u : Fin n) (es : List (Fin n × W)) (dist : Fin n → D) : Fin n → D :=
  es.foldl (fun d e ↦
    let newDist := addW (d u) e.2
    if lt newDist (d e.1) then Function.update d e.1 newDist else d) dist

/-- Literal edge relaxation loop from `main.tex:181-184, 197-200` using the printed inverted
condition `if distances[neighbor] < new_distance:`. -/
def relaxEdgesLiteralWith {n : ℕ} {W : Type u} {D : Type v}
    (lt : D → D → Bool) (addW : D → W → D)
    (u : Fin n) (es : List (Fin n × W)) (dist : Fin n → D) : Fin n → D :=
  es.foldl (fun d e ↦
    let newDist := addW (d u) e.2
    if lt (d e.1) newDist then Function.update d e.1 newDist else d) dist

/-- `relaxEdgesWith` on an empty edge list leaves distances unchanged. -/
@[simp]
theorem relaxEdgesWith_nil {n : ℕ} {W : Type u} {D : Type v}
    (lt : D → D → Bool) (addW : D → W → D) (u : Fin n) (dist : Fin n → D) :
    relaxEdgesWith lt addW u [] dist = dist := by rfl

/-- `relaxEdgesWith` unfolds one edge at a time via `List.foldl_cons`. -/
@[simp]
theorem relaxEdgesWith_cons {n : ℕ} {W : Type u} {D : Type v}
    (lt : D → D → Bool) (addW : D → W → D) (u : Fin n)
    (e : Fin n × W) (es : List (Fin n × W)) (dist : Fin n → D) :
    relaxEdgesWith lt addW u (e :: es) dist =
      relaxEdgesWith lt addW u es
        (let newDist := addW (dist u) e.2
         if lt newDist (dist e.1) then Function.update dist e.1 newDist else dist) := by rfl

/-- `relaxEdgesLiteralWith` on an empty edge list leaves distances unchanged. -/
@[simp]
theorem relaxEdgesLiteralWith_nil {n : ℕ} {W : Type u} {D : Type v}
    (lt : D → D → Bool) (addW : D → W → D) (u : Fin n) (dist : Fin n → D) :
    relaxEdgesLiteralWith lt addW u [] dist = dist := by rfl

/-- `relaxEdgesLiteralWith` unfolds one edge at a time via `List.foldl_cons`. -/
@[simp]
theorem relaxEdgesLiteralWith_cons {n : ℕ} {W : Type u} {D : Type v}
    (lt : D → D → Bool) (addW : D → W → D) (u : Fin n)
    (e : Fin n × W) (es : List (Fin n × W)) (dist : Fin n → D) :
    relaxEdgesLiteralWith lt addW u (e :: es) dist =
      relaxEdgesLiteralWith lt addW u es
        (let newDist := addW (dist u) e.2
         if lt (dist e.1) newDist then Function.update dist e.1 newDist else dist) := by rfl

/-- Main `while unvisited:` loop of Dijkstra's algorithm (`main.tex:179-186, 195-202`) with
standard relaxation `new_distance < distances[neighbor]`. -/
def dijkstraLoopWith {n : ℕ} {W : Type u} {D : Type v}
    (lt : D → D → Bool) (addW : D → W → D) (adj : Fin n → List (Fin n × W))
    (unvisited : List (Fin n)) (dist : Fin n → D) : Fin n → D :=
  match unvisited with
  | [] => dist
  | x :: xs =>
    let current := pickMinAux lt dist x xs
    let dist' := relaxEdgesWith lt addW current (adj current) dist
    dijkstraLoopWith lt addW adj ((x :: xs).erase current) dist'
termination_by unvisited.length
decreasing_by
  have hmem : pickMinAux lt dist x xs ∈ x :: xs := pickMinAux_mem lt dist x xs
  rw [List.length_erase_of_mem hmem]
  exact Nat.sub_lt (List.length_pos_of_mem hmem) Nat.one_pos

/-- Structurally recursive fuel-bounded evaluator matching `dijkstraLoopWith` for kernel
computation on concrete benchmark graphs. -/
def dijkstraLoopFuel {n : ℕ} {W : Type u} {D : Type v}
    (lt : D → D → Bool) (addW : D → W → D) (adj : Fin n → List (Fin n × W)) :
    ℕ → List (Fin n) → (Fin n → D) → Fin n → D
  | 0, _, dist => dist
  | _ + 1, [], dist => dist
  | k + 1, x :: xs, dist =>
    let current := pickMinAux lt dist x xs
    let dist' := relaxEdgesWith lt addW current (adj current) dist
    dijkstraLoopFuel lt addW adj k ((x :: xs).erase current) dist'

/-- `dijkstraLoopFuel` at fuel `0` returns the current distance map. -/
@[simp]
theorem dijkstraLoopFuel_zero {n : ℕ} {W : Type u} {D : Type v}
    (lt : D → D → Bool) (addW : D → W → D) (adj : Fin n → List (Fin n × W))
    (unvisited : List (Fin n)) (dist : Fin n → D) :
    dijkstraLoopFuel lt addW adj 0 unvisited dist = dist := by rfl

/-- `dijkstraLoopFuel` on an empty unvisited list returns the current distance map. -/
@[simp]
theorem dijkstraLoopFuel_succ_nil {n : ℕ} {W : Type u} {D : Type v}
    (lt : D → D → Bool) (addW : D → W → D) (adj : Fin n → List (Fin n × W))
    (k : ℕ) (dist : Fin n → D) :
    dijkstraLoopFuel lt addW adj (k + 1) [] dist = dist := by rfl

/-- `dijkstraLoopFuel` unfolds one step on a nonempty unvisited list. -/
@[simp]
theorem dijkstraLoopFuel_succ_cons {n : ℕ} {W : Type u} {D : Type v}
    (lt : D → D → Bool) (addW : D → W → D) (adj : Fin n → List (Fin n × W))
    (k : ℕ) (x : Fin n) (xs : List (Fin n)) (dist : Fin n → D) :
    dijkstraLoopFuel lt addW adj (k + 1) (x :: xs) dist =
      let current := pickMinAux lt dist x xs
      let dist' := relaxEdgesWith lt addW current (adj current) dist
      dijkstraLoopFuel lt addW adj k ((x :: xs).erase current) dist' := by rfl

/-- `dijkstraLoopWith` agrees with the structurally recursive fuel evaluator whenever
`unvisited.length ≤ k`. -/
theorem dijkstraLoopWith_eq_fuel {n : ℕ} {W : Type u} {D : Type v}
    (lt : D → D → Bool) (addW : D → W → D) (adj : Fin n → List (Fin n × W))
    (k : ℕ) (unvisited : List (Fin n)) (hk : unvisited.length ≤ k) (dist : Fin n → D) :
    dijkstraLoopWith lt addW adj unvisited dist =
      dijkstraLoopFuel lt addW adj k unvisited dist := by
  induction k generalizing unvisited dist with
  | zero =>
    cases unvisited with
    | nil => simp only [dijkstraLoopWith, dijkstraLoopFuel]
    | cons x xs => simp only [List.length_cons] at hk; omega
  | succ k ih =>
    cases unvisited with
    | nil => simp only [dijkstraLoopWith, dijkstraLoopFuel]
    | cons x xs =>
      have hmem : pickMinAux lt dist x xs ∈ x :: xs := pickMinAux_mem lt dist x xs
      have hlen : ((x :: xs).erase (pickMinAux lt dist x xs)).length ≤ k := by
        rw [List.length_erase_of_mem hmem]
        simp only [List.length_cons] at hk ⊢
        omega
      rw [dijkstraLoopWith, dijkstraLoopFuel]
      exact ih _ hlen _

/-- Main `while unvisited:` loop for the literal listing (`main.tex:179-186, 195-202`) using
`relaxEdgesLiteralWith` (`if distances[neighbor] < new_distance:`). -/
def dijkstraLoopLiteralWith {n : ℕ} {W : Type u} {D : Type v}
    (lt : D → D → Bool) (addW : D → W → D) (adj : Fin n → List (Fin n × W))
    (unvisited : List (Fin n)) (dist : Fin n → D) : Fin n → D :=
  match unvisited with
  | [] => dist
  | x :: xs =>
    let current := pickMinAux lt dist x xs
    let dist' := relaxEdgesLiteralWith lt addW current (adj current) dist
    dijkstraLoopLiteralWith lt addW adj ((x :: xs).erase current) dist'
termination_by unvisited.length
decreasing_by
  have hmem : pickMinAux lt dist x xs ∈ x :: xs := pickMinAux_mem lt dist x xs
  rw [List.length_erase_of_mem hmem]
  exact Nat.sub_lt (List.length_pos_of_mem hmem) Nat.one_pos

/-- Exact sequence of `current` vertices extracted by `dijkstraLoopWith`. -/
def dijkstraVisitedLoopWith {n : ℕ} {W : Type u} {D : Type v}
    (lt : D → D → Bool) (addW : D → W → D) (adj : Fin n → List (Fin n × W))
    (unvisited : List (Fin n)) (dist : Fin n → D) : List (Fin n) :=
  match unvisited with
  | [] => []
  | x :: xs =>
    let current := pickMinAux lt dist x xs
    let dist' := relaxEdgesWith lt addW current (adj current) dist
    current :: dijkstraVisitedLoopWith lt addW adj ((x :: xs).erase current) dist'
termination_by unvisited.length
decreasing_by
  have hmem : pickMinAux lt dist x xs ∈ x :: xs := pickMinAux_mem lt dist x xs
  rw [List.length_erase_of_mem hmem]
  exact Nat.sub_lt (List.length_pos_of_mem hmem) Nat.one_pos

/-- Initial distance map for `dijkstra_basic`: `0` at `source` and `⊤` elsewhere
(`main.tex:176-177`). -/
def initDistBasic {n : ℕ} {W : Type u} [Zero W] (source : Fin n) : Fin n → WithTop W :=
  Function.update (fun _ ↦ (⊤ : WithTop W)) source (0 : W)

/-- Initial distance map for `dijkstra_abs`: `finite 0` at `source` and `absInf` elsewhere
(`main.tex:192-193`). -/
def initDistAbs {n : ℕ} {W : Type u} [Zero W] (source : Fin n) : Fin n → AbsInfVal W :=
  Function.update (fun _ ↦ AbsInfVal.absInf) source (AbsInfVal.finite 0)

/-- `initDistAbs source v` equals `finite 0` at `source` and `absInf` at every other vertex. -/
@[simp]
theorem initDistAbs_eq_ite {n : ℕ} {W : Type u} [Zero W] (source v : Fin n) :
    initDistAbs (W := W) source v = if v = source then .finite 0 else .absInf := by
  by_cases hv : v = source
  · subst hv
    simp only [initDistAbs, Function.update_self, ↓reduceIte]
  · simp only [initDistAbs, Function.update_of_ne hv, hv, ↓reduceIte]

/-- `toWithTop` maps `initDistAbs` pointwise to `initDistBasic`. -/
theorem toWithTop_initDistAbs {n : ℕ} {W : Type u} [Zero W] (source v : Fin n) :
    toWithTop (initDistAbs (W := W) source v) = initDistBasic (W := W) source v := by
  by_cases hv : v = source
  · subst hv
    simp only [initDistAbs, initDistBasic, Function.update_self, toWithTop_finite]
  · simp only [initDistAbs, initDistBasic, Function.update_of_ne hv, toWithTop_absInf]

/-- Repaired `dijkstra_basic` over `WithTop W` (`main.tex:174-187` with standard relaxation
`new_distance < distances[neighbor]`). -/
def dijkstraBasic {n : ℕ} {W : Type u} [LinearOrder W] [AddMonoid W]
    (adj : Fin n → List (Fin n × W)) (source : Fin n) : Fin n → WithTop W :=
  dijkstraLoopWith (fun a b ↦ decide (a < b)) (fun (d : WithTop W) (w : W) ↦ d + (w : WithTop W))
    adj (List.finRange n) (initDistBasic source)

/-- Repaired `dijkstra_abs` parameterized by an arbitrary C-level `AbsInf` comparison handler
`cmp`. -/
def dijkstraAbsWith {n : ℕ} {W : Type u} [LinearOrder W] [AddMonoid W]
    (cmp : RichCmpOp → AbsInfVal W → RichCmpRes)
    (adj : Fin n → List (Fin n × W)) (source : Fin n) : Fin n → AbsInfVal W :=
  dijkstraLoopWith (pyLtWith cmp) (fun d w ↦ absInfAddLeft d (.finite w))
    adj (List.finRange n) (initDistAbs source)

/-- Repaired `dijkstra_abs` using the paper's `AbsInf_richcompare` and `AbsInf_add`
(`main.tex:189-203` with standard relaxation `new_distance < distances[neighbor]`). -/
def dijkstraAbs {n : ℕ} {W : Type u} [LinearOrder W] [AddMonoid W]
    (adj : Fin n → List (Fin n × W)) (source : Fin n) : Fin n → AbsInfVal W :=
  dijkstraLoopWith pyLt (fun d w ↦ absInfAddLeft d (.finite w))
    adj (List.finRange n) (initDistAbs source)

/-- `dijkstraAbs` agrees with `n`-step structural evaluation `dijkstraLoopFuel`. -/
theorem dijkstraAbs_eq_fuel {n : ℕ} {W : Type u} [LinearOrder W] [AddMonoid W]
    (adj : Fin n → List (Fin n × W)) (source : Fin n) :
    dijkstraAbs adj source =
      dijkstraLoopFuel pyLt (fun d w ↦ absInfAddLeft d (.finite w))
        adj n (List.finRange n) (initDistAbs source) :=
  dijkstraLoopWith_eq_fuel pyLt (fun d w ↦ absInfAddLeft d (.finite w))
    adj n (List.finRange n) (by simp only [List.length_finRange, le_refl]) (initDistAbs source)

/-- Literal `dijkstra_basic` from `main.tex:174-187` with printed
`distances[neighbor] < new_distance`. -/
def dijkstraBasicLiteral {n : ℕ} {W : Type u} [LinearOrder W] [AddMonoid W]
    (adj : Fin n → List (Fin n × W)) (source : Fin n) : Fin n → WithTop W :=
  dijkstraLoopLiteralWith (fun a b ↦ decide (a < b))
    (fun (d : WithTop W) (w : W) ↦ d + (w : WithTop W))
    adj (List.finRange n) (initDistBasic source)

/-- Literal `dijkstra_abs` from `main.tex:189-203` with printed
`distances[neighbor] < new_distance`. -/
def dijkstraAbsLiteral {n : ℕ} {W : Type u} [LinearOrder W] [AddMonoid W]
    (adj : Fin n → List (Fin n × W)) (source : Fin n) : Fin n → AbsInfVal W :=
  dijkstraLoopLiteralWith pyLt (fun d w ↦ absInfAddLeft d (.finite w))
    adj (List.finRange n) (initDistAbs source)

/-- Vertex extraction order of `dijkstraBasic`. -/
def dijkstraVisitedOrderBasic {n : ℕ} {W : Type u} [LinearOrder W] [AddMonoid W]
    (adj : Fin n → List (Fin n × W)) (source : Fin n) : List (Fin n) :=
  dijkstraVisitedLoopWith (fun a b ↦ decide (a < b))
    (fun (d : WithTop W) (w : W) ↦ d + (w : WithTop W))
    adj (List.finRange n) (initDistBasic source)

/-- Vertex extraction order of `dijkstraAbs`. -/
def dijkstraVisitedOrderAbs {n : ℕ} {W : Type u} [LinearOrder W] [AddMonoid W]
    (adj : Fin n → List (Fin n × W)) (source : Fin n) : List (Fin n) :=
  dijkstraVisitedLoopWith pyLt (fun d w ↦ absInfAddLeft d (.finite w))
    adj (List.finRange n) (initDistAbs source)

/-! ### Bisimulation & Behavioral Equivalence -/

/-- General lock-step edge-relaxation bisimulation across a map `f : D₁ → D₂` preserving
strict comparison and finite-weight addition. -/
private theorem relaxEdgesWith_bisim {n : ℕ} {W : Type u} {D₁ D₂ : Type*}
    (f : D₁ → D₂)
    {lt₁ : D₁ → D₁ → Bool} {lt₂ : D₂ → D₂ → Bool}
    {add₁ : D₁ → W → D₁} {add₂ : D₂ → W → D₂}
    (hlt : ∀ a b, lt₁ a b = lt₂ (f a) (f b))
    (hadd : ∀ a w, f (add₁ a w) = add₂ (f a) w)
    (u : Fin n) (es : List (Fin n × W))
    {d₁ : Fin n → D₁} {d₂ : Fin n → D₂}
    (hd : ∀ v, f (d₁ v) = d₂ v) :
    ∀ v, f (relaxEdgesWith lt₁ add₁ u es d₁ v) = relaxEdgesWith lt₂ add₂ u es d₂ v := by
  induction es generalizing d₁ d₂ with
  | nil => exact hd
  | cons e es ih =>
    simp only [relaxEdgesWith_cons]
    apply ih
    intro v
    have hcond : lt₁ (add₁ (d₁ u) e.2) (d₁ e.1) = lt₂ (add₂ (d₂ u) e.2) (d₂ e.1) := by
      rw [hlt, hadd, hd u, hd e.1]
    rw [hcond]
    split_ifs
    · by_cases hv : v = e.1
      · subst hv
        simp only [Function.update_self, hadd, hd u]
      · simp only [Function.update_of_ne hv, hd v]
    · exact hd v

/-- General lock-step literal edge-relaxation bisimulation. -/
private theorem relaxEdgesLiteralWith_bisim {n : ℕ} {W : Type u} {D₁ D₂ : Type*}
    (f : D₁ → D₂)
    {lt₁ : D₁ → D₁ → Bool} {lt₂ : D₂ → D₂ → Bool}
    {add₁ : D₁ → W → D₁} {add₂ : D₂ → W → D₂}
    (hlt : ∀ a b, lt₁ a b = lt₂ (f a) (f b))
    (hadd : ∀ a w, f (add₁ a w) = add₂ (f a) w)
    (u : Fin n) (es : List (Fin n × W))
    {d₁ : Fin n → D₁} {d₂ : Fin n → D₂}
    (hd : ∀ v, f (d₁ v) = d₂ v) :
    ∀ v, f (relaxEdgesLiteralWith lt₁ add₁ u es d₁ v) =
      relaxEdgesLiteralWith lt₂ add₂ u es d₂ v := by
  induction es generalizing d₁ d₂ with
  | nil => exact hd
  | cons e es ih =>
    simp only [relaxEdgesLiteralWith_cons]
    apply ih
    intro v
    have hcond : lt₁ (d₁ e.1) (add₁ (d₁ u) e.2) = lt₂ (d₂ e.1) (add₂ (d₂ u) e.2) := by
      rw [hlt, hadd, hd u, hd e.1]
    rw [hcond]
    split_ifs
    · by_cases hv : v = e.1
      · subst hv
        simp only [Function.update_self, hadd, hd u]
      · simp only [Function.update_of_ne hv, hd v]
    · exact hd v

/-- General loop bisimulation for `dijkstraLoopWith`. -/
private theorem dijkstraLoopWith_bisim {n : ℕ} {W : Type u} {D₁ D₂ : Type*}
    (f : D₁ → D₂)
    {lt₁ : D₁ → D₁ → Bool} {lt₂ : D₂ → D₂ → Bool}
    {add₁ : D₁ → W → D₁} {add₂ : D₂ → W → D₂}
    (hlt : ∀ a b, lt₁ a b = lt₂ (f a) (f b))
    (hadd : ∀ a w, f (add₁ a w) = add₂ (f a) w)
    (adj : Fin n → List (Fin n × W))
    (unvisited : List (Fin n))
    {d₁ : Fin n → D₁} {d₂ : Fin n → D₂}
    (hd : ∀ v, f (d₁ v) = d₂ v) :
    ∀ v, f (dijkstraLoopWith lt₁ add₁ adj unvisited d₁ v) =
      dijkstraLoopWith lt₂ add₂ adj unvisited d₂ v := by
  match unvisited with
  | [] =>
    intro v
    simp only [dijkstraLoopWith, hd v]
  | x :: xs =>
    have hcur : pickMinAux lt₁ d₁ x xs = pickMinAux lt₂ d₂ x xs :=
      pickMinAux_congr (fun a b ↦ by rw [hlt, hd a, hd b]) x xs
    have hmem : pickMinAux lt₁ d₁ x xs ∈ x :: xs := pickMinAux_mem lt₁ d₁ x xs
    have hrel := relaxEdgesWith_bisim f hlt hadd (pickMinAux lt₁ d₁ x xs)
      (adj (pickMinAux lt₁ d₁ x xs)) hd
    intro v
    unfold dijkstraLoopWith
    simp only []
    rw [← hcur]
    exact dijkstraLoopWith_bisim f hlt hadd adj ((x :: xs).erase (pickMinAux lt₁ d₁ x xs)) hrel v
termination_by unvisited.length
decreasing_by
  rw [List.length_erase_of_mem hmem]
  exact Nat.sub_lt (List.length_pos_of_mem hmem) Nat.one_pos

/-- General loop bisimulation for `dijkstraLoopLiteralWith`. -/
private theorem dijkstraLoopLiteralWith_bisim {n : ℕ} {W : Type u} {D₁ D₂ : Type*}
    (f : D₁ → D₂)
    {lt₁ : D₁ → D₁ → Bool} {lt₂ : D₂ → D₂ → Bool}
    {add₁ : D₁ → W → D₁} {add₂ : D₂ → W → D₂}
    (hlt : ∀ a b, lt₁ a b = lt₂ (f a) (f b))
    (hadd : ∀ a w, f (add₁ a w) = add₂ (f a) w)
    (adj : Fin n → List (Fin n × W))
    (unvisited : List (Fin n))
    {d₁ : Fin n → D₁} {d₂ : Fin n → D₂}
    (hd : ∀ v, f (d₁ v) = d₂ v) :
    ∀ v, f (dijkstraLoopLiteralWith lt₁ add₁ adj unvisited d₁ v) =
      dijkstraLoopLiteralWith lt₂ add₂ adj unvisited d₂ v := by
  match unvisited with
  | [] =>
    intro v
    simp only [dijkstraLoopLiteralWith, hd v]
  | x :: xs =>
    have hcur : pickMinAux lt₁ d₁ x xs = pickMinAux lt₂ d₂ x xs :=
      pickMinAux_congr (fun a b ↦ by rw [hlt, hd a, hd b]) x xs
    have hmem : pickMinAux lt₁ d₁ x xs ∈ x :: xs := pickMinAux_mem lt₁ d₁ x xs
    have hrel := relaxEdgesLiteralWith_bisim f hlt hadd (pickMinAux lt₁ d₁ x xs)
      (adj (pickMinAux lt₁ d₁ x xs)) hd
    intro v
    unfold dijkstraLoopLiteralWith
    simp only []
    rw [← hcur]
    exact dijkstraLoopLiteralWith_bisim f hlt hadd adj
      ((x :: xs).erase (pickMinAux lt₁ d₁ x xs)) hrel v
termination_by unvisited.length
decreasing_by
  rw [List.length_erase_of_mem hmem]
  exact Nat.sub_lt (List.length_pos_of_mem hmem) Nat.one_pos

/-- General trace-order bisimulation for `dijkstraVisitedLoopWith`. -/
private theorem dijkstraVisitedLoopWith_bisim {n : ℕ} {W : Type u} {D₁ D₂ : Type*}
    (f : D₁ → D₂)
    {lt₁ : D₁ → D₁ → Bool} {lt₂ : D₂ → D₂ → Bool}
    {add₁ : D₁ → W → D₁} {add₂ : D₂ → W → D₂}
    (hlt : ∀ a b, lt₁ a b = lt₂ (f a) (f b))
    (hadd : ∀ a w, f (add₁ a w) = add₂ (f a) w)
    (adj : Fin n → List (Fin n × W))
    (unvisited : List (Fin n))
    {d₁ : Fin n → D₁} {d₂ : Fin n → D₂}
    (hd : ∀ v, f (d₁ v) = d₂ v) :
    dijkstraVisitedLoopWith lt₁ add₁ adj unvisited d₁ =
      dijkstraVisitedLoopWith lt₂ add₂ adj unvisited d₂ := by
  match unvisited with
  | [] => simp only [dijkstraVisitedLoopWith]
  | x :: xs =>
    have hcur : pickMinAux lt₁ d₁ x xs = pickMinAux lt₂ d₂ x xs :=
      pickMinAux_congr (fun a b ↦ by rw [hlt, hd a, hd b]) x xs
    have hmem : pickMinAux lt₁ d₁ x xs ∈ x :: xs := pickMinAux_mem lt₁ d₁ x xs
    have hrel := relaxEdgesWith_bisim f hlt hadd (pickMinAux lt₁ d₁ x xs)
      (adj (pickMinAux lt₁ d₁ x xs)) hd
    unfold dijkstraVisitedLoopWith
    simp only []
    rw [← hcur]
    congr 1
    exact dijkstraVisitedLoopWith_bisim f hlt hadd adj
      ((x :: xs).erase (pickMinAux lt₁ d₁ x xs)) hrel
termination_by unvisited.length
decreasing_by
  rw [List.length_erase_of_mem hmem]
  exact Nat.sub_lt (List.length_pos_of_mem hmem) Nat.one_pos

/-- **Main Behavioral Equivalence Theorem (`main.tex:78, 169-203`)**: Over any linearly ordered
additive monoid of weights `W`, replacing `WithTop` / `float('inf')` by `AbsInf` (with exact
C-extension `<` and left-`+` semantics) yields the exact same final distances at every vertex. -/
theorem dijkstraAbs_equiv_dijkstraBasic {n : ℕ} {W : Type u} [LinearOrder W] [AddMonoid W]
    (adj : Fin n → List (Fin n × W)) (source v : Fin n) :
    toWithTop (dijkstraAbs adj source v) = dijkstraBasic adj source v :=
  dijkstraLoopWith_bisim (W := W) toWithTop
    (fun a b ↦ pyLt_eq_decide_toWithTop a b)
    (fun a w ↦ toWithTop_absInfAddLeft_finite a w)
    adj (List.finRange n) (toWithTop_initDistAbs (W := W) source) v

/-- **Trace Bisimulation Theorem (`main.tex:169-203`)**: `dijkstra_abs` and `dijkstra_basic`
select and visit the exact same sequence of `current` vertices in every iteration (including
identical tie-breaking). -/
theorem dijkstraVisitedOrderAbs_eq_basic {n : ℕ} {W : Type u} [LinearOrder W] [AddMonoid W]
    (adj : Fin n → List (Fin n × W)) (source : Fin n) :
    dijkstraVisitedOrderAbs adj source = dijkstraVisitedOrderBasic adj source :=
  dijkstraVisitedLoopWith_bisim (W := W) toWithTop
    (fun a b ↦ pyLt_eq_decide_toWithTop a b)
    (fun a w ↦ toWithTop_absInfAddLeft_finite a w)
    adj (List.finRange n) (toWithTop_initDistAbs (W := W) source)

/-- **Unobservability of `AbsInf_richcompare` Edge Cases**: Any C-level `AbsInf` comparison
handler satisfying `IsValidAbsInfLtCmp` produces the exact same `dijkstra_abs` result, regardless
of how it behaves on `AbsInf > AbsInf`, `<=`, `>=`, `==`, or `!=`. -/
theorem dijkstraAbsWith_eq_dijkstraAbs {n : ℕ} {W : Type u} [LinearOrder W] [AddMonoid W]
    {cmp : RichCmpOp → AbsInfVal W → RichCmpRes} (hcmp : IsValidAbsInfLtCmp cmp)
    (adj : Fin n → List (Fin n × W)) (source v : Fin n) :
    dijkstraAbsWith cmp adj source v = dijkstraAbs adj source v :=
  dijkstraLoopWith_bisim (W := W) id
    (fun a b ↦ pyLtWith_eq_pyLt hcmp a b)
    (fun _ _ ↦ rfl)
    adj (List.finRange n) (fun _ ↦ rfl) v

/-- Even under the literal printed inequality `distances[neighbor] < new_distance`
(`main.tex:183, 199`), `dijkstraAbsLiteral` and `dijkstraBasicLiteral` remain behaviorally
equivalent. -/
theorem dijkstraAbsLiteral_equiv_dijkstraBasicLiteral {n : ℕ} {W : Type u}
    [LinearOrder W] [AddMonoid W]
    (adj : Fin n → List (Fin n × W)) (source v : Fin n) :
    toWithTop (dijkstraAbsLiteral adj source v) = dijkstraBasicLiteral adj source v :=
  dijkstraLoopLiteralWith_bisim (W := W) toWithTop
    (fun a b ↦ pyLt_eq_decide_toWithTop a b)
    (fun a w ↦ toWithTop_absInfAddLeft_finite a w)
    adj (List.finRange n) (toWithTop_initDistAbs (W := W) source) v

/-! ### Formalization Note: Disproof of the Literal Printed Relaxation Condition -/

/-- Under the literal relaxation loop (`distances[neighbor] < new_distance`), any vertex currently
at `⊤` can never be modified, because `⊤ < newDist` is always `false`. -/
private theorem relaxEdgesLiteralBasic_of_eq_top {n : ℕ} {W : Type u} [LinearOrder W] [AddMonoid W]
    (u : Fin n) (es : List (Fin n × W)) (d : Fin n → WithTop W) {v : Fin n} (hv : d v = ⊤) :
    relaxEdgesLiteralWith (fun a b ↦ decide (a < b))
      (fun (x : WithTop W) (w : W) ↦ x + (w : WithTop W)) u es d v = ⊤ := by
  induction es generalizing d with
  | nil => exact hv
  | cons e es ih =>
    simp only [relaxEdgesLiteralWith_cons]
    apply ih
    by_cases hev : e.1 = v
    · subst hev
      simp only [hv, not_top_lt, decide_false, Bool.false_eq_true, ↓reduceIte]
    · split_ifs
      · rw [Function.update_of_ne (Ne.symm hev), hv]
      · exact hv

/-- Under the literal loop `dijkstraLoopLiteralWith`, any vertex initially at `⊤` remains `⊤`
throughout the entire execution. -/
private theorem dijkstraLoopLiteralBasic_of_eq_top {n : ℕ} {W : Type u}
    [LinearOrder W] [AddMonoid W]
    (adj : Fin n → List (Fin n × W)) (unvisited : List (Fin n))
    (d : Fin n → WithTop W) {v : Fin n} (hv : d v = ⊤) :
    dijkstraLoopLiteralWith (fun a b ↦ decide (a < b))
      (fun (x : WithTop W) (w : W) ↦ x + (w : WithTop W)) adj unvisited d v = ⊤ := by
  match unvisited with
  | [] =>
    simp only [dijkstraLoopLiteralWith, hv]
  | x :: xs =>
    have hmem : pickMinAux (fun a b : WithTop W ↦ decide (a < b)) d x xs ∈ x :: xs :=
      pickMinAux_mem _ d x xs
    have hnext : relaxEdgesLiteralWith (fun a b ↦ decide (a < b))
        (fun (x : WithTop W) (w : W) ↦ x + (w : WithTop W))
        (pickMinAux (fun a b ↦ decide (a < b)) d x xs)
        (adj (pickMinAux (fun a b ↦ decide (a < b)) d x xs)) d v = ⊤ :=
      relaxEdgesLiteralBasic_of_eq_top _ _ d hv
    unfold dijkstraLoopLiteralWith
    exact dijkstraLoopLiteralBasic_of_eq_top adj
      ((x :: xs).erase (pickMinAux (fun a b ↦ decide (a < b)) d x xs)) _ hnext
termination_by unvisited.length
decreasing_by
  rw [List.length_erase_of_mem hmem]
  exact Nat.sub_lt (List.length_pos_of_mem hmem) Nat.one_pos

/-- **Formalization Note (`main.tex:183`)**: Under the literal printed condition
`if distances[neighbor] < new_distance:` in `dijkstra_basic`, every vertex `v ≠ source` remains
permanently at `⊤` for every graph and weight assignment. -/
theorem dijkstraBasicLiteral_eq_top_of_ne_source {n : ℕ} {W : Type u}
    [LinearOrder W] [AddMonoid W]
    (adj : Fin n → List (Fin n × W)) {source v : Fin n} (hv : v ≠ source) :
    dijkstraBasicLiteral adj source v = ⊤ :=
  dijkstraLoopLiteralBasic_of_eq_top adj (List.finRange n) (initDistBasic source)
    (by simp only [initDistBasic, Function.update_of_ne hv])

/-- **Formalization Note (`main.tex:199`)**: Under the literal printed condition
`if distances[neighbor] < new_distance:` in `dijkstra_abs`, every vertex `v ≠ source` remains
permanently at `AbsInf` for every graph and weight assignment. -/
theorem dijkstraAbsLiteral_eq_absInf_of_ne_source {n : ℕ} {W : Type u}
    [LinearOrder W] [AddMonoid W]
    (adj : Fin n → List (Fin n × W)) {source v : Fin n} (hv : v ≠ source) :
    dijkstraAbsLiteral adj source v = .absInf := by
  apply toWithTop_injective
  rw [dijkstraAbsLiteral_equiv_dijkstraBasicLiteral,
    dijkstraBasicLiteral_eq_top_of_ne_source adj hv, toWithTop_absInf]

/-! ### Shortest-Path Correctness via `CslibFrontier.Algorithms.Dijkstra` -/

/-- Pointwise agreement between `relaxEdgesWith` over `WithTop ℕ = ℕ∞` and
`Cslib.Algorithms.Dijkstra.ListInstance.relaxEdges`. -/
private theorem relaxEdgesBasicNat_eq_cslib_relaxEdges {n : ℕ} (u : Fin n)
    (es : List (Fin n × ℕ)) (d : Fin n → ℕ∞) (v : Fin n) :
    relaxEdgesWith (fun a b : ℕ∞ ↦ decide (a < b)) (fun (x : ℕ∞) (w : ℕ) ↦ x + (w : ℕ∞))
      u es d v = ListInstance.relaxEdges (d u) es v (d v) := by
  induction es generalizing d with
  | nil => rfl
  | cons e es ih =>
    simp only [relaxEdgesWith_cons, ListInstance.relaxEdges, List.foldl_cons]
    rw [ih]
    have hdu : (if decide (d u + (e.2 : ℕ∞) < d e.1) = true then
        Function.update d e.1 (d u + (e.2 : ℕ∞)) else d) u = d u := by
      by_cases he : e.1 = u
      · subst he
        have hnot : ¬ (d e.1 + (e.2 : ℕ∞) < d e.1) := not_lt_of_ge (le_add_right le_rfl)
        simp only [hnot, decide_false, Bool.false_eq_true, ↓reduceIte]
      · split_ifs
        · exact Function.update_of_ne (Ne.symm he) _ d
        · rfl
    have hdv : (if decide (d u + (e.2 : ℕ∞) < d e.1) = true then
        Function.update d e.1 (d u + (e.2 : ℕ∞)) else d) v =
        (if e.1 = v then min (d v) (d u + (e.2 : ℕ∞)) else d v) := by
      by_cases he : e.1 = v
      · subst he
        simp only [↓reduceIte, decide_eq_true_eq]
        split_ifs with hlt
        · rw [Function.update_self, min_eq_right (le_of_lt hlt)]
        · rw [min_eq_left (le_of_not_gt hlt)]
      · simp only [he, ↓reduceIte]
        split_ifs
        · exact Function.update_of_ne (Ne.symm he) _ d
        · rfl
    change ListInstance.relaxEdges _ es v _ = ListInstance.relaxEdges _ es v _
    rw [hdu, hdv]

/-- On any `ListInstance`, one pass of `relaxEdgesWith` over `G.adj u` computes
`G.toInstance.relax d u`. -/
private theorem relaxEdgesBasicNat_eq_relax (G : ListInstance) (d : Fin G.n → ℕ∞) (u : Fin G.n) :
    relaxEdgesWith (fun a b : ℕ∞ ↦ decide (a < b)) (fun (x : ℕ∞) (w : ℕ) ↦ x + (w : ℕ∞))
      u (G.adj u) d = G.toInstance.relax d u := by
  funext v
  rw [relaxEdgesBasicNat_eq_cslib_relaxEdges, G.relaxEdges_eq_relax d u v]

/-- Relaxing any edge list from a vertex at distance `⊤` leaves all tentative distances unchanged.
-/
private theorem cslib_relaxEdges_top {n : ℕ} (es : List (Fin n × ℕ)) (v : Fin n) (x0 : ℕ∞) :
    ListInstance.relaxEdges ⊤ es v x0 = x0 := by
  induction es generalizing x0 with
  | nil => rfl
  | cons e es ih =>
    simp only [ListInstance.relaxEdges, List.foldl_cons]
    change ListInstance.relaxEdges ⊤ es v _ = x0
    by_cases he : e.1 = v
    · have htop : (⊤ : ℕ∞) + (e.2 : ℕ∞) = ⊤ := WithTop.top_add (e.2 : ℕ∞)
      simp only [he, ↓reduceIte, htop, min_top_right]
      exact ih x0
    · simp only [he, ↓reduceIte]
      exact ih x0

/-- Once every remaining unvisited vertex has distance `⊤`, `dijkstraLoopWith` over `ℕ∞` leaves
the distance map completely unchanged. -/
private theorem dijkstraLoopBasicNat_of_forall_top {n : ℕ}
    (adj : Fin n → List (Fin n × ℕ)) (unvisited : List (Fin n)) (d : Fin n → ℕ∞)
    (htop : ∀ v ∈ unvisited, d v = ⊤) :
    dijkstraLoopWith (fun a b : ℕ∞ ↦ decide (a < b)) (fun (x : ℕ∞) (w : ℕ) ↦ x + (w : ℕ∞))
      adj unvisited d = d := by
  match unvisited with
  | [] => simp only [dijkstraLoopWith]
  | x :: xs =>
    have hmem : pickMinAux (fun a b : ℕ∞ ↦ decide (a < b)) d x xs ∈ x :: xs :=
      pickMinAux_mem _ d x xs
    have hcur_top : d (pickMinAux (fun a b : ℕ∞ ↦ decide (a < b)) d x xs) = ⊤ :=
      htop _ hmem
    have hrel : relaxEdgesWith (fun a b : ℕ∞ ↦ decide (a < b))
        (fun (x : ℕ∞) (w : ℕ) ↦ x + (w : ℕ∞))
        (pickMinAux (fun a b : ℕ∞ ↦ decide (a < b)) d x xs)
        (adj (pickMinAux (fun a b : ℕ∞ ↦ decide (a < b)) d x xs)) d = d := by
      funext v
      rw [relaxEdgesBasicNat_eq_cslib_relaxEdges, hcur_top, cslib_relaxEdges_top]
    unfold dijkstraLoopWith
    simp only []
    rw [hrel]
    exact dijkstraLoopBasicNat_of_forall_top adj
      ((x :: xs).erase (pickMinAux (fun a b : ℕ∞ ↦ decide (a < b)) d x xs)) d
      (fun v hv ↦ htop v (List.mem_of_mem_erase hv))
termination_by unvisited.length
decreasing_by
  rw [List.length_erase_of_mem hmem]
  exact Nat.sub_lt (List.length_pos_of_mem hmem) Nat.one_pos

/-- Main inductive invariant proof for `dijkstraLoopWith` over `ℕ∞`, directly reusing
`Cslib.Algorithms.Dijkstra.Instance.Inv.step` and `Inv.eq_dist`. -/
private theorem dijkstraLoopBasicNat_eq_dist (G : ListInstance)
    (unvisited : List (Fin G.n)) (hnodup : unvisited.Nodup) (d : Fin G.n → ℕ∞)
    (hInv : G.toInstance.Inv (Finset.univ \ unvisited.toFinset) d) :
    ∀ v : Fin G.n,
      dijkstraLoopWith (fun a b : ℕ∞ ↦ decide (a < b)) (fun (x : ℕ∞) (w : ℕ) ↦ x + (w : ℕ∞))
        G.adj unvisited d v = G.dist G.source v := by
  match unvisited with
  | [] =>
    intro v
    simp only [dijkstraLoopWith]
    have hdone : ∀ w ∉ (Finset.univ \ ([] : List (Fin G.n)).toFinset), d w = ⊤ := by
      intro w hw
      simp only [List.toFinset_nil, Finset.sdiff_empty, Finset.mem_univ, not_true_eq_false] at hw
    exact Instance.Inv.eq_dist G.toInstance hInv hdone v
  | x :: xs =>
    set u := pickMinAux (fun a b : ℕ∞ ↦ decide (a < b)) d x xs
    have hu_mem : u ∈ x :: xs := pickMinAux_mem _ d x xs
    have hu_notS : u ∉ Finset.univ \ (x :: xs).toFinset := by
      simp only [Finset.mem_sdiff, Finset.mem_univ, List.mem_toFinset, true_and, not_not]
      exact hu_mem
    have hmin : ∀ w ∉ Finset.univ \ (x :: xs).toFinset, d u ≤ d w := by
      intro w hw
      simp only [Finset.mem_sdiff, Finset.mem_univ, List.mem_toFinset, true_and, not_not] at hw
      exact pickMinAux_min d x xs w hw
    by_cases hfin : d u = ⊤
    · have htop : ∀ w ∈ x :: xs, d w = ⊤ := by
        intro w hw
        have hle := pickMinAux_min d x xs w hw
        rw [hfin] at hle
        exact top_le_iff.mp hle
      have hdone : ∀ w ∉ Finset.univ \ (x :: xs).toFinset, d w = ⊤ := by
        intro w hw
        simp only [Finset.mem_sdiff, Finset.mem_univ, List.mem_toFinset, true_and, not_not] at hw
        exact htop w hw
      intro v
      rw [dijkstraLoopBasicNat_of_forall_top G.adj (x :: xs) d htop]
      exact Instance.Inv.eq_dist G.toInstance hInv hdone v
    · have hInv' : G.toInstance.Inv (insert u (Finset.univ \ (x :: xs).toFinset))
          (G.toInstance.relax d u) :=
        Instance.Inv.step G.toInstance hInv hu_notS hmin hfin
      have hset : Finset.univ \ ((x :: xs).erase u).toFinset =
          insert u (Finset.univ \ (x :: xs).toFinset) := by
        ext w
        simp only [Finset.mem_sdiff, Finset.mem_univ, List.mem_toFinset, true_and,
          Finset.mem_insert, hnodup.mem_erase_iff]
        by_cases hwu : w = u
        · subst hwu
          simp only [ne_eq, not_true_eq_false, false_and, not_false_eq_true, true_or]
        · simp only [hwu, ne_eq, not_false_eq_true, true_and, false_or]
      have hInv'' : G.toInstance.Inv (Finset.univ \ ((x :: xs).erase u).toFinset)
          (relaxEdgesWith (fun a b : ℕ∞ ↦ decide (a < b)) (fun (x : ℕ∞) (w : ℕ) ↦ x + (w : ℕ∞))
            u (G.adj u) d) :=
        hset.symm ▸ (relaxEdgesBasicNat_eq_relax G d u).symm ▸ hInv'
      intro v
      unfold dijkstraLoopWith
      exact dijkstraLoopBasicNat_eq_dist G ((x :: xs).erase u) (hnodup.erase u) _ hInv'' v
termination_by unvisited.length
decreasing_by
  rw [List.length_erase_of_mem hu_mem]
  exact Nat.sub_lt (List.length_pos_of_mem hu_mem) Nat.one_pos

/-- `dijkstraBasic` computes exact shortest-path distances on every
`Cslib.Algorithms.Dijkstra.ListInstance`. -/
theorem dijkstraBasic_correct (G : ListInstance) (v : Fin G.n) :
    (dijkstraBasic G.adj G.source v : ℕ∞) = G.dist G.source v := by
  have hS : Finset.univ \ (List.finRange G.n).toFinset = (∅ : Finset (Fin G.n)) := by
    ext w
    simp only [Finset.mem_sdiff, Finset.mem_univ, List.mem_toFinset, List.mem_finRange,
      not_true_eq_false, and_false, Finset.notMem_empty]
  have hInv : G.toInstance.Inv (Finset.univ \ (List.finRange G.n).toFinset)
      (initDistBasic G.source) :=
    hS.symm ▸ Instance.Inv.init G.toInstance
  exact dijkstraLoopBasicNat_eq_dist G (List.finRange G.n) (List.nodup_finRange G.n)
    (initDistBasic G.source) hInv v

/-- **Main Correctness Theorem (`main.tex:78, 169-203`)**: On every weighted directed graph
`G : Cslib.Algorithms.Dijkstra.ListInstance`, `dijkstraAbs` computes the exact shortest-path
distance `G.dist G.source v` for every vertex `v` (`finite d` when reachable at distance `d`,
and `absInf` when unreachable). -/
theorem dijkstraAbs_correct (G : ListInstance) (v : Fin G.n) :
    (toWithTop (dijkstraAbs G.adj G.source v) : ℕ∞) = G.dist G.source v := by
  rw [dijkstraAbs_equiv_dijkstraBasic]
  exact dijkstraBasic_correct G v

/-- Reachability characterization: `dijkstraAbs` returns `absInf` iff `G.dist G.source v = ⊤`. -/
theorem dijkstraAbs_eq_absInf_iff (G : ListInstance) (v : Fin G.n) :
    dijkstraAbs G.adj G.source v = .absInf ↔ G.dist G.source v = ⊤ := by
  rw [← dijkstraAbs_correct G v]
  cases dijkstraAbs G.adj G.source v with
  | finite d =>
    simp only [reduceCtorEq, toWithTop_finite, false_iff]
    exact ENat.natCast_ne_top d
  | absInf =>
    simp only [toWithTop_absInf]
    exact ⟨fun _ ↦ rfl, fun _ ↦ trivial⟩

/-- Finite-distance characterization: `dijkstraAbs` returns `finite d` iff `G.dist G.source v = d`.
-/
theorem dijkstraAbs_eq_finite_iff (G : ListInstance) (v : Fin G.n) (d : ℕ) :
    dijkstraAbs G.adj G.source v = .finite d ↔ G.dist G.source v = (d : ℕ∞) := by
  rw [← dijkstraAbs_correct G v]
  cases dijkstraAbs G.adj G.source v with
  | finite d' =>
    simp only [AbsInfVal.finite.injEq, toWithTop_finite]
    exact ENat.natCast_inj.symm
  | absInf =>
    simp only [reduceCtorEq, toWithTop_absInf, false_iff]
    exact ENat.top_ne_natCast d

/-- **Agreement with `CslibFrontier`'s Interface Client (`Cslib.Algorithms.Lean.Dijkstra`)**:
For every `ListInstance` fitting in key/value bounds `K, V`, `dijkstraAbs` agrees vertex-by-vertex
with the distance map computed by `Cslib.Algorithms.Lean.Dijkstra.dijkstra`. -/
theorem dijkstraAbs_eq_cslib_dijkstra_client (G : ListInstance) {K V : ℕ}
    (hK : G.n * G.maxWeight ≤ K) (hV : G.n * G.maxWeight < V) :
    ∃ dist : Cslib.DataStructure.Dictionary.State G.n,
      (Cslib.Algorithms.Lean.Dijkstra.spec G.n K V).clientState
        (Cslib.Algorithms.Lean.Dijkstra.init G)
        (Cslib.Algorithms.Lean.Dijkstra.dijkstra G.source) =
        (Cslib.DataStructure.PriorityQueue.IndexedMinPQ.empty G.n, dist, G.adj) ∧
      (∀ v d, dist v = some d ↔ dijkstraAbs G.adj G.source v = .finite d) ∧
      (∀ v, dist v = none ↔ dijkstraAbs G.adj G.source v = .absInf) := by
  obtain ⟨_, dist, hstate, hdist⟩ := Cslib.Algorithms.Lean.Dijkstra.dijkstra_correct G hK hV
  refine ⟨dist, hstate, ?_, ?_⟩
  · intro v d
    rw [hdist v d, dijkstraAbs_eq_finite_iff]
  · intro v
    rw [dijkstraAbs_eq_absInf_iff]
    cases hdv : dist v with
    | none =>
      simp only [true_iff]
      cases hgd : G.dist G.source v with
      | top => rfl
      | coe d =>
        have := (hdist v d).mpr hgd
        rw [hdv] at this
        cases this
    | some d =>
      simp only [reduceCtorEq, false_iff]
      have := (hdist v d).mp hdv
      rw [this]
      exact ENat.natCast_ne_top d

/-! ### Exact Comparison Count & Coercion-Elimination Instrumentation -/

/-- Exact number of `<` comparisons executed during `dijkstraLoopWith` (`xs.length` comparisons
in `pickMinAux` plus `(adj current).length` comparisons in edge relaxation per iteration). -/
def dijkstraLoopComparisons {n : ℕ} {W : Type u} {D : Type v}
    (lt : D → D → Bool) (addW : D → W → D) (adj : Fin n → List (Fin n × W))
    (unvisited : List (Fin n)) (dist : Fin n → D) : ℕ :=
  match unvisited with
  | [] => 0
  | x :: xs =>
    let current := pickMinAux lt dist x xs
    let dist' := relaxEdgesWith lt addW current (adj current) dist
    xs.length + (adj current).length +
      dijkstraLoopComparisons lt addW adj ((x :: xs).erase current) dist'
termination_by unvisited.length
decreasing_by
  have hmem : pickMinAux lt dist x xs ∈ x :: xs := pickMinAux_mem lt dist x xs
  rw [List.length_erase_of_mem hmem]
  exact Nat.sub_lt (List.length_pos_of_mem hmem) Nat.one_pos

/-- Total `<` comparisons executed by `dijkstraAbs` on `(adj, source)`. -/
def dijkstraComparisons {n : ℕ} {W : Type u} [LinearOrder W] [AddMonoid W]
    (adj : Fin n → List (Fin n × W)) (source : Fin n) : ℕ :=
  dijkstraLoopComparisons pyLt (fun d w ↦ absInfAddLeft d (.finite w))
    adj (List.finRange n) (initDistAbs source)

/-- Exact number of `<` comparisons in `dijkstraLoopWith` on any duplicate-free list `unvisited`
equals `unvisited.length * (unvisited.length - 1) / 2 + ∑ v ∈ unvisited.toFinset, (adj v).length`.
-/
private theorem dijkstraLoopComparisons_eq {n : ℕ} {W : Type u} {D : Type v}
    (lt : D → D → Bool) (addW : D → W → D) (adj : Fin n → List (Fin n × W))
    (unvisited : List (Fin n)) (hnodup : unvisited.Nodup) (dist : Fin n → D) :
    dijkstraLoopComparisons lt addW adj unvisited dist =
      unvisited.length * (unvisited.length - 1) / 2 +
        ∑ v ∈ unvisited.toFinset, (adj v).length := by
  match unvisited with
  | [] =>
    simp only [dijkstraLoopComparisons, List.length_nil, Nat.zero_mul, Nat.zero_div,
      List.toFinset_nil, Finset.sum_empty, add_zero]
  | x :: xs =>
    set u := pickMinAux lt dist x xs
    have hu_mem : u ∈ x :: xs := pickMinAux_mem lt dist x xs
    have hlen_erase : ((x :: xs).erase u).length = xs.length := by
      rw [List.length_erase_of_mem hu_mem]
      simp only [List.length_cons, Nat.add_sub_cancel]
    have hset_erase : ((x :: xs).erase u).toFinset = (x :: xs).toFinset.erase u := by
      ext w
      simp only [List.mem_toFinset, hnodup.mem_erase_iff, Finset.mem_erase]
    have hsum : ∑ v ∈ (x :: xs).toFinset, (adj v).length =
        (adj u).length + ∑ v ∈ ((x :: xs).erase u).toFinset, (adj v).length := by
      rw [hset_erase, Finset.add_sum_erase (x :: xs).toFinset (fun v ↦ (adj v).length)
        (List.mem_toFinset.mpr hu_mem)]
    have htri : (xs.length + 1) * xs.length / 2 =
        xs.length + xs.length * (xs.length - 1) / 2 := by
      cases hk : xs.length with
      | zero => rfl
      | succ k =>
        have h1 : (k + 1 + 1) * (k + 1) = 2 * (k + 1) + (k + 1) * k := by ring
        rw [h1, Nat.add_sub_cancel, Nat.mul_add_div (by decide : 0 < 2)]
    have hrec := dijkstraLoopComparisons_eq lt addW adj ((x :: xs).erase u) (hnodup.erase u)
      (relaxEdgesWith lt addW u (adj u) dist)
    unfold dijkstraLoopComparisons
    change xs.length + (adj u).length +
        dijkstraLoopComparisons lt addW adj ((x :: xs).erase u)
          (relaxEdgesWith lt addW u (adj u) dist) = _
    rw [hrec, hlen_erase, hsum, List.length_cons, Nat.add_sub_cancel, htri]
    omega
termination_by unvisited.length
decreasing_by
  rw [List.length_erase_of_mem hu_mem]
  exact Nat.sub_lt (List.length_pos_of_mem hu_mem) Nat.one_pos

/-- **Exact Comparison Complexity (`main.tex:174-203`)**: On a graph with `n` vertices and
`m = ∑ u, (adj u).length` edges, `dijkstra_abs` (and identically `dijkstra_basic`) executes
exactly `n * (n - 1) / 2 + m` distance comparisons. -/
theorem dijkstraComparisons_eq {n : ℕ} {W : Type u} [LinearOrder W] [AddMonoid W]
    (adj : Fin n → List (Fin n × W)) (source : Fin n) :
    dijkstraComparisons adj source = n * (n - 1) / 2 + ∑ u : Fin n, (adj u).length := by
  have h := dijkstraLoopComparisons_eq pyLt (fun d w ↦ absInfAddLeft d (.finite w))
    adj (List.finRange n) (List.nodup_finRange n) (initDistAbs source)
  have hfin : (List.finRange n).toFinset = Finset.univ := by
    ext w
    simp only [List.mem_toFinset, List.mem_finRange, Finset.mem_univ]
  rw [List.length_finRange, hfin] at h
  exact h

/-- Accumulate `opCoercions r` across all comparisons in `pickMinAux`. -/
def pickMinCoercions {V : Type u} {W : Type v} [LinearOrder W]
    (r : InfRepr) (dist : V → AbsInfVal W) : V → List V → ℕ
  | _, [] => 0
  | best, y :: ys =>
    opCoercions r (dist y) (dist best) +
      pickMinCoercions r dist (if pyLt (dist y) (dist best) then y else best) ys

/-- Accumulate `opCoercions r` across all additions (`d u + w`) and relaxation comparisons
(`newDist < d neighbor`) in `relaxEdgesWith`. -/
def relaxCoercions {n : ℕ} {W : Type u} [LinearOrder W] [Add W]
    (r : InfRepr) (u : Fin n) : List (Fin n × W) → (Fin n → AbsInfVal W) → ℕ
  | [], _ => 0
  | e :: es, d =>
    let newDist := absInfAddLeft (d u) (.finite e.2)
    let stepCost := opCoercions r (d u) (.finite e.2) + opCoercions r newDist (d e.1)
    let d' := if pyLt newDist (d e.1) then Function.update d e.1 newDist else d
    stepCost + relaxCoercions r u es d'

/-- Accumulate `opCoercions r` across an entire execution of `dijkstraLoopWith`. -/
def dijkstraLoopCoercions {n : ℕ} {W : Type u} [LinearOrder W] [AddMonoid W]
    (r : InfRepr) (adj : Fin n → List (Fin n × W))
    (unvisited : List (Fin n)) (dist : Fin n → AbsInfVal W) : ℕ :=
  match unvisited with
  | [] => 0
  | x :: xs =>
    let current := pickMinAux pyLt dist x xs
    let minCost := pickMinCoercions r dist x xs
    let relCost := relaxCoercions r current (adj current) dist
    let dist' := relaxEdgesWith pyLt (fun d w ↦ absInfAddLeft d (.finite w))
      current (adj current) dist
    minCost + relCost + dijkstraLoopCoercions r adj ((x :: xs).erase current) dist'
termination_by unvisited.length
decreasing_by
  have hmem : pickMinAux pyLt dist x xs ∈ x :: xs := pickMinAux_mem pyLt dist x xs
  rw [List.length_erase_of_mem hmem]
  exact Nat.sub_lt (List.length_pos_of_mem hmem) Nat.one_pos

/-- Total Python `int`-to-`float` coercions incurred across a full Dijkstra execution under
representation `r ∈ {floatInf, absInf}` (`main.tex:66, 89`). -/
def dijkstraRunCoercions {n : ℕ} {W : Type u} [LinearOrder W] [AddMonoid W]
    (r : InfRepr) (adj : Fin n → List (Fin n × W)) (source : Fin n) : ℕ :=
  dijkstraLoopCoercions r adj (List.finRange n) (initDistAbs source)

private theorem pickMinCoercions_absInf {V : Type u} {W : Type v} [LinearOrder W]
    (dist : V → AbsInfVal W) (best : V) (xs : List V) :
    pickMinCoercions .absInf dist best xs = 0 := by
  induction xs generalizing best with
  | nil => rfl
  | cons y ys ih =>
    simp only [pickMinCoercions, opCoercions_absInf, zero_add]
    exact ih _

private theorem relaxCoercions_absInf {n : ℕ} {W : Type u} [LinearOrder W] [Add W]
    (u : Fin n) (es : List (Fin n × W)) (d : Fin n → AbsInfVal W) :
    relaxCoercions .absInf u es d = 0 := by
  induction es generalizing d with
  | nil => rfl
  | cons e es ih =>
    simp only [relaxCoercions, opCoercions_absInf, zero_add]
    exact ih _

private theorem dijkstraLoopCoercions_absInf {n : ℕ} {W : Type u} [LinearOrder W] [AddMonoid W]
    (adj : Fin n → List (Fin n × W)) (unvisited : List (Fin n)) (dist : Fin n → AbsInfVal W) :
    dijkstraLoopCoercions .absInf adj unvisited dist = 0 := by
  match unvisited with
  | [] => simp only [dijkstraLoopCoercions]
  | x :: xs =>
    have hmem : pickMinAux pyLt dist x xs ∈ x :: xs := pickMinAux_mem pyLt dist x xs
    unfold dijkstraLoopCoercions
    simp only [pickMinCoercions_absInf, relaxCoercions_absInf, zero_add]
    exact dijkstraLoopCoercions_absInf adj ((x :: xs).erase (pickMinAux pyLt dist x xs)) _
termination_by unvisited.length
decreasing_by
  rw [List.length_erase_of_mem hmem]
  exact Nat.sub_lt (List.length_pos_of_mem hmem) Nat.one_pos

/-- **Zero-Coercion Theorem (`main.tex:89`)**: `dijkstra_abs` executes with identically zero
`int`-to-`float` coercions on every graph. -/
theorem dijkstraRunCoercions_absInf {n : ℕ} {W : Type u} [LinearOrder W] [AddMonoid W]
    (adj : Fin n → List (Fin n × W)) (source : Fin n) :
    dijkstraRunCoercions .absInf adj source = 0 :=
  dijkstraLoopCoercions_absInf adj (List.finRange n) (initDistAbs source)

/-- When `best` already holds a finite distance and every remaining element of `xs` holds
`absInf`, `pickMinCoercions .floatInf` incurs exactly `xs.length` float coercions. -/
private theorem pickMinCoercions_floatInf_of_finite_vs_inf {V : Type u} {W : Type v}
    [LinearOrder W] (dist : V → AbsInfVal W) (best : V) (a : W) (hbest : dist best = .finite a)
    (xs : List V) (hxs : ∀ y ∈ xs, dist y = .absInf) :
    pickMinCoercions .floatInf dist best xs = xs.length := by
  induction xs with
  | nil => rfl
  | cons y ys ih =>
    have hy : dist y = .absInf := hxs y List.mem_cons_self
    have hlt : pyLt (dist y) (dist best) = false := by
      rw [hy, hbest, pyLt_eq_decide_toWithTop]
      simp only [toWithTop_absInf, toWithTop_finite, not_top_lt, decide_false]
    have hcost : opCoercions .floatInf (dist y) (dist best) = 1 := by
      rw [hy, hbest, opCoercions_floatInf_absInf_finite]
    simp only [pickMinCoercions, hcost, hlt, Bool.false_eq_true, ↓reduceIte, List.length_cons]
    rw [ih (fun z hz ↦ hxs z (List.mem_cons_of_mem y hz))]
    omega

/-- In a `pickMin` scan where `best` holds `absInf` and `xs` contains some finite element,
`pickMinCoercions .floatInf` is strictly positive (`≥ 1`). -/
private theorem pickMinCoercions_floatInf_pos_of_exists_finite {V : Type u} {W : Type v}
    [LinearOrder W] (dist : V → AbsInfVal W) (best : V) (hbest : dist best = .absInf)
    (xs : List V) (hex : ∃ z ∈ xs, ∃ a : W, dist z = .finite a) :
    1 ≤ pickMinCoercions .floatInf dist best xs := by
  induction xs generalizing best with
  | nil =>
    rcases hex with ⟨_, hmem, _⟩
    cases hmem
  | cons y ys ih =>
    rcases hex with ⟨z, hz, a, hza⟩
    rcases List.mem_cons.mp hz with rfl | hzys
    · have hcost : opCoercions .floatInf (dist z) (dist best) = 1 := by
        rw [hza, hbest, opCoercions_floatInf_finite_absInf]
      simp only [pickMinCoercions, hcost]
      omega
    · cases hdy : dist y with
      | finite b =>
        have hcost : opCoercions .floatInf (dist y) (dist best) = 1 := by
          rw [hdy, hbest, opCoercions_floatInf_finite_absInf]
        simp only [pickMinCoercions, hcost]
        omega
      | absInf =>
        have hlt : pyLt (dist y) (dist best) = false := by
          rw [hdy, hbest, pyLt_eq_decide_toWithTop]
          simp only [toWithTop_absInf, lt_self_iff_false, decide_false]
        simp only [pickMinCoercions, hlt, Bool.false_eq_true, ↓reduceIte]
        have hrec := ih best hbest ⟨z, hzys, a, hza⟩
        omega

/-- **Strict Coercion Elimination (`main.tex:66, 89`)**: On every graph with `n ≥ 2` vertices,
`dijkstra_basic` with `float('inf')` incurs strictly positive float coercions, whereas
`dijkstra_abs` incurs `0`. -/
theorem dijkstraRunCoercions_floatInf_pos {n : ℕ} {W : Type u} [LinearOrder W] [AddMonoid W]
    (hn : 2 ≤ n) (adj : Fin n → List (Fin n × W)) (source : Fin n) :
    0 < dijkstraRunCoercions .floatInf adj source := by
  cases n with
  | zero => omega
  | succ m =>
    cases hfin : List.finRange (m + 1) with
    | nil =>
      have hlen := congrArg List.length hfin
      simp only [List.length_finRange, List.length_nil] at hlen
      omega
    | cons x xs =>
      have hmin_ge : 1 ≤ pickMinCoercions .floatInf (initDistAbs (W := W) source) x xs := by
        by_cases hxs : x = source
        · have hx0 : initDistAbs (W := W) source x = .finite (0 : W) := by
            rw [hxs, initDistAbs, Function.update_self]
          have hrest : ∀ y ∈ xs, initDistAbs (W := W) source y = .absInf := by
            intro y hy
            have hnd := List.nodup_finRange (m + 1)
            rw [hfin, List.nodup_cons] at hnd
            have hne : y ≠ source := by
              intro hEq
              rw [hEq, ← hxs] at hy
              exact hnd.1 hy
            simp only [initDistAbs, Function.update_of_ne hne]
          rw [pickMinCoercions_floatInf_of_finite_vs_inf _ x (0 : W) hx0 xs hrest]
          have hlen := congrArg List.length hfin
          simp only [List.length_finRange, List.length_cons] at hlen
          omega
        · have hxinf : initDistAbs (W := W) source x = .absInf := by
            simp only [initDistAbs, Function.update_of_ne hxs]
          have hsmem : source ∈ xs := by
            have hall : source ∈ List.finRange (m + 1) := List.mem_finRange source
            rw [hfin, List.mem_cons] at hall
            exact hall.resolve_left (Ne.symm hxs)
          exact pickMinCoercions_floatInf_pos_of_exists_finite _ x hxinf xs
            ⟨source, hsmem, (0 : W), by simp only [initDistAbs, Function.update_self]⟩
      unfold dijkstraRunCoercions
      rw [hfin]
      rw [dijkstraLoopCoercions]
      omega

end Papers.arxiv_2504_04302

end

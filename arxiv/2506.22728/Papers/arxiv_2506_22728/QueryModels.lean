module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haruki Umezaki, Hiroki Shibata, Dominik
   Köppl, Yuto Nakashima, Shunsuke Inenaga, Hideo Bannai, "Counting Distinct (Non-)Crossing
   Substrings in Optimal Time", arXiv:2506.22728, https://arxiv.org/abs/2506.22728. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Algorithms.Lean.Query.FreeM
public import Cslib.Algorithms.Lean.TimeM
public import CslibFrontier.Algorithms.Lean.ZFunction.Basic

import CslibFrontier.Foundations.Data.List.CommonPrefix
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith

/-!
# Equality-Testing and Comparison Query Models & Linear-Time Equality Z-Scan

This module formalizes the deterministic equality-testing and comparison decision-tree models
used in Sections 2, 4, 5, 6, and Appendix A of Umezaki et al. (`arXiv:2506.22728`), built on
`Cslib.FreeM` and `Cslib.Algorithms.Lean.TimeM`.

## Main definitions

* `EqQuery n`: index-based equality-testing oracle signature for length-`n` inputs.
* `CmpQuery n`: index-based `≤`-comparison oracle signature for length-`n` inputs.
* `EqStepOp n`: combined equality-testing and unit-cost RAM step signature (enforcing
  type-theoretically that algorithms inspect alphabet symbols exclusively via equality tests).
* `eqQueryCount`, `ramStepCount`, `liftTimeM`, `toEqQuery`.
* `zScanEqM`: linear-time equality-testing Z-algorithm on virtual index arrays
  `Array (Option (Fin n))` computing `Cslib.Algorithms.Lean.ZFunction.zFunction` in
  `≤ 3 * s.size + 1` RAM steps and equality tests.

## Main results

* `eval_eq_of_eqOracle_agree`, `eval_eq_of_cmpOracle_agree`: transcript-agreement invariance.
* `zScanEqM_eval`: correctness of `zScanEqM` against `Cslib.Algorithms.Lean.ZFunction.zFunction`.
* `zScanEqM_ramStepCount_le`, `zScanEqM_eqQueryCount_le`: linear RAM step and equality-test bounds.
-/

public section

namespace Papers.arxiv_2506_22728

open Cslib Cslib.Algorithms.Lean Cslib.Algorithms.Lean.ZFunction

/-! ### Pure equality-testing query model (`EqQuery`) -/

/-- Query signature for deterministic equality-testing algorithms on inputs of length `n`:
the algorithm may only ask whether input positions `i` and `j` hold equal symbols. -/
inductive EqQuery (n : ℕ) : Type → Type where
  | eq (i j : Fin n) : EqQuery n Bool

/-- Lift a single equality test into `FreeM (EqQuery n)`. -/
def EqQuery.ask {n : ℕ} (i j : Fin n) : FreeM (EqQuery n) Bool :=
  FreeM.lift (.eq i j)

/-- The honest equality oracle induced by a length-`n` string `w : Fin n → α`. -/
def eqOracle {n : ℕ} {α : Type*} [DecidableEq α] (w : Fin n → α) :
    {ι : Type} → EqQuery n ι → ι
  | _, .eq i j => decide (w i = w j)

theorem eqOracle_eq {n : ℕ} {α : Type*} [DecidableEq α] (w : Fin n → α) (i j : Fin n) :
    eqOracle w (.eq i j) = decide (w i = w j) := by
  unfold eqOracle
  rfl

/-- The list of index pairs `(i, j)` queried during the execution of `p` under `oracle`. -/
def eqQueriedPairs {n : ℕ} {γ : Type} (oracle : {ι : Type} → EqQuery n ι → ι) :
    FreeM (EqQuery n) γ → List (Fin n × Fin n)
  | .pure _ => []
  | .liftBind (.eq i j) cont =>
      (i, j) :: eqQueriedPairs oracle (cont (oracle (.eq i j)))

theorem eqQueriedPairs_pure {n : ℕ} {γ : Type}
    (oracle : {ι : Type} → EqQuery n ι → ι) (a : γ) :
    eqQueriedPairs oracle (pure a : FreeM (EqQuery n) γ) = [] := by
  unfold eqQueriedPairs
  rfl

theorem eqQueriedPairs_liftBind {n : ℕ} {γ : Type}
    (oracle : {ι : Type} → EqQuery n ι → ι) (i j : Fin n) (cont : Bool → FreeM (EqQuery n) γ) :
    eqQueriedPairs oracle (.liftBind (.eq i j) cont) =
      (i, j) :: eqQueriedPairs oracle (cont (oracle (.eq i j))) := by
  rw [eqQueriedPairs]

theorem length_eqQueriedPairs {n : ℕ} {γ : Type}
    (oracle : {ι : Type} → EqQuery n ι → ι) (p : FreeM (EqQuery n) γ) :
    (eqQueriedPairs oracle p).length = p.countQueries oracle := by
  induction p with
  | pure a =>
    rw [eqQueriedPairs_pure, List.length_nil, FreeM.countQueries_pure]
  | lift_bind op cont ih =>
    cases op with
    | eq i j =>
      change ((i, j) :: eqQueriedPairs oracle (cont (oracle (.eq i j)))).length =
        1 + (cont (oracle (.eq i j))).countQueries oracle
      rw [List.length_cons, ih (oracle (.eq i j))]
      omega

theorem eqQueriedPairs_eq_of_agree {n : ℕ} {γ : Type}
    (oracle oracle' : {ι : Type} → EqQuery n ι → ι) (p : FreeM (EqQuery n) γ)
    (hagree : ∀ i j, (i, j) ∈ eqQueriedPairs oracle p →
      oracle (.eq i j) = oracle' (.eq i j)) :
    eqQueriedPairs oracle' p = eqQueriedPairs oracle p := by
  induction p with
  | pure a => rfl
  | lift_bind op cont ih =>
    cases op with
    | eq i j =>
      have hij : oracle (.eq i j) = oracle' (.eq i j) :=
        hagree i j (List.mem_cons_self ..)
      change (i, j) :: eqQueriedPairs oracle' (cont (oracle' (.eq i j))) =
        (i, j) :: eqQueriedPairs oracle (cont (oracle (.eq i j)))
      rw [← hij]
      congr 1
      exact ih (oracle (.eq i j)) fun a b hab =>
        hagree a b (List.mem_cons_of_mem _ hab)

theorem eval_eq_of_eqOracle_agree {n : ℕ} {γ : Type}
    (oracle oracle' : {ι : Type} → EqQuery n ι → ι) (p : FreeM (EqQuery n) γ)
    (hagree : ∀ i j, (i, j) ∈ eqQueriedPairs oracle p →
      oracle (.eq i j) = oracle' (.eq i j)) :
    p.eval oracle' = p.eval oracle := by
  induction p with
  | pure a => rfl
  | lift_bind op cont ih =>
    cases op with
    | eq i j =>
      have hij : oracle (.eq i j) = oracle' (.eq i j) :=
        hagree i j (List.mem_cons_self ..)
      change (cont (oracle' (.eq i j))).eval oracle' = (cont (oracle (.eq i j))).eval oracle
      rw [← hij]
      exact ih (oracle (.eq i j)) fun a b hab =>
        hagree a b (List.mem_cons_of_mem _ hab)

/-! ### Pure comparison query model (`CmpQuery`) -/

/-- Query signature for deterministic comparison algorithms on inputs of length `n`:
the algorithm may only ask whether `w[i] ≤ w[j]`. -/
inductive CmpQuery (n : ℕ) : Type → Type where
  | le (i j : Fin n) : CmpQuery n Bool

/-- Lift a single `≤` comparison into `FreeM (CmpQuery n)`. -/
def CmpQuery.ask {n : ℕ} (i j : Fin n) : FreeM (CmpQuery n) Bool :=
  FreeM.lift (.le i j)

/-- The honest comparison oracle induced by a length-`n` string `w : Fin n → α`. -/
def cmpOracle {n : ℕ} {α : Type*} [LinearOrder α] (w : Fin n → α) :
    {ι : Type} → CmpQuery n ι → ι
  | _, .le i j => decide (w i ≤ w j)

theorem cmpOracle_le {n : ℕ} {α : Type*} [LinearOrder α] (w : Fin n → α) (i j : Fin n) :
    cmpOracle w (.le i j) = decide (w i ≤ w j) := by
  unfold cmpOracle
  rfl

/-- The list of index pairs `(i, j)` compared during the execution of `p` under `oracle`. -/
def cmpQueriedPairs {n : ℕ} {γ : Type} (oracle : {ι : Type} → CmpQuery n ι → ι) :
    FreeM (CmpQuery n) γ → List (Fin n × Fin n)
  | .pure _ => []
  | .liftBind (.le i j) cont =>
      (i, j) :: cmpQueriedPairs oracle (cont (oracle (.le i j)))

theorem cmpQueriedPairs_pure {n : ℕ} {γ : Type}
    (oracle : {ι : Type} → CmpQuery n ι → ι) (a : γ) :
    cmpQueriedPairs oracle (pure a : FreeM (CmpQuery n) γ) = [] := by
  unfold cmpQueriedPairs
  rfl

theorem cmpQueriedPairs_liftBind {n : ℕ} {γ : Type}
    (oracle : {ι : Type} → CmpQuery n ι → ι) (i j : Fin n) (cont : Bool → FreeM (CmpQuery n) γ) :
    cmpQueriedPairs oracle (.liftBind (.le i j) cont) =
      (i, j) :: cmpQueriedPairs oracle (cont (oracle (.le i j))) := by
  rw [cmpQueriedPairs]

theorem length_cmpQueriedPairs {n : ℕ} {γ : Type}
    (oracle : {ι : Type} → CmpQuery n ι → ι) (p : FreeM (CmpQuery n) γ) :
    (cmpQueriedPairs oracle p).length = p.countQueries oracle := by
  induction p with
  | pure a =>
    change ([] : List (Fin n × Fin n)).length = 0
    rfl
  | lift_bind op cont ih =>
    cases op with
    | le i j =>
      change ((i, j) :: cmpQueriedPairs oracle (cont (oracle (.le i j)))).length =
        1 + (cont (oracle (.le i j))).countQueries oracle
      rw [List.length_cons, ih (oracle (.le i j))]
      omega

theorem eval_eq_of_cmpOracle_agree {n : ℕ} {γ : Type}
    (oracle oracle' : {ι : Type} → CmpQuery n ι → ι) (p : FreeM (CmpQuery n) γ)
    (hagree : ∀ i j, (i, j) ∈ cmpQueriedPairs oracle p →
      oracle (.le i j) = oracle' (.le i j)) :
    p.eval oracle' = p.eval oracle := by
  induction p with
  | pure a => rfl
  | lift_bind op cont ih =>
    cases op with
    | le i j =>
      have hij : oracle (.le i j) = oracle' (.le i j) :=
        hagree i j (List.mem_cons_self ..)
      change (cont (oracle' (.le i j))).eval oracle' = (cont (oracle (.le i j))).eval oracle
      rw [← hij]
      exact ih (oracle (.le i j)) fun a b hab =>
        hagree a b (List.mem_cons_of_mem _ hab)

theorem cmpQueriedPairs_eq_of_agree {n : ℕ} {γ : Type}
    (oracle oracle' : {ι : Type} → CmpQuery n ι → ι) (p : FreeM (CmpQuery n) γ)
    (hagree : ∀ i j, (i, j) ∈ cmpQueriedPairs oracle p →
      oracle (.le i j) = oracle' (.le i j)) :
    cmpQueriedPairs oracle' p = cmpQueriedPairs oracle p := by
  induction p with
  | pure a => rfl
  | lift_bind op cont ih =>
    cases op with
    | le i j =>
      have hij : oracle (.le i j) = oracle' (.le i j) :=
        hagree i j (List.mem_cons_self ..)
      change (i, j) :: cmpQueriedPairs oracle' (cont (oracle' (.le i j))) =
        (i, j) :: cmpQueriedPairs oracle (cont (oracle (.le i j)))
      rw [← hij]
      congr 1
      exact ih (oracle (.le i j)) fun a b hab =>
        hagree a b (List.mem_cons_of_mem _ hab)

/-! ### Combined equality-testing + RAM-step signature (`EqStepOp`) -/

/-- Operations of a unit-cost RAM algorithm in the equality-testing model on a length-`n` input:
`.eq i j` performs one symbol equality test (and one RAM step), while `.tick` accounts for one
non-character RAM operation. -/
inductive EqStepOp (n : ℕ) : Type → Type where
  | eq (i j : Fin n) : EqStepOp n Bool
  | tick : EqStepOp n PUnit

/-- Honest oracle for `EqStepOp n` on input `w : Fin n → α`. -/
def eqStepOracle {n : ℕ} {α : Type*} [DecidableEq α] (w : Fin n → α) :
    {ι : Type} → EqStepOp n ι → ι
  | _, .eq i j => decide (w i = w j)
  | _, .tick => PUnit.unit

/-- Weight counting only symbol equality tests. -/
def eqQueryWeight {n : ℕ} : {ι : Type} → EqStepOp n ι → ℕ
  | _, .eq _ _ => 1
  | _, .tick => 0

/-- Weight counting all unit-cost RAM steps (including equality tests). -/
def ramStepWeight {n : ℕ} : {ι : Type} → EqStepOp n ι → ℕ
  | _, .eq _ _ => 1
  | _, .tick => 1

/-- Lift a single equality test into `FreeM (EqStepOp n)`. -/
def askEqStep {n : ℕ} (i j : Fin n) : FreeM (EqStepOp n) Bool :=
  FreeM.lift (.eq i j)

/-- Charge `1` RAM step without accessing input characters. -/
def tickStep {n : ℕ} : FreeM (EqStepOp n) PUnit :=
  FreeM.lift .tick

/-- Charge `k` RAM steps without accessing input characters. -/
def ticksStep {n : ℕ} : ℕ → FreeM (EqStepOp n) PUnit
  | 0 => pure PUnit.unit
  | k + 1 => tickStep >>= fun _ => ticksStep k

/-- Number of character equality tests performed by `p` on input `w`. -/
def eqQueryCount {n : ℕ} {α : Type*} {γ : Type} [DecidableEq α] (w : Fin n → α)
    (p : FreeM (EqStepOp n) γ) : ℕ :=
  p.cost (eqStepOracle w) eqQueryWeight

/-- Total unit-cost RAM steps performed by `p` on input `w`. -/
def ramStepCount {n : ℕ} {α : Type*} {γ : Type} [DecidableEq α] (w : Fin n → α)
    (p : FreeM (EqStepOp n) γ) : ℕ :=
  p.cost (eqStepOracle w) ramStepWeight

theorem eval_askEqStep {n : ℕ} {α : Type*} [DecidableEq α] (w : Fin n → α) (i j : Fin n) :
    (askEqStep i j).eval (eqStepOracle w) = decide (w i = w j) := by
  unfold askEqStep eqStepOracle
  rfl

theorem eqQueryCount_askEqStep {n : ℕ} {α : Type*} [DecidableEq α] (w : Fin n → α)
    (i j : Fin n) :
    eqQueryCount w (askEqStep i j) = 1 := by
  unfold eqQueryCount askEqStep eqQueryWeight
  rw [FreeM.cost_lift]

theorem ramStepCount_askEqStep {n : ℕ} {α : Type*} [DecidableEq α] (w : Fin n → α)
    (i j : Fin n) :
    ramStepCount w (askEqStep i j) = 1 := by
  unfold ramStepCount askEqStep ramStepWeight
  rw [FreeM.cost_lift]

theorem eval_tickStep {n : ℕ} {α : Type*} [DecidableEq α] (w : Fin n → α) :
    (tickStep (n := n)).eval (eqStepOracle w) = PUnit.unit := by
  unfold tickStep eqStepOracle
  rfl

theorem eqQueryCount_tickStep {n : ℕ} {α : Type*} [DecidableEq α] (w : Fin n → α) :
    eqQueryCount w (tickStep (n := n)) = 0 := by
  unfold eqQueryCount tickStep eqQueryWeight
  rw [FreeM.cost_lift]

theorem ramStepCount_tickStep {n : ℕ} {α : Type*} [DecidableEq α] (w : Fin n → α) :
    ramStepCount w (tickStep (n := n)) = 1 := by
  unfold ramStepCount tickStep ramStepWeight
  rw [FreeM.cost_lift]

theorem eqQueryCount_pure {n : ℕ} {α : Type*} {γ : Type} [DecidableEq α] (w : Fin n → α) (a : γ) :
    eqQueryCount w (pure a : FreeM (EqStepOp n) γ) = 0 := by
  unfold eqQueryCount
  exact FreeM.cost_pure _ _ a

theorem ramStepCount_pure {n : ℕ} {α : Type*} {γ : Type} [DecidableEq α] (w : Fin n → α) (a : γ) :
    ramStepCount w (pure a : FreeM (EqStepOp n) γ) = 0 := by
  unfold ramStepCount
  exact FreeM.cost_pure _ _ a

theorem eqQueryCount_bind {n : ℕ} {α : Type*} {β γ : Type} [DecidableEq α] (w : Fin n → α)
    (t : FreeM (EqStepOp n) β) (f : β → FreeM (EqStepOp n) γ) :
    eqQueryCount w (t >>= f) = eqQueryCount w t + eqQueryCount w (f (t.eval (eqStepOracle w))) :=
  FreeM.cost_bind (eqStepOracle w) eqQueryWeight t f

theorem ramStepCount_bind {n : ℕ} {α : Type*} {β γ : Type} [DecidableEq α] (w : Fin n → α)
    (t : FreeM (EqStepOp n) β) (f : β → FreeM (EqStepOp n) γ) :
    ramStepCount w (t >>= f) = ramStepCount w t + ramStepCount w (f (t.eval (eqStepOracle w))) :=
  FreeM.cost_bind (eqStepOracle w) ramStepWeight t f

theorem eval_ticksStep {n : ℕ} {α : Type*} [DecidableEq α] (w : Fin n → α) (k : ℕ) :
    (ticksStep (n := n) k).eval (eqStepOracle w) = PUnit.unit := by
  induction k with
  | zero =>
    unfold ticksStep
    exact FreeM.eval_pure _ _
  | succ k ih =>
    simp only [ticksStep, ih]

theorem eqQueryCount_ticksStep {n : ℕ} {α : Type*} [DecidableEq α] (w : Fin n → α) (k : ℕ) :
    eqQueryCount w (ticksStep (n := n) k) = 0 := by
  induction k with
  | zero =>
    unfold ticksStep
    exact eqQueryCount_pure w PUnit.unit
  | succ k ih =>
    rw [ticksStep, eqQueryCount_bind, eqQueryCount_tickStep, ih]

theorem ramStepCount_ticksStep {n : ℕ} {α : Type*} [DecidableEq α] (w : Fin n → α) (k : ℕ) :
    ramStepCount w (ticksStep (n := n) k) = k := by
  induction k with
  | zero =>
    unfold ticksStep
    exact ramStepCount_pure w PUnit.unit
  | succ k ih =>
    rw [ticksStep, ramStepCount_bind, ramStepCount_tickStep, ih]
    omega

theorem eqQueryCount_le_ramStepCount {n : ℕ} {α : Type*} {γ : Type} [DecidableEq α] (w : Fin n → α)
    (p : FreeM (EqStepOp n) γ) :
    eqQueryCount w p ≤ ramStepCount w p := by
  unfold eqQueryCount ramStepCount
  induction p with
  | pure a => exact le_rfl
  | lift_bind op cont ih =>
    cases op with
    | eq i j =>
      have h := ih (eqStepOracle w (.eq i j))
      change 1 + (cont (eqStepOracle w (.eq i j))).cost (eqStepOracle w) eqQueryWeight ≤
        1 + (cont (eqStepOracle w (.eq i j))).cost (eqStepOracle w) ramStepWeight
      omega
    | tick =>
      have h := ih PUnit.unit
      change 0 + (cont PUnit.unit).cost (eqStepOracle w) eqQueryWeight ≤
        1 + (cont PUnit.unit).cost (eqStepOracle w) ramStepWeight
      omega

/-- Lift a character-free `TimeM ℕ` computation into `FreeM (EqStepOp n)` with `0` equality tests
and identical RAM step count. -/
def liftTimeM {n : ℕ} {γ : Type} (m : TimeM ℕ γ) : FreeM (EqStepOp n) γ :=
  ticksStep m.time >>= fun _ => pure m.ret

theorem eval_liftTimeM {n : ℕ} {α : Type*} {γ : Type} [DecidableEq α] (w : Fin n → α)
    (m : TimeM ℕ γ) :
    (liftTimeM (n := n) m).eval (eqStepOracle w) = m.ret := by
  simp only [liftTimeM, FreeM.eval_bind, FreeM.eval_pure]

theorem eqQueryCount_liftTimeM {n : ℕ} {α : Type*} {γ : Type} [DecidableEq α] (w : Fin n → α)
    (m : TimeM ℕ γ) :
    eqQueryCount w (liftTimeM (n := n) m) = 0 := by
  simp only [liftTimeM, eqQueryCount_bind, eqQueryCount_ticksStep, eqQueryCount_pure]

theorem ramStepCount_liftTimeM {n : ℕ} {α : Type*} {γ : Type} [DecidableEq α] (w : Fin n → α)
    (m : TimeM ℕ γ) :
    ramStepCount w (liftTimeM (n := n) m) = m.time := by
  simp only [liftTimeM, ramStepCount_bind, ramStepCount_ticksStep, ramStepCount_pure, Nat.add_zero]

/-- Erase `.tick` operations from a `FreeM (EqStepOp n)` program to obtain a pure
`FreeM (EqQuery n)` equality decision tree with identical semantics and query count. -/
def toEqQuery {n : ℕ} {γ : Type} : FreeM (EqStepOp n) γ → FreeM (EqQuery n) γ
  | .pure a => .pure a
  | .liftBind (.eq i j) cont => .liftBind (.eq i j) fun b => toEqQuery (cont b)
  | .liftBind .tick cont => toEqQuery (cont PUnit.unit)

theorem eval_toEqQuery {n : ℕ} {α : Type*} {γ : Type} [DecidableEq α] (w : Fin n → α)
    (p : FreeM (EqStepOp n) γ) :
    (toEqQuery p).eval (eqOracle w) = p.eval (eqStepOracle w) := by
  induction p with
  | pure a => rfl
  | lift_bind op cont ih =>
    cases op with
    | eq i j => exact ih (decide (w i = w j))
    | tick => exact ih PUnit.unit

theorem countQueries_toEqQuery {n : ℕ} {α : Type*} {γ : Type} [DecidableEq α] (w : Fin n → α)
    (p : FreeM (EqStepOp n) γ) :
    (toEqQuery p).countQueries (eqOracle w) = eqQueryCount w p := by
  unfold eqQueryCount
  induction p with
  | pure a => rfl
  | lift_bind op cont ih =>
    cases op with
    | eq i j =>
      change 1 + (toEqQuery (cont (decide (w i = w j)))).countQueries (eqOracle w) =
        1 + (cont (decide (w i = w j))).cost (eqStepOracle w) eqQueryWeight
      rw [ih (decide (w i = w j))]
    | tick =>
      change (toEqQuery (cont PUnit.unit)).countQueries (eqOracle w) =
        0 + (cont PUnit.unit).cost (eqStepOracle w) eqQueryWeight
      rw [Nat.zero_add, ih PUnit.unit]

/-! ### Linear-time equality-testing Z-algorithm on virtual index arrays -/

/-- Compare two virtual characters (`none` = fresh separator `#`, `some i` = `w[i]`) using at most
`1` equality query and `1` RAM step. -/
def cmpVirtualChar {n : ℕ} : Option (Fin n) → Option (Fin n) → FreeM (EqStepOp n) Bool
  | none, none => tickStep >>= fun _ => pure true
  | none, some _ => tickStep >>= fun _ => pure false
  | some _, none => tickStep >>= fun _ => pure false
  | some i, some j => askEqStep i j

theorem eval_cmpVirtualChar {n : ℕ} {α : Type*} [DecidableEq α] (w : Fin n → α)
    (a b : Option (Fin n)) :
    (cmpVirtualChar a b).eval (eqStepOracle w) = decide (a.map w = b.map w) := by
  cases a <;> cases b <;>
    simp only [cmpVirtualChar, FreeM.eval_bind, FreeM.eval_pure, eval_askEqStep,
      Option.map_none, Option.map_some, Option.some.injEq, reduceCtorEq, decide_true, decide_false]

theorem ramStepCount_cmpVirtualChar {n : ℕ} {α : Type*} [DecidableEq α] (w : Fin n → α)
    (a b : Option (Fin n)) :
    ramStepCount w (cmpVirtualChar a b) = 1 := by
  cases a <;> cases b <;>
    simp only [cmpVirtualChar, ramStepCount_bind, ramStepCount_tickStep, ramStepCount_pure,
      ramStepCount_askEqStep, Nat.add_zero]

/-- Equality-query Z-extension helper matching `Cslib.Algorithms.Lean.ZFunction.extend`. -/
private def zExtendM {n : ℕ} (s : Array (Option (Fin n))) (i h : ℕ) :
    FreeM (EqStepOp n) ℕ :=
  if hlt : h < s.size ∧ i + h < s.size then
    cmpVirtualChar (s[h]'hlt.1) (s[i + h]'hlt.2) >>= fun eq =>
      if eq then zExtendM s i (h + 1) else pure h
  else
    tickStep >>= fun _ => pure h
termination_by s.size - (i + h)

private theorem zExtendM_eval {n : ℕ} {α : Type*} [DecidableEq α] (w : Fin n → α)
    (s : Array (Option (Fin n))) (i h : ℕ) :
    (zExtendM s i h).eval (eqStepOracle w) =
      h + List.lcpLen ((s.toList.map (Option.map w)).drop h)
        ((s.toList.map (Option.map w)).drop (i + h)) := by
  fun_induction zExtendM s i h with
  | case1 h hlt ih =>
    simp only [FreeM.eval_bind, eval_cmpVirtualChar]
    split_ifs with heq
    · have heq' : (s[h]'hlt.1).map w = (s[i + h]'hlt.2).map w := of_decide_eq_true heq
      rw [ih]
      have h1 : h < (s.toList.map (Option.map w)).length := by simp [hlt.1]
      have h2 : i + h < (s.toList.map (Option.map w)).length := by simp [hlt.2]
      rw [List.drop_eq_getElem_cons h1, List.drop_eq_getElem_cons h2]
      simp only [List.getElem_map, Array.getElem_toList, heq', List.lcpLen_cons_cons_self]
      have hadd : i + (h + 1) = i + h + 1 := by omega
      rw [hadd]
      omega
    · have hne : (s[h]'hlt.1).map w ≠ (s[i + h]'hlt.2).map w :=
        of_decide_eq_false (Bool.eq_false_iff.mpr heq)
      rw [FreeM.eval_pure]
      have h1 : h < (s.toList.map (Option.map w)).length := by simp [hlt.1]
      have h2 : i + h < (s.toList.map (Option.map w)).length := by simp [hlt.2]
      rw [List.drop_eq_getElem_cons h1, List.drop_eq_getElem_cons h2]
      simp only [List.getElem_map, Array.getElem_toList, List.lcpLen_cons_cons, hne,
        ↓reduceIte, Nat.add_zero]
  | case2 h hlt =>
    simp only [FreeM.eval_bind, FreeM.eval_pure]
    have hl1 := List.lcpLen_le_length_left ((s.toList.map (Option.map w)).drop h)
      ((s.toList.map (Option.map w)).drop (i + h))
    have hl2 := List.lcpLen_le_length_right ((s.toList.map (Option.map w)).drop h)
      ((s.toList.map (Option.map w)).drop (i + h))
    simp only [List.length_drop, List.length_map, Array.length_toList] at hl1 hl2
    omega

private theorem zExtendM_ramStepCount_le {n : ℕ} {α : Type*} [DecidableEq α] (w : Fin n → α)
    (s : Array (Option (Fin n))) (i h : ℕ) :
    ramStepCount w (zExtendM s i h) ≤ ((zExtendM s i h).eval (eqStepOracle w) - h) + 1 := by
  fun_induction zExtendM s i h with
  | case1 h hlt ih =>
    simp only [ramStepCount_bind, ramStepCount_cmpVirtualChar, FreeM.eval_bind,
      eval_cmpVirtualChar]
    split_ifs with heq
    · have hstep := ih
      have hev := zExtendM_eval w s i (h + 1)
      omega
    · rw [ramStepCount_pure, FreeM.eval_pure]
      omega
  | case2 h hlt =>
    simp only [ramStepCount_bind, ramStepCount_tickStep, ramStepCount_pure,
      FreeM.eval_bind, FreeM.eval_pure]
    omega

/-- Equality-query Z-algorithm main loop matching `Cslib.Algorithms.Lean.ZFunction.zLoop`. -/
private def zLoopM {n : ℕ} (s : Array (Option (Fin n))) (i l r : ℕ) (z : Array ℕ) :
    FreeM (EqStepOp n) (Array ℕ) :=
  if i < s.size then
    if z.getD (i - l) 0 < r - i then
      tickStep >>= fun _ => zLoopM s (i + 1) l r (z.push (z.getD (i - l) 0))
    else
      tickStep >>= fun _ =>
        zExtendM s i (r - i) >>= fun k =>
          zLoopM s (i + 1) i (i + k) (z.push k)
  else
    pure z
termination_by s.size - i

private theorem z_push_getElem_eq {α : Type*} [DecidableEq α] {t : List α} {z : Array ℕ}
    {i v : ℕ} (hz : z.size = i)
    (hzs : ∀ (j : ℕ) (hj : j < i), z[j]'(hz ▸ hj) = List.lcpLen t (t.drop j))
    (hv : v = List.lcpLen t (t.drop i)) (j : ℕ) (hj : j < i + 1) :
    (z.push v)[j]'(by rw [Array.size_push, hz]; exact hj) = List.lcpLen t (t.drop j) := by
  rw [Array.getElem_push]
  split_ifs with hji
  · exact hzs j (hz ▸ hji)
  · rw [show j = i by omega]
    exact hv

private theorem zLoopM_eval {n : ℕ} {α : Type*} [DecidableEq α] (w : Fin n → α)
    (s : Array (Option (Fin n))) (i l r : ℕ) (z : Array ℕ)
    (hi1 : 1 ≤ i) (hi : i ≤ s.size) (hz : z.size = i)
    (hzs : ∀ (j : ℕ) (hj : j < i),
      z[j]'(hz ▸ hj) = List.lcpLen (s.toList.map (Option.map w))
        ((s.toList.map (Option.map w)).drop j))
    (hl : l < i) (hl0 : r = 0 ∨ 0 < l)
    (hrl : r ≤ l + List.lcpLen (s.toList.map (Option.map w))
      ((s.toList.map (Option.map w)).drop l))
    (hr : r ≤ s.size) :
    ((zLoopM s i l r z).eval (eqStepOracle w)).toList =
      zFunction (s.toList.map (Option.map w)) := by
  set t := s.toList.map (Option.map w)
  have htlen : t.length = s.size := by simp [t]
  fun_induction zLoopM s i l r z with
  | case3 i l r z his =>
    rw [FreeM.eval_pure]
    refine List.ext_getElem (by rw [Array.length_toList, length_zFunction, htlen]; omega)
      fun j h1 h2 => ?_
    rw [Array.getElem_toList, getElem_zFunction]
    exact hzs j (by rw [Array.length_toList] at h1; omega)
  | case1 i l r z his hcopy ih =>
    simp only [FreeM.eval_bind]
    have hir : i < r := by omega
    have hgetD : z.getD (i - l) 0 = List.lcpLen t (t.drop (i - l)) := by
      have hil : i - l < i := by omega
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (hz ▸ hil), Option.getD_some]
      exact hzs (i - l) hil
    have hbox := min_lcpLen_zBox t hl.le hir.le hrl
    have hval : z.getD (i - l) 0 = List.lcpLen t (t.drop i) := by omega
    exact ih (by omega) (by omega) (by rw [Array.size_push, hz]) (by omega) hl0 hr
      (z_push_getElem_eq hz hzs hval) hrl
  | case2 i l r z his hncopy ih =>
    simp only [FreeM.eval_bind]
    have hh : r - i ≤ List.lcpLen t (t.drop i) := by
      by_cases hir : i < r
      · have hil : i - l < i := by omega
        have hgetD : z.getD (i - l) 0 = List.lcpLen t (t.drop (i - l)) := by
          rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (hz ▸ hil), Option.getD_some]
          exact hzs (i - l) hil
        have hbox := min_lcpLen_zBox t hl.le hir.le hrl
        omega
      · simp [Nat.sub_eq_zero_of_le (Nat.not_lt.mp hir)]
    set k := (zExtendM s i (r - i)).eval (eqStepOracle w)
    have hk : k = List.lcpLen t (t.drop i) := by
      dsimp only [k]
      rw [zExtendM_eval]
      have hdrop := List.lcpLen_eq_add_lcpLen_drop hh
      rw [List.drop_drop] at hdrop
      exact hdrop.symm
    have hlen := List.lcpLen_le_length_right t (t.drop i)
    rw [List.length_drop, htlen] at hlen
    exact ih k (by omega) (by omega) (by rw [Array.size_push, hz]) (by omega) (Or.inr (by omega))
      (by rw [hk]; omega) (z_push_getElem_eq hz hzs hk) (by rw [hk])

private theorem zLoopM_ramStepCount_le {n : ℕ} {α : Type*} [DecidableEq α] (w : Fin n → α)
    (s : Array (Option (Fin n))) (i l r : ℕ) (z : Array ℕ)
    (hi : i ≤ s.size) (hr : r ≤ s.size) :
    ramStepCount w (zLoopM s i l r z) + r ≤ 2 * (s.size - i) + s.size := by
  fun_induction zLoopM s i l r z with
  | case3 i l r z his =>
    rw [ramStepCount_pure]
    omega
  | case1 i l r z his hcopy ih =>
    rw [ramStepCount_bind, ramStepCount_tickStep]
    have hrec := ih (by omega) hr
    omega
  | case2 i l r z his hncopy ih =>
    rw [ramStepCount_bind, ramStepCount_tickStep, ramStepCount_bind]
    set k := (zExtendM s i (r - i)).eval (eqStepOracle w)
    have hk_ev := zExtendM_eval w s i (r - i)
    have hk_le_s : i + k ≤ s.size := by
      have hl2 := List.lcpLen_le_length_right
        ((s.toList.map (Option.map w)).drop (r - i))
        ((s.toList.map (Option.map w)).drop (i + (r - i)))
      simp only [List.length_drop, List.length_map, Array.length_toList] at hl2
      dsimp only [k]
      rw [hk_ev]
      omega
    have hext := zExtendM_ramStepCount_le w s i (r - i)
    have hrec := ih k (by omega) hk_le_s
    have hkr : r - i ≤ k := by dsimp only [k]; rw [hk_ev]; omega
    omega

/-- Equality-testing Z-algorithm on a virtual index array `s : Array (Option (Fin n))`,
returning the exact Z-function of `s.map (Option.map w)` in `≤ 3 * s.size + 1` RAM steps and
equality tests. -/
def zScanEqM {n : ℕ} (s : Array (Option (Fin n))) : FreeM (EqStepOp n) (Array ℕ) :=
  tickStep >>= fun _ =>
    if s.size = 0 then pure #[] else zLoopM s 1 0 0 #[s.size]

theorem zScanEqM_eval {n : ℕ} {α : Type*} [DecidableEq α] (w : Fin n → α)
    (s : Array (Option (Fin n))) :
    ((zScanEqM s).eval (eqStepOracle w)).toList = zFunction (s.toList.map (Option.map w)) := by
  unfold zScanEqM
  simp only [FreeM.eval_bind]
  split_ifs with h0
  · rw [FreeM.eval_pure, Array.toList_empty, zFunction, List.length_map, Array.length_toList, h0,
      List.range_zero, List.map_nil]
  · refine zLoopM_eval w s 1 0 0 #[s.size] le_rfl (by omega) rfl (fun j hj => ?_)
      Nat.zero_lt_one (Or.inl rfl) (Nat.zero_le _) (Nat.zero_le _)
    obtain rfl : j = 0 := by omega
    simp only [List.drop_zero, List.lcpLen_self, List.length_map, Array.length_toList]
    rfl

theorem size_zScanEqM_eval {n : ℕ} {α : Type*} [DecidableEq α] (w : Fin n → α)
    (s : Array (Option (Fin n))) :
    ((zScanEqM s).eval (eqStepOracle w)).size = s.size := by
  rw [← Array.length_toList, zScanEqM_eval, length_zFunction, List.length_map, Array.length_toList]

theorem getElem_zScanEqM_eval {n : ℕ} {α : Type*} [DecidableEq α] (w : Fin n → α)
    (s : Array (Option (Fin n))) {i : ℕ} (hi : i < ((zScanEqM s).eval (eqStepOracle w)).size) :
    ((zScanEqM s).eval (eqStepOracle w))[i]'hi =
      List.lcpLen (s.toList.map (Option.map w)) ((s.toList.map (Option.map w)).drop i) := by
  rw [← Array.getElem_toList hi]
  have hi' : i < (zFunction (s.toList.map (Option.map w))).length := by
    rw [← zScanEqM_eval w s, Array.length_toList]; exact hi
  rw [← getElem_zFunction (s.toList.map (Option.map w)) i hi']
  congr 1
  exact zScanEqM_eval w s

theorem zScanEqM_ramStepCount_le {n : ℕ} {α : Type*} [DecidableEq α] (w : Fin n → α)
    (s : Array (Option (Fin n))) :
    ramStepCount w (zScanEqM s) ≤ 3 * s.size + 1 := by
  unfold zScanEqM
  rw [ramStepCount_bind, ramStepCount_tickStep]
  split_ifs with h0
  · rw [ramStepCount_pure]; omega
  · have h := zLoopM_ramStepCount_le w s 1 0 0 #[s.size] (by omega) (Nat.zero_le _)
    omega

theorem zScanEqM_eqQueryCount_le {n : ℕ} {α : Type*} [DecidableEq α] (w : Fin n → α)
    (s : Array (Option (Fin n))) :
    eqQueryCount w (zScanEqM s) ≤ 3 * s.size + 1 :=
  (eqQueryCount_le_ramStepCount w (zScanEqM s)).trans (zScanEqM_ramStepCount_le w s)

end Papers.arxiv_2506_22728

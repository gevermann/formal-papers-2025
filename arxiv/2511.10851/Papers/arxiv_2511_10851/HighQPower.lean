module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chris Umans, Siki Wang, "A number-theoretic
   conjecture implying faster algorithms for polynomial factorization and integer
   factorization", arXiv:2511.10851, https://arxiv.org/abs/2511.10851. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_10851.AlgebraicComputation
public import Papers.arxiv_2511_10851.FrobeniusBase

/-!
# Structured Computation of High Frobenius Powers Modulo a Polynomial

This module formalizes the structured deterministic computation of iterated Frobenius powers
`X ^ (|F| ^ a) %ₘ h` via balanced binary digit extraction, repeated squaring, and iterated modular
composition of Chris Umans and Siki Wang, `arXiv:2511.10851` (Section 1.1), proved under standard
Lean axioms.

## Main declarations

* `Papers.arxiv_2511_10851.highQPowerProg`: universe-polymorphic structured deterministic program
  computing `X ^ (|F| ^ a) %ₘ h` on input `(h, a)`.
* `Papers.arxiv_2511_10851.highQPowerProg_eval`: algebraic correctness of `highQPowerProg` over
  any finite field `F` and monic modulus `h : F[X]`.
* `Papers.arxiv_2511_10851.highQPowerProg_bitCost_quasiLinear_le`,
  `Papers.arxiv_2511_10851.highQPowerProg_bitCost_quasiLinear_le_of_subexp`,
  `Papers.arxiv_2511_10851.highQPowerProg_bitCost_ku_le`: explicit dynamic bit-operation bounds
  for `highQPowerProg` under `Computability.quasiLinearMcCost` and `Computability.kuMcCost ε`.
* `Papers.arxiv_2511_10851.zmod2_highQPowerProg_witness`: concrete non-vacuity witness over
  `ZMod 2` on `zmod2WitnessPoly`.

* Structured PHOAS evaluation, bit-cost unfolding, and binary bit-length helper lemmas
  (`algProg_eval_eq`, `algProg_bitCost_eq`, `randAlgProg_evalWithCoins_eq`,
  `randAlgProg_bitCostWithCoins_eq`, `evalExpr_*`, `bitCostExpr_*`, `bitLen_*`).

## Source correspondence

* `distinct_degree_factor.tex` (`arXiv:2511.10851`):
  * Proposition 1.2 (`\label{prop:high-q-power}`, lines 45–54):
    `highQPowerProg`, `highQPowerProg_eval`, `highQPowerProg_bitCost_quasiLinear_le`,
    `highQPowerProg_bitCost_quasiLinear_le_of_subexp`, `highQPowerProg_bitCost_ku_le`.

-/

public section

namespace Papers.arxiv_2511_10851

open Polynomial
open scoped BigOperators

universe u

/-! ### Monic GCD Bridge, Subprogram Helpers, and Bit-Length Estimates -/

theorem algProg_eval_eq {R : Type u} [Field R] {s t : Computability.ValTy}
    (P : Computability.AlgProg.{u} s t) {α β : Type*} [Computability.AlgType R s α]
    [Computability.AlgType R t β] (x : α) :
    P.eval R x = (Computability.AlgType.toSem (R := R) (t := t)).symm
      (Computability.evalExpr R (P.expr (Computability.AlgType.toSem (R := R) (t := s) x))) := by
        rfl

theorem algProg_bitCost_eq {R : Type u} [Field R] (mc : ℕ → ℕ → ℕ)
    {s t : Computability.ValTy} (P : Computability.AlgProg.{u} s t) {α : Type*}
    [Computability.AlgType R s α] (x : α) :
    P.bitCost R mc x =
      Computability.bitCostExpr R mc
        (P.expr (Computability.AlgType.toSem (R := R) (t := s) x)) := by rfl

theorem randAlgProg_evalWithCoins_eq {R : Type u} [Field R] {s t : Computability.ValTy}
    (P : Computability.RandAlgProg.{u} s t) {α β : Type*} [Computability.AlgType R s α]
    [Computability.AlgType R t β] (x : α) (coins : Fin (P.numCoins.eval R x) → Bool) :
    P.evalWithCoins R x coins = P.body.eval R (x, List.ofFn coins) := by rfl

theorem randAlgProg_bitCostWithCoins_eq {R : Type u} [Field R] (mc : ℕ → ℕ → ℕ)
    {s t : Computability.ValTy} (P : Computability.RandAlgProg.{u} s t) {α : Type*}
    [Computability.AlgType R s α] (x : α) (coins : Fin (P.numCoins.eval R x) → Bool) :
    P.bitCostWithCoins R mc x coins =
      P.numCoins.bitCost R mc x + P.body.bitCost R mc (x, List.ofFn coins) := by rfl

theorem randAlgProg_succeedsWithProb_eq {R : Type u} [Field R] {s t : Computability.ValTy}
    (P : Computability.RandAlgProg.{u} s t) {α β : Type*} [Computability.AlgType R s α]
    [Computability.AlgType R t β] (x : α) (good : β → Prop) (p : ℝ) :
    P.succeedsWithProb R x good p ↔
      p * (2 : ℝ) ^ (P.numCoins.eval R x : ℕ) ≤ (P.successCount R x good : ℝ) := by rfl

theorem randAlgProg_successCount_eq {R : Type u} [Field R]
    {s t : Computability.ValTy} (P : Computability.RandAlgProg.{u} s t) {α β : Type*}
    [Computability.AlgType R s α] [Computability.AlgType R t β] (x : α) (good : β → Prop) :
    P.successCount R x good =
      (@Finset.filter (Fin (P.numCoins.eval R x) → Bool)
        (fun coins ↦ good (P.evalWithCoins R x coins))
        (Classical.decPred _) Finset.univ).card := by
  classical exact rfl

theorem evalExpr_prog {R : Type u} [Field R] {s t : Computability.ValTy}
    (P : Computability.AlgProg.{u} s t) {α β : Type*} [Computability.AlgType R s α]
    [Computability.AlgType R t β] (x : α) :
    Computability.evalExpr R (P.expr (Computability.AlgType.toSem (R := R) (t := s) x)) =
      Computability.AlgType.toSem (R := R) (t := t) (P.eval R x : β) := by
  rw [algProg_eval_eq]; exact (Equiv.apply_symm_apply _ _).symm

theorem bitCostExpr_prog {R : Type u} [Field R] (mc : ℕ → ℕ → ℕ)
    {s t : Computability.ValTy} (P : Computability.AlgProg.{u} s t) {α : Type*}
    [Computability.AlgType R s α] (x : α) :
    Computability.bitCostExpr R mc (P.expr (Computability.AlgType.toSem (R := R) (t := s) x)) =
      P.bitCost R mc x := by rfl

theorem natIterVal_zero {α : Type u} (init : α) (f : ℕ → α → α) :
    Computability.natIterVal 0 init f = init := by rfl
theorem natIterVal_succ {α : Type u} (n : ℕ) (init : α) (f : ℕ → α → α) :
    Computability.natIterVal (n + 1) init f = f n (Computability.natIterVal n init f) := by rfl
theorem natIterCost_zero {α : Type u} (init : α) (f : ℕ → α → α) (c : ℕ → α → ℕ) :
    Computability.natIterCost 0 init f c = 1 := by rfl
theorem natIterCost_succ {α : Type u} (n : ℕ) (init : α) (f : ℕ → α → α) (c : ℕ → α → ℕ) :
    Computability.natIterCost (n + 1) init f c =
      Computability.natIterCost n init f c + (1 + c n (Computability.natIterVal n init f)) := by rfl
theorem listFoldlCost_nil {α : Type u} {β : Type*} (init : β) (f : β → α → β)
    (c : β → α → ℕ) : Computability.listFoldlCost [] init f c = 1 := by rfl
theorem listFoldlCost_cons {α : Type u} {β : Type*} (x : α) (xs : List α) (init : β)
    (f : β → α → β) (c : β → α → ℕ) : Computability.listFoldlCost (x :: xs) init f c =
      (1 + c init x) + Computability.listFoldlCost xs (f init x) f c := by rfl

section ExprEqs
variable {R : Type u} [Field R] (mc : ℕ → ℕ → ℕ)
local notation "Sem" => Computability.ValTy.Sem R
local notation "Expr" => Computability.AlgExpr (Computability.ValTy.Sem R)

theorem evalExpr_var {t} (v : Sem t) : Computability.evalExpr R (.var v) = v := by rfl
theorem evalExpr_letBind {a b} (e1 : Expr a) (k : Sem a → Expr b) :
    Computability.evalExpr R (.letBind e1 k) =
      Computability.evalExpr R (k (Computability.evalExpr R e1)) := by rfl
theorem evalExpr_boolLit (b : Bool) : Computability.evalExpr R (.boolLit b) = ULift.up b := by rfl
theorem evalExpr_boolAnd (a b : ULift.{u} Bool) :
    Computability.evalExpr R (.boolAnd a b) = ULift.up (a.down && b.down) := by rfl
theorem evalExpr_boolOr (a b : ULift.{u} Bool) :
    Computability.evalExpr R (.boolOr a b) = ULift.up (a.down || b.down) := by rfl
theorem evalExpr_ite {t} (c : ULift.{u} Bool) (eT eF : Expr t) :
    Computability.evalExpr R (.ite c eT eF) =
      if c.down then Computability.evalExpr R eT else Computability.evalExpr R eF := by rfl
theorem evalExpr_pair {a b} (x : Sem a) (y : Sem b) :
    Computability.evalExpr R (.pair x y) = (x, y) := by rfl
theorem evalExpr_fst {a b} (p : Sem (.prod a b)) : Computability.evalExpr R (.fst p) = p.1 := by rfl
theorem evalExpr_snd {a b} (p : Sem (.prod a b)) : Computability.evalExpr R (.snd p) = p.2 := by rfl
theorem evalExpr_nil {a} : Computability.evalExpr R (.nil (a := a)) = [] := by rfl
theorem evalExpr_cons {a} (x : Sem a) (xs : List (Sem a)) :
    Computability.evalExpr R (.cons x xs) = x :: xs := by rfl
theorem evalExpr_listLength {a} (xs : List (Sem a)) :
    Computability.evalExpr R (.listLength xs) = ULift.up xs.length := by rfl
theorem evalExpr_listGetD {a} (xs : List (Sem a)) (i : ULift.{u} ℕ) (d : Sem a) :
    Computability.evalExpr R (.listGetD xs i d) = xs.getD i.down d := by rfl
theorem evalExpr_listSet {a} (xs : List (Sem a)) (i : ULift.{u} ℕ) (v : Sem a) :
    Computability.evalExpr R (.listSet xs i v) = xs.set i.down v := by rfl
theorem evalExpr_listReplicate {a} (n : ULift.{u} ℕ) (v : Sem a) :
    Computability.evalExpr R (.listReplicate n v) = List.replicate n.down v := by rfl
theorem evalExpr_listReverse {a} (xs : List (Sem a)) :
    Computability.evalExpr R (.listReverse xs) = xs.reverse := by rfl
theorem evalExpr_listTake {a} (k : ULift.{u} ℕ) (xs : List (Sem a)) :
    Computability.evalExpr R (.listTake k xs) = xs.take k.down := by rfl
theorem evalExpr_listDrop {a} (k : ULift.{u} ℕ) (xs : List (Sem a)) :
    Computability.evalExpr R (.listDrop k xs) = xs.drop k.down := by rfl
theorem evalExpr_natIter {s} (n : ULift.{u} ℕ) (init : Sem s)
    (step : ULift.{u} ℕ → Sem s → Expr s) :
    Computability.evalExpr R (.natIter n init step) =
      Computability.natIterVal n.down init
        (fun i acc ↦ Computability.evalExpr R (step (ULift.up i) acc)) := by rfl
theorem evalExpr_listFoldl {a s} (xs : List (Sem a)) (init : Sem s)
    (step : Sem s → Sem a → Expr s) :
    Computability.evalExpr R (.listFoldl xs init step) =
      xs.foldl (fun acc x ↦ Computability.evalExpr R (step acc x)) init := by rfl
theorem evalExpr_natLit (n : ℕ) : Computability.evalExpr R (.natLit n) = ULift.up n := by rfl
theorem evalExpr_natAdd (a b : ULift.{u} ℕ) :
    Computability.evalExpr R (.natAdd a b) = ULift.up (a.down + b.down) := by rfl
theorem evalExpr_natSub (a b : ULift.{u} ℕ) :
    Computability.evalExpr R (.natSub a b) = ULift.up (a.down - b.down) := by rfl
theorem evalExpr_natEq (a b : ULift.{u} ℕ) :
    Computability.evalExpr R (.natEq a b) = ULift.up (decide (a.down = b.down)) := by rfl
theorem evalExpr_natLt (a b : ULift.{u} ℕ) :
    Computability.evalExpr R (.natLt a b) = ULift.up (decide (a.down < b.down)) := by rfl
theorem evalExpr_natLe (a b : ULift.{u} ℕ) :
    Computability.evalExpr R (.natLe a b) = ULift.up (decide (a.down ≤ b.down)) := by rfl
theorem evalExpr_natMul (a b : ULift.{u} ℕ) :
    Computability.evalExpr R (.natMul a b) = ULift.up (a.down * b.down) := by rfl
theorem evalExpr_natDiv (a b : ULift.{u} ℕ) :
    Computability.evalExpr R (.natDiv a b) = ULift.up (a.down / b.down) := by rfl
theorem evalExpr_natMod (a b : ULift.{u} ℕ) :
    Computability.evalExpr R (.natMod a b) = ULift.up (a.down % b.down) := by rfl
theorem evalExpr_natLog2 (a : ULift.{u} ℕ) :
    Computability.evalExpr R (.natLog2 a) = ULift.up (Nat.log 2 a.down) := by rfl
theorem evalExpr_natClog2 (a : ULift.{u} ℕ) :
    Computability.evalExpr R (.natClog2 a) = ULift.up (Nat.clog 2 a.down) := by rfl
theorem evalExpr_ringCard : Computability.evalExpr R .ringCard = ULift.up (Nat.card R) := by rfl
theorem evalExpr_polyOne : Computability.evalExpr R .polyOne = (1 : R[X]) := by rfl
theorem evalExpr_polyX : Computability.evalExpr R .polyX = (X : R[X]) := by rfl
theorem evalExpr_polyDeg (p : R[X]) :
    Computability.evalExpr R (.polyDeg p) = ULift.up p.natDegree := by rfl
theorem evalExpr_polyEq (p q : R[X]) :
    Computability.evalExpr R (.polyEq p q) = ULift.up (Computability.propBool (p = q)) := by rfl
theorem evalExpr_polySub (p q : R[X]) : Computability.evalExpr R (.polySub p q) = p - q := by rfl
theorem evalExpr_polyMul (p q : R[X]) : Computability.evalExpr R (.polyMul p q) = p * q := by rfl
theorem evalExpr_polyDivByMonic (p q : R[X]) :
    Computability.evalExpr R (.polyDivByMonic p q) = p /ₘ q := by rfl
theorem evalExpr_polyModByMonic (p q : R[X]) :
    Computability.evalExpr R (.polyModByMonic p q) = p %ₘ q := by rfl
theorem evalExpr_polyMonicGcd (p q : R[X]) :
    Computability.evalExpr R (.polyMonicGcd p q) = Computability.monicGcd p q := by rfl
theorem evalExpr_polyModComp (f g h : R[X]) :
    Computability.evalExpr R (.polyModComp f g h) = (f.comp g) %ₘ h := by rfl

theorem bitCostExpr_var {t} (v : Sem t) : Computability.bitCostExpr R mc (.var v) = 0 := by rfl
theorem bitCostExpr_letBind {a b} (e1 : Expr a) (k : Sem a → Expr b) :
    Computability.bitCostExpr R mc (.letBind e1 k) =
      Computability.bitCostExpr R mc e1 +
        Computability.bitCostExpr R mc (k (Computability.evalExpr R e1)) := by rfl
theorem bitCostExpr_boolLit (b : Bool) : Computability.bitCostExpr R mc (.boolLit b) = 1 := by rfl
theorem bitCostExpr_boolAnd (a b : ULift.{u} Bool) :
    Computability.bitCostExpr R mc (.boolAnd a b) = 1 := by rfl
theorem bitCostExpr_boolOr (a b : ULift.{u} Bool) :
    Computability.bitCostExpr R mc (.boolOr a b) = 1 := by rfl
theorem bitCostExpr_ite {t} (c : ULift.{u} Bool) (eT eF : Expr t) :
    Computability.bitCostExpr R mc (.ite c eT eF) =
      1 + if c.down then Computability.bitCostExpr R mc eT
        else Computability.bitCostExpr R mc eF := by rfl
theorem bitCostExpr_pair {a b} (x : Sem a) (y : Sem b) :
    Computability.bitCostExpr R mc (.pair x y) = 1 := by rfl
theorem bitCostExpr_fst {a b} (p : Sem (.prod a b)) :
    Computability.bitCostExpr R mc (.fst p) = 1 := by rfl
theorem bitCostExpr_snd {a b} (p : Sem (.prod a b)) :
    Computability.bitCostExpr R mc (.snd p) = 1 := by rfl
theorem bitCostExpr_nil {a} : Computability.bitCostExpr R mc (.nil (a := a)) = 1 := by rfl
theorem bitCostExpr_cons {a} (x : Sem a) (xs : List (Sem a)) :
    Computability.bitCostExpr R mc (.cons x xs) = 1 := by rfl
theorem bitCostExpr_listLength {a} (xs : List (Sem a)) :
    Computability.bitCostExpr R mc (.listLength xs) = 1 := by rfl
theorem bitCostExpr_listGetD {a} (xs : List (Sem a)) (i : ULift.{u} ℕ) (d : Sem a) :
    Computability.bitCostExpr R mc (.listGetD xs i d) = 1 := by rfl
theorem bitCostExpr_listSet {a} (xs : List (Sem a)) (i : ULift.{u} ℕ) (v : Sem a) :
    Computability.bitCostExpr R mc (.listSet xs i v) = 1 := by rfl
theorem bitCostExpr_listReplicate {a} (n : ULift.{u} ℕ) (v : Sem a) :
    Computability.bitCostExpr R mc (.listReplicate n v) = n.down + 1 := by rfl
theorem bitCostExpr_listReverse {a} (xs : List (Sem a)) :
    Computability.bitCostExpr R mc (.listReverse xs) = xs.length + 1 := by rfl
theorem bitCostExpr_listTake {a} (k : ULift.{u} ℕ) (xs : List (Sem a)) :
    Computability.bitCostExpr R mc (.listTake k xs) = min k.down xs.length + 1 := by rfl
theorem bitCostExpr_listDrop {a} (k : ULift.{u} ℕ) (xs : List (Sem a)) :
    Computability.bitCostExpr R mc (.listDrop k xs) = min k.down xs.length + 1 := by rfl
theorem bitCostExpr_natIter {s} (n : ULift.{u} ℕ) (init : Sem s)
    (step : ULift.{u} ℕ → Sem s → Expr s) :
    Computability.bitCostExpr R mc (.natIter n init step) =
      Computability.natIterCost n.down init
        (fun i acc ↦ Computability.evalExpr R (step (ULift.up i) acc))
        (fun i acc ↦ Computability.bitCostExpr R mc (step (ULift.up i) acc)) := by rfl
theorem bitCostExpr_listFoldl {a s} (xs : List (Sem a)) (init : Sem s)
    (step : Sem s → Sem a → Expr s) :
    Computability.bitCostExpr R mc (.listFoldl xs init step) =
      Computability.listFoldlCost xs init (fun acc x ↦ Computability.evalExpr R (step acc x))
        (fun acc x ↦ Computability.bitCostExpr R mc (step acc x)) := by rfl
theorem bitCostExpr_natLit (n : ℕ) :
    Computability.bitCostExpr R mc (.natLit n) = Computability.bitLen n := by rfl
theorem bitCostExpr_natAdd (a b : ULift.{u} ℕ) : Computability.bitCostExpr R mc (.natAdd a b) =
    max (Computability.bitLen a.down) (Computability.bitLen b.down) := by rfl
theorem bitCostExpr_natSub (a b : ULift.{u} ℕ) : Computability.bitCostExpr R mc (.natSub a b) =
    max (Computability.bitLen a.down) (Computability.bitLen b.down) := by rfl
theorem bitCostExpr_natEq (a b : ULift.{u} ℕ) : Computability.bitCostExpr R mc (.natEq a b) =
    max (Computability.bitLen a.down) (Computability.bitLen b.down) := by rfl
theorem bitCostExpr_natLt (a b : ULift.{u} ℕ) : Computability.bitCostExpr R mc (.natLt a b) =
    max (Computability.bitLen a.down) (Computability.bitLen b.down) := by rfl
theorem bitCostExpr_natLe (a b : ULift.{u} ℕ) : Computability.bitCostExpr R mc (.natLe a b) =
    max (Computability.bitLen a.down) (Computability.bitLen b.down) := by rfl
theorem bitCostExpr_natMul (a b : ULift.{u} ℕ) :
    Computability.bitCostExpr R mc (.natMul a b) = Computability.fastIntOpCost a.down b.down := by
      rfl
theorem bitCostExpr_natDiv (a b : ULift.{u} ℕ) :
    Computability.bitCostExpr R mc (.natDiv a b) = Computability.fastIntOpCost a.down b.down := by
      rfl
theorem bitCostExpr_natMod (a b : ULift.{u} ℕ) :
    Computability.bitCostExpr R mc (.natMod a b) = Computability.fastIntOpCost a.down b.down := by
      rfl
theorem bitCostExpr_natLog2 (a : ULift.{u} ℕ) :
    Computability.bitCostExpr R mc (.natLog2 a) = Computability.fastIntOpCost a.down a.down := by
      rfl
theorem bitCostExpr_natClog2 (a : ULift.{u} ℕ) :
    Computability.bitCostExpr R mc (.natClog2 a) = Computability.fastIntOpCost a.down a.down := by
      rfl
theorem bitCostExpr_ringCard :
    Computability.bitCostExpr R mc .ringCard = Computability.bitLen (Nat.card R) := by rfl
theorem bitCostExpr_polyOne :
    Computability.bitCostExpr R mc .polyOne = Computability.bitLen (Nat.card R) := by rfl
theorem bitCostExpr_polyX :
    Computability.bitCostExpr R mc .polyX = Computability.bitLen (Nat.card R) := by rfl
theorem bitCostExpr_polyDeg (p : R[X]) : Computability.bitCostExpr R mc (.polyDeg p) =
    Computability.degSize p * Computability.bitLen (Nat.card R) := by rfl
theorem bitCostExpr_polyEq (p q : R[X]) :
    Computability.bitCostExpr R mc (.polyEq p q) =
      max (Computability.degSize p) (Computability.degSize q) *
        Computability.bitLen (Nat.card R) := by rfl
theorem bitCostExpr_polySub (p q : R[X]) :
    Computability.bitCostExpr R mc (.polySub p q) =
      max (Computability.degSize p) (Computability.degSize q) *
        Computability.bitLen (Nat.card R) := by rfl
theorem bitCostExpr_polyMul (p q : R[X]) :
    Computability.bitCostExpr R mc (.polyMul p q) =
      Computability.fastPolyOpCost (max (Computability.degSize p) (Computability.degSize q))
        (Computability.bitLen (Nat.card R)) := by rfl
theorem bitCostExpr_polyDivByMonic (p q : R[X]) :
    Computability.bitCostExpr R mc (.polyDivByMonic p q) =
      Computability.fastPolyOpCost (max (Computability.degSize p) (Computability.degSize q))
        (Computability.bitLen (Nat.card R)) := by rfl
theorem bitCostExpr_polyModByMonic (p q : R[X]) :
    Computability.bitCostExpr R mc (.polyModByMonic p q) =
      Computability.fastPolyOpCost (max (Computability.degSize p) (Computability.degSize q))
        (Computability.bitLen (Nat.card R)) := by rfl
theorem bitCostExpr_polyMonicGcd (p q : R[X]) :
    Computability.bitCostExpr R mc (.polyMonicGcd p q) =
      Computability.fastPolyOpCost (max (Computability.degSize p) (Computability.degSize q))
        (Computability.bitLen (Nat.card R)) := by rfl
theorem bitCostExpr_polyModComp (f g h : R[X]) :
    Computability.bitCostExpr R mc (.polyModComp f g h) =
      mc (max (Computability.degSize f) (max (Computability.degSize g) (Computability.degSize h)))
        (Computability.bitLen (Nat.card R)) := by rfl
end ExprEqs

theorem bitLen_lt_two_pow (n : ℕ) : n < 2 ^ Computability.bitLen n :=
  Nat.lt_pow_succ_log_self (by decide : 1 < 2) n

theorem clog_two_le_bitLen (n : ℕ) : Nat.clog 2 n ≤ Computability.bitLen n :=
  (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr (bitLen_lt_two_pow n).le

theorem two_pow_clog_le_two_mul {n : ℕ} (hn : 1 ≤ n) : 2 ^ Nat.clog 2 n ≤ 2 * n := by
  by_cases h1 : n ≤ 1
  · obtain rfl : n = 1 := by omega
    simp
  · have hc_pos : 0 < Nat.clog 2 n := Nat.clog_pos (by decide : 1 < 2) (by omega)
    have hnot : ¬ Nat.clog 2 n ≤ Nat.clog 2 n - 1 := by omega
    rw [Nat.clog_le_iff_le_pow (by decide : 1 < 2)] at hnot
    have hpow : 2 ^ Nat.clog 2 n = 2 * 2 ^ (Nat.clog 2 n - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hc_pos, pow_succ']
    omega

theorem bitLen_two_pow (k : ℕ) : Computability.bitLen (2 ^ k) = k + 1 := by
  rw [Computability.bitLen_def, Nat.log_pow (by decide : 1 < 2)]

theorem bitLen_le_of_lt_two_pow {x k : ℕ} (hk : 1 ≤ k) (hx : x < 2 ^ k) :
    Computability.bitLen x ≤ k := by
  rcases eq_or_ne x 0 with rfl | hx0
  · simpa using hk
  · have := Nat.log_lt_of_lt_pow hx0 hx; rw [Computability.bitLen_def]; omega

theorem bitLen_two_mul_le (n : ℕ) :
    Computability.bitLen (2 * n) ≤ 2 * Computability.bitLen n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · have hlt : 2 * n < 2 ^ (Computability.bitLen n + 1) := by
      rw [pow_succ']; exact Nat.mul_lt_mul_of_pos_left (bitLen_lt_two_pow n) (by decide)
    have := bitLen_le_of_lt_two_pow (by omega) hlt; have := Computability.bitLen_pos n; omega

theorem bitLen_le_self {n : ℕ} (hn : 1 ≤ n) : Computability.bitLen n ≤ n := by
  rcases eq_or_lt_of_le hn with rfl | hgt
  · simp
  · have := Nat.log_lt_self 2 (by omega : n ≠ 0); rw [Computability.bitLen_def]; omega

theorem sq_bitLen_le_four_mul {n : ℕ} (hn : 1 ≤ n) :
    (Computability.bitLen n) ^ 2 ≤ 4 * n := by
  set k := Nat.log 2 n
  suffices h : (k + 1) ^ 2 ≤ 4 * 2 ^ k by
    rw [Computability.bitLen_def]
    exact h.trans (Nat.mul_le_mul_left 4 (Nat.pow_log_le_self 2 (by omega)))
  induction k with
  | zero => decide
  | succ m ih =>
    rcases le_or_gt m 2 with hm | hm
    · interval_cases m <;> decide
    · calc (m + 1 + 1) ^ 2 ≤ 2 * (m + 1) ^ 2 := by nlinarith
        _ ≤ 2 * (4 * 2 ^ m) := Nat.mul_le_mul_left 2 ih
        _ = 4 * 2 ^ (m + 1) := by ring

theorem fastIntOpCost_le_linear (a b : ℕ) :
    Computability.fastIntOpCost a b ≤ 16 * (a + b + 1) := by
  set L := max (Computability.bitLen a) (Computability.bitLen b)
  have hL : L ≤ Computability.bitLen (a + b + 1) :=
    max_le (Computability.bitLen_mono (by omega)) (Computability.bitLen_mono (by omega))
  have h1 : (Computability.bitLen L) ^ 2 ≤ 4 * L :=
    sq_bitLen_le_four_mul (lt_of_lt_of_le (Computability.bitLen_pos a) (le_max_left _ _))
  calc L * (Computability.bitLen L) ^ 2 ≤ L * (4 * L) := Nat.mul_le_mul_left L h1
    _ = 4 * L ^ 2 := by ring
    _ ≤ 4 * (Computability.bitLen (a + b + 1)) ^ 2 :=
        Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left hL 2)
    _ ≤ 4 * (4 * (a + b + 1)) := Nat.mul_le_mul_left 4 (sq_bitLen_le_four_mul (by omega))
    _ = 16 * (a + b + 1) := by ring

/-! ### Balanced Binary Digit Extraction and High Frobenius Powers Modulo `h` -/

private lemma mul_modByMonic {R : Type*} [CommRing R] (a b : R[X]) {h : R[X]} (hh : h.Monic) :
    ((a %ₘ h) * (b %ₘ h)) %ₘ h = (a * b) %ₘ h := by
  refine modByMonic_eq_of_dvd_sub hh ?_
  convert dvd_add (dvd_mul_of_dvd_left (dvd_modByMonic_sub a h) (b %ₘ h))
    (dvd_mul_of_dvd_right (dvd_modByMonic_sub b h) a) using 1; ring

private lemma mul_X_modByMonic {R : Type*} [CommRing R] (a : R[X]) {h : R[X]} (hh : h.Monic) :
    ((a %ₘ h) * X) %ₘ h = (a * X) %ₘ h :=
  modByMonic_eq_of_dvd_sub hh
    (by simpa [sub_mul] using dvd_mul_of_dvd_left (dvd_modByMonic_sub a h) X)

private lemma degSize_modByMonic_le {R : Type u} [Field R] (p : R[X]) {h : R[X]}
    (hh : h.Monic) (hn : 1 ≤ h.natDegree) : Computability.degSize (p %ₘ h) ≤ h.natDegree := by
  rw [Computability.degSize_def]
  by_cases hp : p %ₘ h = 0
  · simp [hp]; omega
  · have := natDegree_lt_natDegree hp (degree_modByMonic_lt p hh); omega

private def modsOf : ℕ → List ℕ
  | 0 => [2]
  | j + 1 =>
    let ms := modsOf j
    let d := ms.headD 2
    (d * d) :: ms

private lemma modsOf_props :
    ∀ j : ℕ, (modsOf j).headD 2 = 2 ^ (2 ^ j) ∧ (modsOf j).length = j + 1 ∧
      ∀ k (hk : k < (modsOf j).length), (modsOf j)[k] = 2 ^ (2 ^ (j - k))
  | 0 => by simp [modsOf]
  | j + 1 => by
    obtain ⟨hhd, hlen, hget⟩ := modsOf_props j
    have hsq : 2 ^ (2 ^ j) * 2 ^ (2 ^ j) = 2 ^ (2 ^ (j + 1)) := by
      rw [← pow_add, pow_succ, mul_two]
    have hhd_mul : (modsOf j).headD 2 * (modsOf j).headD 2 = 2 ^ (2 ^ (j + 1)) := by
      rw [hhd, hsq]
    refine ⟨by dsimp only [modsOf]; rw [hhd_mul]; rfl, by simp [modsOf, hlen], fun k hk ↦ ?_⟩
    cases k with
    | zero => dsimp only [modsOf]; rw [hhd_mul]; rfl
    | succ k' =>
      simp only [modsOf, List.length_cons, Nat.add_lt_add_iff_right] at hk
      simpa [modsOf] using hget k' hk

private def evalBase (B : ℕ) (xs : List ℕ) : ℕ :=
  xs.foldl (fun acc d ↦ B * acc + d) 0

private lemma evalBase_append (B : ℕ) (xs ys : List ℕ) :
    evalBase B (xs ++ ys) = evalBase B xs * B ^ ys.length + evalBase B ys := by
  have hgen : ∀ (zs : List ℕ) (c : ℕ),
      zs.foldl (fun acc d ↦ B * acc + d) c = c * B ^ zs.length + evalBase B zs := by
    intro zs; induction zs with
    | nil => intro c; simp [evalBase]
    | cons d tl ih =>
      intro c; simp only [List.foldl_cons, List.length_cons, evalBase, mul_zero, zero_add]
      rw [ih (B * c + d), ih d]; ring
  simp only [evalBase, List.foldl_append]; exact hgen ys (evalBase B xs)

private def splitStep (M : ℕ) (xs : List ℕ) : List ℕ :=
  (xs.foldl (fun acc x ↦ (x % M) :: (x / M) :: acc) []).reverse

private lemma splitStep_props {M1 M2 : ℕ} (hM : M2 = M1 * M1) (hM1 : 2 ≤ M1) :
    ∀ xs : List ℕ, (∀ x ∈ xs, x < M2) →
      (splitStep M1 xs).length = 2 * xs.length ∧
      (∀ y ∈ splitStep M1 xs, y < M1) ∧
      evalBase M1 (splitStep M1 xs) = evalBase M2 xs := by
  have hrev : ∀ (xs acc : List ℕ),
      xs.foldl (fun a x ↦ (x % M1) :: (x / M1) :: a) acc =
        (splitStep M1 xs).reverse ++ acc := by
    intro xs; induction xs with
    | nil => intro acc; simp [splitStep]
    | cons x tl ih =>
      intro acc; simp only [splitStep, List.foldl_cons]
      rw [ih ((x % M1) :: (x / M1) :: acc), ih [x % M1, x / M1]]; simp [List.append_assoc]
  have hcons : ∀ (x : ℕ) (tl : List ℕ),
      splitStep M1 (x :: tl) = (x / M1) :: (x % M1) :: splitStep M1 tl := fun x tl ↦ by
    simp only [splitStep, List.foldl_cons]
    rw [hrev tl [x % M1, x / M1], List.reverse_append, List.reverse_reverse]; rfl
  intro xs; induction xs with
  | nil => intro _; simp [splitStep, evalBase]
  | cons x tl ih =>
    intro hxs
    have hx : x < M2 := hxs x List.mem_cons_self
    obtain ⟨ihl, ihb, ihe⟩ := ih fun z hz ↦ hxs z (List.mem_cons_of_mem x hz)
    rw [hcons]
    have hq_lt : x / M1 < M1 := Nat.div_lt_of_lt_mul (hM ▸ hx)
    have hr_lt : x % M1 < M1 := Nat.mod_lt x (by omega)
    refine ⟨by simp [ihl]; omega, fun y hy ↦ ?_, ?_⟩
    · simp only [List.mem_cons] at hy
      rcases hy with rfl | rfl | hy
      · exact hq_lt
      · exact hr_lt
      · exact ihb y hy
    · have h1 := evalBase_append M1 [x / M1, x % M1] (splitStep M1 tl)
      have h2 := evalBase_append M2 [x] tl
      have htwo : evalBase M1 [x / M1, x % M1] = x := by
        simp only [evalBase, List.foldl_cons, List.foldl_nil, mul_zero, zero_add]
        exact Nat.div_add_mod x M1
      have hone : evalBase M2 [x] = x := by simp [evalBase]
      have hpow : M1 ^ (2 * tl.length) = M2 ^ tl.length := by rw [pow_mul, sq, ← hM]
      change evalBase M1 ([x / M1, x % M1] ++ splitStep M1 tl) = evalBase M2 ([x] ++ tl)
      rw [h1, h2, htwo, hone, ihl, hpow, ihe]

private def splitAll : List ℕ → List ℕ → List ℕ
  | [], xs => xs
  | M :: ms, xs => splitAll ms (splitStep M xs)

private lemma splitAll_modsOf :
    ∀ (j : ℕ) (xs : List ℕ), (∀ x ∈ xs, x < 2 ^ (2 ^ (j + 1))) →
      (splitAll (modsOf j) xs).length = 2 ^ (j + 1) * xs.length ∧
      (∀ b ∈ splitAll (modsOf j) xs, b < 2) ∧
      evalBase 2 (splitAll (modsOf j) xs) = evalBase (2 ^ (2 ^ (j + 1))) xs
  | 0, xs, hxs => by
    obtain ⟨hl, hb, he⟩ := splitStep_props (M1 := 2) (M2 := 4) rfl (by decide) xs
      (fun x hx ↦ by simpa using hxs x hx)
    dsimp only [modsOf, splitAll]
    exact ⟨by simpa using hl, hb, by simpa using he⟩
  | j + 1, xs, hxs => by
    obtain ⟨hhd, _, _⟩ := modsOf_props j
    have hM : 2 ^ (2 ^ (j + 2)) = (2 ^ (2 ^ (j + 1))) * (2 ^ (2 ^ (j + 1))) := by
      rw [← pow_add, show 2 ^ (j + 2) = 2 ^ (j + 1) + 2 ^ (j + 1) by
        rw [show j + 2 = (j + 1) + 1 from rfl, pow_succ, mul_two]]
    have h2le : 2 ≤ 2 ^ (2 ^ (j + 1)) :=
      Nat.le_self_pow (Nat.pos_iff_ne_zero.mp (by positivity)) 2
    have hhd' : (modsOf j).headD 2 * (modsOf j).headD 2 = 2 ^ (2 ^ (j + 1)) := by
      rw [hhd, ← pow_add, show 2 ^ j + 2 ^ j = 2 ^ (j + 1) by rw [pow_succ, mul_two]]
    simp only [modsOf, splitAll, hhd']
    obtain ⟨hl1, hb1, he1⟩ := splitStep_props hM h2le xs hxs
    obtain ⟨hl2, hb2, he2⟩ := splitAll_modsOf j (splitStep (2 ^ (2 ^ (j + 1))) xs) hb1
    refine ⟨by rw [hl2, hl1]; ring, hb2, he2.trans he1⟩

private def splitStepProg :
    Computability.AlgProg.{u} (.prod (.list .nat) .nat) (.list .nat) where
  expr inp :=
    .letBind (.fst inp) fun xs ↦ .letBind (.snd inp) fun M ↦ .letBind .nil fun emp ↦
    .letBind (.listFoldl xs emp fun acc x ↦
      .letBind (.natMod x M) fun r ↦ .letBind (.natDiv x M) fun q ↦
      .letBind (.cons q acc) fun acc1 ↦ .cons r acc1) fun rev ↦
    .listReverse rev

private lemma splitStepProg_spec {R : Type u} [Field R] (mc : ℕ → ℕ → ℕ)
    {M1 M2 : ℕ} (hM : M2 = M1 * M1) (hM1 : 2 ≤ M1) (xs : List ℕ) (hxs : ∀ x ∈ xs, x < M2) :
    splitStepProg.eval R (xs, M1) = splitStep M1 xs ∧
      splitStepProg.bitCost R mc (xs, M1) ≤
        xs.length * (5 + 2 * Computability.bitLen M2 *
          (Computability.bitLen (Computability.bitLen M2)) ^ 2) + 2 * xs.length + 6 := by
  let bodyExpr : Computability.ValTy.Sem R (.list .nat) → Computability.ValTy.Sem R .nat →
      Computability.AlgExpr (Computability.ValTy.Sem R) (.list .nat) := fun a x ↦
    .letBind (.natMod x (ULift.up M1)) fun r ↦ .letBind (.natDiv x (ULift.up M1)) fun q ↦
    .letBind (.cons q a) fun a1 ↦ .cons r a1
  have hfold_ev : ∀ (ys acc : List ℕ),
      Computability.evalExpr R (.listFoldl (ys.map ULift.up) (acc.map ULift.up) bodyExpr) =
        (ys.foldl (fun a x ↦ (x % M1) :: (x / M1) :: a) acc).map ULift.up := by
    intro ys; induction ys with
    | nil => intro acc; rfl
    | cons y tl ih =>
      intro acc
      simpa [evalExpr_listFoldl, evalExpr_letBind, evalExpr_natMod, evalExpr_natDiv,
        evalExpr_cons, bodyExpr] using ih ((y % M1) :: (y / M1) :: acc)
  have hev0 := hfold_ev xs []
  simp only [List.map_nil] at hev0
  refine ⟨?_, ?_⟩
  · rw [algProg_eval_eq, Computability.AlgType.toSem_prod, Equiv.prodCongr_apply,
      Prod.map_apply, Computability.AlgType.toSem_list, Computability.listMapEquiv_apply,
      Computability.AlgType.toSem_nat,
      show (Equiv.ulift.symm : ℕ → ULift.{u} ℕ) = ULift.up from rfl]
    dsimp only [splitStepProg, bodyExpr] at hev0 ⊢
    simp only [evalExpr_letBind, evalExpr_fst, evalExpr_snd, evalExpr_nil, evalExpr_listReverse,
      evalExpr_listFoldl, evalExpr_natMod, evalExpr_natDiv, evalExpr_cons] at hev0 ⊢
    change ((List.foldl (fun acc x ↦ ULift.up (x.down % M1) :: ULift.up (x.down / M1) :: acc)
      [] (xs.map ULift.up)).reverse).map ULift.down = _
    rw [hev0, ← List.map_reverse]; simp [splitStep, Function.comp_def]
  · set U2 := Computability.bitLen M2 * (Computability.bitLen (Computability.bitLen M2)) ^ 2
    set Kstep := 2 + 2 * U2
    obtain ⟨_, hfc⟩ := Computability.listFoldl_invariant_and_bitCost_le R mc
      (xs.map ULift.up) Kstep [] bodyExpr (fun _ ↦ True) trivial
      (fun a _ x hx ↦ by
        obtain ⟨x0, hx0, rfl⟩ := List.mem_map.mp hx
        have hx_lt : x0 < M2 := hxs x0 hx0
        have hM1_le : M1 ≤ M2 := by rw [hM]; exact Nat.le_mul_self M1
        have hL : max (Computability.bitLen x0) (Computability.bitLen M1) ≤
            Computability.bitLen M2 :=
          max_le (Computability.bitLen_mono (by omega)) (Computability.bitLen_mono hM1_le)
        have hfc1 : Computability.fastIntOpCost x0 M1 ≤ U2 :=
          Nat.mul_le_mul hL (Nat.pow_le_pow_left (Computability.bitLen_mono hL) 2)
        refine ⟨trivial, ?_⟩
        dsimp only [bodyExpr, Kstep]
        simp only [bitCostExpr_letBind, bitCostExpr_natMod, bitCostExpr_natDiv, bitCostExpr_cons,
          evalExpr_natMod, evalExpr_natDiv, evalExpr_cons]; omega)
    rw [List.length_map] at hfc
    have hlen_rev : (Computability.evalExpr R (.listFoldl (xs.map ULift.up) [] bodyExpr)).length =
        2 * xs.length := by
      rw [hev0, List.length_map]; simpa [splitStep] using (splitStep_props hM hM1 xs hxs).1
    rw [algProg_bitCost_eq, Computability.AlgType.toSem_prod, Equiv.prodCongr_apply,
      Prod.map_apply, Computability.AlgType.toSem_list, Computability.listMapEquiv_apply,
      Computability.AlgType.toSem_nat,
      show (Equiv.ulift.symm : ℕ → ULift.{u} ℕ) = ULift.up from rfl]
    dsimp only [splitStepProg]
    change 1 + (1 + (1 + (Computability.bitCostExpr R mc
      (.listFoldl (xs.map ULift.up) [] bodyExpr) +
      ((Computability.evalExpr R (.listFoldl (xs.map ULift.up) [] bodyExpr)).length + 1)))) ≤ _
    rw [hlen_rev]
    have hmulK : xs.length * (1 + Kstep) ≤ xs.length * (5 + 2 * U2) :=
      Nat.mul_le_mul_left _ (by dsimp [Kstep]; omega)
    have heqU : xs.length * (5 + 2 * Computability.bitLen M2 *
        (Computability.bitLen (Computability.bitLen M2)) ^ 2) =
        xs.length * (5 + 2 * U2) := by dsimp [U2]; ring
    rw [heqU]; omega

private def modsProg : Computability.AlgProg.{u} .nat (.list .nat) where
  expr j0 :=
    .letBind (.natLit 0) fun z ↦ .letBind (.natLit 2) fun two ↦ .letBind .nil fun emp ↦
    .letBind (.cons two emp) fun initMods ↦
    .natIter j0 initMods fun _ ms ↦
      .letBind (.listGetD ms z two) fun d ↦ .letBind (.natMul d d) fun d2 ↦ .cons d2 ms

private lemma modsProg_spec {R : Type u} [Field R] (mc : ℕ → ℕ → ℕ) {j0 B : ℕ}
    (hB : 1 ≤ B) (hj0 : ∀ k < j0, 2 ^ k ≤ B) :
    modsProg.eval R j0 = modsOf j0 ∧
      modsProg.bitCost R mc j0 ≤
        8 + j0 * (8 * B * (Computability.bitLen B) ^ 2 + 6) := by
  set Wb := B * (Computability.bitLen B) ^ 2
  obtain ⟨hinv, hcost⟩ := Computability.natIter_invariant_and_bitCost_le R mc
    (s := .list .nat) j0 (8 * Wb + 5) [ULift.up 2]
    (fun _ ms ↦ .letBind (.listGetD ms (ULift.up 0) (ULift.up 2)) fun d ↦
      .letBind (.natMul d d) fun d2 ↦ .cons d2 ms)
    (fun k ms ↦ ms = (modsOf k).map ULift.up) rfl
    (fun k hk ms hms ↦ by
      subst hms
      obtain ⟨hhd, hlen, _⟩ := modsOf_props k
      have hget : ((modsOf k).map ULift.up).getD 0 (ULift.up 2) = ULift.up (2 ^ (2 ^ k)) := by
        cases hm : modsOf k with
        | nil => simp [hm] at hlen
        | cons hd tl => simp [hm] at hhd; simp [hhd]
      refine ⟨by
        simp only [evalExpr_letBind, evalExpr_listGetD, evalExpr_natMul, evalExpr_cons, modsOf]
        rw [hget, hhd]; simp, ?_⟩
      simp only [bitCostExpr_letBind, bitCostExpr_listGetD, bitCostExpr_natMul, bitCostExpr_cons,
        evalExpr_listGetD, evalExpr_natMul, hget]
      have hbd : Computability.bitLen (2 ^ (2 ^ k)) ≤ 2 * B := by
        rw [bitLen_two_pow]; have := hj0 k hk; omega
      have hbL : Computability.bitLen (2 * B) ≤ 2 * Computability.bitLen B := bitLen_two_mul_le B
      have hmul_c : Computability.fastIntOpCost (2 ^ (2 ^ k)) (2 ^ (2 ^ k)) ≤ 8 * Wb := by
        calc Computability.fastIntOpCost (2 ^ (2 ^ k)) (2 ^ (2 ^ k))
            ≤ (2 * B) * (2 * Computability.bitLen B) ^ 2 := by
              simp only [Computability.fastIntOpCost_def, max_self]
              exact Nat.mul_le_mul hbd (Nat.pow_le_pow_left
                ((Computability.bitLen_mono hbd).trans hbL) 2)
          _ = 8 * Wb := by dsimp [Wb]; ring
      omega)
  refine ⟨?_, ?_⟩
  · rw [algProg_eval_eq, Computability.AlgType.toSem_nat,
      Computability.AlgType.toSem_list, Computability.listMapEquiv_symm_apply,
      Computability.AlgType.toSem_nat, Equiv.symm_symm,
      show (Equiv.ulift : ULift.{u} ℕ ≃ ℕ) = ⟨ULift.down, ULift.up, fun _ ↦ rfl, fun _ ↦ rfl⟩
        from rfl]
    dsimp only [modsProg, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk]
    rw [evalExpr_letBind, evalExpr_letBind, evalExpr_letBind, evalExpr_letBind]
    simp only [evalExpr_natLit, evalExpr_nil, evalExpr_cons]
    rw [hinv]; simp [Function.comp_def]
  · rw [algProg_bitCost_eq, Computability.AlgType.toSem_nat,
      show (Equiv.ulift.symm : ℕ → ULift.{u} ℕ) = ULift.up from rfl]
    dsimp only [modsProg]
    rw [bitCostExpr_letBind, bitCostExpr_letBind, bitCostExpr_letBind, bitCostExpr_letBind]
    simp only [evalExpr_natLit, evalExpr_nil, evalExpr_cons, bitCostExpr_natLit,
      bitCostExpr_nil, bitCostExpr_cons]
    have hb2 : Computability.bitLen 2 = 2 := by decide
    rw [Computability.bitLen_zero, hb2]
    have hexp : j0 * (8 * B * (Computability.bitLen B) ^ 2 + 6) = j0 * (1 + (8 * Wb + 5)) := by
      dsimp [Wb]; ring
    rw [hexp]; omega

private def splitAllProg :
    Computability.AlgProg.{u} (.prod (.list .nat) .nat) (.list .nat) where
  expr inp :=
    .letBind (.fst inp) fun mods ↦ .letBind (.snd inp) fun m ↦ .letBind .nil fun emp ↦
    .letBind (.cons m emp) fun initXs ↦
    .listFoldl mods initXs fun xs M ↦
      .letBind (.pair xs M) fun p ↦ splitStepProg.expr p

private lemma splitAllProg_spec {R : Type u} [Field R] (mc : ℕ → ℕ → ℕ) {j0 B m : ℕ}
    (hB : 1 ≤ B) (hpow : 2 ^ (j0 + 1) ≤ 2 * B) (hm : m < 2 ^ (2 ^ (j0 + 1))) :
    splitAllProg.eval R (modsOf j0, m) = splitAll (modsOf j0) [m] ∧
      splitAllProg.bitCost R mc (modsOf j0, m) ≤
        5 + (j0 + 1) * (150 * (B * (Computability.bitLen B) ^ 2)) := by
  set Wb := B * (Computability.bitLen B) ^ 2
  have hWb_pos : 1 ≤ Wb := Nat.mul_pos hB (pow_pos (Computability.bitLen_pos B) 2)
  let stepF : Computability.ValTy.Sem R (.list .nat) → Computability.ValTy.Sem R .nat →
      Computability.AlgExpr (Computability.ValTy.Sem R) (.list .nat) :=
    fun xs M ↦ .letBind (.pair xs M) fun p ↦ splitStepProg.expr p
  have hall : ∀ (j : ℕ) (xs : List ℕ), 2 ^ (j + 1) * xs.length ≤ 2 * B →
      (∀ x ∈ xs, x < 2 ^ (2 ^ (j + 1))) →
      Computability.evalExpr R (.listFoldl ((modsOf j).map ULift.up) (xs.map ULift.up) stepF) =
        (splitAll (modsOf j) xs).map ULift.up ∧
      Computability.bitCostExpr R mc
        (.listFoldl ((modsOf j).map ULift.up) (xs.map ULift.up) stepF) ≤
        1 + (j + 1) * (150 * Wb) := by
    intro j; induction j with
    | zero =>
      intro xs hlen_bd hxs
      obtain ⟨hev0, hcost0⟩ := splitStepProg_spec (R := R) mc (M1 := 2) (M2 := 4) rfl
        (by decide) xs (fun x hx ↦ by simpa using hxs x hx)
      have hev_e := evalExpr_prog splitStepProg (R := R) (β := List ℕ) (xs, 2)
      have hc_e := bitCostExpr_prog mc splitStepProg (R := R) (xs, 2)
      simp only [Computability.AlgType.toSem_prod, Computability.AlgType.toSem_list,
        Computability.AlgType.toSem_nat, Equiv.prodCongr_apply, Prod.map_apply,
        Computability.listMapEquiv_apply,
        show (Equiv.ulift.symm : ℕ → ULift.{u} ℕ) = ULift.up from rfl] at hev_e hc_e
      have hstep0 : Computability.evalExpr R (stepF (xs.map ULift.up) (ULift.up 2)) =
          (splitStep 2 xs).map ULift.up := by
        dsimp only [stepF]; rw [evalExpr_letBind, evalExpr_pair, hev_e, hev0]
      have hsc0 : Computability.bitCostExpr R mc (stepF (xs.map ULift.up) (ULift.up 2)) =
          1 + splitStepProg.bitCost R mc (xs, 2) := by
        dsimp only [stepF]; rw [bitCostExpr_letBind, bitCostExpr_pair, evalExpr_pair, hc_e]
      simp only [modsOf, splitAll, List.map_cons, List.map_nil]
      rw [evalExpr_listFoldl, List.foldl_cons, List.foldl_nil, hstep0]
      refine ⟨rfl, ?_⟩
      rw [bitCostExpr_listFoldl, listFoldlCost_cons, hstep0, listFoldlCost_nil, hsc0]
      have hb4 : Computability.bitLen 4 = 3 := by decide
      have hb3 : Computability.bitLen 3 = 2 := by decide
      rw [hb4, hb3] at hcost0
      have hxs_le : xs.length ≤ B := by omega
      have h1 : B ≤ Wb := Nat.le_mul_of_pos_right B (pow_pos (Computability.bitLen_pos B) 2)
      omega
    | succ j ih =>
      intro xs hlen_bd hxs
      obtain ⟨hhd, _, _⟩ := modsOf_props j
      set M1 := 2 ^ (2 ^ (j + 1))
      set M2 := 2 ^ (2 ^ (j + 2))
      have hM : M2 = M1 * M1 := by
        dsimp [M1, M2]; rw [← pow_add, show 2 ^ (j + 2) = 2 ^ (j + 1) + 2 ^ (j + 1) by
          rw [show j + 2 = (j + 1) + 1 from rfl, pow_succ, mul_two]]
      have h2le : 2 ≤ M1 := Nat.le_self_pow (Nat.pos_iff_ne_zero.mp (by positivity)) 2
      have hhd' : (modsOf j).headD 2 * (modsOf j).headD 2 = M1 := by
        dsimp [M1]; rw [hhd, ← pow_add, show 2 ^ j + 2 ^ j = 2 ^ (j + 1) by rw [pow_succ, mul_two]]
      obtain ⟨hl1, hb1, _⟩ := splitStep_props hM h2le xs hxs
      obtain ⟨hev1, hcost1⟩ := splitStepProg_spec (R := R) mc hM h2le xs hxs
      have hev_e := evalExpr_prog splitStepProg (R := R) (β := List ℕ) (xs, M1)
      have hc_e := bitCostExpr_prog mc splitStepProg (R := R) (xs, M1)
      simp only [Computability.AlgType.toSem_prod, Computability.AlgType.toSem_list,
        Computability.AlgType.toSem_nat, Equiv.prodCongr_apply, Prod.map_apply,
        Computability.listMapEquiv_apply,
        show (Equiv.ulift.symm : ℕ → ULift.{u} ℕ) = ULift.up from rfl] at hev_e hc_e
      have hstep1 : Computability.evalExpr R (stepF (xs.map ULift.up) (ULift.up M1)) =
          (splitStep M1 xs).map ULift.up := by
        dsimp only [stepF]; rw [evalExpr_letBind, evalExpr_pair, hev_e, hev1]
      have hsc1 : Computability.bitCostExpr R mc (stepF (xs.map ULift.up) (ULift.up M1)) =
          1 + splitStepProg.bitCost R mc (xs, M1) := by
        dsimp only [stepF]; rw [bitCostExpr_letBind, bitCostExpr_pair, evalExpr_pair, hc_e]
      have hlen_bd' : 2 ^ (j + 1) * (splitStep M1 xs).length ≤ 2 * B := by
        rw [hl1]
        have hp2 : 2 ^ (j + 1) * (2 * xs.length) = 2 ^ (j + 2) * xs.length := by
          rw [show j + 2 = (j + 1) + 1 from rfl, pow_succ]; ring
        exact hp2.trans_le hlen_bd
      obtain ⟨ihev, ihcost⟩ := ih (splitStep M1 xs) hlen_bd' hb1
      simp only [modsOf, splitAll, hhd', List.map_cons]
      rw [evalExpr_listFoldl, List.foldl_cons, hstep1, ← evalExpr_listFoldl]
      refine ⟨ihev, ?_⟩
      rw [bitCostExpr_listFoldl, listFoldlCost_cons, hstep1, hsc1]
      rw [bitCostExpr_listFoldl] at ihcost
      have hstep_ub : splitStepProg.bitCost R mc (xs, M1) ≤ 147 * Wb := by
        rcases (by omega : xs.length = 0 ∨ 1 ≤ xs.length) with h0 | h1
        · rw [h0] at hcost1; omega
        · have h2j2_le : 2 ^ (j + 2) ≤ 2 * B := le_trans (Nat.le_mul_of_pos_right _ h1) hlen_bd
          have hbM2 : Computability.bitLen M2 ≤ 3 * B := by dsimp [M2]; rw [bitLen_two_pow]; omega
          have hbbM2 : Computability.bitLen (Computability.bitLen M2) ≤
              3 * Computability.bitLen B := by
            have hlt : Computability.bitLen M2 < 2 ^ (Computability.bitLen B + 2) := by
              calc Computability.bitLen M2 ≤ 3 * B := hbM2
                _ < 4 * 2 ^ Computability.bitLen B := by have := bitLen_lt_two_pow B; omega
                _ = 2 ^ (Computability.bitLen B + 2) := by rw [pow_add]; ring
            have := bitLen_le_of_lt_two_pow (by omega) hlt
            have := Computability.bitLen_pos B; omega
          have hxs_le : xs.length ≤ 2 * B :=
            le_trans (Nat.le_mul_of_pos_left _ (by positivity)) hlen_bd
          have hprod_le : xs.length * Computability.bitLen M2 ≤ 6 * B := by
            rw [show Computability.bitLen M2 = 2 ^ (j + 2) + 1 from bitLen_two_pow _]; nlinarith
          have hbpos := pow_pos (Computability.bitLen_pos B) 2
          have hB_le_Wb : B ≤ Wb := Nat.le_mul_of_pos_right B hbpos
          have hsq : (Computability.bitLen (Computability.bitLen M2)) ^ 2 ≤
              9 * (Computability.bitLen B) ^ 2 := by
            calc _ ≤ (3 * Computability.bitLen B) ^ 2 := Nat.pow_le_pow_left hbbM2 2
              _ = 9 * (Computability.bitLen B) ^ 2 := by ring
          have hmain_term : xs.length * (5 + 2 * Computability.bitLen M2 *
              (Computability.bitLen (Computability.bitLen M2)) ^ 2) ≤ 118 * Wb := by
            calc xs.length * (5 + 2 * Computability.bitLen M2 *
                  (Computability.bitLen (Computability.bitLen M2)) ^ 2)
                = 5 * xs.length + 2 * (xs.length * Computability.bitLen M2) *
                    (Computability.bitLen (Computability.bitLen M2)) ^ 2 := by ring
              _ ≤ 10 * B + 2 * (6 * B) * (9 * (Computability.bitLen B) ^ 2) :=
                  Nat.add_le_add (by omega) (Nat.mul_le_mul (Nat.mul_le_mul_left 2 hprod_le) hsq)
              _ ≤ 10 * Wb + 108 * Wb := by
                  refine Nat.add_le_add (Nat.mul_le_mul_left 10 hB_le_Wb) ?_
                  dsimp [Wb]; ring_nf; exact le_rfl
              _ = 118 * Wb := by ring
          omega
      have hexp : (j + 1 + 1) * (150 * Wb) = (j + 1) * (150 * Wb) + 150 * Wb := by ring
      rw [hexp]; omega
  obtain ⟨hev_all, hcost_all⟩ := hall j0 [m] (by simpa using hpow)
    (fun x hx ↦ (List.mem_singleton.mp hx) ▸ hm)
  refine ⟨?_, ?_⟩
  · rw [algProg_eval_eq, Computability.AlgType.toSem_prod, Equiv.prodCongr_apply,
      Prod.map_apply, Computability.AlgType.toSem_list, Computability.listMapEquiv_apply,
      Computability.AlgType.toSem_nat, Computability.listMapEquiv_symm_apply,
      show (Equiv.ulift.symm : ℕ → ULift.{u} ℕ) = ULift.up from rfl]
    change (Computability.evalExpr R (.listFoldl ((modsOf j0).map ULift.up)
      ([m].map ULift.up) stepF)).map ULift.down = _
    rw [hev_all]; simp [Function.comp_def]
  · rw [algProg_bitCost_eq, Computability.AlgType.toSem_prod, Equiv.prodCongr_apply,
      Prod.map_apply, Computability.AlgType.toSem_list, Computability.listMapEquiv_apply,
      Computability.AlgType.toSem_nat,
      show (Equiv.ulift.symm : ℕ → ULift.{u} ℕ) = ULift.up from rfl]
    change 1 + (1 + (1 + (1 + Computability.bitCostExpr R mc
      (.listFoldl ((modsOf j0).map ULift.up) ([m].map ULift.up) stepF)))) ≤ _
    omega

private def hornerBitsProg : Computability.AlgProg.{u} .nat (.list .nat) where
  expr m :=
    .letBind (.natLog2 m) fun lm ↦ .letBind (.natLit 0) fun z ↦ .letBind (.natLit 1) fun one ↦
    .letBind (.natAdd lm one) fun B ↦ .letBind (.natClog2 B) fun t ↦
    .letBind (.natEq t z) fun isZero ↦ .letBind .nil fun emp ↦
    .ite isZero (.cons m emp)
      (.letBind (.natSub t one) fun j0 ↦ .letBind (modsProg.expr j0) fun mods ↦
       .letBind (.pair mods m) fun pm ↦ splitAllProg.expr pm)

private lemma hornerBitsProg_spec {R : Type u} [Field R] (mc : ℕ → ℕ → ℕ) (m : ℕ) :
    let bs : List ℕ := hornerBitsProg.eval R m
    bs.length ≤ 2 * Computability.bitLen m ∧ (∀ b ∈ bs, b < 2) ∧
      bs.foldl (fun acc b ↦ 2 * acc + b) 0 = m ∧
      hornerBitsProg.bitCost R mc m ≤
        300 * Computability.bitLen m * (Computability.bitLen (Computability.bitLen m)) ^ 3 := by
  intro bs
  set B := Computability.bitLen m
  have hB_pos : 1 ≤ B := Computability.bitLen_pos m
  set Wb := B * (Computability.bitLen B) ^ 2
  have hWb_pos : 1 ≤ Wb := Nat.mul_pos hB_pos (pow_pos (Computability.bitLen_pos B) 2)
  set Z := B * (Computability.bitLen B) ^ 3
  have hZ_pos : 1 ≤ Z := Nat.mul_pos hB_pos (pow_pos (Computability.bitLen_pos B) 3)
  set t := Nat.clog 2 B
  have ht_le_bB : t ≤ Computability.bitLen B := clog_two_le_bitLen B
  have hm_lt_B : m < 2 ^ B := bitLen_lt_two_pow m
  have hfast_m : Computability.fastIntOpCost m m ≤ 8 * Z := by
    calc Computability.fastIntOpCost m m = Wb := by
          simp [Computability.fastIntOpCost_def, Wb, B]
      _ ≤ Z := Nat.mul_le_mul_left B (Nat.pow_le_pow_right (Computability.bitLen_pos B) (by decide))
      _ ≤ 8 * Z := by omega
  have hfast_B : Computability.fastIntOpCost B B ≤ 8 * Z := by
    calc Computability.fastIntOpCost B B
        = Computability.bitLen B * (Computability.bitLen (Computability.bitLen B)) ^ 2 := by
          simp [Computability.fastIntOpCost_def]
      _ ≤ Computability.bitLen B * (4 * Computability.bitLen B) :=
          Nat.mul_le_mul_left _ (sq_bitLen_le_four_mul (Computability.bitLen_pos B))
      _ = 4 * (1 * (Computability.bitLen B) ^ 2) := by ring
      _ ≤ 4 * Wb := Nat.mul_le_mul_left 4 (Nat.mul_le_mul_right _ hB_pos)
      _ ≤ 4 * Z := Nat.mul_le_mul_left 4
          (Nat.mul_le_mul_left B (Nat.pow_le_pow_right (Computability.bitLen_pos B) (by decide)))
      _ ≤ 8 * Z := by omega
  by_cases ht0 : t = 0
  · have hB1 : B = 1 := by
      have : B ≤ 2 ^ t := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mp le_rfl
      rw [ht0] at this; omega
    have hm_lt2 : m < 2 := by simpa [hB1] using hm_lt_B
    have hev : bs = [m] := by
      rw [show bs = hornerBitsProg.eval R m from rfl, algProg_eval_eq,
        Computability.AlgType.toSem_nat, Computability.AlgType.toSem_list,
        Computability.listMapEquiv_symm_apply]
      dsimp only [hornerBitsProg]
      have hlm : Nat.log 2 m + 1 = B := by rfl
      simp [hlm, show Nat.clog 2 B = t from rfl, ht0]
    refine ⟨by rw [hev]; simp; omega, fun b hb ↦ by rw [hev, List.mem_singleton] at hb; omega,
      by rw [hev]; simp, ?_⟩
    rw [algProg_bitCost_eq, Computability.AlgType.toSem_nat]
    dsimp only [hornerBitsProg]
    have hlm : Nat.log 2 m + 1 = B := by rfl
    simp only [bitCostExpr_letBind, bitCostExpr_natLog2, bitCostExpr_natLit, bitCostExpr_natAdd,
      bitCostExpr_natClog2, bitCostExpr_natEq, bitCostExpr_nil, bitCostExpr_ite, bitCostExpr_cons,
      evalExpr_natLog2, evalExpr_natLit, evalExpr_natAdd, evalExpr_natClog2, evalExpr_natEq,
      evalExpr_nil, show (Equiv.ulift.symm m : ULift.{u} ℕ).down = m from rfl, hlm,
      show Nat.clog 2 B = t from rfl, ht0, decide_true, ↓reduceIte,
      Computability.bitLen_zero, Computability.bitLen_one]
    have hblm : Computability.bitLen (Nat.log 2 m) ≤ Computability.bitLen B :=
      Computability.bitLen_mono (by omega)
    have hbB_le_Z : Computability.bitLen B ≤ Z := by
      calc Computability.bitLen B ≤ (Computability.bitLen B) ^ 3 := Nat.le_self_pow (by decide) _
        _ ≤ Z := Nat.le_mul_of_pos_left _ hB_pos
    have h300 : 300 * B * (Computability.bitLen B) ^ 3 = 300 * Z := by dsimp [Z]; ring
    rw [h300]; omega
  · set j0 := t - 1
    have hj0_eq : j0 + 1 = t := by omega
    have hpow_t_le : 2 ^ t ≤ 2 * B := two_pow_clog_le_two_mul hB_pos
    have hB_le_pow_t : B ≤ 2 ^ t := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mp le_rfl
    have hm_lt_top : m < 2 ^ (2 ^ (j0 + 1)) :=
      lt_of_lt_of_le hm_lt_B (Nat.pow_le_pow_right (by decide) (hj0_eq ▸ hB_le_pow_t))
    obtain ⟨hmods_ev, hmods_cost⟩ := modsProg_spec (R := R) mc (j0 := j0) hB_pos fun k hk ↦ by
      have hnot : ¬ t ≤ k := by omega
      rw [Nat.clog_le_iff_le_pow (by decide : 1 < 2)] at hnot; omega
    obtain ⟨hsp_ev, hsp_cost⟩ := splitAllProg_spec (R := R) mc hB_pos (hj0_eq ▸ hpow_t_le) hm_lt_top
    obtain ⟨hsp_len, hsp_lt, hsp_val⟩ := splitAll_modsOf j0 [m]
      (fun x hx ↦ (List.mem_singleton.mp hx) ▸ hm_lt_top)
    have hm_e := evalExpr_prog modsProg (R := R) (β := List ℕ) j0
    have hm_c := bitCostExpr_prog mc modsProg (R := R) j0
    have hs_e := evalExpr_prog splitAllProg (R := R) (β := List ℕ) (modsOf j0, m)
    have hs_c := bitCostExpr_prog mc splitAllProg (R := R) (modsOf j0, m)
    simp only [Computability.AlgType.toSem_prod, Computability.AlgType.toSem_list,
      Computability.AlgType.toSem_nat, Equiv.prodCongr_apply, Prod.map_apply,
      Computability.listMapEquiv_apply,
      show (Equiv.ulift.symm : ℕ → ULift.{u} ℕ) = ULift.up from rfl]
      at hm_e hm_c hs_e hs_c
    rw [hmods_ev] at hm_e
    rw [hsp_ev] at hs_e
    have hev_bs : bs = splitAll (modsOf j0) [m] := by
      rw [show bs = hornerBitsProg.eval R m from rfl, algProg_eval_eq,
        Computability.AlgType.toSem_nat, Computability.AlgType.toSem_list,
        Computability.listMapEquiv_symm_apply,
        show (Equiv.ulift.symm : ℕ → ULift.{u} ℕ) = ULift.up from rfl]
      dsimp only [hornerBitsProg]
      have hlm : Nat.log 2 m + 1 = B := by rfl
      have hsub : t - 1 = j0 := by rfl
      simp only [evalExpr_letBind, evalExpr_natLog2, evalExpr_natLit, evalExpr_natAdd,
        evalExpr_natClog2, evalExpr_natEq, evalExpr_nil, evalExpr_ite, evalExpr_natSub,
        evalExpr_pair, hlm, show Nat.clog 2 B = t from rfl, ht0, decide_false,
        Bool.false_eq_true, ↓reduceIte, hsub, hm_e, hs_e]
      simp [Function.comp_def]
    refine ⟨by rw [hev_bs, hsp_len]; simp [hj0_eq, hpow_t_le],
      fun b hb ↦ hsp_lt b (hev_bs ▸ hb),
      by rw [hev_bs]; simpa [evalBase] using hsp_val, ?_⟩
    rw [algProg_bitCost_eq, Computability.AlgType.toSem_nat,
      show (Equiv.ulift.symm : ℕ → ULift.{u} ℕ) = ULift.up from rfl]
    dsimp only [hornerBitsProg]
    have hlm : Nat.log 2 m + 1 = B := by rfl
    have hsub : t - 1 = j0 := by rfl
    simp only [bitCostExpr_letBind, bitCostExpr_natLog2, bitCostExpr_natLit, bitCostExpr_natAdd,
      bitCostExpr_natClog2, bitCostExpr_natEq, bitCostExpr_nil, bitCostExpr_ite,
      bitCostExpr_natSub, bitCostExpr_pair, evalExpr_natLog2, evalExpr_natLit, evalExpr_natAdd,
      evalExpr_natClog2, evalExpr_natEq, evalExpr_nil, evalExpr_natSub, evalExpr_pair, hlm,
      show Nat.clog 2 B = t from rfl, ht0, decide_false, Bool.false_eq_true, ↓reduceIte,
      Computability.bitLen_zero, Computability.bitLen_one, hsub, hm_e, hm_c, hs_c]
    have hall_Z : (j0 + 1) * (150 * Wb) ≤ 150 * Z := by
      rw [hj0_eq]
      calc t * (150 * Wb) ≤ Computability.bitLen B * (150 * Wb) :=
            Nat.mul_le_mul_right _ ht_le_bB
        _ = 150 * Z := by dsimp [Wb, Z]; ring
    have hmods_Z : j0 * (8 * B * (Computability.bitLen B) ^ 2 + 6) ≤ 14 * Z := by
      have h8 : 8 * B * (Computability.bitLen B) ^ 2 + 6 ≤ 14 * Wb := by
        have : 8 * B * (Computability.bitLen B) ^ 2 = 8 * Wb := by dsimp [Wb]; ring
        rw [this]; omega
      calc j0 * (8 * B * (Computability.bitLen B) ^ 2 + 6)
          ≤ j0 * (14 * Wb) := Nat.mul_le_mul_left _ h8
        _ ≤ Computability.bitLen B * (14 * Wb) := Nat.mul_le_mul_right _ (by omega)
        _ = 14 * Z := by dsimp [Wb, Z]; ring
    have hblm : Computability.bitLen (Nat.log 2 m) ≤ Z :=
      (Computability.bitLen_mono (by omega : Nat.log 2 m ≤ B)).trans <|
        (Nat.le_self_pow (by decide : 3 ≠ 0) _).trans (Nat.le_mul_of_pos_left _ hB_pos)
    have hbt_Z : Computability.bitLen t ≤ Z := by
      have h1 : Computability.bitLen t ≤ Computability.bitLen B :=
        (Computability.bitLen_mono ht_le_bB).trans (bitLen_le_self (Computability.bitLen_pos B))
      exact h1.trans ((Nat.le_self_pow (by decide : 3 ≠ 0) _).trans
        (Nat.le_mul_of_pos_left _ hB_pos))
    have h300 : 300 * B * (Computability.bitLen B) ^ 3 = 300 * Z := by dsimp [Z]; ring
    have h150 : (j0 + 1) * (150 * (B * (Computability.bitLen B) ^ 2)) =
        (j0 + 1) * (150 * Wb) := by rfl
    rw [h150] at hsp_cost; rw [h300]; omega

private def xqStageProg : Computability.AlgProg.{u} (.prod .poly (.list .nat)) .poly where
  expr inp :=
    .letBind (.fst inp) fun h ↦ .letBind (.snd inp) fun qBits ↦
    .letBind .polyOne fun oneP ↦ .letBind .polyX fun xP ↦
    .letBind (.polyModByMonic oneP h) fun init1 ↦
    .listFoldl qBits init1 fun acc b ↦
      .letBind (.polyMul acc acc) fun sq ↦ .letBind (.polyModByMonic sq h) fun sqMod ↦
      .letBind (.natLit 1) fun oneN ↦ .letBind (.natEq b oneN) fun isOdd ↦
      .ite isOdd (.letBind (.polyMul sqMod xP) fun mx ↦ .polyModByMonic mx h) (.var sqMod)

private lemma xqStageProg_spec {F : Type u} [Field F] [Fintype F] (mc : ℕ → ℕ → ℕ) {h : F[X]}
    (hh : h.Monic) (hn : 1 ≤ h.natDegree) (bs : List ℕ) (hbs : ∀ b ∈ bs, b < 2) :
    xqStageProg.eval F (h, bs) = X ^ (bs.foldl (fun acc b ↦ 2 * acc + b) 0) %ₘ h ∧
      xqStageProg.bitCost F mc (h, bs) ≤
        (16 + 38 * bs.length) * h.natDegree * (Computability.bitLen h.natDegree) ^ 2 *
          (Computability.bitLen (Fintype.card F)) ^ 2 := by
  set n := h.natDegree; set qBits := Computability.bitLen (Fintype.card F)
  have hcard_q : Computability.bitLen (Nat.card F) = qBits := by
    simp [qBits, Nat.card_eq_fintype_card]
  have hstep : ∀ (ys : List ℕ) (c : ℕ), (∀ b ∈ ys, b < 2) →
      (ys.map ULift.up.{u}).foldl (fun (acc : F[X]) (b : ULift.{u} ℕ) ↦
        if decide (b.down = 1) = true then (((acc * acc) %ₘ h) * X) %ₘ h else (acc * acc) %ₘ h)
        (X ^ c %ₘ h) = X ^ (ys.foldl (fun acc b ↦ 2 * acc + b) c) %ₘ h := by
    intro ys; induction ys with
    | nil => intro _ _; rfl
    | cons b tl ih =>
      intro c hy; have hb : b < 2 := hy b List.mem_cons_self
      have hsq : ((X ^ c %ₘ h) * (X ^ c %ₘ h)) %ₘ h = X ^ (2 * c) %ₘ h := by
        rw [mul_modByMonic _ _ hh, ← pow_add, ← two_mul]
      simp only [List.map_cons, List.foldl_cons]
      rcases (by omega : b = 0 ∨ b = 1) with rfl | rfl
      · simpa [hsq] using ih (2 * c) (fun z hz ↦ hy z (List.mem_cons_of_mem _ hz))
      · have hmx : ((X ^ (2 * c) %ₘ h) * X) %ₘ h = X ^ (2 * c + 1) %ₘ h := by
          rw [mul_X_modByMonic _ hh, pow_succ]
        simpa [hsq, hmx] using ih (2 * c + 1) (fun z hz ↦ hy z (List.mem_cons_of_mem _ hz))
  refine ⟨by
    change (Computability.evalExpr F (xqStageProg.expr (h, bs.map ULift.up)) : F[X]) = _
    dsimp only [xqStageProg]
    simp only [evalExpr_letBind, evalExpr_fst, evalExpr_snd, evalExpr_polyOne, evalExpr_polyX,
      evalExpr_polyModByMonic, evalExpr_listFoldl, evalExpr_polyMul, evalExpr_natLit,
      evalExpr_natEq, evalExpr_ite, evalExpr_var]
    simpa [pow_zero] using hstep bs 0 hbs, ?_⟩
  set W := n * (Computability.bitLen n) ^ 2 * qBits ^ 2
  have hfast_le : ∀ D ≤ 2 * n, Computability.fastPolyOpCost D qBits ≤ 8 * W := fun D hD ↦ by
    have hbD := (Computability.bitLen_mono hD).trans (bitLen_two_mul_le n)
    calc Computability.fastPolyOpCost D qBits
        ≤ (2 * n) * (2 * Computability.bitLen n) ^ 2 * qBits ^ 2 :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul hD (Nat.pow_le_pow_left hbD 2))
      _ = 8 * W := by dsimp [W]; ring
  have hW_pos : 1 ≤ W := Nat.mul_pos (Nat.mul_pos hn (pow_pos (Computability.bitLen_pos n) 2))
    (pow_pos (Computability.bitLen_pos _) 2)
  have hdeg_one : Computability.degSize (1 : F[X]) = 1 := by simp [Computability.degSize_def]
  have hdeg_X : Computability.degSize (X : F[X]) = 2 := by simp [Computability.degSize_def]
  obtain ⟨_, hfoldCost⟩ := Computability.listFoldl_invariant_and_bitCost_le F mc
    (a := .nat) (s := .poly) (bs.map ULift.up) (36 * W) (1 %ₘ h)
    (fun acc b ↦ .letBind (.polyMul acc acc) fun sq ↦ .letBind (.polyModByMonic sq h) fun sqMod ↦
      .letBind (.natLit 1) fun oneN ↦ .letBind (.natEq b oneN) fun isOdd ↦
      .ite isOdd (.letBind (.polyMul sqMod X) fun mx ↦ .polyModByMonic mx h) (.var sqMod))
    (fun p ↦ Computability.degSize p ≤ n) (degSize_modByMonic_le 1 hh hn)
    (fun acc hacc b hb ↦ by
      obtain ⟨b0, hb0_mem, rfl⟩ := List.mem_map.mp hb
      have hb_lt : b0 < 2 := hbs b0 hb0_mem
      have hsq_deg : Computability.degSize (acc * acc) ≤ 2 * n := by
        have : acc.natDegree < n := by simp only [Computability.degSize_def] at hacc; omega
        have := natDegree_mul_le (p := acc) (q := acc); simp only [Computability.degSize_def]; omega
      have hsqMod_deg := degSize_modByMonic_le (acc * acc) hh hn
      have hmx_deg : Computability.degSize (((acc * acc) %ₘ h) * X) ≤ 2 * n := by
        have : ((acc * acc) %ₘ h).natDegree < n := by
          simp only [Computability.degSize_def] at hsqMod_deg; omega
        have : (((acc * acc) %ₘ h) * X).natDegree ≤ ((acc * acc) %ₘ h).natDegree + 1 :=
          natDegree_mul_le.trans (by simp)
        simp only [Computability.degSize_def]; omega
      have hc1 := hfast_le (Computability.degSize acc) (by omega)
      have hc2 := hfast_le (max (Computability.degSize (acc * acc)) (Computability.degSize h))
        (max_le hsq_deg (by simp only [Computability.degSize_def, n]; omega))
      have hc3 := hfast_le (max (Computability.degSize ((acc * acc) %ₘ h)) 2) (by omega)
      have hc4 := hfast_le
        (max (Computability.degSize (((acc * acc) %ₘ h) * X)) (Computability.degSize h))
        (max_le hmx_deg (by simp only [Computability.degSize_def, n]; omega))
      simp only [evalExpr_letBind, evalExpr_polyMul, evalExpr_polyModByMonic, evalExpr_natLit,
        evalExpr_natEq, evalExpr_ite, evalExpr_var, bitCostExpr_letBind, bitCostExpr_polyMul,
        bitCostExpr_polyModByMonic, bitCostExpr_natLit, bitCostExpr_natEq, bitCostExpr_ite,
        bitCostExpr_var]
      rcases (by omega : b0 = 0 ∨ b0 = 1) with rfl | rfl
      · refine ⟨hsqMod_deg, ?_⟩
        simp only [Nat.reduceEqDiff, decide_false, Bool.false_eq_true, ↓reduceIte,
          hcard_q, Computability.bitLen_zero, Computability.bitLen_one, max_self]; omega
      · refine ⟨degSize_modByMonic_le _ hh hn, ?_⟩
        simp only [decide_true, ↓reduceIte, hcard_q, Computability.bitLen_one, max_self, hdeg_X]
        omega)
  change Computability.bitCostExpr F mc (xqStageProg.expr (h, bs.map ULift.up)) ≤ _
  dsimp only [xqStageProg]
  rw [bitCostExpr_letBind, bitCostExpr_letBind, bitCostExpr_letBind, bitCostExpr_letBind,
    bitCostExpr_letBind]
  simp only [evalExpr_fst, evalExpr_snd, evalExpr_polyOne, evalExpr_polyX, evalExpr_polyModByMonic,
    bitCostExpr_fst, bitCostExpr_snd, bitCostExpr_polyOne, bitCostExpr_polyX,
    bitCostExpr_polyModByMonic]
  rw [List.length_map] at hfoldCost
  have hinit1 := hfast_le (max 1 (Computability.degSize h))
    (by simp only [Computability.degSize_def, n]; omega)
  have hq_le : qBits ≤ W := by
    calc qBits = 1 * 1 * qBits := by ring
      _ ≤ (n * (Computability.bitLen n) ^ 2) * qBits * qBits := Nat.mul_le_mul_right _
          (Nat.mul_le_mul (Nat.mul_pos hn (pow_pos (Computability.bitLen_pos n) 2))
            (Computability.bitLen_pos _))
      _ = W := by dsimp [W]; ring
  have hmul : bs.length * (1 + 36 * W) ≤ 38 * (bs.length * W) := by
    calc bs.length * (1 + 36 * W) ≤ bs.length * (38 * W) := Nat.mul_le_mul_left _ (by omega)
      _ = 38 * (bs.length * W) := by ring
  have hrhs : (16 + 38 * bs.length) * n * (Computability.bitLen n) ^ 2 * qBits ^ 2 =
      16 * W + 38 * (bs.length * W) := by dsimp [W]; ring
  simp only [hcard_q, hdeg_one, hrhs] at hfoldCost ⊢; omega

private def frobStageProg :
    Computability.AlgProg.{u} (.prod (.prod .poly .poly) (.list .nat)) .poly where
  expr inp :=
    .letBind (.fst inp) fun hxq ↦ .letBind (.fst hxq) fun h ↦ .letBind (.snd hxq) fun xq ↦
    .letBind (.snd inp) fun aBits ↦ .letBind .polyX fun xP ↦
    .letBind (.polyModByMonic xP h) fun init2 ↦
    .listFoldl aBits init2 fun res b ↦
      .letBind (.polyModComp res res h) fun dbl ↦
      .letBind (.natLit 1) fun oneN ↦ .letBind (.natEq b oneN) fun isOdd ↦
      .ite isOdd (.polyModComp dbl xq h) (.var dbl)

private lemma frobStageProg_spec {F : Type u} [Field F] [Fintype F] (mc : ℕ → ℕ → ℕ) {h : F[X]}
    (hh : h.Monic) (hn : 1 ≤ h.natDegree) (bs : List ℕ) (hbs : ∀ b ∈ bs, b < 2) :
    let xq := X ^ (Fintype.card F) %ₘ h
    frobStageProg.eval F ((h, xq), bs) =
        X ^ (Fintype.card F ^ (bs.foldl (fun acc b ↦ 2 * acc + b) 0)) %ₘ h ∧
      frobStageProg.bitCost F mc ((h, xq), bs) ≤
        16 * h.natDegree * (Computability.bitLen h.natDegree) ^ 2 *
          (Computability.bitLen (Fintype.card F)) ^ 2 +
        2 * bs.length * mc (h.natDegree + 1) (Computability.bitLen (Fintype.card F)) +
        5 * bs.length := by
  intro xq; set n := h.natDegree; set qBits := Computability.bitLen (Fintype.card F)
  have hcard_q : Computability.bitLen (Nat.card F) = qBits := by
    simp [qBits, Nat.card_eq_fintype_card]
  have hstep : ∀ (ys : List ℕ) (c : ℕ), (∀ b ∈ ys, b < 2) →
      (ys.map ULift.up.{u}).foldl (fun (res : F[X]) (b : ULift.{u} ℕ) ↦
        if decide (b.down = 1) = true then (((res.comp res) %ₘ h).comp xq) %ₘ h
        else (res.comp res) %ₘ h) (X ^ (Fintype.card F ^ c) %ₘ h) =
        X ^ (Fintype.card F ^ (ys.foldl (fun acc b ↦ 2 * acc + b) c)) %ₘ h := by
    intro ys; induction ys with
    | nil => intro _ _; rfl
    | cons b tl ih =>
      intro c hy; have hb : b < 2 := hy b List.mem_cons_self
      have hdbl : ((X ^ (Fintype.card F ^ c) %ₘ h).comp
          (X ^ (Fintype.card F ^ c) %ₘ h)) %ₘ h = X ^ (Fintype.card F ^ (2 * c)) %ₘ h := by
        simpa [two_mul] using frobenius_modByMonic_comp hh c c
      simp only [List.map_cons, List.foldl_cons]
      rcases (by omega : b = 0 ∨ b = 1) with rfl | rfl
      · simpa [hdbl] using ih (2 * c) (fun z hz ↦ hy z (List.mem_cons_of_mem _ hz))
      · have hinc : ((X ^ (Fintype.card F ^ (2 * c)) %ₘ h).comp xq) %ₘ h =
            X ^ (Fintype.card F ^ (2 * c + 1)) %ₘ h := by
          simpa [xq, pow_one] using frobenius_modByMonic_comp hh (2 * c) 1
        simpa [hdbl, hinc] using ih (2 * c + 1) (fun z hz ↦ hy z (List.mem_cons_of_mem _ hz))
  refine ⟨by
    change (Computability.evalExpr F (frobStageProg.expr ((h, xq), bs.map ULift.up)) : F[X]) = _
    dsimp only [frobStageProg]
    simp only [evalExpr_letBind, evalExpr_fst, evalExpr_snd, evalExpr_polyX,
      evalExpr_polyModByMonic, evalExpr_listFoldl, evalExpr_polyModComp, evalExpr_natLit,
      evalExpr_natEq, evalExpr_ite, evalExpr_var]
    simpa [pow_zero] using hstep bs 0 hbs, ?_⟩
  have hxq_deg : Computability.degSize xq ≤ n := degSize_modByMonic_le _ hh hn
  obtain ⟨_, hfoldCost⟩ := Computability.listFoldl_invariant_and_bitCost_le F mc
    (a := .nat) (s := .poly) (bs.map ULift.up) (2 * mc (n + 1) qBits + 3) (X %ₘ h)
    (fun res b ↦ .letBind (.polyModComp res res h) fun dbl ↦
      .letBind (.natLit 1) fun oneN ↦ .letBind (.natEq b oneN) fun isOdd ↦
      .ite isOdd (.polyModComp dbl xq h) (.var dbl))
    (fun p ↦ Computability.degSize p ≤ n) (degSize_modByMonic_le X hh hn)
    (fun res hres b hb ↦ by
      obtain ⟨b0, hb0_mem, rfl⟩ := List.mem_map.mp hb
      have hb_lt : b0 < 2 := hbs b0 hb0_mem
      have hdbl_deg := degSize_modByMonic_le (res.comp res) hh hn
      have hm1 : max (Computability.degSize res)
          (max (Computability.degSize res) (Computability.degSize h)) = n + 1 := by
        simp only [Computability.degSize_def, n] at hres ⊢; omega
      have hm2 : max (Computability.degSize ((res.comp res) %ₘ h))
          (max (Computability.degSize xq) (Computability.degSize h)) = n + 1 := by
        simp only [Computability.degSize_def, n] at hdbl_deg hxq_deg ⊢; omega
      simp only [evalExpr_letBind, evalExpr_polyModComp, evalExpr_natLit, evalExpr_natEq,
        evalExpr_ite, evalExpr_var, bitCostExpr_letBind, bitCostExpr_polyModComp,
        bitCostExpr_natLit, bitCostExpr_natEq, bitCostExpr_ite, bitCostExpr_var]
      rcases (by omega : b0 = 0 ∨ b0 = 1) with rfl | rfl
      · refine ⟨hdbl_deg, ?_⟩
        simp only [Nat.reduceEqDiff, decide_false, Bool.false_eq_true, ↓reduceIte,
          hcard_q, Computability.bitLen_zero, Computability.bitLen_one, hm1]; omega
      · refine ⟨degSize_modByMonic_le _ hh hn, ?_⟩
        simp only [decide_true, ↓reduceIte, hcard_q, Computability.bitLen_one, max_self, hm1, hm2]
        omega)
  change Computability.bitCostExpr F mc (frobStageProg.expr ((h, xq), bs.map ULift.up)) ≤ _
  dsimp only [frobStageProg]
  rw [bitCostExpr_letBind, bitCostExpr_letBind, bitCostExpr_letBind, bitCostExpr_letBind,
    bitCostExpr_letBind, bitCostExpr_letBind]
  simp only [evalExpr_fst, evalExpr_snd, evalExpr_polyX, evalExpr_polyModByMonic, bitCostExpr_fst,
    bitCostExpr_snd, bitCostExpr_polyX, bitCostExpr_polyModByMonic]
  rw [List.length_map] at hfoldCost
  set W := n * (Computability.bitLen n) ^ 2 * qBits ^ 2
  have hW_pos : 1 ≤ W := Nat.mul_pos (Nat.mul_pos hn (pow_pos (Computability.bitLen_pos n) 2))
    (pow_pos (Computability.bitLen_pos _) 2)
  have hinit2 : Computability.fastPolyOpCost (max 2 (Computability.degSize h)) qBits ≤ 8 * W := by
    have hD : max 2 (Computability.degSize h) ≤ 2 * n := by
      simp only [Computability.degSize_def, n]; omega
    have hbD := (Computability.bitLen_mono hD).trans (bitLen_two_mul_le n)
    calc Computability.fastPolyOpCost (max 2 (Computability.degSize h)) qBits
        ≤ (2 * n) * (2 * Computability.bitLen n) ^ 2 * qBits ^ 2 :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul hD (Nat.pow_le_pow_left hbD 2))
      _ = 8 * W := by dsimp [W]; ring
  have hq_le : qBits ≤ W := by
    calc qBits = 1 * 1 * qBits := by ring
      _ ≤ (n * (Computability.bitLen n) ^ 2) * qBits * qBits := Nat.mul_le_mul_right _
          (Nat.mul_le_mul (Nat.mul_pos hn (pow_pos (Computability.bitLen_pos n) 2))
            (Computability.bitLen_pos _))
      _ = W := by dsimp [W]; ring
  have hdeg_X : Computability.degSize (X : F[X]) = 2 := by simp [Computability.degSize_def]
  have hmul : bs.length * (1 + (2 * mc (n + 1) qBits + 3)) =
      2 * bs.length * mc (n + 1) qBits + 4 * bs.length := by ring
  have h16W : 16 * n * (Computability.bitLen n) ^ 2 * qBits ^ 2 = 16 * W := by dsimp [W]; ring
  simp only [hcard_q, hdeg_X, h16W] at hfoldCost ⊢; omega

/-- Structured deterministic program computing `X ^ ((Nat.card F) ^ a) %ₘ h` on input `(h, a)` by
composing balanced binary digit extraction, Horner repeated squaring for `X ^ (Nat.card F) %ₘ h`,
and Horner iterated modular composition. -/
def highQPowerProg : Computability.AlgProg.{u} (.prod .poly .nat) .poly where
  expr inp :=
    .letBind (.fst inp) fun h ↦ .letBind (.snd inp) fun a ↦
    .letBind .ringCard fun q ↦ .letBind (hornerBitsProg.expr q) fun qbs ↦
    .letBind (.pair h qbs) fun hq ↦ .letBind (xqStageProg.expr hq) fun xq ↦
    .letBind (hornerBitsProg.expr a) fun abs ↦ .letBind (.pair h xq) fun hxq ↦
    .letBind (.pair hxq abs) fun inp2 ↦ frobStageProg.expr inp2

private lemma frobStageProg_eval_one {F : Type u} [Field F] (xq : F[X]) (aBits : List ℕ) :
    frobStageProg.eval F (((1 : F[X]), xq), aBits) = 0 := by
  change (Computability.evalExpr F (frobStageProg.expr (((1 : F[X]), xq), aBits.map ULift.up)) :
    F[X]) = 0
  dsimp only [frobStageProg]
  simp only [evalExpr_letBind, evalExpr_fst, evalExpr_snd, evalExpr_polyX,
    evalExpr_polyModByMonic, evalExpr_listFoldl, evalExpr_polyModComp, evalExpr_natLit,
    evalExpr_natEq, evalExpr_ite, evalExpr_var, modByMonic_one, ite_self]
  suffices ∀ ys : List (ULift.{u} ℕ),
      ys.foldl (fun (_ : F[X]) (_ : ULift.{u} ℕ) ↦ (0 : F[X])) 0 = 0 from this _
  intro ys; induction ys with | nil => rfl | cons _ _ ih => simpa using ih

private lemma highQPowerProg_unfold {F : Type u} [Field F] (mc : ℕ → ℕ → ℕ) (h : F[X]) (a : ℕ) :
    let qbs : List ℕ := hornerBitsProg.eval F (Nat.card F)
    let xq : F[X] := xqStageProg.eval F (h, qbs)
    let abs : List ℕ := hornerBitsProg.eval F a
    highQPowerProg.eval F (h, a) = frobStageProg.eval F ((h, xq), abs) ∧
      highQPowerProg.bitCost F mc (h, a) =
        1 + (1 + (Computability.bitLen (Nat.card F) +
          (hornerBitsProg.bitCost F mc (Nat.card F) +
            (1 + (xqStageProg.bitCost F mc (h, qbs) +
              (hornerBitsProg.bitCost F mc a +
                (1 + (1 + frobStageProg.bitCost F mc ((h, xq), abs))))))))) := by
  intro qbs xq abs
  have hqb_ev := evalExpr_prog (R := F) hornerBitsProg (β := List ℕ) (Nat.card F)
  have hab_ev := evalExpr_prog (R := F) hornerBitsProg (β := List ℕ) a
  have hxq_ev := evalExpr_prog (R := F) xqStageProg (β := F[X]) (h, qbs)
  have hf_ev := evalExpr_prog (R := F) frobStageProg (β := F[X]) ((h, xq), abs)
  have hqb_c := bitCostExpr_prog (R := F) mc hornerBitsProg (Nat.card F)
  have hab_c := bitCostExpr_prog (R := F) mc hornerBitsProg a
  have hxq_c := bitCostExpr_prog (R := F) mc xqStageProg (h, qbs)
  have hf_c := bitCostExpr_prog (R := F) mc frobStageProg ((h, xq), abs)
  simp only [Computability.AlgType.toSem_prod, Computability.AlgType.toSem_poly,
    Computability.AlgType.toSem_nat, Computability.AlgType.toSem_list, Equiv.prodCongr_apply,
    Prod.map_apply, Equiv.refl_apply, Computability.listMapEquiv_apply] at hqb_ev hab_ev hxq_ev
  simp only [Computability.AlgType.toSem_prod, Computability.AlgType.toSem_poly,
    Computability.AlgType.toSem_nat, Computability.AlgType.toSem_list, Equiv.prodCongr_apply,
    Prod.map_apply, Equiv.refl_apply, Computability.listMapEquiv_apply] at hf_ev
  simp only [Computability.AlgType.toSem_prod, Computability.AlgType.toSem_poly,
    Computability.AlgType.toSem_nat, Computability.AlgType.toSem_list, Equiv.prodCongr_apply,
    Prod.map_apply, Equiv.refl_apply, Computability.listMapEquiv_apply] at hqb_c hab_c hxq_c hf_c
  constructor
  · rw [algProg_eval_eq, Computability.AlgType.toSem_prod, Equiv.prodCongr_apply,
      Prod.map_apply, Computability.AlgType.toSem_poly, Equiv.refl_apply, Equiv.refl_symm,
      Equiv.refl_apply, Computability.AlgType.toSem_nat]
    dsimp only [highQPowerProg]
    simp only [evalExpr_letBind, evalExpr_fst, evalExpr_snd, evalExpr_ringCard, evalExpr_pair,
      show ULift.up (Nat.card F) = Equiv.ulift.symm (Nat.card F) from rfl, hqb_ev, hab_ev]
    rw [show Computability.AlgProg.eval F hornerBitsProg (Nat.card F) = qbs from rfl,
      show Computability.AlgProg.eval F hornerBitsProg a = abs from rfl, hxq_ev,
      show Computability.AlgProg.eval F xqStageProg (h, qbs) = xq from rfl]
    exact hf_ev
  · rw [algProg_bitCost_eq, Computability.AlgType.toSem_prod, Equiv.prodCongr_apply,
      Prod.map_apply, Computability.AlgType.toSem_poly, Equiv.refl_apply,
      Computability.AlgType.toSem_nat]
    dsimp only [highQPowerProg]
    simp only [bitCostExpr_letBind, bitCostExpr_fst, bitCostExpr_snd, bitCostExpr_ringCard,
      bitCostExpr_pair, evalExpr_fst, evalExpr_snd, evalExpr_ringCard, evalExpr_pair,
      show ULift.up (Nat.card F) = Equiv.ulift.symm (Nat.card F) from rfl,
      hqb_ev, hab_ev, hqb_c, hab_c]
    rw [show Computability.AlgProg.eval F hornerBitsProg (Nat.card F) = qbs from rfl,
      show Computability.AlgProg.eval F hornerBitsProg a = abs from rfl, hxq_ev, hxq_c,
      show Computability.AlgProg.eval F xqStageProg (h, qbs) = xq from rfl, hf_c]

/-- Algebraic correctness of `highQPowerProg`: for every finite field `F`, monic polynomial
`h : F[X]`, and natural exponent `a : ℕ`, evaluating `highQPowerProg` on `(h, a)` produces
`X ^ (|F| ^ a) %ₘ h`. -/
theorem highQPowerProg_eval {F : Type u} [Field F] [Fintype F] {h : F[X]} (hh : h.Monic)
    (a : ℕ) : highQPowerProg.eval F (h, a) = X ^ (Fintype.card F ^ a) %ₘ h := by
  rw [(highQPowerProg_unfold (F := F) Computability.quasiLinearMcCost h a).1]
  by_cases hn : 1 ≤ h.natDegree
  · obtain ⟨_, hqb_lt, hqb_val, _⟩ := hornerBitsProg_spec (R := F)
      Computability.quasiLinearMcCost (Nat.card F)
    obtain ⟨_, hab_lt, hab_val, _⟩ := hornerBitsProg_spec (R := F)
      Computability.quasiLinearMcCost a
    obtain ⟨hxq, _⟩ := xqStageProg_spec (F := F) Computability.quasiLinearMcCost hh hn
      (hornerBitsProg.eval F (Nat.card F)) hqb_lt
    obtain ⟨hfrob, _⟩ := frobStageProg_spec (F := F) Computability.quasiLinearMcCost hh hn
      (hornerBitsProg.eval F a) hab_lt
    rw [hqb_val, Nat.card_eq_fintype_card] at hxq; rw [hab_val] at hfrob
    rw [Nat.card_eq_fintype_card, hxq, hfrob]
  · obtain rfl : h = 1 := Polynomial.eq_one_of_monic_natDegree_zero hh (by omega)
    rw [frobStageProg_eval_one, modByMonic_one]

private lemma highQPowerProg_bitCost_le_of_mc {F : Type u} [Field F] [Fintype F]
    (mc : ℕ → ℕ → ℕ) {h : F[X]} (hh : h.Monic) (hn : 1 ≤ h.natDegree) (a : ℕ) :
    highQPowerProg.bitCost F mc (h, a) ≤
      1400 * h.natDegree * (Computability.bitLen h.natDegree) ^ 2 *
          (Computability.bitLen (Fintype.card F)) ^ 3 +
        4 * Computability.bitLen a * mc (h.natDegree + 1) (Computability.bitLen (Fintype.card F)) +
        320 * Computability.bitLen a * (Computability.bitLen (Computability.bitLen a)) ^ 3 := by
  set n := h.natDegree; set qBits := Computability.bitLen (Fintype.card F)
  have hcard : Nat.card F = Fintype.card F := Nat.card_eq_fintype_card
  have hqBits_ge : 2 ≤ qBits := by
    have : 2 ≤ Fintype.card F := Fintype.one_lt_card
    dsimp [qBits]; rw [Computability.bitLen_def]
    have := Nat.le_log_of_pow_le (by decide : 1 < 2) (by omega : 2 ^ 1 ≤ Fintype.card F); omega
  obtain ⟨hqb_len, hqb_lt, hqb_val, hqb_cost⟩ := hornerBitsProg_spec (R := F) mc (Fintype.card F)
  obtain ⟨hab_len, hab_lt, _, hab_cost⟩ := hornerBitsProg_spec (R := F) mc a
  obtain ⟨hxq_ev, hxq_cost⟩ := xqStageProg_spec (F := F) mc hh hn
    (hornerBitsProg.eval F (Fintype.card F)) hqb_lt
  rw [hqb_val] at hxq_ev
  obtain ⟨_, hfrob_cost⟩ := frobStageProg_spec (F := F) mc hh hn (hornerBitsProg.eval F a) hab_lt
  rw [(highQPowerProg_unfold (F := F) mc h a).2, hcard, hxq_ev]
  set W := n * (Computability.bitLen n) ^ 2 * qBits ^ 2
  set Za := Computability.bitLen a * (Computability.bitLen (Computability.bitLen a)) ^ 3
  have hW_pos : 1 ≤ W :=
    Nat.mul_pos (Nat.mul_pos hn (pow_pos (Computability.bitLen_pos n) 2)) (by positivity)
  have hqb_ub : hornerBitsProg.bitCost F mc (Fintype.card F) ≤ 1200 * (W * qBits) := by
    have h3 : (Computability.bitLen qBits) ^ 3 ≤ 4 * qBits ^ 2 := by
      calc (Computability.bitLen qBits) ^ 3
          = (Computability.bitLen qBits) ^ 2 * Computability.bitLen qBits := by ring
        _ ≤ (4 * qBits) * qBits := Nat.mul_le_mul (sq_bitLen_le_four_mul (by omega))
            (bitLen_le_self (by omega))
        _ = 4 * qBits ^ 2 := by ring
    have hq2_le_W : qBits ^ 2 ≤ W :=
      Nat.le_mul_of_pos_left (qBits ^ 2) (Nat.mul_pos hn (pow_pos (Computability.bitLen_pos n) 2))
    exact hqb_cost.trans <| by
      calc 300 * qBits * (Computability.bitLen qBits) ^ 3 ≤ 300 * qBits * (4 * qBits ^ 2) :=
            Nat.mul_le_mul_left _ h3
        _ = 1200 * (qBits ^ 2 * qBits) := by ring
        _ ≤ 1200 * (W * qBits) := Nat.mul_le_mul_left 1200 (Nat.mul_le_mul_right qBits hq2_le_W)
  have hxq_ub : xqStageProg.bitCost F mc (h, hornerBitsProg.eval F (Fintype.card F)) ≤
      92 * (W * qBits) := by
    calc xqStageProg.bitCost F mc (h, hornerBitsProg.eval F (Fintype.card F))
        ≤ (16 + 38 * (hornerBitsProg.eval F (Fintype.card F) : List ℕ).length) * W := by
          simpa [W, n, qBits, mul_assoc] using hxq_cost
      _ ≤ (92 * qBits) * W := Nat.mul_le_mul_right W (by omega)
      _ = 92 * (W * qBits) := by ring
  have hfrob_ub : frobStageProg.bitCost F mc ((h, X ^ Fintype.card F %ₘ h), hornerBitsProg.eval F a)
      ≤ 16 * (W * qBits) + 4 * Computability.bitLen a * mc (n + 1) qBits +
        10 * Computability.bitLen a := by
    have hW_q : 16 * W ≤ 16 * (W * qBits) := by
      have : 16 * (W * qBits) = (16 * W) * qBits := by ring
      rw [this]; exact Nat.le_mul_of_pos_right _ (by omega)
    have hm := Nat.mul_le_mul_right (mc (n + 1) qBits)
      (by omega : 2 * (hornerBitsProg.eval F a : List ℕ).length ≤ 4 * Computability.bitLen a)
    have h0 : frobStageProg.bitCost F mc
        ((h, X ^ Fintype.card F %ₘ h), hornerBitsProg.eval F a) ≤
        16 * W + 2 * (hornerBitsProg.eval F a : List ℕ).length * mc (n + 1) qBits +
          5 * (hornerBitsProg.eval F a : List ℕ).length := by
      have heq : 16 * h.natDegree * (Computability.bitLen h.natDegree) ^ 2 *
          (Computability.bitLen (Fintype.card F)) ^ 2 = 16 * W := by dsimp [W, n, qBits]; ring
      simpa [heq, n, qBits] using hfrob_cost
    omega
  have hab_ub : hornerBitsProg.bitCost F mc a ≤ 300 * Za := by
    have : 300 * Computability.bitLen a * (Computability.bitLen (Computability.bitLen a)) ^ 3 =
        300 * Za := by dsimp [Za]; ring
    rwa [this] at hab_cost
  have hq_le_Wq : qBits ≤ W * qBits := by
    calc qBits = 1 * qBits := by ring
      _ ≤ W * qBits := Nat.mul_le_mul_right qBits hW_pos
  have hWq_pos : 1 ≤ W * qBits := Nat.mul_pos hW_pos (by omega)
  have hba_le : Computability.bitLen a ≤ Za :=
    Nat.le_mul_of_pos_right _ (pow_pos (Computability.bitLen_pos _) 3)
  have hrhs1 : 1400 * n * (Computability.bitLen n) ^ 2 * qBits ^ 3 = 1400 * (W * qBits) := by
    dsimp [W]; ring
  have hrhs2 : 320 * Computability.bitLen a *
      (Computability.bitLen (Computability.bitLen a)) ^ 3 = 320 * Za := by dsimp [Za]; ring
  rw [hrhs1, hrhs2]; omega

/-- Quasi-linear modular-composition bit-cost bound for `highQPowerProg`: computing
`X ^ (|F| ^ a) %ₘ h` for monic `h` of degree `n ≥ 1` takes `Õ(n) * (log |F| + log a)` bit
operations. -/
theorem highQPowerProg_bitCost_quasiLinear_le {F : Type u} [Field F] [Fintype F] {h : F[X]}
    (hh : h.Monic) (hn : 1 ≤ h.natDegree) (a : ℕ) :
    highQPowerProg.bitCost F Computability.quasiLinearMcCost (h, a) ≤
      1400 * h.natDegree * (Computability.bitLen h.natDegree) ^ 2 *
          (Computability.bitLen (Fintype.card F)) ^ 2 *
          (Computability.bitLen (Fintype.card F) + Computability.bitLen a) +
        320 * Computability.bitLen a * (Computability.bitLen (Computability.bitLen a)) ^ 3 := by
  set n := h.natDegree; set qBits := Computability.bitLen (Fintype.card F)
  have hbase := highQPowerProg_bitCost_le_of_mc Computability.quasiLinearMcCost hh hn a
  have hmc : Computability.quasiLinearMcCost (n + 1) qBits ≤
      8 * n * (Computability.bitLen n) ^ 2 * qBits ^ 2 := by
    have hn1 : n + 1 ≤ 2 * n := by omega
    have hb := (Computability.bitLen_mono hn1).trans (bitLen_two_mul_le n)
    calc Computability.quasiLinearMcCost (n + 1) qBits
        ≤ (2 * n) * (2 * Computability.bitLen n) ^ 2 * qBits ^ 2 :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul hn1 (Nat.pow_le_pow_left hb 2))
      _ = 8 * n * (Computability.bitLen n) ^ 2 * qBits ^ 2 := by ring
  have hmul := Nat.mul_le_mul_left (4 * Computability.bitLen a) hmc
  refine hbase.trans ((Nat.add_le_add_right (Nat.add_le_add_left hmul _) _).trans ?_)
  set U := n * (Computability.bitLen n) ^ 2 * qBits ^ 2
  have heq1 : 1400 * n * (Computability.bitLen n) ^ 2 * qBits ^ 3 +
      4 * Computability.bitLen a * (8 * n * (Computability.bitLen n) ^ 2 * qBits ^ 2) =
      1400 * (U * qBits) + 32 * (U * Computability.bitLen a) := by dsimp [U]; ring
  have heq2 : 1400 * n * (Computability.bitLen n) ^ 2 * qBits ^ 2 *
      (qBits + Computability.bitLen a) =
      1400 * (U * qBits) + 1400 * (U * Computability.bitLen a) := by dsimp [U]; ring
  rw [heq1, heq2]; omega

/-- Pure `n * (bitLen n) ^ 2 * qBits ^ 2 * (qBits + bitLen a)` specialization of
`highQPowerProg_bitCost_quasiLinear_le` in the non-doubly-exponential exponent regime
`(bitLen (bitLen a)) ^ 3 ≤ n * (bitLen n) ^ 2 * qBits ^ 2` (which holds whenever `bitLen a ≤ 2 ^ n`,
including all subexponential and polynomial-degree Frobenius exponents). -/
theorem highQPowerProg_bitCost_quasiLinear_le_of_subexp {F : Type u} [Field F] [Fintype F]
    {h : F[X]} (hh : h.Monic) (hn : 1 ≤ h.natDegree) {a : ℕ}
    (ha : (Computability.bitLen (Computability.bitLen a)) ^ 3 ≤
      h.natDegree * (Computability.bitLen h.natDegree) ^ 2 *
        (Computability.bitLen (Fintype.card F)) ^ 2) :
    highQPowerProg.bitCost F Computability.quasiLinearMcCost (h, a) ≤
      1720 * h.natDegree * (Computability.bitLen h.natDegree) ^ 2 *
          (Computability.bitLen (Fintype.card F)) ^ 2 *
          (Computability.bitLen (Fintype.card F) + Computability.bitLen a) := by
  have hbase := highQPowerProg_bitCost_quasiLinear_le hh hn a
  have hmul := Nat.mul_le_mul_left (320 * Computability.bitLen a) ha
  refine hbase.trans ((Nat.add_le_add_left hmul _).trans ?_)
  set U := h.natDegree * (Computability.bitLen h.natDegree) ^ 2 *
    (Computability.bitLen (Fintype.card F)) ^ 2
  set Q := Computability.bitLen (Fintype.card F); set A := Computability.bitLen a
  have heq1 : 1400 * h.natDegree * (Computability.bitLen h.natDegree) ^ 2 * Q ^ 2 * (Q + A) +
      320 * A * U = 1400 * (U * Q) + 1720 * (U * A) := by dsimp [U]; ring
  have heq2 : 1720 * h.natDegree * (Computability.bitLen h.natDegree) ^ 2 * Q ^ 2 * (Q + A) =
      1720 * (U * Q) + 1720 * (U * A) := by dsimp [U]; ring
  rw [heq1, heq2]; omega

/-- Kedlaya–Umans modular-composition (`kuMcCost ε`, `0 ≤ ε`) bit-cost bound for
`highQPowerProg`. -/
theorem highQPowerProg_bitCost_ku_le {F : Type u} [Field F] [Fintype F] {ε : ℝ} (hε : 0 ≤ ε)
    {h : F[X]} (hh : h.Monic) (hn : 1 ≤ h.natDegree) (a : ℕ) :
    highQPowerProg.bitCost F (Computability.kuMcCost ε) (h, a) ≤
      1400 * ⌈((h.natDegree + 1 : ℕ) : ℝ) ^ (1 + ε)⌉₊ * (Computability.bitLen h.natDegree) ^ 2 *
          (Computability.bitLen (Fintype.card F)) ^ 2 *
          (Computability.bitLen (Fintype.card F) + Computability.bitLen a) +
        320 * Computability.bitLen a * (Computability.bitLen (Computability.bitLen a)) ^ 3 := by
  set n := h.natDegree; set qBits := Computability.bitLen (Fintype.card F)
  set K := ⌈((n + 1 : ℕ) : ℝ) ^ (1 + ε)⌉₊
  have hbase := highQPowerProg_bitCost_le_of_mc (Computability.kuMcCost ε) hh hn a
  have hge_n1 : ((n + 1 : ℕ) : ℝ) ≤ ((n + 1 : ℕ) : ℝ) ^ (1 + ε) := by
    have h1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ n + 1)
    simpa using Real.rpow_le_rpow_of_exponent_le h1 (by linarith : (1 : ℝ) ≤ 1 + ε)
  have hn_le_ceil : n + 1 ≤ K := by
    exact_mod_cast hge_n1.trans (Nat.le_ceil (((n + 1 : ℕ) : ℝ) ^ (1 + ε)))
  have hku : Computability.kuMcCost ε (n + 1) qBits ≤
      K * (Computability.bitLen n) ^ 2 * qBits ^ 2 := by
    rw [Computability.kuMcCost_def, max_eq_right (by omega : 1 ≤ K)]
    calc K * qBits ^ 2 = K * 1 * qBits ^ 2 := by ring
      _ ≤ K * (Computability.bitLen n) ^ 2 * qBits ^ 2 :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left K (pow_pos (Computability.bitLen_pos n) 2))
  have h1 : 1400 * n * (Computability.bitLen n) ^ 2 * qBits ^ 3 ≤
      1400 * K * (Computability.bitLen n) ^ 2 * qBits ^ 3 :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 1400 (by omega : n ≤ K)))
  have h2 := Nat.mul_le_mul_left (4 * Computability.bitLen a) hku
  refine hbase.trans ((Nat.add_le_add_right (Nat.add_le_add h1 h2) _).trans ?_)
  set Y := K * (Computability.bitLen n) ^ 2 * qBits ^ 2
  have heq1 : 1400 * K * (Computability.bitLen n) ^ 2 * qBits ^ 3 +
      4 * Computability.bitLen a * (K * (Computability.bitLen n) ^ 2 * qBits ^ 2) =
      1400 * (Y * qBits) + 4 * (Y * Computability.bitLen a) := by dsimp [Y]; ring
  have heq2 : 1400 * K * (Computability.bitLen n) ^ 2 * qBits ^ 2 * (qBits + Computability.bitLen a)
      = 1400 * (Y * qBits) + 1400 * (Y * Computability.bitLen a) := by dsimp [Y]; ring
  rw [heq1, heq2]; omega

/-- Concrete `ZMod 2` non-vacuity witness for `highQPowerProg` on the degree-`4` monic squarefree
polynomial `zmod2WitnessPoly = X * (X + 1) * (X ^ 2 + X + 1)`. -/
theorem zmod2_highQPowerProg_witness :
    highQPowerProg.eval (ZMod 2) (zmod2WitnessPoly, 2) = X ∧
      0 < highQPowerProg.bitCost (ZMod 2) Computability.quasiLinearMcCost (zmod2WitnessPoly, 2) ∧
      highQPowerProg.bitCost (ZMod 2) Computability.quasiLinearMcCost (zmod2WitnessPoly, 2) ≤
        990720 := by
  obtain ⟨hmon, hsq, hdeg, _, _, _, hgcd⟩ := zmod2WitnessPoly_ddf_and_gcd
  have hcard : Fintype.card (ZMod 2) = 2 := ZMod.card 2
  have hdvd : zmod2WitnessPoly ∣ X ^ (2 ^ 2) - X := by
    have h2 : dvdDegFactor zmod2WitnessPoly 2 = zmod2WitnessPoly := by
      have hdiff := difference_polys_gcd hmon hsq 1 3
      have habs : Int.natAbs (((1 : ℕ) : ℤ) - ((3 : ℕ) : ℤ)) = 2 := by decide
      rw [hcard, habs] at hdiff; exact hdiff.symm.trans hgcd
    have hd := monicGcd_X_pow_card_pow_sub_X hmon hsq 2
    rw [hcard, h2] at hd
    exact hd ▸ Computability.monicGcd_dvd_left _ _
  have hev : highQPowerProg.eval (ZMod 2) (zmod2WitnessPoly, 2) = X := by
    rw [highQPowerProg_eval hmon 2, hcard]
    refine (modByMonic_eq_of_dvd_sub hmon hdvd).trans ((modByMonic_eq_self_iff hmon).mpr ?_)
    rw [degree_X, degree_eq_natDegree hmon.ne_zero, hdeg]
    exact WithBot.coe_lt_coe.mpr (by decide)
  have hpos : 0 < highQPowerProg.bitCost (ZMod 2) Computability.quasiLinearMcCost
      (zmod2WitnessPoly, 2) :=
    Computability.bitCostExpr_pos_of_isPureVar_eq_false (ZMod 2)
      (fun _ _ hD hB ↦ Computability.quasiLinearMcCost_pos hD hB) rfl
  have hcost := highQPowerProg_bitCost_quasiLinear_le_of_subexp (h := zmod2WitnessPoly) hmon
    (by omega) (a := 2) (by rw [hdeg, hcard]; decide)
  rw [hdeg, hcard] at hcost
  exact ⟨hev, hpos, hcost.trans (by decide)⟩

end Papers.arxiv_2511_10851

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Klaus Meer, Adrian Wurm, "Some structural
   complexity results for $\exists\mathbb R$", arXiv:2502.00680,
   https://arxiv.org/abs/2502.00680, DOI: https://doi.org/10.1007/978-3-031-95908-0_22. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Classes.NP
public import Papers.arxiv_2502_00680.BSSArithPolyTime
public import Papers.arxiv_2502_00680.BSSBytecode
import CslibFrontier.Computability.Complexity.Problems.OneInThreeSAT
import CslibFrontier.Computability.Complexity.Problems.OneInThreeSAT.Reduction
import CslibFrontier.Computability.Complexity.Problems.SAT.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeListPrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeOptionPrimitives
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Theorem 1: `BP(NP_R^0) = ∃ℝ` and `NP ⊆ ∃ℝ`

This module completes the proof of Theorem 1 (`satz:npr0=existsR`) of Meer and Wurm
(`arXiv:2502.00680`), establishing `ExistsR_subset_BP_NPR0` via polynomial-time RPN bytecode
compilation of `QPS0` instances, combining it with `BP_NPR0_subset_ExistsR` to obtain
`BP_NPR0 = ExistsR`, and proving the classical inclusion `NP encBits ⊆ ExistsR`.

## Main definitions

* `Papers.arxiv_2502_00680.emitNatOps`, `emitIntOps`, `emitRatOps`, `emitVarOps`:
  polynomial-time RPN bytecode emitters for rational constants and witness variables.
* `Papers.arxiv_2502_00680.emitQuadPolyOps`, `compileQPSInst`, `compileQPS`:
  polynomial-time RPN bytecode compiler for `QPS0`.

## Main results

* `Papers.arxiv_2502_00680.ExistsR_subset_BP_NPR0`: reverse direction `∃ℝ ⊆ BP(NP_R^0)`.
* `Papers.arxiv_2502_00680.BP_NPR0_eq_ExistsR`: **Theorem 1** (`BP(NP_R^0) = ∃ℝ`).
* `Papers.arxiv_2502_00680.NP_subset_ExistsR`: classical inclusion `NP ⊆ ∃ℝ`.
-/

public section

namespace Papers.arxiv_2502_00680

open Cslib.Complexity Cslib.Logic.PL
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

private abbrev encLinTerm : ℕ × ℚ ↪ List Bool := encPair encUnary encRat
private abbrev encQuadTerm : (ℕ × ℕ) × ℚ ↪ List Bool := encPair (encPair encUnary encUnary) encRat

private theorem pt_of_eq {α β : Type} {encIn : α ↪ List Bool} {encOut : β ↪ List Bool}
    {f g : α → β} (hf : ComputableInPolyTime f encIn encOut) (h : ∀ a, g a = f a) :
    ComputableInPolyTime g encIn encOut :=
  hf.of_enc_eq fun a => congrArg encOut (h a)

private theorem pt_unary_lt {α : Type} {enc : α ↪ List Bool} {a b : α → ℕ}
    (ha : ComputableInPolyTime a enc encUnary) (hb : ComputableInPolyTime b enc encUnary) :
    ComputableInPolyTime (fun x => decide (a x < b x)) enc encBool := by
  have h : ComputableInPolyTime
      (fun x => if (b x - a x == 0) then false else true) enc encBool :=
    ComputableInPolyTime.ite' (unary_beq (unary_sub' hb ha) (.const 0))
      (.const false) (.const true)
  refine pt_of_eq h fun x => ?_
  by_cases hlt : a x < b x
  · have hne : b x - a x ≠ 0 := by omega
    simp [hlt, hne]
  · have h0 : b x - a x = 0 := by omega
    simp [hlt, h0]

private theorem pt_mkQuadPoly {α : Type} {enc : α ↪ List Bool}
    {c : α → ℚ} {lin : α → List (ℕ × ℚ)} {quad : α → List ((ℕ × ℕ) × ℚ)}
    (hc : ComputableInPolyTime c enc encRat)
    (hlin : ComputableInPolyTime lin enc (encList (encPair encUnary encRat)))
    (hquad : ComputableInPolyTime quad enc (encList (encPair (encPair encUnary encUnary) encRat))) :
    ComputableInPolyTime (fun x => QuadPoly.mk (c x) (lin x) (quad x)) enc encQuadPoly := by
  have h := hc.prod (hlin.prod hquad)
  exact h.of_enc_eq fun x => encQuadPoly_apply ⟨c x, lin x, quad x⟩

private theorem pt_mkQPS {α : Type} {enc : α ↪ List Bool}
    {m : α → ℕ} {ps : α → List QuadPoly}
    (hm : ComputableInPolyTime m enc encUnary)
    (hps : ComputableInPolyTime ps enc (encList encQuadPoly)) :
    ComputableInPolyTime (fun x => QPSInstance.mk (m x) (ps x)) enc encQPS := by
  have h := hm.prod hps
  exact h.of_enc_eq fun x => encQPS_apply ⟨m x, ps x⟩

private theorem pt_listAppend {α β : Type} {encIn : α ↪ List Bool} {encB : β ↪ List Bool}
    {l₁ l₂ : α → List β}
    (h₁ : ComputableInPolyTime l₁ encIn (encList encB))
    (h₂ : ComputableInPolyTime l₂ encIn (encList encB)) :
    ComputableInPolyTime (fun x => l₁ x ++ l₂ x) encIn (encList encB) :=
  (listAppend encB).comp (h₁.prod h₂)

private theorem pt_listCons {α β : Type} {encIn : α ↪ List Bool} {encB : β ↪ List Bool}
    {a : α → β} {l : α → List β}
    (ha : ComputableInPolyTime a encIn encB)
    (hl : ComputableInPolyTime l encIn (encList encB)) :
    ComputableInPolyTime (fun x => a x :: l x) encIn (encList encB) :=
  (cons encB).comp (ha.prod hl)

private theorem pt_listSingleton {α β : Type} {encIn : α ↪ List Bool} {encB : β ↪ List Bool}
    {a : α → β} (ha : ComputableInPolyTime a encIn encB) :
    ComputableInPolyTime (fun x => [a x]) encIn (encList encB) :=
  pt_listCons ha (.const [])

private theorem pt_qpBool {α : Type} {enc : α ↪ List Bool} {v : α → ℕ}
    (hv : ComputableInPolyTime v enc encUnary) :
    ComputableInPolyTime (fun x => qpBool (v x)) enc encQuadPoly :=
  pt_mkQuadPoly (.const 0) (pt_listSingleton (hv.prod (.const (-1 : ℚ))))
    (pt_listSingleton ((hv.prod hv).prod (.const (1 : ℚ))))

/-! ### Reusable RPN bytecode emitters and `QPS⁰` compiler -/

/-- Emit RPN bytecode that pushes a natural number `n` onto the real stack using its MSB-first
binary expansion. -/
@[expose] def emitNatOps (n : ℕ) : List BytecodeOp :=
  .pushZero :: (Nat.bits n).reverse.map fun b => if b then .dblAdd1 else .dblAdd0

/-- Emit RPN bytecode that pushes an integer `z` onto the real stack. -/
@[expose] def emitIntOps (z : ℤ) : List BytecodeOp :=
  emitNatOps z.natAbs ++ if decide (z < 0) then [.neg] else []

/-- Emit RPN bytecode that pushes a rational `q` onto the real stack. -/
@[expose] def emitRatOps (q : ℚ) : List BytecodeOp :=
  emitIntOps q.num ++ emitNatOps q.den ++ [.div]

/-- Emit RPN bytecode that pushes witness coordinate `wit i` onto the real stack. -/
@[expose] def emitVarOps (i : ℕ) : List BytecodeOp :=
  .varReset :: List.replicate i .varInc ++ [.pushWit]

/-- Emit RPN bytecode that evaluates `p : QuadPoly` on witness coordinates `0 .. m - 1` and checks
`p(wit) = 0`. -/
@[expose] def emitQuadPolyOps (m : ℕ) (p : QuadPoly) : List BytecodeOp :=
  emitRatOps p.const ++
  (p.lin.flatMap fun t =>
    if decide (t.1 < m) then emitRatOps t.2 ++ emitVarOps t.1 ++ [.mul, .add] else []) ++
  (p.quad.flatMap fun t =>
    if decide (t.1.1 < m) && decide (t.1.2 < m) then
      emitRatOps t.2 ++ emitVarOps t.1.1 ++ [.mul] ++ emitVarOps t.1.2 ++ [.mul, .add]
    else []) ++
  [.checkZero]

/-- Compile a `QPSInstance` into an oracle-free RPN bytecode verifier. -/
@[expose] def compileQPSInst (inst : QPSInstance) : List BytecodeOp :=
  inst.polys.flatMap (emitQuadPolyOps inst.numVars) ++ [.accept]

/-- Compile any binary string `w` into an oracle-free RPN bytecode verifier for `QPS0`. -/
@[expose] def compileQPS (w : List Bool) : List BytecodeOp :=
  if isValidQPS w then compileQPSInst (qpsDecoder.decode w) else [.reject]

private theorem ofBits_append_singleton (l : List Bool) (b : Bool) :
    ofBits (l ++ [b]) = ofBits l + if b then 2 ^ l.length else 0 := by
  induction l with
  | nil => cases b <;> rfl
  | cons a t ih =>
    simp only [List.cons_append, ofBits, List.foldr_cons, List.length_cons, pow_succ] at ih ⊢
    cases a <;> cases b <;>
      simp only [Nat.bit_true, Nat.bit_false, Bool.false_eq_true, ↓reduceIte] at ih ⊢ <;> omega

private theorem evalBytecodeOps_dblBits (allowOracle : Bool) (A : Set (List ℝ))
    (wit : ℕ → ℝ) (vIdx : ℕ) (stk : List ℝ) (bs : List Bool) (v : ℝ) (rest : List BytecodeOp) :
    evalBytecodeOps allowOracle A wit vIdx (v :: stk)
      ((bs.map fun b => if b then BytecodeOp.dblAdd1 else BytecodeOp.dblAdd0) ++ rest) =
    evalBytecodeOps allowOracle A wit vIdx
      ((v * (2 : ℝ) ^ bs.length + (ofBits bs.reverse : ℝ)) :: stk) rest := by
  induction bs generalizing v with
  | nil => simp [ofBits]
  | cons b t ih =>
    simp only [List.map_cons, List.cons_append, List.length_cons, List.reverse_cons,
      ofBits_append_singleton, List.length_reverse]
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte, evalBytecodeOps_dblAdd0_cons, add_zero]
      rw [ih (v + v)]
      congr 2; ring
    · simp only [↓reduceIte, evalBytecodeOps_dblAdd1_cons, Nat.cast_add, Nat.cast_pow,
        Nat.cast_ofNat]
      rw [ih (v + v + 1)]
      congr 2; ring

/-- Evaluating `emitNatOps n` pushes `(n : ℝ)` onto the stack. -/
theorem evalBytecodeOps_emitNatOps (allowOracle : Bool) (A : Set (List ℝ))
    (wit : ℕ → ℝ) (vIdx : ℕ) (stk : List ℝ) (n : ℕ) (rest : List BytecodeOp) :
    evalBytecodeOps allowOracle A wit vIdx stk (emitNatOps n ++ rest) =
      evalBytecodeOps allowOracle A wit vIdx ((n : ℝ) :: stk) rest := by
  unfold emitNatOps
  simp only [List.cons_append, evalBytecodeOps_pushZero]
  rw [evalBytecodeOps_dblBits, zero_mul, zero_add, List.reverse_reverse]
  have h : ofBits (Nat.bits n) = n := Nat.foldr_bit_bits n
  rw [h]

/-- Evaluating `emitIntOps z` pushes `(z : ℝ)` onto the stack. -/
theorem evalBytecodeOps_emitIntOps (allowOracle : Bool) (A : Set (List ℝ))
    (wit : ℕ → ℝ) (vIdx : ℕ) (stk : List ℝ) (z : ℤ) (rest : List BytecodeOp) :
    evalBytecodeOps allowOracle A wit vIdx stk (emitIntOps z ++ rest) =
      evalBytecodeOps allowOracle A wit vIdx ((z : ℝ) :: stk) rest := by
  unfold emitIntOps
  rw [List.append_assoc, evalBytecodeOps_emitNatOps]
  cases z with
  | ofNat n =>
    simp [Int.ofNat_eq_natCast, show ¬((n : ℤ) < 0) by omega]
  | negSucc n =>
    simp only [Int.negSucc_lt_zero, decide_true, ↓reduceIte, List.cons_append, List.nil_append,
      evalBytecodeOps_neg_cons, Int.natAbs_negSucc, Int.cast_negSucc]

/-- Evaluating `emitRatOps q` pushes `(q : ℝ)` onto the stack. -/
theorem evalBytecodeOps_emitRatOps (allowOracle : Bool) (A : Set (List ℝ))
    (wit : ℕ → ℝ) (vIdx : ℕ) (stk : List ℝ) (q : ℚ) (rest : List BytecodeOp) :
    evalBytecodeOps allowOracle A wit vIdx stk (emitRatOps q ++ rest) =
      evalBytecodeOps allowOracle A wit vIdx ((q : ℝ) :: stk) rest := by
  unfold emitRatOps
  rw [List.append_assoc, List.append_assoc, evalBytecodeOps_emitIntOps, evalBytecodeOps_emitNatOps]
  simp only [List.cons_append, List.nil_append, evalBytecodeOps_div_cons]
  have hne : (q.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
  simp [hne, Rat.cast_def]

private theorem evalBytecodeOps_replicate_varInc (allowOracle : Bool) (A : Set (List ℝ))
    (wit : ℕ → ℝ) (vIdx : ℕ) (stk : List ℝ) (i : ℕ) (rest : List BytecodeOp) :
    evalBytecodeOps allowOracle A wit vIdx stk (List.replicate i BytecodeOp.varInc ++ rest) =
      evalBytecodeOps allowOracle A wit (vIdx + i) stk rest := by
  induction i generalizing vIdx with
  | zero => simp
  | succ i ih =>
    simp only [List.replicate_succ, List.cons_append, evalBytecodeOps_varInc]
    rw [ih (vIdx + 1)]
    congr 1; omega

/-- Evaluating `emitVarOps i` resets `vIdx` to `i` and pushes `wit i` onto the stack. -/
theorem evalBytecodeOps_emitVarOps (allowOracle : Bool) (A : Set (List ℝ))
    (wit : ℕ → ℝ) (vIdx : ℕ) (stk : List ℝ) (i : ℕ) (rest : List BytecodeOp) :
    evalBytecodeOps allowOracle A wit vIdx stk (emitVarOps i ++ rest) =
      evalBytecodeOps allowOracle A wit i (wit i :: stk) rest := by
  unfold emitVarOps
  simp only [List.cons_append, List.append_assoc, evalBytecodeOps_varReset]
  rw [evalBytecodeOps_replicate_varInc, Nat.zero_add]
  rfl

private theorem evalBytecodeOps_linTerms (allowOracle : Bool) (A : Set (List ℝ))
    (wit : ℕ → ℝ) (m : ℕ) (lin : List (ℕ × ℚ)) (vIdx : ℕ) (acc : ℝ) (stk : List ℝ)
    (rest : List BytecodeOp) :
    ∃ vIdx',
      evalBytecodeOps allowOracle A wit vIdx (acc :: stk)
        ((lin.flatMap fun t =>
            if decide (t.1 < m) then emitRatOps t.2 ++ emitVarOps t.1 ++ [.mul, .add] else []) ++
          rest) =
      evalBytecodeOps allowOracle A wit vIdx'
        ((acc + (lin.map fun t =>
          if t.1 < m then (t.2 : ℝ) * wit t.1 else 0).sum) :: stk) rest := by
  induction lin generalizing vIdx acc with
  | nil => exact ⟨vIdx, by simp⟩
  | cons t ts ih =>
    rw [List.flatMap_cons, List.append_assoc, List.map_cons, List.sum_cons]
    by_cases hlt : t.1 < m
    · have h1 : (if decide (t.1 < m) then emitRatOps t.2 ++ emitVarOps t.1 ++ [.mul, .add]
          else []) = emitRatOps t.2 ++ emitVarOps t.1 ++ [.mul, .add] := by simp [hlt]
      have h2 : (if t.1 < m then (t.2 : ℝ) * wit t.1 else 0) = (t.2 : ℝ) * wit t.1 := by
        simp [hlt]
      rw [h1, h2, List.append_assoc, List.append_assoc, evalBytecodeOps_emitRatOps,
        evalBytecodeOps_emitVarOps]
      simp only [List.cons_append, List.nil_append, evalBytecodeOps_mul_cons,
        evalBytecodeOps_add_cons]
      obtain ⟨vIdx', h⟩ := ih t.1 (acc + (t.2 : ℝ) * wit t.1)
      refine ⟨vIdx', h.trans ?_⟩
      congr 2; ring
    · have h1 : (if decide (t.1 < m) then emitRatOps t.2 ++ emitVarOps t.1 ++ [.mul, .add]
          else []) = [] := by simp [hlt]
      have h2 : (if t.1 < m then (t.2 : ℝ) * wit t.1 else 0) = 0 := by simp [hlt]
      rw [h1, h2, List.nil_append, zero_add]
      exact ih vIdx acc

private theorem evalBytecodeOps_quadTerms (allowOracle : Bool) (A : Set (List ℝ))
    (wit : ℕ → ℝ) (m : ℕ) (quad : List ((ℕ × ℕ) × ℚ)) (vIdx : ℕ) (acc : ℝ) (stk : List ℝ)
    (rest : List BytecodeOp) :
    ∃ vIdx',
      evalBytecodeOps allowOracle A wit vIdx (acc :: stk)
        ((quad.flatMap fun t =>
            if decide (t.1.1 < m) && decide (t.1.2 < m) then
              emitRatOps t.2 ++ emitVarOps t.1.1 ++ [.mul] ++ emitVarOps t.1.2 ++ [.mul, .add]
            else []) ++ rest) =
      evalBytecodeOps allowOracle A wit vIdx'
        ((acc + (quad.map fun t =>
          if t.1.1 < m ∧ t.1.2 < m then (t.2 : ℝ) * wit t.1.1 * wit t.1.2 else 0).sum) ::
          stk) rest := by
  induction quad generalizing vIdx acc with
  | nil => exact ⟨vIdx, by simp⟩
  | cons t ts ih =>
    rw [List.flatMap_cons, List.append_assoc, List.map_cons, List.sum_cons]
    by_cases hlt : t.1.1 < m ∧ t.1.2 < m
    · have h1 : (if decide (t.1.1 < m) && decide (t.1.2 < m) then
          emitRatOps t.2 ++ emitVarOps t.1.1 ++ [.mul] ++ emitVarOps t.1.2 ++ [.mul, .add]
          else []) = emitRatOps t.2 ++ emitVarOps t.1.1 ++ [.mul] ++ emitVarOps t.1.2 ++
            [.mul, .add] := by simp [hlt.1, hlt.2]
      have h2 : (if t.1.1 < m ∧ t.1.2 < m then (t.2 : ℝ) * wit t.1.1 * wit t.1.2 else 0) =
          (t.2 : ℝ) * wit t.1.1 * wit t.1.2 := by simp [hlt]
      rw [h1, h2, List.append_assoc, List.append_assoc, List.append_assoc, List.append_assoc,
        evalBytecodeOps_emitRatOps, evalBytecodeOps_emitVarOps]
      simp only [List.cons_append, List.nil_append, evalBytecodeOps_mul_cons]
      rw [evalBytecodeOps_emitVarOps]
      simp only [evalBytecodeOps_mul_cons, evalBytecodeOps_add_cons]
      obtain ⟨vIdx', h⟩ := ih t.1.2 (acc + (t.2 : ℝ) * wit t.1.1 * wit t.1.2)
      refine ⟨vIdx', h.trans ?_⟩
      congr 2; ring
    · have hbf : (decide (t.1.1 < m) && decide (t.1.2 < m)) = false := by
        rw [Bool.and_eq_false_iff, decide_eq_false_iff_not, decide_eq_false_iff_not]
        tauto
      have h1 : (if decide (t.1.1 < m) && decide (t.1.2 < m) then
          emitRatOps t.2 ++ emitVarOps t.1.1 ++ [.mul] ++ emitVarOps t.1.2 ++ [.mul, .add]
          else []) = [] := by simp [hbf]
      have h2 : (if t.1.1 < m ∧ t.1.2 < m then (t.2 : ℝ) * wit t.1.1 * wit t.1.2 else 0) =
          0 := by simp [hlt]
      rw [h1, h2, List.nil_append, zero_add]
      exact ih vIdx acc

private theorem evalBytecodeOps_emitQuadPolyOps (allowOracle : Bool) (A : Set (List ℝ))
    (wit : ℕ → ℝ) (m : ℕ) (p : QuadPoly) (vIdx : ℕ) (rest : List BytecodeOp) :
    ∃ vIdx',
      evalBytecodeOps allowOracle A wit vIdx [] (emitQuadPolyOps m p ++ rest) =
        if p.eval (fun i : Fin m => wit i.val) = 0 then
          evalBytecodeOps allowOracle A wit vIdx' [] rest
        else false := by
  unfold emitQuadPolyOps
  rw [List.append_assoc, List.append_assoc, List.append_assoc, evalBytecodeOps_emitRatOps]
  obtain ⟨v1, h1⟩ := evalBytecodeOps_linTerms allowOracle A wit m p.lin vIdx (p.const : ℝ) [] _
  rw [h1]
  have h2' := evalBytecodeOps_quadTerms allowOracle A wit m p.quad v1
    ((p.const : ℝ) + (p.lin.map fun t => if t.1 < m then (t.2 : ℝ) * wit t.1 else 0).sum)
    [] (.checkZero :: rest)
  obtain ⟨v3, h3⟩ := h2'
  rw [show ([BytecodeOp.checkZero] ++ rest) = BytecodeOp.checkZero :: rest from rfl, h3]
  refine ⟨v3, ?_⟩
  simp only [evalBytecodeOps_checkZero_cons]
  have heq :
      (p.const : ℝ) + (p.lin.map fun t => if t.1 < m then (t.2 : ℝ) * wit t.1 else 0).sum +
        (p.quad.map fun t =>
          if t.1.1 < m ∧ t.1.2 < m then (t.2 : ℝ) * wit t.1.1 * wit t.1.2 else 0).sum =
      p.eval (fun i : Fin m => wit i.val) := by
    cases p; rw [QuadPoly.eval_mk]; simp
  rw [heq]

private theorem evalBytecodeOps_compileQPSInst (allowOracle : Bool) (A : Set (List ℝ))
    (wit : ℕ → ℝ) (inst : QPSInstance) (vIdx : ℕ) :
    evalBytecodeOps allowOracle A wit vIdx [] (compileQPSInst inst) = true ↔
      ∀ p ∈ inst.polys, p.eval (fun i : Fin inst.numVars => wit i.val) = 0 := by
  unfold compileQPSInst
  generalize inst.polys = ps
  induction ps generalizing vIdx with
  | nil => simp
  | cons p ps ih =>
    simp only [List.flatMap_cons, List.append_assoc]
    obtain ⟨v', hv'⟩ := evalBytecodeOps_emitQuadPolyOps allowOracle A wit inst.numVars p vIdx
      (ps.flatMap (emitQuadPolyOps inst.numVars) ++ [.accept])
    rw [hv']
    by_cases hp : p.eval (fun i : Fin inst.numVars => wit i.val) = 0
    · simp only [hp, ↓reduceIte, ih v', List.mem_cons, forall_eq_or_imp, true_and]
    · simp [hp]

private theorem encodeBytecode_map {α : Type*} (l : List α) (f : α → BytecodeOp) :
    encodeBytecode (l.map f) = l.flatMap fun a => encodeBytecodeOp (f a) := by
  induction l with
  | nil => simp
  | cons a t ih => simp [ih]

private theorem encodeBytecode_flatMap {α : Type*} (l : List α) (f : α → List BytecodeOp) :
    encodeBytecode (l.flatMap f) = l.flatMap fun a => encodeBytecode (f a) := by
  induction l with
  | nil => simp
  | cons a t ih => simp [ih]

/-- Polynomial-time computability of `encodeBytecode ∘ emitNatOps`. -/
theorem computableInPolyTime_encode_emitNatOps :
    ComputableInPolyTime (fun n : ℕ => encodeBytecode (emitNatOps n)) encNat encBits := by
  have hrev : ComputableInPolyTime (fun n : ℕ => (Nat.bits n).reverse) encNat encBits :=
    bitsReverse.comp natBits
  have hlist : ComputableInPolyTime (fun n : ℕ => (Nat.bits n).reverse) encNat (encList encBool) :=
    (bits_encList_polyTime encBool).1.comp hrev
  have hbody : ComputableInPolyTime
      (fun n : ℕ => (Nat.bits n).reverse.flatMap fun b =>
        encodeBytecodeOp (if b then .dblAdd1 else .dblAdd0))
      encNat encBits :=
    flatMapToBitsWithInput hlist
      (pt_of_eq (ComputableInPolyTime.ite' (snd encNat encBool)
        (.const (encodeBytecodeOp .dblAdd1)) (.const (encodeBytecodeOp .dblAdd0)))
        fun p => by cases p.2 <;> rfl)
  refine pt_of_eq (bitsAppend (.const (encodeBytecodeOp .pushZero)) hbody) fun n => ?_
  simp only [emitNatOps, encodeBytecode_cons, encodeBytecode_map]

/-- Polynomial-time computability of `encodeBytecode ∘ emitIntOps`. -/
theorem computableInPolyTime_encode_emitIntOps :
    ComputableInPolyTime (fun z : ℤ => encodeBytecode (emitIntOps z)) encIntBin encBits := by
  have h := bitsAppend (computableInPolyTime_encode_emitNatOps.comp intBin_natAbs)
    (ComputableInPolyTime.ite' intBin_isNeg (.const (encodeBytecodeOp .neg)) (.const []))
  refine pt_of_eq h fun z => ?_
  simp only [emitIntOps, encodeBytecode_append]
  split_ifs <;> simp

/-- Polynomial-time computability of `encodeBytecode ∘ emitRatOps`. -/
theorem computableInPolyTime_encode_emitRatOps :
    ComputableInPolyTime (fun q : ℚ => encodeBytecode (emitRatOps q)) encRat encBits := by
  have h := bitsAppend
    (bitsAppend (computableInPolyTime_encode_emitIntOps.comp rat_num)
      (computableInPolyTime_encode_emitNatOps.comp rat_den))
    (.const (encodeBytecodeOp .div))
  refine pt_of_eq h fun q => ?_
  simp [emitRatOps]

/-- Polynomial-time computability of `encodeBytecode ∘ emitVarOps`. -/
theorem computableInPolyTime_encode_emitVarOps :
    ComputableInPolyTime (fun i : ℕ => encodeBytecode (emitVarOps i)) encUnary encBits := by
  have hrep : ComputableInPolyTime (fun i : ℕ => List.replicate i true)
      encUnary (encList encBool) :=
    ComputableInPolyTime.replicate .id' (.const true)
  have hinc : ComputableInPolyTime
      (fun i : ℕ => (List.replicate i true).flatMap fun _ => encodeBytecodeOp .varInc)
      encUnary encBits :=
    flatMapToBitsWithInput hrep (.const (encodeBytecodeOp .varInc))
  have h := bitsAppend
    (bitsAppend (.const (encodeBytecodeOp .varReset)) hinc)
    (.const (encodeBytecodeOp .pushWit))
  refine pt_of_eq h fun i => ?_
  simp only [emitVarOps, List.cons_append, encodeBytecode_cons, encodeBytecode_append,
    encodeBytecode_nil, List.append_nil, List.append_assoc]
  congr 1; congr 1
  induction i with
  | zero => simp
  | succ i ih => simp [List.replicate_succ, ih]

private theorem computableInPolyTime_encode_compileQPS :
    ComputableInPolyTime (fun w : List Bool => encodeBytecode (compileQPS w)) encBits encBits := by
  have hInst : ComputableInPolyTime (fun inst : QPSInstance => encodeBytecode (compileQPSInst inst))
      encQPS encBits := by
    have hqpsTup : ComputableInPolyTime (fun inst : QPSInstance => (inst.numVars, inst.polys))
        encQPS (encPair encUnary (encList encQuadPoly)) :=
      ComputableInPolyTime.of_eq fun inst => (encQPS_apply inst).symm
    have hm : ComputableInPolyTime (fun inst : QPSInstance => inst.numVars) encQPS encUnary :=
      (ComputableInPolyTime.fst encUnary (encList encQuadPoly)).comp hqpsTup
    have hps : ComputableInPolyTime (fun inst : QPSInstance => inst.polys)
        encQPS (encList encQuadPoly) :=
      (ComputableInPolyTime.snd encUnary (encList encQuadPoly)).comp hqpsTup
    have hPoly : ComputableInPolyTime
        (fun x : QPSInstance × QuadPoly => encodeBytecode (emitQuadPolyOps x.1.numVars x.2))
        (encPair encQPS encQuadPoly) encBits := by
      let encIP := encPair encQPS encQuadPoly
      have hqpTup : ComputableInPolyTime (fun p : QuadPoly => (p.const, (p.lin, p.quad)))
          encQuadPoly (encPair encRat (encPair (encList encLinTerm) (encList encQuadTerm))) :=
        ComputableInPolyTime.of_eq fun p => (encQuadPoly_apply p).symm
      have hm' : ComputableInPolyTime (fun x : QPSInstance × QuadPoly => x.1.numVars)
          encIP encUnary := hm.comp (fst _ _)
      have hpConst : ComputableInPolyTime (fun x : QPSInstance × QuadPoly => x.2.const)
          encIP encRat :=
        ((ComputableInPolyTime.fst encRat _).comp hqpTup).comp (snd _ _)
      have hpLin : ComputableInPolyTime (fun x : QPSInstance × QuadPoly => x.2.lin)
          encIP (encList encLinTerm) :=
        (((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd encRat _)).comp
          hqpTup).comp (snd _ _)
      have hpQuad : ComputableInPolyTime (fun x : QPSInstance × QuadPoly => x.2.quad)
          encIP (encList encQuadTerm) :=
        (((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd encRat _)).comp
          hqpTup).comp (snd _ _)
      have hLinBody : ComputableInPolyTime
          (fun y : (QPSInstance × QuadPoly) × (ℕ × ℚ) =>
            encodeBytecode (if decide (y.2.1 < y.1.1.numVars) then
              emitRatOps y.2.2 ++ emitVarOps y.2.1 ++ [.mul, .add] else []))
          (encPair encIP encLinTerm) encBits := by
        have hlt : ComputableInPolyTime (fun y : (QPSInstance × QuadPoly) × (ℕ × ℚ) =>
            decide (y.2.1 < y.1.1.numVars)) (encPair encIP encLinTerm) encBool :=
          pt_unary_lt ((fst encUnary encRat).comp (snd encIP encLinTerm))
            (hm'.comp (fst encIP encLinTerm))
        have hthen : ComputableInPolyTime (fun y : (QPSInstance × QuadPoly) × (ℕ × ℚ) =>
            encodeBytecode (emitRatOps y.2.2) ++ encodeBytecode (emitVarOps y.2.1) ++
              encodeBytecode [.mul, .add]) (encPair encIP encLinTerm) encBits :=
          bitsAppend
            (bitsAppend
              (computableInPolyTime_encode_emitRatOps.comp
                ((snd encUnary encRat).comp (snd encIP encLinTerm)))
              (computableInPolyTime_encode_emitVarOps.comp
                ((fst encUnary encRat).comp (snd encIP encLinTerm))))
            (.const (encodeBytecode [.mul, .add]))
        refine pt_of_eq (ComputableInPolyTime.ite' hlt hthen (.const [])) fun y => ?_
        by_cases h : y.2.1 < y.1.1.numVars <;> simp [h]
      have hLinBits : ComputableInPolyTime
          (fun x : QPSInstance × QuadPoly =>
            x.2.lin.flatMap fun t =>
              encodeBytecode (if decide (t.1 < x.1.numVars) then
                emitRatOps t.2 ++ emitVarOps t.1 ++ [.mul, .add] else []))
          encIP encBits :=
        flatMapToBitsWithInput hpLin hLinBody
      have hQuadBits : ComputableInPolyTime
          (fun x : QPSInstance × QuadPoly =>
            x.2.quad.flatMap fun t =>
              encodeBytecode (if decide (t.1.1 < x.1.numVars) && decide (t.1.2 < x.1.numVars) then
                emitRatOps t.2 ++ emitVarOps t.1.1 ++ [.mul] ++ emitVarOps t.1.2 ++ [.mul, .add]
              else []))
          encIP encBits := by
        let encIPQ := encPair encIP encQuadTerm
        have hi1 : ComputableInPolyTime (fun y : (QPSInstance × QuadPoly) × ((ℕ × ℕ) × ℚ) =>
            y.2.1.1) encIPQ encUnary :=
          (fst encUnary encUnary).comp ((fst (encPair encUnary encUnary) encRat).comp (snd _ _))
        have hi2 : ComputableInPolyTime (fun y : (QPSInstance × QuadPoly) × ((ℕ × ℕ) × ℚ) =>
            y.2.1.2) encIPQ encUnary :=
          (snd encUnary encUnary).comp ((fst (encPair encUnary encUnary) encRat).comp (snd _ _))
        have hc : ComputableInPolyTime (fun y : (QPSInstance × QuadPoly) × ((ℕ × ℕ) × ℚ) =>
            y.2.2) encIPQ encRat :=
          (snd (encPair encUnary encUnary) encRat).comp (snd _ _)
        have hcond : ComputableInPolyTime (fun y : (QPSInstance × QuadPoly) × ((ℕ × ℕ) × ℚ) =>
            decide (y.2.1.1 < y.1.1.numVars) && decide (y.2.1.2 < y.1.1.numVars)) encIPQ encBool :=
          pt_of_eq (ComputableInPolyTime.ite' (pt_unary_lt hi1 (hm'.comp (fst _ _)))
            (pt_unary_lt hi2 (hm'.comp (fst _ _))) (.const false)) fun y => by
            cases h1 : decide (y.2.1.1 < y.1.1.numVars) <;> simp [h1]
        have hthen : ComputableInPolyTime (fun y : (QPSInstance × QuadPoly) × ((ℕ × ℕ) × ℚ) =>
            encodeBytecode (emitRatOps y.2.2) ++ encodeBytecode (emitVarOps y.2.1.1) ++
              encodeBytecodeOp .mul ++ encodeBytecode (emitVarOps y.2.1.2) ++
              encodeBytecode [.mul, .add]) encIPQ encBits :=
          bitsAppend
            (bitsAppend
              (bitsAppend
                (bitsAppend (computableInPolyTime_encode_emitRatOps.comp hc)
                  (computableInPolyTime_encode_emitVarOps.comp hi1))
                (.const (encodeBytecodeOp .mul)))
              (computableInPolyTime_encode_emitVarOps.comp hi2))
            (.const (encodeBytecode [.mul, .add]))
        have hQuadBody : ComputableInPolyTime
            (fun y : (QPSInstance × QuadPoly) × ((ℕ × ℕ) × ℚ) =>
              encodeBytecode (if decide (y.2.1.1 < y.1.1.numVars) &&
                  decide (y.2.1.2 < y.1.1.numVars) then
                emitRatOps y.2.2 ++ emitVarOps y.2.1.1 ++ [.mul] ++ emitVarOps y.2.1.2 ++
                  [.mul, .add]
              else [])) encIPQ encBits := by
          refine pt_of_eq (ComputableInPolyTime.ite' hcond hthen (.const [])) fun y => ?_
          cases decide (y.2.1.1 < y.1.1.numVars) && decide (y.2.1.2 < y.1.1.numVars) <;>
            simp
        exact flatMapToBitsWithInput hpQuad hQuadBody
      have hAll : ComputableInPolyTime
          (fun x : QPSInstance × QuadPoly =>
            encodeBytecode (emitRatOps x.2.const) ++
            (x.2.lin.flatMap fun t =>
              encodeBytecode (if decide (t.1 < x.1.numVars) then
                emitRatOps t.2 ++ emitVarOps t.1 ++ [.mul, .add] else [])) ++
            (x.2.quad.flatMap fun t =>
              encodeBytecode (if decide (t.1.1 < x.1.numVars) && decide (t.1.2 < x.1.numVars) then
                emitRatOps t.2 ++ emitVarOps t.1.1 ++ [.mul] ++ emitVarOps t.1.2 ++ [.mul, .add]
              else [])) ++
            encodeBytecodeOp .checkZero)
          encIP encBits :=
        bitsAppend
          (bitsAppend
            (bitsAppend (computableInPolyTime_encode_emitRatOps.comp hpConst) hLinBits)
            hQuadBits)
          (.const (encodeBytecodeOp .checkZero))
      refine pt_of_eq hAll fun x => ?_
      simp [emitQuadPolyOps, encodeBytecode_flatMap]
    have hPsBits : ComputableInPolyTime
        (fun inst : QPSInstance =>
          inst.polys.flatMap fun p => encodeBytecode (emitQuadPolyOps inst.numVars p))
        encQPS encBits :=
      flatMapToBitsWithInput hps hPoly
    have hAll : ComputableInPolyTime
        (fun inst : QPSInstance =>
          (inst.polys.flatMap fun p => encodeBytecode (emitQuadPolyOps inst.numVars p)) ++
            encodeBytecodeOp .accept)
        encQPS encBits :=
      bitsAppend hPsBits (.const (encodeBytecodeOp .accept))
    refine pt_of_eq hAll fun inst => ?_
    simp [compileQPSInst, encodeBytecode_flatMap]
  have h := ComputableInPolyTime.ite' computableInPolyTime_isValidQPS
    (hInst.comp qpsDecoder.computableInPolyTime) (.const (encodeBytecodeOp .reject))
  refine pt_of_eq h fun w => ?_
  unfold compileQPS
  split_ifs <;> simp

/-- **Reverse direction of Theorem 1**: `∃ℝ ⊆ BP(NP_R^0)`. -/
theorem ExistsR_subset_BP_NPR0 : ExistsR ⊆ BP_NPR0 := by
  intro L hL
  rw [mem_ExistsR_iff] at hL
  obtain ⟨f, hf, hred⟩ := hL
  have hcomp : ComputableInPolyTime (fun w => encodeBytecode (compileQPS (f w))) encBits encBits :=
    computableInPolyTime_encode_compileQPS.comp hf
  have hmem := polyTime_bytecode_mem_BP_NPR0 hcomp
  have heq : {w : List Bool | ∃ z : List ℝ,
      evalBytecodeOps false ∅ (fun j => z.getD j 0) 0 [] (compileQPS (f w)) = true} = L := by
    ext w
    simp only [Set.mem_ofPred_eq]
    rw [hred w, mem_QPS0_iff]
    unfold compileQPS
    cases hv : isValidQPS (f w)
    · simp
    · simp only [↓reduceIte, true_and, evalBytecodeOps_compileQPSInst]
      constructor
      · rintro ⟨z, hz⟩
        exact ⟨fun i => z.getD i.val 0, hz⟩
      · rintro ⟨x, hx⟩
        refine ⟨List.ofFn x, fun p hp => ?_⟩
        have hfn : (fun i : Fin (qpsDecoder.decode (f w)).numVars =>
            (List.ofFn x).getD i.val 0) = x := by
          funext i
          simp [List.getD_eq_getElem?_getD, i.isLt]
        rw [hfn]
        exact hx p hp
  rwa [heq] at hmem

/-- **Theorem 1 (`satz:npr0=existsR`)**: `BP(NP_R^0) = ∃ℝ`. -/
theorem BP_NPR0_eq_ExistsR : BP_NPR0 = ExistsR :=
  Set.Subset.antisymm BP_NPR0_subset_ExistsR ExistsR_subset_BP_NPR0

/-! ### Classical inclusion `NP ⊆ ∃ℝ` via Positive 1-in-3 SAT -/

private def varIdx (vars : List ℕ) (v : ℕ) : ℕ :=
  ((vars.zipIdx.find? fun p => p.1 == v).getD (0, 0)).2

private theorem mem_zipIdx_iff_getElem {α : Type*} (l : List α) (a : α) (i : ℕ) :
    (a, i) ∈ l.zipIdx ↔ ∃ h : i < l.length, l[i] = a := by
  have hgen : ∀ (xs : List α) (off : ℕ),
      (a, i) ∈ xs.zipIdx off ↔ ∃ h : i - off < xs.length, off ≤ i ∧ xs[i - off] = a := by
    intro xs
    induction xs with
    | nil => intro off; simp
    | cons x t ih =>
      intro off
      rw [List.zipIdx_cons, List.mem_cons, ih (off + 1)]
      constructor
      · rintro (h | ⟨hlt, hle, hget⟩)
        · cases h; exact ⟨by simp, le_rfl, by simp⟩
        · refine ⟨by simp; omega, by omega, ?_⟩
          have hsub : i - off = (i - (off + 1)) + 1 := by omega
          simpa [hsub] using hget
      · rintro ⟨hlt, hle, hget⟩
        by_cases heq : i = off
        · subst heq
          simp only [Nat.sub_self, List.getElem_cons_zero] at hget
          left; exact Prod.ext hget.symm rfl
        · right
          have hsub : i - off = (i - (off + 1)) + 1 := by omega
          simp only [hsub, List.getElem_cons_succ] at hget
          exact ⟨by simp at hlt; omega, by omega, hget⟩
  rw [hgen l 0]
  simp

private theorem varIdx_lt_and_getElem {vars : List ℕ} {v : ℕ} (hv : v ∈ vars) :
    ∃ h : varIdx vars v < vars.length, vars[varIdx vars v] = v := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hv
  have hmem : (vars[i], i) ∈ vars.zipIdx := (mem_zipIdx_iff_getElem vars vars[i] i).mpr ⟨hi, rfl⟩
  cases hfind : vars.zipIdx.find? (fun p => p.1 == vars[i]) with
  | none =>
    have hfalse := List.find?_eq_none.mp hfind (vars[i], i) hmem
    simp at hfalse
  | some p =>
    have hpmem : p ∈ vars.zipIdx := List.mem_of_find?_eq_some hfind
    have hpeq : p.1 = vars[i] := by simpa using List.find?_some hfind
    obtain ⟨hlt, hget⟩ := (mem_zipIdx_iff_getElem vars p.1 p.2).mp hpmem
    refine ⟨by simpa [varIdx, hfind] using hlt, ?_⟩
    simpa [varIdx, hfind, hpeq] using hget

private theorem pt_varIdx :
    ComputableInPolyTime (fun p : List ℕ × ℕ => varIdx p.1 p.2)
      (encPair (encList encNat) encNat) encUnary := by
  have hzip : ComputableInPolyTime (fun p : List ℕ × ℕ => p.1.zipIdx)
      (encPair (encList encNat) encNat) (encList (encPair encNat encUnary)) :=
    (zipIdx encNat).comp (fst _ _)
  have hfind : ComputableInPolyTime
      (fun p : List ℕ × ℕ => p.1.zipIdx.find? fun q => q.1 == p.2)
      (encPair (encList encNat) encNat) (encOption (encPair encNat encUnary)) :=
    findWithInput hzip
      (ComputableInPolyTime.beq ((fst encNat encUnary).comp (snd _ _))
        ((snd (encList encNat) encNat).comp (fst _ _)))
  have hget : ComputableInPolyTime
      (fun p : List ℕ × ℕ => (p.1.zipIdx.find? fun q => q.1 == p.2).getD (0, 0))
      (encPair (encList encNat) encNat) (encPair encNat encUnary) :=
    optionGetDWithInput hfind (.const (0, 0))
  exact (snd encNat encUnary).comp hget

private def oneInThreeToQPS (φ : CNF ℕ) : QPSInstance :=
  if PositiveOneInThreeSAT.syntaxCheck φ then
    let vars := φ.distinctVars
    let boolPolys := (List.range vars.length).map qpBool
    let clausePolys := φ.map fun c =>
      QuadPoly.mk (-1) (c.map fun l => (varIdx vars l.1, (1 : ℚ))) []
    ⟨vars.length, boolPolys ++ clausePolys⟩
  else
    unsolvableQPS

private theorem pt_oneInThreeToQPS :
    ComputableInPolyTime oneInThreeToQPS encCNF encQPS := by
  have hvars : ComputableInPolyTime (CNF.distinctVars (V := ℕ)) encCNF (encList encNat) :=
    SAT.computableInPolyTime_distinctVars
  have hvlen : ComputableInPolyTime (fun φ : CNF ℕ => φ.distinctVars.length) encCNF encUnary :=
    (ComputableInPolyTime.length_list encNat).comp hvars
  have hbool : ComputableInPolyTime
      (fun φ : CNF ℕ => (List.range φ.distinctVars.length).map qpBool)
      encCNF (encList encQuadPoly) :=
    mapWith (par := id) (list := fun φ : CNF ℕ => List.range φ.distinctVars.length)
      (pt_qpBool (snd encCNF encUnary)) .id' (unary_range' hvlen)
  have hclauses : ComputableInPolyTime
      (fun φ : CNF ℕ => φ.map fun c =>
        QuadPoly.mk (-1) (c.map fun l => (varIdx φ.distinctVars l.1, (1 : ℚ))) [])
      encCNF (encList encQuadPoly) := by
    have hlin : ComputableInPolyTime
        (fun p : CNF ℕ × Clause ℕ =>
          p.2.map fun l => (varIdx p.1.distinctVars l.1, (1 : ℚ)))
        (encPair encCNF (encList (encPair encNat encBool))) (encList encLinTerm) :=
      mapWith (par := fun p : CNF ℕ × Clause ℕ => p.1.distinctVars) (list := Prod.snd)
        ((pt_varIdx.comp
          ((fst (encList encNat) (encPair encNat encBool)).prod
            ((fst encNat encBool).comp (snd _ _)))).prod (.const (1 : ℚ)))
        (hvars.comp (fst _ _)) (snd _ _)
    have hbody : ComputableInPolyTime
        (fun p : CNF ℕ × Clause ℕ =>
          QuadPoly.mk (-1) (p.2.map fun l => (varIdx p.1.distinctVars l.1, (1 : ℚ))) [])
        (encPair encCNF (encList (encPair encNat encBool))) encQuadPoly :=
      pt_mkQuadPoly (.const (-1 : ℚ)) hlin (.const [])
    have hid : ComputableInPolyTime (fun φ : CNF ℕ => (φ : List (Clause ℕ)))
        encCNF (encList (encList (encPair encNat encBool))) :=
      ComputableInPolyTime.of_eq fun _ => rfl
    exact mapWith (par := id) (list := fun φ : CNF ℕ => (φ : List (Clause ℕ))) hbody .id' hid
  exact ComputableInPolyTime.ite' PositiveOneInThreeSAT.computableInPolyTime_syntaxCheck
    (pt_mkQPS hvlen (pt_listAppend hbool hclauses)) (.const unsolvableQPS)

private theorem oneInThreeToQPS_solvable_iff (φ : CNF ℕ) :
    (oneInThreeToQPS φ).IsSolvable ↔ φ ∈ PositiveOneInThreeSAT := by
  rw [PositiveOneInThreeSAT.mem_iff_syntaxCheck]
  unfold oneInThreeToQPS
  cases hsyn : PositiveOneInThreeSAT.syntaxCheck φ with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, false_and, iff_false]
    intro h
    exact encQPS_unsolvableQPS_notMem ((encQPS_mem_QPS0_iff unsolvableQPS).mpr h)
  | true =>
    simp only [↓reduceIte, true_and]
    have hpos : ∀ c ∈ φ, ∀ l ∈ c, l.2 = true :=
      (OneSAT.positiveCheck_iff φ).mp (PositiveOneInThreeSAT.syntaxCheck_iff φ |>.mp hsyn).2
    let vars := φ.distinctVars
    have hmem_vars : ∀ c ∈ φ, ∀ l ∈ c, l.1 ∈ vars := by
      intro c hc l hl
      have h1 : l.1 ∈ φ.vars := by
        simp only [CNF.vars]
        exact List.mem_map.mpr ⟨l, List.mem_flatten.mpr ⟨c, hc, hl⟩, rfl⟩
      exact CNF.mem_distinctVars.mpr h1
    constructor
    · rintro ⟨x, hx⟩
      have hbool : ∀ i : Fin vars.length, x i = 0 ∨ x i = 1 := by
        intro i
        have hp : qpBool i.val ∈ (⟨vars.length,
            (List.range vars.length).map qpBool ++
            φ.map fun c => QuadPoly.mk (-1) (c.map fun l => (varIdx vars l.1, (1 : ℚ))) []⟩ :
            QPSInstance).polys := by
          simp only [List.mem_append, List.mem_map, List.mem_range]
          left; exact ⟨i.val, i.isLt, rfl⟩
        have hv := (eval_qpBool_eq_zero x i.val).mp (hx _ hp)
        rwa [padVal_of_lt x i.isLt] at hv
      let σ : ℕ → Bool := fun v =>
        if hv : v ∈ vars then
          decide (x ⟨varIdx vars v, (varIdx_lt_and_getElem hv).1⟩ = 1)
        else false
      refine ⟨σ, ?_⟩
      simp only [CNF.evalOne, List.all_eq_true]
      intro c hc
      have hp : QuadPoly.mk (-1) (c.map fun l => (varIdx vars l.1, (1 : ℚ))) [] ∈
          (⟨vars.length,
            (List.range vars.length).map qpBool ++
            φ.map fun c => QuadPoly.mk (-1) (c.map fun l => (varIdx vars l.1, (1 : ℚ))) []⟩ :
            QPSInstance).polys := by
        simp only [List.mem_append, List.mem_map]
        right; exact ⟨c, hc, rfl⟩
      have hpe := hx _ hp
      rw [eval_eq_padVal] at hpe
      simp only [Rat.cast_neg, Rat.cast_one, List.map_nil, List.sum_nil, add_zero,
        List.map_map, Function.comp_def, one_mul] at hpe
      have hsum : (c.map fun l => padVal x (varIdx vars l.1)).sum =
          ((c.countP (Literal.eval σ) : ℕ) : ℝ) := by
        have haux : ∀ (l : List (Literal ℕ)), (∀ lit ∈ l, lit.1 ∈ vars ∧ lit.2 = true) →
            (l.map fun lit => padVal x (varIdx vars lit.1)).sum =
              ((l.countP (Literal.eval σ) : ℕ) : ℝ) := by
          intro l hl
          induction l with
          | nil => simp
          | cons lit rest ih =>
            obtain ⟨hm, hp'⟩ := hl lit (by simp)
            have hlt := (varIdx_lt_and_getElem hm).1
            rw [List.map_cons, List.sum_cons, List.countP_cons, padVal_of_lt x hlt,
              ih fun a ha => hl a (by simp [ha])]
            have hev : Literal.eval σ lit =
                decide (x ⟨varIdx vars lit.1, hlt⟩ = 1) := by
              simp [Literal.eval, hp', σ, hm]
            rw [hev]
            rcases hbool ⟨varIdx vars lit.1, hlt⟩ with h0 | h1
            · simp [h0]
            · simp [h1]; ring
        exact haux c fun lit hlit => ⟨hmem_vars c hc lit hlit, hpos c hc lit hlit⟩
      rw [hsum] at hpe
      have hc1 : (c.countP (Literal.eval σ) : ℝ) = 1 := by linarith
      have hcn : c.countP (Literal.eval σ) = 1 := by exact_mod_cast hc1
      simp [Clause.evalOne, hcn]
    · rintro ⟨σ, hσ⟩
      let x : Fin vars.length → ℝ := fun i => if σ vars[i.val] then 1 else 0
      refine ⟨x, fun p hp => ?_⟩
      simp only [List.mem_append, List.mem_map, List.mem_range] at hp
      rcases hp with ⟨i, hi, rfl⟩ | ⟨c, hc, rfl⟩
      · rw [eval_qpBool_eq_zero, padVal_of_lt x hi]
        dsimp only [x]
        cases σ vars[i] <;> simp
      · rw [eval_eq_padVal]
        simp only [Rat.cast_neg, Rat.cast_one, List.map_nil, List.sum_nil, add_zero,
          List.map_map, Function.comp_def, one_mul]
        have hsum : (c.map fun l => padVal x (varIdx vars l.1)).sum =
            ((c.countP (Literal.eval σ) : ℕ) : ℝ) := by
          have haux : ∀ (l : List (Literal ℕ)), (∀ lit ∈ l, lit.1 ∈ vars ∧ lit.2 = true) →
              (l.map fun lit => padVal x (varIdx vars lit.1)).sum =
                ((l.countP (Literal.eval σ) : ℕ) : ℝ) := by
            intro l hl
            induction l with
            | nil => simp
            | cons lit rest ih =>
              obtain ⟨hm, hp'⟩ := hl lit (by simp)
              obtain ⟨hlt, hget⟩ := varIdx_lt_and_getElem hm
              rw [List.map_cons, List.sum_cons, List.countP_cons, padVal_of_lt x hlt,
                ih fun a ha => hl a (by simp [ha])]
              simp only [x, hget, Literal.eval, hp']
              cases σ lit.1 <;> simp [add_comm]
          exact haux c fun lit hlit => ⟨hmem_vars c hc lit hlit, hpos c hc lit hlit⟩
        rw [hsum]
        have hc1 : c.evalOne σ = true := (List.all_eq_true.mp hσ) c hc
        have hcn : c.countP (Literal.eval σ) = 1 := by simpa [Clause.evalOne] using hc1
        rw [hcn]
        norm_num

/-- **Classical inclusion `NP ⊆ ∃ℝ`**: every language in `NP encBits` reduces in polynomial time
to `QPS0` (via `PositiveOneInThreeSAT`). -/
theorem NP_subset_ExistsR : NP encBits ⊆ ExistsR := by
  intro L hL
  rw [mem_ExistsR_iff]
  have hred1 : PolyTimeReducible encBits encCNF L PositiveOneInThreeSAT :=
    PositiveOneInThreeSAT_npComplete.2 encBits L hL
  have hred2 : PolyTimeReducible encCNF encBits PositiveOneInThreeSAT QPS0 := by
    refine ⟨fun φ => encQPS (oneInThreeToQPS φ), encoding_comp pt_oneInThreeToQPS, fun φ => ?_⟩
    rw [encQPS_mem_QPS0_iff, oneInThreeToQPS_solvable_iff]
  exact hred1.trans hred2

end Papers.arxiv_2502_00680

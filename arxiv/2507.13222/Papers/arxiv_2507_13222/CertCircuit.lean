module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guy Blanc, Caleb Koch, Carmen Strassle,
   Li-Yang Tan, "Computational-Statistical Tradeoffs from NP-hardness", arXiv:2507.13222,
   https://arxiv.org/abs/2507.13222. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.DecisionTree.Leaves
public import Papers.arxiv_2507_13222.LearningDefs

import CslibFrontier.Computability.Circuit.Encoding.Evaluation
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Log
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Explicit Polynomial-Time De Morgan Circuits for Prefix-Indexed Codeword Concepts

Constructs `certCircuitCode d nPref powK z cw : Boolean.CircuitCode` (`powK = 2 ^ kIdx`,
`nPref + kIdx ≤ d`, `z.length = nPref`), a linear-size (`d + nPref + 3 * powK + 1` gates) De Morgan
circuit over `d` input wires checking that the first `nPref` input bits match `z` and looking up
`cw.getD i false` where `i` is the big-endian integer encoded by input bits `nPref, …, nPref + kIdx
- 1`. Setting `nPref = n` represents `Cert_z` (`concept-class.tex`); setting `nPref = 0` represents
`UnifCert_z` (`extensions.tex`).

## Main definitions

* `constFalseCircuitCode`: constant-`false` De Morgan circuit code on `d` input wires.
* `certCircuitCode`: binary-heap-indexed De Morgan circuit code for prefix match + codeword lookup.

## Main results

* `circuitConcept_constFalse`: `constFalseCircuitCode d` computes the constant-`false` concept.
* `length_certCircuitCode`: exact gate count `d + nPref + 3 * powK + 1`.
* `circuitConcept_certCircuitCode`: exact evaluation semantics of `certCircuitCode`.
* `computableInPolyTime_certCircuitCode`: `certCircuitCode` is computable in polynomial time from
  unary `(d, nPref, powK)` and bitstrings `(z, cw)`.
-/

public section

namespace Papers.arxiv_2507_13222

open Cslib Cslib.BitString Cslib.Circuits Cslib.Circuits.Boolean Cslib.Complexity
open _root_.Turing _root_.Turing.MultiTapeTM

attribute [local irreducible] ComputableInPolyTime

private lemma list_getD_eq_getElem {α : Type*} (l : List α) (i : ℕ) (d : α) (hi : i < l.length) :
    l.getD i d = l[i] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; rfl

/-- Constant-`false` De Morgan circuit code with `d` input wires. -/
@[expose] def constFalseCircuitCode (d : ℕ) : CircuitCode :=
  ([(.const false, [])], [d])

theorem circuitConcept_constFalse (d : ℕ) :
    circuitConcept d (constFalseCircuitCode d) = fun _ => false := by
  funext x
  simp only [circuitConcept_eq_eval, constFalseCircuitCode, evalCircuitOutputs, evalOutputs,
    evalCode, List.foldl_cons, List.foldl_nil, evalCodeStep, List.map_cons, List.map_nil,
    List.headD_cons]
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp), List.length_ofFn,
    Nat.sub_self]
  rfl

/-- Explicit De Morgan circuit code over `d` input wires (`nPref + kIdx ≤ d`, `powK = 2 ^ kIdx`),
checking that the first `nPref` input bits match `z` and outputting `cw.getD i false` where `i` is
the big-endian integer encoded by input bits `nPref, …, nPref + kIdx - 1`. Setting `nPref = 0`
gives the circuit for `UnifCert_z`. -/
@[expose] def certCircuitCode (d nPref powK : ℕ) (z cw : List Bool) : CircuitCode :=
  let wFalse := d
  let wTrue := d + 1
  let constGates : List (Op × List ℕ) := [(.const false, []), (.const true, [])]
  let notGates : List (Op × List ℕ) := (List.range d).map fun j => (.not, [j])
  let baseMatch := 2 * d + 2
  let matchGates : List (Op × List ℕ) := (List.range nPref).map fun j =>
    (.and, [if j == 0 then wTrue else baseMatch + j - 1,
      if z.getD j false then j else d + 2 + j])
  let wMatch := if nPref == 0 then wTrue else baseMatch + nPref - 1
  let baseInd := baseMatch + nPref
  let indGates : List (Op × List ℕ) := (List.range (2 * powK - 1)).map fun t =>
    if t == 0 then (.and, [wMatch, wMatch])
    else
      let u := t + 1
      let bitPos := nPref + (Nat.log 2 u - 1)
      (.and, [baseInd + (u / 2 - 1), if u % 2 == 1 then bitPos else d + 2 + bitPos])
  let baseOr := baseInd + (2 * powK - 1)
  let orGates : List (Op × List ℕ) := (List.range powK).map fun i =>
    (.or, [if i == 0 then wFalse else baseOr + i - 1,
      if cw.getD i false then baseInd + (powK - 1) + i else wFalse])
  (constGates ++ notGates ++ matchGates ++ indGates ++ orGates, [baseOr + powK - 1])

theorem length_certCircuitCode (d nPref powK : ℕ) (z cw : List Bool) (hpow : 1 ≤ powK) :
    (certCircuitCode d nPref powK z cw).1.length = d + nPref + 3 * powK + 1 := by
  simp only [certCircuitCode, List.length_append, List.length_cons, List.length_nil,
    List.length_map, List.length_range]
  omega

private theorem evalCode_isCodeFrom_cert (d nPref kIdx : ℕ) (z cw : List Bool)
    (hdim : nPref + kIdx ≤ d) :
    Program.IsCodeFrom Boolean.signature d 0
      (certCircuitCode d nPref (2 ^ kIdx) z cw).1 := by
  have hpow : 1 ≤ 2 ^ kIdx := Nat.one_le_two_pow
  apply Program.isCodeFrom_of_getElem
  intro j hj
  simp only [certCircuitCode, List.length_append, List.length_cons, List.length_nil,
    List.length_map, List.length_range] at hj
  set cG : List (Op × List ℕ) := [(.const false, []), (.const true, [])]
  set nG : List (Op × List ℕ) := (List.range d).map fun t => (.not, [t])
  set bM := 2 * d + 2
  set mG : List (Op × List ℕ) := (List.range nPref).map fun t =>
    (.and, [if t == 0 then d + 1 else bM + t - 1, if z.getD t false then t else d + 2 + t])
  set wM := if nPref == 0 then d + 1 else bM + nPref - 1
  set bI := bM + nPref
  set iG : List (Op × List ℕ) := (List.range (2 * 2 ^ kIdx - 1)).map fun t =>
    if t == 0 then (.and, [wM, wM])
    else
      let u := t + 1
      let bitPos := nPref + (Nat.log 2 u - 1)
      (.and, [bI + (u / 2 - 1), if u % 2 == 1 then bitPos else d + 2 + bitPos])
  set bO := bI + (2 * 2 ^ kIdx - 1)
  set oG : List (Op × List ℕ) := (List.range (2 ^ kIdx)).map fun t =>
    (.or, [if t == 0 then d else bO + t - 1,
      if cw.getD t false then bI + (2 ^ kIdx - 1) + t else d])
  have hcL : cG.length = 2 := rfl
  have hnL : nG.length = d := by simp [nG]
  have hmL : mG.length = nPref := by simp [mG]
  have hiL : iG.length = 2 * 2 ^ kIdx - 1 := by simp [iG]
  have hoL : oG.length = 2 ^ kIdx := by simp [oG]
  change (let g := (cG ++ nG ++ mG ++ iG ++ oG)[j]'(by simp [hcL, hnL, hmL, hiL, hoL]; omega)
    g.2.length = Boolean.signature.Arity g.1 ∧ ∀ w ∈ g.2, w < d + j)
  by_cases h1 : j < 2
  · have hget : (cG ++ nG ++ mG ++ iG ++ oG)[j]'(by simp [hcL, hnL, hmL, hiL, hoL]; omega) =
        cG[j]'h1 := by
      simp only [List.append_assoc]
      exact List.getElem_append_left (by omega)
    rw [hget]
    interval_cases j <;> simp [cG]
  · by_cases h2 : j < 2 + d
    · have hget : (cG ++ nG ++ mG ++ iG ++ oG)[j]'(by simp [hcL, hnL, hmL, hiL, hoL]; omega) =
          nG[j - 2]'(by omega) := by
        simp only [List.append_assoc]
        rw [List.getElem_append_right (by omega), List.getElem_append_left (by omega)]
        congr 1
      rw [hget]
      simp only [nG, List.getElem_map, List.getElem_range, List.length_singleton,
        List.mem_singleton, true_and]
      rintro w rfl; omega
    · by_cases h3 : j < 2 + d + nPref
      · have hget : (cG ++ nG ++ mG ++ iG ++ oG)[j]'(by simp [hcL, hnL, hmL, hiL, hoL]; omega) =
            mG[j - (2 + d)]'(by omega) := by
          simp only [List.append_assoc]
          rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega),
            List.getElem_append_left (by omega)]
          congr 1; omega
        rw [hget]
        simp only [mG, List.getElem_map, List.getElem_range, List.length_cons,
          List.length_nil, List.mem_cons, List.not_mem_nil, or_false, true_and]
        rintro w (rfl | rfl)
        · split_ifs <;> omega
        · split_ifs <;> omega
      · by_cases h4 : j < 2 + d + nPref + (2 * 2 ^ kIdx - 1)
        · have hget : (cG ++ nG ++ mG ++ iG ++ oG)[j]'(by simp [hcL, hnL, hmL, hiL, hoL]; omega) =
              iG[j - (2 + d + nPref)]'(by omega) := by
            simp only [List.append_assoc]
            rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega),
              List.getElem_append_right (by omega), List.getElem_append_left (by omega)]
            congr 1; omega
          rw [hget]
          simp only [iG, List.getElem_map, List.getElem_range]
          set t := j - (2 + d + nPref)
          by_cases ht0 : t = 0
          · simp only [ht0, beq_self_eq_true, ↓reduceIte, List.length_cons,
              List.length_nil, List.mem_cons, List.not_mem_nil, or_false, true_and]
            rintro w (rfl | rfl) <;> dsimp only [wM, bM] <;> split_ifs <;> omega
          · have hne : (t == 0) = false := beq_false_of_ne ht0
            simp only [hne, Bool.false_eq_true, ↓reduceIte, List.length_cons,
              List.length_nil, List.mem_cons, List.not_mem_nil, or_false, true_and]
            have hlog_lt : Nat.log 2 (t + 1) ≤ kIdx := by
              have hlt : t + 1 < 2 ^ (kIdx + 1) := by rw [pow_succ']; omega
              exact Nat.le_of_lt_succ (Nat.log_lt_of_lt_pow (by omega) hlt)
            rintro w (rfl | rfl)
            · dsimp only [bI, bM]; omega
            · split_ifs <;> omega
        · have hget : (cG ++ nG ++ mG ++ iG ++ oG)[j]'(by simp [hcL, hnL, hmL, hiL, hoL]; omega) =
              oG[j - (2 + d + nPref + (2 * 2 ^ kIdx - 1))]'(by omega) := by
            simp only [List.append_assoc]
            rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega),
              List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
            congr 1; omega
          rw [hget]
          simp only [oG, List.getElem_map, List.getElem_range, List.length_cons,
            List.length_nil, List.mem_cons, List.not_mem_nil, or_false, true_and]
          rintro w (rfl | rfl)
          · dsimp only [bO, bI, bM]; split_ifs <;> omega
          · dsimp only [bI, bM]; split_ifs <;> omega

/-- Exact evaluation semantics of `certCircuitCode`. -/
theorem circuitConcept_certCircuitCode (d nPref kIdx : ℕ) (z cw : List Bool)
    (hdim : nPref + kIdx ≤ d) (hz : z.length = nPref) (x : Fin d → Bool) :
    circuitConcept d (certCircuitCode d nPref (2 ^ kIdx) z cw) x =
      if (List.ofFn x).take nPref == z then
        cw.getD (BitString.binaryValue (((List.ofFn x).drop nPref).take kIdx)) false
      else false := by
  have hpow : 1 ≤ 2 ^ kIdx := Nat.one_le_two_pow
  set code := certCircuitCode d nPref (2 ^ kIdx) z cw
  set vals := evalCode Boolean.interpretation false (List.ofFn x) code.1
  have hwf : Program.IsCodeFrom Boolean.signature (List.ofFn x).length 0 code.1 := by
    rw [List.length_ofFn]; exact evalCode_isCodeFrom_cert d nPref kIdx z cw hdim
  have hget_in : ∀ j < d, vals.getD j false = (List.ofFn x).getD j false := fun j hj =>
    getD_evalCode_of_lt Boolean.interpretation false (List.ofFn x) code.1 (by simp [hj])
  have hgate : ∀ {j : ℕ} {g : Op × List ℕ}, code.1[j]? = some g →
      vals.getD (d + j) false =
        Boolean.interpretation g.1 fun a => g.2[a.val]?.elim false (vals.getD · false) := by
    intro j g hg
    have h := getD_evalCode Boolean.interpretation false (List.ofFn x) hwf hg
    simpa only [List.length_ofFn] using h
  set cG : List (Op × List ℕ) := [(.const false, []), (.const true, [])]
  set nG : List (Op × List ℕ) := (List.range d).map fun t => (.not, [t])
  set bM := 2 * d + 2
  set mG : List (Op × List ℕ) := (List.range nPref).map fun t =>
    (.and, [if t == 0 then d + 1 else bM + t - 1, if z.getD t false then t else d + 2 + t])
  set wM := if nPref == 0 then d + 1 else bM + nPref - 1
  set bI := bM + nPref
  set iG : List (Op × List ℕ) := (List.range (2 * 2 ^ kIdx - 1)).map fun t =>
    if t == 0 then (.and, [wM, wM])
    else
      let u := t + 1
      let bitPos := nPref + (Nat.log 2 u - 1)
      (.and, [bI + (u / 2 - 1), if u % 2 == 1 then bitPos else d + 2 + bitPos])
  set bO := bI + (2 * 2 ^ kIdx - 1)
  set oG : List (Op × List ℕ) := (List.range (2 ^ kIdx)).map fun t =>
    (.or, [if t == 0 then d else bO + t - 1,
      if cw.getD t false then bI + (2 ^ kIdx - 1) + t else d])
  have hcode1 : code.1 = cG ++ nG ++ mG ++ iG ++ oG := rfl
  have hcL : cG.length = 2 := rfl
  have hnL : nG.length = d := by simp [nG]
  have hmL : mG.length = nPref := by simp [mG]
  have hiL : iG.length = 2 * 2 ^ kIdx - 1 := by simp [iG]
  have hoL : oG.length = 2 ^ kIdx := by simp [oG]
  have hvFalse : vals.getD d false = false := by
    have hg : code.1[0]? = some (.const false, []) := by rw [hcode1]; rfl
    simpa [Boolean.interpretation] using hgate hg
  have hvTrue : vals.getD (d + 1) false = true := by
    have hg : code.1[1]? = some (.const true, []) := by rw [hcode1]; rfl
    simpa [Boolean.interpretation] using hgate hg
  have hvNot : ∀ j < d, vals.getD (d + 2 + j) false = !((List.ofFn x).getD j false) := by
    intro j hj
    have hg : code.1[2 + j]? = some (.not, [j]) := by
      rw [hcode1]; simp only [List.append_assoc]
      rw [List.getElem?_append_right (by omega), List.getElem?_append_left (by omega), hcL,
        show 2 + j - 2 = j by omega]
      simp [nG, hj]
    have h := hgate hg
    rw [show d + (2 + j) = d + 2 + j by omega] at h
    rw [h]
    change (!vals.getD j false) = !((List.ofFn x).getD j false)
    rw [hget_in j hj]
  have hvMatch_step : ∀ j < nPref,
      vals.getD (bM + j) false = ((List.ofFn x).take (j + 1) == z.take (j + 1)) := by
    intro j
    induction j with
    | zero =>
      intro hj
      have hg : code.1[2 + d + 0]? =
          some (.and, [d + 1, if z.getD 0 false then 0 else d + 2 + 0]) := by
        rw [hcode1]; simp only [List.append_assoc]
        rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega),
          List.getElem?_append_left (by omega), hcL, hnL, show 2 + d + 0 - 2 - d = 0 by omega]
        simp [mG, hj]
      have h := hgate hg
      rw [show d + (2 + d + 0) = bM + 0 by omega] at h
      rw [h]
      change (vals.getD (d + 1) false &&
        vals.getD (if z.getD 0 false then 0 else d + 2 + 0) false) = _
      rw [hvTrue, Bool.true_and]
      have htake_x : (List.ofFn x).take 1 = [(List.ofFn x).getD 0 false] := by
        rw [List.take_one, List.head?_eq_getElem?, List.getElem?_eq_getElem (by simp; omega),
          Option.toList_some, list_getD_eq_getElem _ _ _ (by simp; omega)]
      have htake_z : z.take 1 = [z.getD 0 false] := by
        rw [List.take_one, List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega),
          Option.toList_some, list_getD_eq_getElem _ _ _ (by omega)]
      rw [htake_x, htake_z]
      cases hz0 : z.getD 0 false
      · simp only [Bool.false_eq_true, ↓reduceIte, hvNot 0 (by omega)]
        cases (List.ofFn x).getD 0 false <;> rfl
      · simp only [↓reduceIte, hget_in 0 (by omega)]
        cases (List.ofFn x).getD 0 false <;> rfl
    | succ j ih =>
      intro hj
      have hg : code.1[2 + d + (j + 1)]? =
          some (.and, [bM + j, if z.getD (j + 1) false then j + 1 else d + 2 + (j + 1)]) := by
        rw [hcode1]; simp only [List.append_assoc]
        rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega),
          List.getElem?_append_left (by omega), hcL, hnL,
          show 2 + d + (j + 1) - 2 - d = j + 1 by omega]
        simp [mG, hj]
      have h := hgate hg
      rw [show d + (2 + d + (j + 1)) = bM + (j + 1) by omega] at h
      rw [h]
      change (vals.getD (bM + j) false &&
        vals.getD (if z.getD (j + 1) false then j + 1 else d + 2 + (j + 1)) false) = _
      rw [ih (by omega)]
      have htx : (List.ofFn x).take (j + 2) =
          (List.ofFn x).take (j + 1) ++ [(List.ofFn x).getD (j + 1) false] := by
        rw [List.take_add_one, List.getElem?_eq_getElem (by simp; omega), Option.toList_some,
          list_getD_eq_getElem _ _ _ (by simp; omega)]
      have htz : z.take (j + 2) = z.take (j + 1) ++ [z.getD (j + 1) false] := by
        rw [List.take_add_one, List.getElem?_eq_getElem (by omega), Option.toList_some,
          list_getD_eq_getElem _ _ _ (by omega)]
      rw [htx, htz]
      have hlit : vals.getD (if z.getD (j + 1) false then j + 1 else d + 2 + (j + 1)) false =
          ((List.ofFn x).getD (j + 1) false == z.getD (j + 1) false) := by
        cases hzj : z.getD (j + 1) false
        · simp only [Bool.false_eq_true, ↓reduceIte, hvNot (j + 1) (by omega)]
          cases (List.ofFn x).getD (j + 1) false <;> rfl
        · simp only [↓reduceIte, hget_in (j + 1) (by omega)]
          cases (List.ofFn x).getD (j + 1) false <;> rfl
      rw [hlit]
      apply Bool.eq_iff_iff.mpr
      simp only [Bool.and_eq_true, beq_iff_eq]
      constructor
      · rintro ⟨h1, h2⟩; rw [h1, h2]
      · intro h
        have hlen_eq : ((List.ofFn x).take (j + 1)).length = (z.take (j + 1)).length := by
          simp [hz]; omega
        obtain ⟨h1, h2⟩ := List.append_inj h hlen_eq
        exact ⟨h1, (List.cons.inj h2).1⟩
  set matchVal : Bool := ((List.ofFn x).take nPref == z)
  have hvMatch : vals.getD wM false = matchVal := by
    cases nPref with
    | zero =>
      have hznil : z = [] := List.length_eq_zero_iff.mp hz
      dsimp only [wM, matchVal]
      simp only [beq_self_eq_true, ↓reduceIte, hvTrue, List.take_zero, hznil]
    | succ m =>
      have hne : (m + 1 == 0) = false := beq_false_of_ne (Nat.succ_ne_zero m)
      have hsub : bM + (m + 1) - 1 = bM + m := by omega
      dsimp only [wM]
      simp only [hne, Bool.false_eq_true, ↓reduceIte, hsub]
      have hstep := hvMatch_step m (Nat.lt_succ_self m)
      simpa only [matchVal, hz ▸ List.take_length] using hstep
  have hvInd : ∀ u, 1 ≤ u → u < 2 * 2 ^ kIdx →
      vals.getD (bI + (u - 1)) false =
        (matchVal &&
          decide (BitString.binaryValue (((List.ofFn x).drop nPref).take (Nat.log 2 u)) =
            u - 2 ^ Nat.log 2 u)) := by
    intro u
    induction u using Nat.strong_induction_on with
    | _ u ih =>
      intro hu1 hult
      rcases Nat.eq_or_lt_of_le hu1 with rfl | hu2
      · have hg : code.1[2 + d + nPref + 0]? = some (.and, [wM, wM]) := by
          rw [hcode1]; simp only [List.append_assoc]
          rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega),
            List.getElem?_append_right (by omega), List.getElem?_append_left (by omega),
            hcL, hnL, hmL, show 2 + d + nPref + 0 - 2 - d - nPref = 0 by omega]
          have hpos : 0 < 2 * 2 ^ kIdx - 1 := by omega
          simp [iG, hpos]
        have h := hgate hg
        rw [show d + (2 + d + nPref + 0) = bI + 0 by omega] at h
        rw [Nat.sub_self, h]
        change (vals.getD wM false && vals.getD wM false) = _
        rw [hvMatch]
        simp [BitString.binaryValue]
      · set t := u - 1
        have ht_ne : t ≠ 0 := by omega
        have ht_lt : t < 2 * 2 ^ kIdx - 1 := by omega
        have hg : code.1[2 + d + nPref + t]? =
            some (.and, [bI + (u / 2 - 1),
              if u % 2 == 1 then nPref + (Nat.log 2 u - 1)
              else d + 2 + (nPref + (Nat.log 2 u - 1))]) := by
          rw [hcode1]; simp only [List.append_assoc]
          rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega),
            List.getElem?_append_right (by omega), List.getElem?_append_left (by omega),
            hcL, hnL, hmL, show 2 + d + nPref + t - 2 - d - nPref = t by omega]
          have hu_eq : t + 1 = u := by omega
          simp [iG, ht_lt, ht_ne, hu_eq]
        have h := hgate hg
        rw [show d + (2 + d + nPref + t) = bI + (u - 1) by omega] at h
        rw [h]
        change (vals.getD (bI + (u / 2 - 1)) false &&
          vals.getD (if u % 2 == 1 then nPref + (Nat.log 2 u - 1)
            else d + 2 + (nPref + (Nat.log 2 u - 1))) false) = _
        have hlog_pos : 1 ≤ Nat.log 2 u := Nat.le_log_of_pow_le (by decide) (by omega)
        have hlog_le : Nat.log 2 u ≤ kIdx := by
          have : u < 2 ^ (kIdx + 1) := by rw [pow_succ']; omega
          exact Nat.le_of_lt_succ (Nat.log_lt_of_lt_pow (by omega) this)
        have hlog_div : Nat.log 2 (u / 2) = Nat.log 2 u - 1 := by
          rw [← Nat.log_div_base 2 u]
        have hih := ih (u / 2) (by omega) (by omega) (by omega)
        rw [hih, hlog_div]
        set r := Nat.log 2 u - 1
        have hr_succ : r + 1 = Nat.log 2 u := by omega
        have hpos_lt : nPref + r < d := by omega
        have hlit : vals.getD (if u % 2 == 1 then nPref + r else d + 2 + (nPref + r)) false =
            decide (((List.ofFn x).getD (nPref + r) false).toNat = u % 2) := by
          by_cases hmod : u % 2 = 1
          · simp only [hmod, beq_self_eq_true, ↓reduceIte, hget_in (nPref + r) hpos_lt]
            cases (List.ofFn x).getD (nPref + r) false <;> rfl
          · have hmod0 : u % 2 = 0 := by omega
            simp only [hmod0, show (0 == 1) = false by decide, Bool.false_eq_true, ↓reduceIte,
              hvNot (nPref + r) hpos_lt]
            cases (List.ofFn x).getD (nPref + r) false <;> rfl
        rw [hlit, Bool.and_assoc]
        congr 1
        have htake_succ : ((List.ofFn x).drop nPref).take (Nat.log 2 u) =
            ((List.ofFn x).drop nPref).take r ++ [(List.ofFn x).getD (nPref + r) false] := by
          rw [← hr_succ, List.take_add_one, List.getElem?_drop,
            List.getElem?_eq_getElem (by simp; omega), Option.toList_some,
            list_getD_eq_getElem _ _ _ (by simp; omega)]
        rw [htake_succ, BitString.binaryValue_snoc]
        have hpow_ge : 2 ^ r ≤ u / 2 := by
          have : 2 ^ (r + 1) ≤ u := hr_succ ▸ Nat.pow_log_le_self 2 (by omega)
          rw [pow_succ] at this; omega
        have hpow_eq : 2 ^ Nat.log 2 u = 2 * 2 ^ r := by rw [← hr_succ, pow_succ']
        have hdiv_eq : u - 2 ^ Nat.log 2 u = 2 * (u / 2 - 2 ^ r) + u % 2 := by omega
        rw [hdiv_eq]
        apply Bool.eq_iff_iff.mpr
        simp only [Bool.and_eq_true, decide_eq_true_eq]
        have hbit_lt : ((List.ofFn x).getD (nPref + r) false).toNat < 2 := by
          cases (List.ofFn x).getD (nPref + r) false <;> decide
        omega
  have hvOr : ∀ i < 2 ^ kIdx,
      vals.getD (bO + i) false =
        (matchVal && decide (BitString.binaryValue (((List.ofFn x).drop nPref).take kIdx) ≤ i) &&
          cw.getD (BitString.binaryValue (((List.ofFn x).drop nPref).take kIdx)) false) := by
    intro i
    set idx := BitString.binaryValue (((List.ofFn x).drop nPref).take kIdx)
    have hidx_lt : idx < 2 ^ kIdx := by
      have hlen : (((List.ofFn x).drop nPref).take kIdx).length = kIdx := by
        rw [List.length_take, List.length_drop, List.length_ofFn]; omega
      rw [← hlen]; exact BitString.binaryValue_lt_two_pow _
    have hind_k : ∀ j < 2 ^ kIdx,
        vals.getD (bI + (2 ^ kIdx - 1) + j) false = (matchVal && decide (idx = j)) := by
      intro j hj
      have hu_ge : 2 ^ kIdx ≤ 2 ^ kIdx + j := Nat.le_add_right ..
      have hu_lt : 2 ^ kIdx + j < 2 ^ (kIdx + 1) := by rw [pow_succ']; omega
      have hlog_eq : Nat.log 2 (2 ^ kIdx + j) = kIdx :=
        Nat.log_eq_of_pow_le_of_lt_pow hu_ge hu_lt
      have h := hvInd (2 ^ kIdx + j) (by omega) (by omega)
      rw [hlog_eq, Nat.add_sub_cancel_left] at h
      simpa only [show bI + (2 ^ kIdx - 1) + j = bI + (2 ^ kIdx + j - 1) by omega] using h
    induction i with
    | zero =>
      intro hi
      have hg : code.1[2 + d + nPref + (2 * 2 ^ kIdx - 1) + 0]? =
          some (.or, [d, if cw.getD 0 false then bI + (2 ^ kIdx - 1) + 0 else d]) := by
        rw [hcode1]; simp only [List.append_assoc]
        rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega),
          List.getElem?_append_right (by omega), List.getElem?_append_right (by omega),
          hcL, hnL, hmL, hiL,
          show 2 + d + nPref + (2 * 2 ^ kIdx - 1) + 0 - 2 - d - nPref - (2 * 2 ^ kIdx - 1) =
            0 by omega]
        simp [oG, hi]
      have h := hgate hg
      rw [show d + (2 + d + nPref + (2 * 2 ^ kIdx - 1) + 0) = bO + 0 by omega] at h
      rw [h]
      change (vals.getD d false ||
        vals.getD (if cw.getD 0 false then bI + (2 ^ kIdx - 1) + 0 else d) false) = _
      rw [hvFalse, Bool.false_or]
      cases hcw0 : cw.getD 0 false
      · simp only [Bool.false_eq_true, ↓reduceIte, hvFalse]
        by_cases h0 : idx = 0
        · rw [h0, hcw0]; simp
        · simp [show ¬ idx ≤ 0 by omega]
      · simp only [↓reduceIte, hind_k 0 hi]
        by_cases h0 : idx = 0
        · rw [h0, hcw0]; simp
        · simp [h0, show ¬ idx ≤ 0 by omega]
    | succ i ih =>
      intro hi
      have hg : code.1[2 + d + nPref + (2 * 2 ^ kIdx - 1) + (i + 1)]? =
          some (.or, [bO + i,
            if cw.getD (i + 1) false then bI + (2 ^ kIdx - 1) + (i + 1) else d]) := by
        rw [hcode1]; simp only [List.append_assoc]
        rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega),
          List.getElem?_append_right (by omega), List.getElem?_append_right (by omega),
          hcL, hnL, hmL, hiL,
          show 2 + d + nPref + (2 * 2 ^ kIdx - 1) + (i + 1) - 2 - d - nPref -
            (2 * 2 ^ kIdx - 1) = i + 1 by omega]
        simp [oG, hi]
      have h := hgate hg
      rw [show d + (2 + d + nPref + (2 * 2 ^ kIdx - 1) + (i + 1)) = bO + (i + 1) by omega] at h
      rw [h]
      change (vals.getD (bO + i) false ||
        vals.getD (if cw.getD (i + 1) false then bI + (2 ^ kIdx - 1) + (i + 1) else d) false) = _
      rw [ih (by omega)]
      by_cases heq : idx = i + 1
      · rw [heq]
        simp only [show ¬ i + 1 ≤ i by omega, decide_false, Bool.and_false, Bool.false_and,
          Bool.false_or, le_rfl, decide_true, Bool.and_true]
        cases hcwi : cw.getD (i + 1) false
        · simp only [Bool.false_eq_true, ↓reduceIte, hvFalse, Bool.and_false]
        · simp only [↓reduceIte, hind_k (i + 1) hi, heq, decide_true, Bool.and_true]
      · have hdec : decide (idx ≤ i + 1) = decide (idx ≤ i) := by
          rw [decide_eq_decide]; omega
        rw [hdec]
        cases hcwi : cw.getD (i + 1) false
        · simp only [Bool.false_eq_true, ↓reduceIte, hvFalse, Bool.or_false]
        · simp only [↓reduceIte, hind_k (i + 1) hi, heq, decide_false, Bool.and_false,
            Bool.or_false]
  have hfinal := hvOr (2 ^ kIdx - 1) (by omega)
  have hidx_le : BitString.binaryValue (((List.ofFn x).drop nPref).take kIdx) ≤ 2 ^ kIdx - 1 := by
    have hlen : (((List.ofFn x).drop nPref).take kIdx).length = kIdx := by
      rw [List.length_take, List.length_drop, List.length_ofFn]; omega
    have hlt := BitString.binaryValue_lt_two_pow (((List.ofFn x).drop nPref).take kIdx)
    rw [hlen] at hlt; omega
  have hout : circuitConcept d code x = vals.getD (bO + 2 ^ kIdx - 1) false := by
    simp only [circuitConcept_eq_eval, code, certCircuitCode, evalCircuitOutputs, evalOutputs,
      List.map_cons, List.map_nil, List.headD_cons, vals, bO, bI, bM]
  rw [hout, show bO + 2 ^ kIdx - 1 = bO + (2 ^ kIdx - 1) by omega, hfinal,
    decide_eq_true hidx_le, Bool.and_true]
  cases matchVal <;> simp

/-- Polynomial-time certificate for constructing `constFalseCircuitCode d` from unary `d`. -/
theorem computableInPolyTime_constFalseCircuitCode :
    ComputableInPolyTime constFalseCircuitCode encUnary Boolean.encCode := by
  have hout : ComputableInPolyTime (fun d : ℕ => [d]) encUnary (encList encNat) :=
    (ComputableInPolyTime.cons encNat).comp
      (ComputableInPolyTime.unary_to_binary.prod (ComputableInPolyTime.const []))
  exact ((ComputableInPolyTime.const (encIn := encUnary) (encOut := encList Boolean.encGate)
    [(.const false, [])]).prod hout).of_enc_eq fun d => by
      simp only [Boolean.encCode, constFalseCircuitCode]

/-- Polynomial-time certificate for constructing `certCircuitCode` from unary `(d, nPref, powK)`
and bitstrings `(z, cw)`. -/
theorem computableInPolyTime_certCircuitCode :
    ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × ℕ) × (List Bool × List Bool) =>
        certCircuitCode p.1.1.1 p.1.1.2 p.1.2 p.2.1 p.2.2)
      (encPair (encPair (encPair encUnary encUnary) encUnary) (encPair encBits encBits))
      Boolean.encCode := by
  let E := encPair (encPair (encPair encUnary encUnary) encUnary) (encPair encBits encBits)
  let encG : Op × List ℕ ↪ List Bool := encPair Boolean.encOp (encList encNat)
  have hd : ComputableInPolyTime (fun p => p.1.1.1) E encUnary :=
    (ComputableInPolyTime.fst encUnary encUnary).comp
      ((ComputableInPolyTime.fst (encPair encUnary encUnary) encUnary).comp
        (ComputableInPolyTime.fst _ _))
  have hnP : ComputableInPolyTime (fun p => p.1.1.2) E encUnary :=
    (ComputableInPolyTime.snd encUnary encUnary).comp
      ((ComputableInPolyTime.fst (encPair encUnary encUnary) encUnary).comp
        (ComputableInPolyTime.fst _ _))
  have hpowK : ComputableInPolyTime (fun p => p.1.2) E encUnary :=
    (ComputableInPolyTime.snd (encPair encUnary encUnary) encUnary).comp
      (ComputableInPolyTime.fst _ _)
  have hz : ComputableInPolyTime (fun p => p.2.1) E encBits :=
    (ComputableInPolyTime.fst encBits encBits).comp (ComputableInPolyTime.snd _ _)
  have hcw : ComputableInPolyTime (fun p => p.2.2) E encBits :=
    (ComputableInPolyTime.snd encBits encBits).comp (ComputableInPolyTime.snd _ _)
  have hpairList {α : Type} {encA : α ↪ List Bool} {f g : α → ℕ}
      (hf : ComputableInPolyTime f encA encUnary) (hg : ComputableInPolyTime g encA encUnary) :
      ComputableInPolyTime (fun x => [f x, g x]) encA (encList encNat) :=
    (ComputableInPolyTime.cons encNat).comp
      ((ComputableInPolyTime.unary_to_binary.comp hf).prod
        ((ComputableInPolyTime.cons encNat).comp
          ((ComputableInPolyTime.unary_to_binary.comp hg).prod (ComputableInPolyTime.const []))))
  have hsingleList {α : Type} {encA : α ↪ List Bool} {f : α → ℕ}
      (hf : ComputableInPolyTime f encA encUnary) :
      ComputableInPolyTime (fun x => [f x]) encA (encList encNat) :=
    (ComputableInPolyTime.cons encNat).comp
      ((ComputableInPolyTime.unary_to_binary.comp hf).prod (ComputableInPolyTime.const []))
  have hcG : ComputableInPolyTime
      (fun _ : ((ℕ × ℕ) × ℕ) × (List Bool × List Bool) =>
        ([(.const false, []), (.const true, [])] : List (Op × List ℕ))) E (encList encG) :=
    ComputableInPolyTime.const _
  have hnG : ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × ℕ) × (List Bool × List Bool) =>
        ((List.range p.1.1.1).map fun j => (Op.not, [j]))) E (encList encG) := by
    refine ComputableInPolyTime.mapWithInput (encIn := E) (encA := encUnary) (encB := encG)
      (f := fun _ j => (Op.not, [j])) (ComputableInPolyTime.range.comp hd) ?_
    exact (ComputableInPolyTime.const (encOut := Boolean.encOp) Op.not).prod
      (hsingleList (ComputableInPolyTime.snd E encUnary))
  let E1 := encPair E encUnary
  have hf1 : ComputableInPolyTime (fun q : (((ℕ × ℕ) × ℕ) × (List Bool × List Bool)) × ℕ =>
      q.1) E1 E := ComputableInPolyTime.fst E encUnary
  have hs1 : ComputableInPolyTime (fun q : (((ℕ × ℕ) × ℕ) × (List Bool × List Bool)) × ℕ =>
      q.2) E1 encUnary := ComputableInPolyTime.snd E encUnary
  have hd1 := hd.comp hf1
  have hnP1 := hnP.comp hf1
  have hpowK1 := hpowK.comp hf1
  have hz1 := hz.comp hf1
  have hcw1 := hcw.comp hf1
  have hbM1 : ComputableInPolyTime
      (fun q : (((ℕ × ℕ) × ℕ) × (List Bool × List Bool)) × ℕ => 2 * q.1.1.1.1 + 2)
      E1 encUnary :=
    ComputableInPolyTime.unary_add.comp
      ((ComputableInPolyTime.unary_mul.comp ((ComputableInPolyTime.const 2).prod hd1)).prod
        (ComputableInPolyTime.const 2))
  have hmG : ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × ℕ) × (List Bool × List Bool) =>
        (List.range p.1.1.2).map fun j =>
          (Op.and, [if j == 0 then p.1.1.1 + 1 else 2 * p.1.1.1 + 2 + j - 1,
            if p.2.1.getD j false then j else p.1.1.1 + 2 + j])) E (encList encG) := by
    refine ComputableInPolyTime.mapWithInput (encIn := E) (encA := encUnary) (encB := encG)
      (f := fun p j => (Op.and, [if j == 0 then p.1.1.1 + 1 else 2 * p.1.1.1 + 2 + j - 1,
        if p.2.1.getD j false then j else p.1.1.1 + 2 + j]))
      (ComputableInPolyTime.range.comp hnP) ?_
    have hw1 : ComputableInPolyTime
        (fun q : (((ℕ × ℕ) × ℕ) × (List Bool × List Bool)) × ℕ =>
          if q.2 == 0 then q.1.1.1.1 + 1 else 2 * q.1.1.1.1 + 2 + q.2 - 1) E1 encUnary :=
      (ComputableInPolyTime.ite (ComputableInPolyTime.beq hs1 (ComputableInPolyTime.const 0))
        (ComputableInPolyTime.unary_add.comp (hd1.prod (ComputableInPolyTime.const 1)))
        (ComputableInPolyTime.unary_sub.comp
          ((ComputableInPolyTime.unary_add.comp (hbM1.prod hs1)).prod
            (ComputableInPolyTime.const 1)))).of_enc_eq fun q => by
        simp only [Function.comp_apply]
    have hw2 : ComputableInPolyTime
        (fun q : (((ℕ × ℕ) × ℕ) × (List Bool × List Bool)) × ℕ =>
          if q.1.2.1.getD q.2 false then q.2 else q.1.1.1.1 + 2 + q.2) E1 encUnary :=
      (ComputableInPolyTime.ite (ComputableInPolyTime.bitsGetDWithInput hz1 hs1 false) hs1
        (ComputableInPolyTime.unary_add.comp
          ((ComputableInPolyTime.unary_add.comp (hd1.prod (ComputableInPolyTime.const 2))).prod
            hs1))).of_enc_eq fun q => by
        simp only [Function.comp_apply]
    exact (ComputableInPolyTime.const (encOut := Boolean.encOp) Op.and).prod (hpairList hw1 hw2)
  have h2pow : ComputableInPolyTime (fun p => 2 * p.1.2 - 1) E encUnary :=
    ComputableInPolyTime.unary_sub.comp
      ((ComputableInPolyTime.unary_mul.comp ((ComputableInPolyTime.const 2).prod hpowK)).prod
        (ComputableInPolyTime.const 1))
  have hiG : ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × ℕ) × (List Bool × List Bool) =>
        let wMatch := if p.1.1.2 == 0 then p.1.1.1 + 1 else 2 * p.1.1.1 + 2 + p.1.1.2 - 1
        let baseInd := 2 * p.1.1.1 + 2 + p.1.1.2
        (List.range (2 * p.1.2 - 1)).map fun t =>
          if t == 0 then (Op.and, [wMatch, wMatch])
          else
            let u := t + 1
            let bitPos := p.1.1.2 + (Nat.log 2 u - 1)
            (Op.and, [baseInd + (u / 2 - 1),
              if u % 2 == 1 then bitPos else p.1.1.1 + 2 + bitPos])) E (encList encG) := by
    refine ComputableInPolyTime.mapWithInput (encIn := E) (encA := encUnary) (encB := encG)
      (f := fun p t =>
        let wMatch := if p.1.1.2 == 0 then p.1.1.1 + 1 else 2 * p.1.1.1 + 2 + p.1.1.2 - 1
        let baseInd := 2 * p.1.1.1 + 2 + p.1.1.2
        if t == 0 then (Op.and, [wMatch, wMatch])
        else
          let u := t + 1
          let bitPos := p.1.1.2 + (Nat.log 2 u - 1)
          (Op.and, [baseInd + (u / 2 - 1),
            if u % 2 == 1 then bitPos else p.1.1.1 + 2 + bitPos]))
      (ComputableInPolyTime.range.comp h2pow) ?_
    have hbI1 : ComputableInPolyTime (fun q => 2 * q.1.1.1.1 + 2 + q.1.1.1.2) E1 encUnary :=
      ComputableInPolyTime.unary_add.comp (hbM1.prod hnP1)
    have hwM1 : ComputableInPolyTime
        (fun q => if q.1.1.1.2 == 0 then q.1.1.1.1 + 1 else 2 * q.1.1.1.1 + 2 + q.1.1.1.2 - 1)
        E1 encUnary :=
      (ComputableInPolyTime.ite (ComputableInPolyTime.beq hnP1 (ComputableInPolyTime.const 0))
        (ComputableInPolyTime.unary_add.comp (hd1.prod (ComputableInPolyTime.const 1)))
        (ComputableInPolyTime.unary_sub.comp (hbI1.prod (ComputableInPolyTime.const 1)))).of_enc_eq
        fun q => by simp only [Function.comp_apply]
    have hu1 : ComputableInPolyTime (fun q => q.2 + 1) E1 encUnary :=
      ComputableInPolyTime.unary_add.comp (hs1.prod (ComputableInPolyTime.const 1))
    have hlog1 : ComputableInPolyTime (fun q => Nat.log 2 (q.2 + 1) - 1) E1 encUnary :=
      ComputableInPolyTime.unary_sub.comp
        ((ComputableInPolyTime.unary_log_two.comp hu1).prod (ComputableInPolyTime.const 1))
    have hbitPos : ComputableInPolyTime (fun q => q.1.1.1.2 + (Nat.log 2 (q.2 + 1) - 1))
        E1 encUnary := ComputableInPolyTime.unary_add.comp (hnP1.prod hlog1)
    have hdiv2 : ComputableInPolyTime (fun q => (q.2 + 1) / 2) E1 encUnary :=
      ComputableInPolyTime.binary_to_unary_bounded (bound := fun q => q.2 + 1)
        (ComputableInPolyTime.binary_div.comp
          ((ComputableInPolyTime.unary_to_binary.comp hu1).prod (ComputableInPolyTime.const 2)))
        hu1 (fun q => Nat.div_le_self _ 2)
    have hmod2 : ComputableInPolyTime (fun q => (q.2 + 1) % 2) E1 encUnary :=
      ComputableInPolyTime.binary_to_unary_bounded (bound := fun q => q.2 + 1)
        (ComputableInPolyTime.binary_mod.comp
          ((ComputableInPolyTime.unary_to_binary.comp hu1).prod (ComputableInPolyTime.const 2)))
        hu1 (fun q => Nat.mod_le _ 2)
    have hpar : ComputableInPolyTime (fun q => 2 * q.1.1.1.1 + 2 + q.1.1.1.2 + ((q.2 + 1) / 2 - 1))
        E1 encUnary :=
      ComputableInPolyTime.unary_add.comp
        (hbI1.prod
          (ComputableInPolyTime.unary_sub.comp (hdiv2.prod (ComputableInPolyTime.const 1))))
    have hbr : ComputableInPolyTime
        (fun q => if (q.2 + 1) % 2 == 1 then q.1.1.1.2 + (Nat.log 2 (q.2 + 1) - 1)
          else q.1.1.1.1 + 2 + (q.1.1.1.2 + (Nat.log 2 (q.2 + 1) - 1))) E1 encUnary :=
      (ComputableInPolyTime.ite (ComputableInPolyTime.beq hmod2 (ComputableInPolyTime.const 1))
        hbitPos
        (ComputableInPolyTime.unary_add.comp
          ((ComputableInPolyTime.unary_add.comp (hd1.prod (ComputableInPolyTime.const 2))).prod
            hbitPos))).of_enc_eq fun q => by simp only [Function.comp_apply]
    have h0 := (ComputableInPolyTime.const (encOut := Boolean.encOp) Op.and).prod
      (hpairList hwM1 hwM1)
    have h1 := (ComputableInPolyTime.const (encOut := Boolean.encOp) Op.and).prod
      (hpairList hpar hbr)
    exact ComputableInPolyTime.ite (ComputableInPolyTime.beq hs1 (ComputableInPolyTime.const 0))
      h0 h1
  have hoG : ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × ℕ) × (List Bool × List Bool) =>
        let baseInd := 2 * p.1.1.1 + 2 + p.1.1.2
        let baseOr := baseInd + (2 * p.1.2 - 1)
        (List.range p.1.2).map fun i =>
          (Op.or, [if i == 0 then p.1.1.1 else baseOr + i - 1,
            if p.2.2.getD i false then baseInd + (p.1.2 - 1) + i else p.1.1.1]))
      E (encList encG) := by
    refine ComputableInPolyTime.mapWithInput (encIn := E) (encA := encUnary) (encB := encG)
      (f := fun p i =>
        let baseInd := 2 * p.1.1.1 + 2 + p.1.1.2
        let baseOr := baseInd + (2 * p.1.2 - 1)
        (Op.or, [if i == 0 then p.1.1.1 else baseOr + i - 1,
          if p.2.2.getD i false then baseInd + (p.1.2 - 1) + i else p.1.1.1]))
      (ComputableInPolyTime.range.comp hpowK) ?_
    have hbI1 : ComputableInPolyTime (fun q => 2 * q.1.1.1.1 + 2 + q.1.1.1.2) E1 encUnary :=
      ComputableInPolyTime.unary_add.comp (hbM1.prod hnP1)
    have hbO1 : ComputableInPolyTime
        (fun q => 2 * q.1.1.1.1 + 2 + q.1.1.1.2 + (2 * q.1.1.2 - 1)) E1 encUnary :=
      ComputableInPolyTime.unary_add.comp (hbI1.prod (h2pow.comp hf1))
    have hprev : ComputableInPolyTime
        (fun q => if q.2 == 0 then q.1.1.1.1
          else 2 * q.1.1.1.1 + 2 + q.1.1.1.2 + (2 * q.1.1.2 - 1) + q.2 - 1) E1 encUnary :=
      (ComputableInPolyTime.ite (ComputableInPolyTime.beq hs1 (ComputableInPolyTime.const 0)) hd1
        (ComputableInPolyTime.unary_sub.comp
          ((ComputableInPolyTime.unary_add.comp (hbO1.prod hs1)).prod
            (ComputableInPolyTime.const 1)))).of_enc_eq fun q => by simp only [Function.comp_apply]
    have hrhs : ComputableInPolyTime
        (fun q => if q.1.2.2.getD q.2 false then
            2 * q.1.1.1.1 + 2 + q.1.1.1.2 + (q.1.1.2 - 1) + q.2 else q.1.1.1.1) E1 encUnary :=
      (ComputableInPolyTime.ite (ComputableInPolyTime.bitsGetDWithInput hcw1 hs1 false)
        (ComputableInPolyTime.unary_add.comp
          ((ComputableInPolyTime.unary_add.comp
            (hbI1.prod (ComputableInPolyTime.unary_sub.comp
              (hpowK1.prod (ComputableInPolyTime.const 1))))).prod hs1))
        hd1).of_enc_eq fun q => by simp only [Function.comp_apply]
    exact (ComputableInPolyTime.const (encOut := Boolean.encOp) Op.or).prod (hpairList hprev hrhs)
  have hallGates := (ComputableInPolyTime.listAppend encG).comp
    (((ComputableInPolyTime.listAppend encG).comp
      (((ComputableInPolyTime.listAppend encG).comp
        (((ComputableInPolyTime.listAppend encG).comp (hcG.prod hnG)).prod hmG)).prod hiG)).prod
      hoG)
  have hbO : ComputableInPolyTime
      (fun p => 2 * p.1.1.1 + 2 + p.1.1.2 + (2 * p.1.2 - 1)) E encUnary :=
    ComputableInPolyTime.unary_add.comp
      ((ComputableInPolyTime.unary_add.comp
        ((ComputableInPolyTime.unary_add.comp
          ((ComputableInPolyTime.unary_mul.comp ((ComputableInPolyTime.const 2).prod hd)).prod
            (ComputableInPolyTime.const 2))).prod hnP)).prod h2pow)
  have houtWire : ComputableInPolyTime
      (fun p => [2 * p.1.1.1 + 2 + p.1.1.2 + (2 * p.1.2 - 1) + p.1.2 - 1]) E
      (encList encNat) :=
    hsingleList (ComputableInPolyTime.unary_sub.comp
      ((ComputableInPolyTime.unary_add.comp (hbO.prod hpowK)).prod (ComputableInPolyTime.const 1)))
  exact (hallGates.prod houtWire).of_enc_eq fun p => by
    simp only [Boolean.encCode, encG, Function.comp_apply, certCircuitCode]

/-! ### 4. Generic suffix-lookup and prefix-matching decision trees (for `prop:cert_dt`) -/

/-- Complete binary lookup decision tree over bits `n, …, n + k - 1`, outputting `cw.getD idx
false` at leaf `idx`. -/
@[expose] def suffixLookupDT (n : ℕ) :
    (k : ℕ) → ℕ → List Bool → DecisionTree (Fin (n + k)) Bool
  | 0, acc, cw => .leaf (cw.getD acc false)
  | k + 1, acc, cw =>
    let lift : Fin (n + k) → Fin (n + (k + 1)) := fun i =>
      if h : i.val < n then ⟨i.val, by omega⟩ else ⟨i.val + 1, by omega⟩
    .node ⟨n, by omega⟩
      ((suffixLookupDT n k (2 * acc) cw).mapQueries lift)
      ((suffixLookupDT n k (2 * acc + 1) cw).mapQueries lift)

theorem eval_suffixLookupDT (n k acc : ℕ) (cw : List Bool) (x : Fin (n + k) → Bool) :
    (suffixLookupDT n k acc cw).eval x =
      cw.getD (acc * 2 ^ k + BitString.binaryValue ((List.ofFn x).drop n)) false := by
  induction k generalizing acc with
  | zero =>
    have hdrop : (List.ofFn x).drop n = [] := by
      rw [List.drop_eq_nil_iff, List.length_ofFn]; omega
    simp [suffixLookupDT, hdrop, BitString.binaryValue]
  | succ k ih =>
    simp only [suffixLookupDT, DecisionTree.eval_node, DecisionTree.eval_mapQueries, ih]
    set lift : Fin (n + k) → Fin (n + (k + 1)) := fun i =>
      if h : i.val < n then ⟨i.val, by omega⟩ else ⟨i.val + 1, by omega⟩
    have hdrop_eq : (List.ofFn x).drop n =
        x ⟨n, by omega⟩ :: (List.ofFn (x ∘ lift)).drop n := by
      apply List.ext_getElem (by simp; omega)
      intro j hj1 hj2
      cases j with
      | zero =>
        simp only [List.getElem_drop, Nat.add_zero, List.getElem_ofFn, List.getElem_cons_zero]
      | succ j =>
        simp only [List.getElem_drop, List.getElem_ofFn, List.getElem_cons_succ,
          Function.comp_apply, lift]
        have hnot : ¬ n + j < n := by omega
        simp only [hnot, ↓reduceDIte]
        exact congrArg x (Fin.ext (by dsimp only; omega))
    have hbin : BitString.binaryValue ((List.ofFn x).drop n) =
        (x ⟨n, by omega⟩).toNat * 2 ^ k +
          BitString.binaryValue ((List.ofFn (x ∘ lift)).drop n) := by
      rw [hdrop_eq]
      have hcons : ∀ (b : Bool) (l : List Bool),
          BitString.binaryValue (b :: l) = b.toNat * 2 ^ l.length + BitString.binaryValue l := by
        intro b l
        induction l using List.reverseRecOn with
        | nil => simp [BitString.binaryValue]
        | append_singleton l a ihl =>
          rw [← List.cons_append, BitString.binaryValue_snoc, BitString.binaryValue_snoc, ihl,
            List.length_append, List.length_singleton, pow_succ]
          ring
      rw [hcons, List.length_drop, List.length_ofFn, Nat.add_sub_cancel_left]
    rw [hbin]
    cases hx : x ⟨n, by omega⟩ <;> simp only [Bool.cond_false, Bool.cond_true, Bool.toNat_false,
      Bool.toNat_true, pow_succ'] <;> congr 1 <;> ring

theorem nodeCount_suffixLookupDT (n k acc : ℕ) (cw : List Bool) :
    (suffixLookupDT n k acc cw).nodeCount = 2 ^ k - 1 := by
  induction k generalizing acc with
  | zero => rfl
  | succ k ih =>
    simp only [suffixLookupDT, DecisionTree.nodeCount_node, DecisionTree.nodeCount_mapQueries, ih,
      pow_succ']
    have hpos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    omega

/-- Prefix-checking decision tree: queries bits `0, …, m - 1`, outputting `false` on any mismatch
against `z` and entering `sub` when all `m` prefix bits match. -/
@[expose] def prefixMatchDT {d : ℕ} (z : List Bool) (sub : DecisionTree (Fin d) Bool) :
    (m : ℕ) → m ≤ d → DecisionTree (Fin d) Bool
  | 0, _ => sub
  | m + 1, hm =>
    let rest := prefixMatchDT z sub m (by omega)
    if z.getD m false then .node ⟨m, by omega⟩ (.leaf false) rest
    else .node ⟨m, by omega⟩ rest (.leaf false)

theorem eval_prefixMatchDT {d : ℕ} (z : List Bool) (sub : DecisionTree (Fin d) Bool)
    (m : ℕ) (hm : m ≤ d) (x : Fin d → Bool) :
    (prefixMatchDT z sub m hm).eval x =
      if ∀ j : Fin m, x ⟨j.val, by omega⟩ = z.getD j.val false then sub.eval x else false := by
  induction m with
  | zero => simp [prefixMatchDT]
  | succ m ih =>
    simp only [prefixMatchDT]
    have hsplit : (∀ j : Fin (m + 1), x ⟨j.val, by omega⟩ = z.getD j.val false) ↔
        ((∀ j : Fin m, x ⟨j.val, by omega⟩ = z.getD j.val false) ∧
          x ⟨m, by omega⟩ = z.getD m false) := by
      constructor
      · intro h
        exact ⟨fun j => h ⟨j.val, by omega⟩, h ⟨m, Nat.lt_succ_self m⟩⟩
      · rintro ⟨h1, h2⟩ j
        rcases Nat.lt_succ_iff_lt_or_eq.mp j.isLt with hlt | heq
        · exact h1 ⟨j.val, hlt⟩
        · simp only [heq]; exact h2
    cases hz : z.getD m false
    · cases hx : x ⟨m, by omega⟩
      · simp only [Bool.false_eq_true, ↓reduceIte, DecisionTree.eval_node, hx, Bool.cond_false,
          ih, hsplit, hz, and_true]
      · simp only [Bool.false_eq_true, ↓reduceIte, DecisionTree.eval_node, DecisionTree.eval_leaf,
          hx, Bool.cond_true, hsplit, hz, Bool.true_eq_false, and_false]
    · cases hx : x ⟨m, by omega⟩
      · simp only [↓reduceIte, DecisionTree.eval_node, DecisionTree.eval_leaf, hx, Bool.cond_false,
          hsplit, hz, Bool.false_eq_true, and_false]
      · simp only [↓reduceIte, DecisionTree.eval_node, hx, Bool.cond_true, ih, hsplit, hz,
          and_true]

theorem nodeCount_prefixMatchDT {d : ℕ} (z : List Bool) (sub : DecisionTree (Fin d) Bool)
    (m : ℕ) (hm : m ≤ d) :
    (prefixMatchDT z sub m hm).nodeCount = m + sub.nodeCount := by
  induction m with
  | zero => simp [prefixMatchDT]
  | succ m ih =>
    simp only [prefixMatchDT]
    split_ifs <;> simp only [DecisionTree.nodeCount_node, DecisionTree.nodeCount_leaf, ih] <;> omega

end Papers.arxiv_2507_13222

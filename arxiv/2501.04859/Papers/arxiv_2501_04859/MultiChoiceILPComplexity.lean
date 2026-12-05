/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lars Rohwedder, "ETH-Tight FPT Algorithm
   for Makespan Minimization on Uniform Machines", arXiv:2501.04859,
   https://arxiv.org/abs/2501.04859. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2501_04859/README.md.
-/

public import Papers.arxiv_2501_04859.Defs
public import Papers.arxiv_2501_04859.MultiChoiceILP
public import Papers.arxiv_2501_04859.MultiChoiceILPSlack
public import Papers.arxiv_2501_04859.MultiChoiceILPDP
public import Papers.arxiv_2501_04859.MultiChoiceILPPoly
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.TwoPow
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Multi-Tape Turing Machine Complexity of Multi-Choice ILP (`thm:ilp`, `cor:ilp2`)

This module proves genuine multi-tape Turing machine running-time and space bounds (via
`Turing.MultiTapeTM.ComputableInPolyTime.exists_computableInO_pad`) for:
1. **Theorem `thm:ilp` (`main.tex:190-196`)**: `solveRawMCILP` solves equality Multi-Choice ILP
   optimally in time and space `C * (d * Δ * |P| + 2) ^ (D * d) * (t + |enc(I)| + 1) ^ D`.
2. **Corollary `cor:ilp2` (`main.tex:484-512`)**: `solveRawMCILPLe` solves inequality
   Multi-Choice ILP optimally in time and space
   `C * (d * (Δ + 1) * (|P| + 1) + 2) ^ (D * d) * (t + |enc(I)| + 1) ^ D`.

## Main definitions

* `Papers.arxiv_2501_04859.mcilpPadExp`, `Papers.arxiv_2501_04859.solveRawMCILP`:
  unpadded equality Multi-Choice ILP solver (`thm:ilp`).
* `Papers.arxiv_2501_04859.mcilpLePadExp`, `Papers.arxiv_2501_04859.solveRawMCILPLe`:
  unpadded inequality Multi-Choice ILP solver (`cor:ilp2`).

## Main results

* `Papers.arxiv_2501_04859.computableInPolyTime_rawReduceLeToEq`: polynomial-time certificate for
  the slack reduction (`main.tex:499-512`).
* `Papers.arxiv_2501_04859.theorem_multichoice_ilp_complexity`: **Theorem `thm:ilp`**.
* `Papers.arxiv_2501_04859.corollary_multichoice_ilp_le_complexity`: **Corollary `cor:ilp2`**.
-/

public section

namespace Papers.arxiv_2501_04859

open Turing.MultiTapeTM
open Turing.MultiTapeTM.ComputableInPolyTime

/-! ### 1. Padding Exponent and Theorem `thm:ilp` (`main.tex:190-196`) -/

/-- Padding exponent `ν(raw) = d * size(8 d Δ |P| + 1) + size(t + 1)` for `solveRawMCILP`. -/
@[expose]
def mcilpPadExp (raw : RawMCILP) : ℕ :=
  let d := raw.2.1.1.length
  let Δ := raw.1.2
  let numParts := raw.2.2.2.2.length
  let W := 8 * d * Δ * numParts + 1
  let t := raw.2.2.2.2.sum
  d * W.size + (t + 1).size

/-- **Unpadded Multi-Choice ILP Solver (`thm:ilp`, `main.tex:190-196`)**:
instantiates `solveRawMCILPPad` with padding `2 ^ mcilpPadExp raw`. -/
@[expose]
def solveRawMCILP (raw : RawMCILP) : Option (List ℕ) :=
  solveRawMCILPPad raw (2 ^ mcilpPadExp raw)

/-- `mcilpPadExp` is polynomial-time into unary. -/
theorem computableInPolyTime_mcilpPadExp :
    ComputableInPolyTime mcilpPadExp encRawMCILP encUnary := by
  have hb : ComputableInPolyTime (fun r : RawMCILP => r.2.1.1) encRawMCILP (encList encIntBin) :=
    (fst _ _).comp ((fst _ _).comp (snd _ _))
  have hdU : ComputableInPolyTime (fun r : RawMCILP => r.2.1.1.length) encRawMCILP encUnary :=
    (length_list encIntBin).comp hb
  have hdB := unary_to_binary.comp hdU
  have hΔ : ComputableInPolyTime (fun r : RawMCILP => r.1.2) encRawMCILP encNat :=
    (snd encNat encNat).comp (fst _ _)
  have htargets : ComputableInPolyTime (fun r : RawMCILP => r.2.2.2.2) encRawMCILP
      (encList encNat) :=
    (snd _ _).comp ((snd _ _).comp ((snd _ _).comp (snd _ _)))
  have hPB := unary_to_binary.comp ((length_list encNat).comp htargets)
  have hW := binary_add' (binary_mul' (binary_mul' (binary_mul' (const 8) hdB) hΔ) hPB) (const 1)
  have ht := binary_sum.comp htargets
  exact unary_add' (unary_mul' hdU (binary_size.comp hW))
    (binary_size.comp (binary_add' ht (const 1)))

private theorem two_pow_size_le_two_mul {n : ℕ} (hn : 0 < n) : 2 ^ n.size ≤ 2 * n := by
  have hpos : 0 < n.size := Nat.size_pos.mpr hn
  have hlo : 2 ^ (n.size - 1) ≤ n := Nat.pow_le_of_le_log (Nat.ne_of_gt hn)
    (by rw [Nat.size_eq_log_two_add_one (Nat.ne_of_gt hn)]; omega)
  have heq : 2 ^ n.size = 2 * 2 ^ (n.size - 1) := by
    have : n.size = (n.size - 1) + 1 := by omega
    conv_lhs => rw [this, pow_succ']
  omega

private theorem le_two_pow_size (n : ℕ) : n ≤ 2 ^ n.size :=
  Nat.le_of_lt (Nat.lt_size_self n)

/-- **Theorem `thm:ilp` (`main.tex:190-196`)**:
Multi-Choice Integer Programming (`max cᵀ x` s.t. `Ax = b`, `∑_{i ∈ S} x_i = t_S`, `x ∈ ℕ^n`)
is solved optimally by `solveRawMCILP` on a multi-tape Turing machine in time and space
`O((d * Δ * |P| + 2)^{O(d)} * (t + |enc(I)| + 1)^{O(1)})`. -/
theorem theorem_multichoice_ilp_complexity :
    (∃ C D : ℕ,
      ComputableInO solveRawMCILP encRawMCILP (encOption (encList encNat))
        (fun raw =>
          C * (raw.2.1.1.length * raw.1.2 * raw.2.2.2.2.length + 2) ^ (D * raw.2.1.1.length) *
            (raw.2.2.2.2.sum + (encRawMCILP raw).length + 1) ^ D)
        (fun raw =>
          C * (raw.2.1.1.length * raw.1.2 * raw.2.2.2.2.length + 2) ^ (D * raw.2.1.1.length) *
            (raw.2.2.2.2.sum + (encRawMCILP raw).length + 1) ^ D)) ∧
    (∀ I : MultiChoiceILP,
      match solveRawMCILP I.toRaw with
      | some l => l.length = I.n ∧ I.IsOptimalEq (fun j => l.getD j.val 0)
      | none => ∀ x : Fin I.n → ℕ, ¬ I.IsFeasibleEq x) := by
  constructor
  · obtain ⟨C, D, hO⟩ :=
      computableInPolyTime_solveRawMCILPPad.exists_computableInO_pad
        computableInPolyTime_mcilpPadExp
    refine ⟨C * 2 ^ D, 5 * D, hO.mono_le (fun raw => ?_) (fun raw => ?_)⟩
    all_goals
      set d := raw.2.1.1.length
      set Δ := raw.1.2
      set P := raw.2.2.2.2.length
      set W := 8 * d * Δ * P + 1
      set t := raw.2.2.2.2.sum
      set L := (encRawMCILP raw).length
      have h2W : 2 ^ W.size ≤ 2 * W := two_pow_size_le_two_mul (by omega)
      have h2t : 2 ^ (t + 1).size ≤ 2 * (t + 1) := two_pow_size_le_two_mul (Nat.succ_pos t)
      have hW_base : 2 * W ≤ (d * Δ * P + 2) ^ 5 := by
        have h1 : 2 * W = 16 * (d * Δ * P) + 2 := by dsimp [W]; ring
        have h3 : (d * Δ * P + 2) ^ 4 ≥ 16 :=
          (by decide : 16 ≤ 2 ^ 4).trans (Nat.pow_le_pow_left (by omega) 4)
        have h4 : (d * Δ * P + 2) ^ 5 = (d * Δ * P + 2) ^ 4 * (d * Δ * P + 2) := by ring
        nlinarith
      have hpow1 : 2 ^ (D * (d * W.size)) ≤ (d * Δ * P + 2) ^ (5 * D * d) := by
        have heq : D * (d * W.size) = W.size * (D * d) := by ring
        rw [heq, pow_mul]
        calc (2 ^ W.size) ^ (D * d)
            ≤ (2 * W) ^ (D * d) := Nat.pow_le_pow_left h2W _
          _ ≤ ((d * Δ * P + 2) ^ 5) ^ (D * d) := Nat.pow_le_pow_left hW_base _
          _ = (d * Δ * P + 2) ^ (5 * D * d) := by rw [← pow_mul]; ring_nf
      have hpow2 : 2 ^ (D * (t + 1).size) ≤ 2 ^ D * (t + L + 1) ^ D := by
        have heq : D * (t + 1).size = (t + 1).size * D := by ring
        rw [heq, pow_mul]
        calc (2 ^ (t + 1).size) ^ D
            ≤ (2 * (t + 1)) ^ D := Nat.pow_le_pow_left h2t _
          _ = 2 ^ D * (t + 1) ^ D := Nat.mul_pow _ _ _
          _ ≤ 2 ^ D * (t + L + 1) ^ D :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) D)
      have hpowL : (L + 1) ^ D ≤ (t + L + 1) ^ D := Nat.pow_le_pow_left (by omega) D
      have hpowT2 : (t + L + 1) ^ D * (t + L + 1) ^ D ≤ (t + L + 1) ^ (5 * D) := by
        rw [← pow_add]
        exact Nat.pow_le_pow_right (by omega) (by omega)
      have hnu : 2 ^ (D * mcilpPadExp raw) = 2 ^ (D * (d * W.size)) * 2 ^ (D * (t + 1).size) := by
        unfold mcilpPadExp
        rw [Nat.mul_add, pow_add]
      rw [hnu]
      calc C * (2 ^ (D * (d * W.size)) * 2 ^ (D * (t + 1).size)) * (L + 1) ^ D
          ≤ C * ((d * Δ * P + 2) ^ (5 * D * d) * (2 ^ D * (t + L + 1) ^ D)) *
              (t + L + 1) ^ D :=
            Nat.mul_le_mul (Nat.mul_le_mul_left C (Nat.mul_le_mul hpow1 hpow2)) hpowL
        _ = C * 2 ^ D * (d * Δ * P + 2) ^ (5 * D * d) *
              ((t + L + 1) ^ D * (t + L + 1) ^ D) := by ring
        _ ≤ C * 2 ^ D * (d * Δ * P + 2) ^ (5 * D * d) * (t + L + 1) ^ (5 * D) :=
            Nat.mul_le_mul_left _ hpowT2
  · intro I
    unfold solveRawMCILP
    have hpad_eq : mcilpPadExp I.toRaw =
        I.d * (8 * I.d * I.Δ * I.numParts + 1).size + (I.totalTarget + 1).size := by
      rw [I.toRaw_eq, I.totalTarget_eq]
      unfold mcilpPadExp
      simp [List.sum_ofFn]
    have hW_le : (8 * I.d * I.Δ * I.numParts + 1) ^ I.d ≤ 2 ^ mcilpPadExp I.toRaw := by
      rw [hpad_eq, pow_add, mul_comm I.d _, pow_mul]
      have h1 : (8 * I.d * I.Δ * I.numParts + 1) ^ I.d ≤
          (2 ^ (8 * I.d * I.Δ * I.numParts + 1).size) ^ I.d :=
        Nat.pow_le_pow_left (le_two_pow_size _) I.d
      exact h1.trans (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))
    have hT_le : I.totalTarget ≤ 2 ^ mcilpPadExp I.toRaw := by
      rw [hpad_eq, pow_add]
      have h1 : I.totalTarget ≤ 2 ^ (I.totalTarget + 1).size :=
        (Nat.le_succ _).trans (le_two_pow_size _)
      exact h1.trans (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _))
    exact solveRawMCILPPad_spec I hW_le hT_le

/-! ### 2. Polynomial-Time Slack Reduction and Corollary `cor:ilp2` (`main.tex:484-512`) -/

/-- `rawReduceLeToEq` is computable in polynomial time on `encRawMCILP`. -/
theorem computableInPolyTime_rawReduceLeToEq :
    ComputableInPolyTime rawReduceLeToEq encRawMCILP encRawMCILP := by
  have hΔ : ComputableInPolyTime (fun r : RawMCILP => r.1.2) encRawMCILP encNat :=
    (snd encNat encNat).comp (fst _ _)
  have hb : ComputableInPolyTime (fun r : RawMCILP => r.2.1.1) encRawMCILP (encList encIntBin) :=
    (fst _ _).comp ((fst _ _).comp (snd _ _))
  have hcols : ComputableInPolyTime (fun r : RawMCILP => r.2.1.2) encRawMCILP
      (encList (encList encIntBin)) :=
    (snd _ _).comp ((fst _ _).comp (snd _ _))
  have hc : ComputableInPolyTime (fun r : RawMCILP => r.2.2.1) encRawMCILP (encList encIntBin) :=
    (fst _ _).comp ((snd _ _).comp (snd _ _))
  have hpart : ComputableInPolyTime (fun r : RawMCILP => r.2.2.2.1) encRawMCILP (encList encNat) :=
    (fst _ _).comp ((snd _ _).comp ((snd _ _).comp (snd _ _)))
  have htargets : ComputableInPolyTime (fun r : RawMCILP => r.2.2.2.2) encRawMCILP
      (encList encNat) :=
    (snd _ _).comp ((snd _ _).comp ((snd _ _).comp (snd _ _)))
  have hdU := (length_list encIntBin).comp hb
  have hPB := unary_to_binary.comp ((length_list encNat).comp htargets)
  have ht := binary_sum.comp htargets
  have hΔ' : ComputableInPolyTime (fun r : RawMCILP => max r.1.2 1) encRawMCILP encNat := by
    have h := (binary_le' hΔ (const 1)).ite' (const 1) hΔ
    refine h.of_enc_eq fun r => congrArg encNat ?_
    by_cases hle : r.1.2 ≤ 1
    · simp [hle]
    · simp [hle, Nat.max_eq_left (Nat.le_of_not_le hle)]
  have hslack := binary_mul' (binary_mul' (const 2) ht) hΔ'
  have hthresh : ComputableInPolyTime (fun r : RawMCILP => (r.1.2 * r.2.2.2.2.sum : ℤ))
      encRawMCILP encIntBin := intBin_mul' (intBin_natCast.comp hΔ) (intBin_natCast.comp ht)
  have hkept : ComputableInPolyTime
      (fun r : RawMCILP =>
        (List.range r.2.1.1.length).filter fun i =>
          decide (r.2.1.1.getD i 0 < (r.1.2 * r.2.2.2.2.sum : ℤ)))
      encRawMCILP (encList encUnary) :=
    filterWithInput (range.comp hdU)
      (intBin_lt'
        (listGetDWithInput (hb.comp (fst encRawMCILP encUnary)) (snd encRawMCILP encUnary) 0)
        (hthresh.comp (fst encRawMCILP encUnary)))
  have hd'U := (length_list encUnary).comp hkept
  have hd'B := unary_to_binary.comp hd'U
  have hb' : ComputableInPolyTime
      (fun r : RawMCILP =>
        ((List.range r.2.1.1.length).filter fun i =>
          decide (r.2.1.1.getD i 0 < (r.1.2 * r.2.2.2.2.sum : ℤ))).map fun i => r.2.1.1.getD i 0)
      encRawMCILP (encList encIntBin) :=
    mapWithInput hkept
      (listGetDWithInput (hb.comp (fst encRawMCILP encUnary)) (snd encRawMCILP encUnary) 0)
  have horigCols : ComputableInPolyTime
      (fun r : RawMCILP =>
        r.2.1.2.map fun col =>
          ((List.range r.2.1.1.length).filter fun i =>
            decide (r.2.1.1.getD i 0 < (r.1.2 * r.2.2.2.2.sum : ℤ))).map fun i => col.getD i 0)
      encRawMCILP (encList (encList encIntBin)) :=
    mapWithInput hcols
      (mapWithInput (hkept.comp (fst encRawMCILP (encList encIntBin)))
        (listGetDWithInput
          ((snd encRawMCILP (encList encIntBin)).comp
            (fst (encPair encRawMCILP (encList encIntBin)) encUnary))
          (snd (encPair encRawMCILP (encList encIntBin)) encUnary) 0))
  have hslackCols : ComputableInPolyTime
      (fun r : RawMCILP =>
        let d' := ((List.range r.2.1.1.length).filter fun i =>
          decide (r.2.1.1.getD i 0 < (r.1.2 * r.2.2.2.2.sum : ℤ))).length
        (List.range d').flatMap fun r' =>
          [(List.range d').map fun i => if i == r' then (1 : ℤ) else 0,
           List.replicate d' (0 : ℤ)])
      encRawMCILP (encList (encList encIntBin)) := by
    let encRU := encPair encRawMCILP encUnary
    have heUnit : ComputableInPolyTime
        (fun pr : RawMCILP × ℕ =>
          (List.range ((List.range pr.1.2.1.1.length).filter fun i =>
              decide (pr.1.2.1.1.getD i 0 < (pr.1.1.2 * pr.1.2.2.2.2.sum : ℤ))).length).map
            fun i => if i == pr.2 then (1 : ℤ) else 0)
        encRU (encList encIntBin) :=
      mapWithInput (range.comp (hd'U.comp (fst encRawMCILP encUnary)))
        ((unary_beq (snd encRU encUnary)
          ((snd encRawMCILP encUnary).comp (fst encRU encUnary))).ite' (const 1) (const 0))
    have hzero : ComputableInPolyTime
        (fun pr : RawMCILP × ℕ =>
          List.replicate ((List.range pr.1.2.1.1.length).filter fun i =>
            decide (pr.1.2.1.1.getD i 0 < (pr.1.1.2 * pr.1.2.2.2.2.sum : ℤ))).length (0 : ℤ))
        encRU (encList encIntBin) :=
      replicate (hd'U.comp (fst encRawMCILP encUnary)) (const 0)
    have hnil : ComputableInPolyTime (fun _ : RawMCILP × ℕ => ([] : List (List ℤ)))
        encRU (encList (encList encIntBin)) := const []
    have hpairL : ComputableInPolyTime
        (fun pr : RawMCILP × ℕ =>
          [(List.range ((List.range pr.1.2.1.1.length).filter fun i =>
              decide (pr.1.2.1.1.getD i 0 < (pr.1.1.2 * pr.1.2.2.2.2.sum : ℤ))).length).map
            fun i => if i == pr.2 then (1 : ℤ) else 0,
           List.replicate ((List.range pr.1.2.1.1.length).filter fun i =>
            decide (pr.1.2.1.1.getD i 0 < (pr.1.1.2 * pr.1.2.2.2.2.sum : ℤ))).length (0 : ℤ)])
        encRU (encList (encList encIntBin)) :=
      ((cons (encList encIntBin)).comp
        (heUnit.prod ((cons (encList encIntBin)).comp (hzero.prod hnil)))).of_enc_eq fun _ => rfl
    exact flatMapWithInput (range.comp hd'U) hpairL
  have hcols' := (listAppend (encList encIntBin)).comp (horigCols.prod hslackCols)
  have hc' := (listAppend encIntBin).comp
    (hc.prod (replicate (unary_mul' (const 2) hd'U) (const 0)))
  have hpartSlack : ComputableInPolyTime
      (fun r : RawMCILP =>
        (List.range ((List.range r.2.1.1.length).filter fun i =>
            decide (r.2.1.1.getD i 0 < (r.1.2 * r.2.2.2.2.sum : ℤ))).length).flatMap
          fun r' => [r.2.2.2.2.length + r', r.2.2.2.2.length + r'])
      encRawMCILP (encList encNat) := by
    have hv := binary_add' (hPB.comp (fst encRawMCILP encUnary))
      (unary_to_binary.comp (snd encRawMCILP encUnary))
    have hnilN : ComputableInPolyTime (fun _ : RawMCILP × ℕ => ([] : List ℕ))
        (encPair encRawMCILP encUnary) (encList encNat) := const []
    have htwo := ((cons encNat).comp
      (hv.prod ((cons encNat).comp (hv.prod hnilN)))).of_enc_eq fun _ => rfl
    exact flatMapWithInput (range.comp hd'U) htwo
  have hpart' := (listAppend encNat).comp (hpart.prod hpartSlack)
  have htargets' := (listAppend encNat).comp (htargets.prod (replicate hd'U hslack))
  exact ((hd'B.prod hΔ').prod ((hb'.prod hcols').prod (hc'.prod (hpart'.prod htargets')))).of_enc_eq
    fun _ => rfl

/-- Padding exponent for the inequality Multi-Choice ILP solver (`cor:ilp2`). -/
@[expose]
def mcilpLePadExp (raw : RawMCILP) : ℕ :=
  mcilpPadExp (rawReduceLeToEq raw)

/-- **Unpadded Inequality Multi-Choice ILP Solver (`cor:ilp2`, `main.tex:484-512`)**. -/
@[expose]
def solveRawMCILPLe (raw : RawMCILP) : Option (List ℕ) :=
  solveRawMCILPLePad raw (2 ^ mcilpLePadExp raw)

/-- `solveRawMCILPLePad` is computable in polynomial time in `(raw, pad)` with `pad` in unary. -/
theorem computableInPolyTime_solveRawMCILPLePad :
    ComputableInPolyTime (fun p : RawMCILP × ℕ => solveRawMCILPLePad p.1 p.2)
      (encPair encRawMCILP encUnary) (encOption (encList encNat)) := by
  let encIn := encPair encRawMCILP encUnary
  have hinner := computableInPolyTime_solveRawMCILPPad.comp
    ((computableInPolyTime_rawReduceLeToEq.comp (fst encRawMCILP encUnary)).prod
      (snd encRawMCILP encUnary))
  have hcols : ComputableInPolyTime (fun p : RawMCILP × ℕ => p.1.2.1.2) encIn
      (encList (encList encIntBin)) :=
    (snd _ _).comp ((fst _ _).comp ((snd _ _).comp (fst encRawMCILP encUnary)))
  have hn : ComputableInPolyTime (fun p : RawMCILP × ℕ => p.1.2.1.2.length) encIn encUnary :=
    (length_list (encList encIntBin)).comp hcols
  have htake_fn : ComputableInPolyTime
      (fun q : (RawMCILP × ℕ) × List ℕ => q.2.take q.1.1.2.1.2.length)
      (encPair encIn (encList encNat)) (encList encNat) :=
    listTakeWithInput (snd encIn (encList encNat)) (hn.comp (fst encIn (encList encNat)))
  have htake := optionMapWithInput (f := fun p y => y.take p.1.2.1.2.length) hinner htake_fn
  exact htake.of_enc_eq fun p => congrArg (encOption (encList encNat)) (by
    rw [solveRawMCILPLePad_eq_map]; rfl)

/-- **Corollary `cor:ilp2` (`main.tex:484-512`)**:
Inequality Multi-Choice Integer Programming (`max cᵀ x` s.t. `Ax ≤ b`, `∑_{i ∈ S} x_i = t_S`,
`x ∈ ℕ^n`) is solved optimally by `solveRawMCILPLe` on a multi-tape Turing machine in time and
space `O((d * (Δ + 1) * (|P| + 1) + 2)^{O(d)} * (t + |enc(I)| + 1)^{O(1)})`. -/
theorem corollary_multichoice_ilp_le_complexity :
    (∃ C D : ℕ,
      ComputableInO solveRawMCILPLe encRawMCILP (encOption (encList encNat))
        (fun raw =>
          C * (raw.2.1.1.length * (raw.1.2 + 1) * (raw.2.2.2.2.length + 1) + 2) ^
              (D * raw.2.1.1.length) *
            (raw.2.2.2.2.sum + (encRawMCILP raw).length + 1) ^ D)
        (fun raw =>
          C * (raw.2.1.1.length * (raw.1.2 + 1) * (raw.2.2.2.2.length + 1) + 2) ^
              (D * raw.2.1.1.length) *
            (raw.2.2.2.2.sum + (encRawMCILP raw).length + 1) ^ D)) ∧
    (∀ I : MultiChoiceILP,
      match solveRawMCILPLe I.toRaw with
      | some l => l.length = I.n ∧ I.IsOptimalLe (fun j => l.getD j.val 0)
      | none => ∀ x : Fin I.n → ℕ, ¬ I.IsFeasibleLe x) := by
  constructor
  · have hnu_poly : ComputableInPolyTime mcilpLePadExp encRawMCILP encUnary :=
      computableInPolyTime_mcilpPadExp.comp computableInPolyTime_rawReduceLeToEq
    obtain ⟨C, D, hO⟩ := computableInPolyTime_solveRawMCILPLePad.exists_computableInO_pad hnu_poly
    have hbound : ∀ raw : RawMCILP,
        C * 2 ^ (D * mcilpLePadExp raw) * ((encRawMCILP raw).length + 1) ^ D ≤
          C * 8 ^ D *
              (raw.2.1.1.length * (raw.1.2 + 1) * (raw.2.2.2.2.length + 1) + 2) ^
                (9 * D * raw.2.1.1.length) *
            (raw.2.2.2.2.sum + (encRawMCILP raw).length + 1) ^ (9 * D) := by
      intro raw
      set d := raw.2.1.1.length
      set Δ := raw.1.2
      set P := raw.2.2.2.2.length
      set t := raw.2.2.2.2.sum
      set L := (encRawMCILP raw).length
      set r' := rawReduceLeToEq raw
      set d' := r'.2.1.1.length
      set Δ' := r'.1.2
      set P' := r'.2.2.2.2.length
      set t' := r'.2.2.2.2.sum
      set W' := 8 * d' * Δ' * P' + 1
      obtain ⟨hd'_le, hΔ'_le, hP'_le, ht'_le⟩ := rawReduceLeToEq_bounds raw
      change d' ≤ d at hd'_le
      change Δ' ≤ Δ + 1 at hΔ'_le
      change P' ≤ P + d at hP'_le
      change t' ≤ t + 2 * d * t * (Δ + 1) at ht'_le
      set B := d * (Δ + 1) * (P + 1) + 2
      have hnu : 2 ^ (D * mcilpLePadExp raw) =
          2 ^ (D * (d' * W'.size)) * 2 ^ (D * (t' + 1).size) := by
        unfold mcilpLePadExp mcilpPadExp
        rw [Nat.mul_add, pow_add]
      rw [hnu]
      have hpowL : (L + 1) ^ D ≤ (t + L + 1) ^ D := Nat.pow_le_pow_left (by omega) D
      rcases Nat.eq_zero_or_pos d with hd0 | hdpos
      · have hd'0 : d' = 0 := by omega
        have ht'0 : t' ≤ t := by rw [hd0] at ht'_le; simpa using ht'_le
        have h2t' : 2 ^ (t' + 1).size ≤ 2 * (t + 1) :=
          (two_pow_size_le_two_mul (Nat.succ_pos t')).trans (by omega)
        have hpow2 : 2 ^ (D * (t' + 1).size) ≤ 8 ^ D * (t + L + 1) ^ D := by
          have heq : D * (t' + 1).size = (t' + 1).size * D := by ring
          rw [heq, pow_mul]
          calc (2 ^ (t' + 1).size) ^ D
              ≤ (2 * (t + 1)) ^ D := Nat.pow_le_pow_left h2t' _
            _ ≤ (8 * (t + L + 1)) ^ D := Nat.pow_le_pow_left (by omega) _
            _ = 8 ^ D * (t + L + 1) ^ D := Nat.mul_pow _ _ _
        have hpowT : (t + L + 1) ^ D * (t + L + 1) ^ D ≤ (t + L + 1) ^ (9 * D) := by
          rw [← pow_add]; exact Nat.pow_le_pow_right (by omega) (by omega)
        simp only [hd'0, hd0, zero_mul, mul_zero, pow_zero, one_mul, mul_one]
        calc C * 2 ^ (D * (t' + 1).size) * (L + 1) ^ D
            ≤ C * (8 ^ D * (t + L + 1) ^ D) * (t + L + 1) ^ D :=
              Nat.mul_le_mul (Nat.mul_le_mul_left C hpow2) hpowL
          _ = C * 8 ^ D * ((t + L + 1) ^ D * (t + L + 1) ^ D) := by ring
          _ ≤ C * 8 ^ D * (t + L + 1) ^ (9 * D) := Nat.mul_le_mul_left _ hpowT
      · have h2W' : 2 ^ W'.size ≤ 2 * W' := two_pow_size_le_two_mul (by omega)
        have hBge2 : 2 ≤ B := by dsimp [B]; omega
        have h2W'_le : 2 * W' ≤ B ^ 7 := by
          have h1 : d' * Δ' ≤ B := by
            have hle1 : d' * Δ' ≤ d * (Δ + 1) := Nat.mul_le_mul hd'_le hΔ'_le
            have hle2 : d * (Δ + 1) ≤ d * (Δ + 1) * (P + 1) :=
              Nat.le_mul_of_pos_right _ (Nat.succ_pos P)
            omega
          have h2 : P' ≤ B := by
            have h1d : d ≤ d * (Δ + 1) := Nat.le_mul_of_pos_right d (Nat.succ_pos Δ)
            have h1p : 1 ≤ d * (Δ + 1) := hdpos.trans_le h1d
            have hPd : P + d ≤ d * (Δ + 1) * (P + 1) := by nlinarith
            omega
          have hprod : d' * Δ' * P' ≤ B * B := Nat.mul_le_mul h1 h2
          have hB5 : 32 ≤ B ^ 5 :=
            (by decide : 32 ≤ 2 ^ 5).trans (Nat.pow_le_pow_left hBge2 5)
          have hB2 : 4 ≤ B * B := Nat.mul_le_mul hBge2 hBge2
          have hpow7 : B ^ 7 = B ^ 5 * (B * B) := by ring
          have h16 : 16 * (d' * Δ' * P') ≤ 16 * (B * B) := Nat.mul_le_mul_left 16 hprod
          have hW'eq : 2 * W' = 16 * (d' * Δ' * P') + 2 := by dsimp [W']; ring
          nlinarith
        have hpow1 : 2 ^ (D * (d' * W'.size)) ≤ B ^ (7 * D * d) := by
          have heq : D * (d' * W'.size) = W'.size * (D * d') := by ring
          rw [heq, pow_mul]
          calc (2 ^ W'.size) ^ (D * d')
              ≤ (2 * W') ^ (D * d') := Nat.pow_le_pow_left h2W' _
            _ ≤ (B ^ 7) ^ (D * d') := Nat.pow_le_pow_left h2W'_le _
            _ = B ^ (7 * D * d') := by rw [← pow_mul]; ring_nf
            _ ≤ B ^ (7 * D * d) := Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left _ hd'_le)
        have h2t' : 2 ^ (t' + 1).size ≤ 2 * (t' + 1) := two_pow_size_le_two_mul (Nat.succ_pos t')
        have ht'_bound : 2 * (t' + 1) ≤ 8 * (d * (Δ + 1) + 1) * (t + L + 1) := by
          set x := d * (Δ + 1)
          have h1 : t' + 1 ≤ (2 * x + 1) * (t + 1) := by
            have : 2 * d * t * (Δ + 1) = 2 * x * t := by dsimp [x]; ring
            nlinarith
          have h2 : 2 * (2 * x + 1) ≤ 8 * (x + 1) := by omega
          nlinarith
        have hfacB : d * (Δ + 1) + 1 ≤ B := by
          have : d * (Δ + 1) ≤ d * (Δ + 1) * (P + 1) :=
            Nat.le_mul_of_pos_right _ (Nat.succ_pos P)
          omega
        have hpow2 : 2 ^ (D * (t' + 1).size) ≤ 8 ^ D * B ^ D * (t + L + 1) ^ D := by
          have heq : D * (t' + 1).size = (t' + 1).size * D := by ring
          rw [heq, pow_mul]
          calc (2 ^ (t' + 1).size) ^ D
              ≤ (2 * (t' + 1)) ^ D := Nat.pow_le_pow_left h2t' _
            _ ≤ (8 * (d * (Δ + 1) + 1) * (t + L + 1)) ^ D := Nat.pow_le_pow_left ht'_bound _
            _ ≤ (8 * B * (t + L + 1)) ^ D :=
              Nat.pow_le_pow_left (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 8 hfacB)) _
            _ = 8 ^ D * B ^ D * (t + L + 1) ^ D := by rw [Nat.mul_pow, Nat.mul_pow]
        have hpowB : B ^ (7 * D * d) * B ^ D ≤ B ^ (9 * D * d) := by
          rw [← pow_add]
          exact Nat.pow_le_pow_right (by omega) (by nlinarith)
        have hpowT : (t + L + 1) ^ D * (t + L + 1) ^ D ≤ (t + L + 1) ^ (9 * D) := by
          rw [← pow_add]
          exact Nat.pow_le_pow_right (by omega) (by omega)
        calc C * (2 ^ (D * (d' * W'.size)) * 2 ^ (D * (t' + 1).size)) * (L + 1) ^ D
            ≤ C * (B ^ (7 * D * d) * (8 ^ D * B ^ D * (t + L + 1) ^ D)) * (t + L + 1) ^ D :=
              Nat.mul_le_mul (Nat.mul_le_mul_left C (Nat.mul_le_mul hpow1 hpow2)) hpowL
          _ = C * 8 ^ D * (B ^ (7 * D * d) * B ^ D) * ((t + L + 1) ^ D * (t + L + 1) ^ D) := by ring
          _ ≤ C * 8 ^ D * B ^ (9 * D * d) * (t + L + 1) ^ (9 * D) :=
              Nat.mul_le_mul (Nat.mul_le_mul_left _ hpowB) hpowT
    exact ⟨C * 8 ^ D, 9 * D, hO.mono_le hbound hbound⟩
  · intro I
    unfold solveRawMCILPLe
    have hred := rawReduceLeToEq_toRaw I
    have hpad_eq : mcilpLePadExp I.toRaw =
        I.reduceLeToEq.d *
            (8 * I.reduceLeToEq.d * I.reduceLeToEq.Δ * I.reduceLeToEq.numParts + 1).size +
          (I.reduceLeToEq.totalTarget + 1).size := by
      unfold mcilpLePadExp
      rw [hred, I.reduceLeToEq.toRaw_eq, I.reduceLeToEq.totalTarget_eq]
      unfold mcilpPadExp
      simp [List.sum_ofFn]
    have hW_le : (8 * I.reduceLeToEq.d * I.reduceLeToEq.Δ * I.reduceLeToEq.numParts + 1) ^
        I.reduceLeToEq.d ≤ 2 ^ mcilpLePadExp I.toRaw := by
      rw [hpad_eq, pow_add, mul_comm I.reduceLeToEq.d _, pow_mul]
      have h1 := Nat.pow_le_pow_left
        (le_two_pow_size (8 * I.reduceLeToEq.d * I.reduceLeToEq.Δ * I.reduceLeToEq.numParts + 1))
        I.reduceLeToEq.d
      exact h1.trans (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))
    have hT_le : I.reduceLeToEq.totalTarget ≤ 2 ^ mcilpLePadExp I.toRaw := by
      rw [hpad_eq, pow_add]
      have h1 : I.reduceLeToEq.totalTarget ≤ 2 ^ (I.reduceLeToEq.totalTarget + 1).size :=
        (Nat.le_succ _).trans (le_two_pow_size _)
      exact h1.trans (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _))
    exact solveRawMCILPLePad_spec I hW_le hT_le

end Papers.arxiv_2501_04859

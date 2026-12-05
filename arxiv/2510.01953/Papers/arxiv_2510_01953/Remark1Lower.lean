module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Harry Buhrman, Niklas Galke, Konstantinos
   Meichanetzidis, "Formal Framework for Quantum Advantage", arXiv:2510.01953,
   https://arxiv.org/abs/2510.01953. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_01953.GapAndAmplification

import CslibFrontier.Computability.Circuit.Quantum.Output
import CslibFrontier.Computability.Complexity.Classes.BQP.Counting
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sum
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Sum
import CslibFrontier.Tactic.PolyTime
import Mathlib.Tactic.Linarith

/-!
# Remark 1 Lower Bound (`C(x) ≤ QC^{t,ε}(x) + c`)

This module proves the lower bound of Remark 1 (`plainC_le_QCTimeBounded_add`): for any fixed
`ε > 0`, there is a constant `c` (depending only on `ε`) such that
`plainC x ≤ QCTimeBounded t ε x + c` for every time bound `t` and string `x`.
-/

public section

namespace Papers.arxiv_2510_01953

open Cslib Cslib.Kolmogorov Cslib.Kolmogorov.DescriptionMethod Cslib.Quantum
open Turing.MultiTapeTM Finset

private theorem polyEq {α β : Type} {ea : α ↪ List Bool} {eb : β ↪ List Bool}
    {f : α → β} (g : α → β) (hf : ComputableInPolyTime f ea eb) (h : ∀ x, f x = g x) :
    ComputableInPolyTime g ea eb := by
  rwa [← funext h]

/-! ### Fixed-Length Bitstring Odometer (`nextFixedBits`) -/

/-- Advance a fixed-length bitstring in LSB-first binary counter order, returning `none` when all
bits are `true`. -/
@[expose] def nextFixedBits (bs : List Bool) : Option (List Bool) :=
  let r := bs.foldl (fun (st : Bool × List Bool) bit =>
    (st.1 && bit, st.2 ++ [st.1 ^^ bit])) (true, [])
  if r.1 then none else some r.2

/-- Interpret a bitstring in LSB-first binary (`foldr`). -/
@[expose] def bitsVal (bs : List Bool) : ℕ :=
  bs.foldr (fun b n => 2 * n + b.toNat) 0

/-- Construct the length-`L` LSB-first binary representation of `k % 2 ^ L`. -/
@[expose] def bitsOfNat : ℕ → ℕ → List Bool
  | 0, _ => []
  | L + 1, k => decide (k % 2 = 1) :: bitsOfNat L (k / 2)

@[simp] theorem length_bitsOfNat (L k : ℕ) : (bitsOfNat L k).length = L := by
  induction L generalizing k with
  | zero => rfl
  | succ L ih => simp [bitsOfNat, ih]

@[simp] theorem bitsOfNat_zero (L : ℕ) : bitsOfNat L 0 = List.replicate L false := by
  induction L with
  | zero => rfl
  | succ L ih => simp [bitsOfNat, ih, List.replicate_succ]

theorem bitsVal_bitsOfNat (L k : ℕ) : bitsVal (bitsOfNat L k) = k % 2 ^ L := by
  induction L generalizing k with
  | zero => simp [bitsOfNat, bitsVal, Nat.mod_one]
  | succ L ih =>
    simp only [bitsOfNat, bitsVal, List.foldr_cons]
    change 2 * bitsVal (bitsOfNat L (k / 2)) + (decide (k % 2 = 1)).toNat = k % 2 ^ (L + 1)
    rw [ih (k / 2)]
    rcases Nat.mod_two_eq_zero_or_one k with h0 | h1
    · have hk : k = 2 * (k / 2) := by omega
      conv_rhs => rw [hk, pow_succ', Nat.mul_mod_mul_left]
      simp [h0]
    · have hk : k = 2 * (k / 2) + 1 := by omega
      have hmod : (2 * (k / 2) + 1) % (2 * 2 ^ L) = 2 * (k / 2 % 2 ^ L) + 1 := by
        have hlt : 2 * (k / 2 % 2 ^ L) + 1 < 2 * 2 ^ L := by
          have := Nat.mod_lt (k / 2) (by positivity : 0 < 2 ^ L)
          omega
        have hdiv : 2 * (k / 2) + 1 =
            (2 * (k / 2 % 2 ^ L) + 1) + (k / 2 / 2 ^ L) * (2 * 2 ^ L) := by
          have hdm := Nat.div_add_mod (k / 2) (2 ^ L)
          nlinarith
        rw [hdiv, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt]
      have hdiv2 : (2 * (k / 2) + 1) / 2 = k / 2 := by omega
      rw [hk, pow_succ', hmod]
      simp [hdiv2]

theorem bitsVal_lt_two_pow (bs : List Bool) : bitsVal bs < 2 ^ bs.length := by
  induction bs with
  | nil => simp [bitsVal]
  | cons b bs ih =>
    simp only [bitsVal, List.foldr_cons, List.length_cons, pow_succ']
    change 2 * bitsVal bs + b.toNat < 2 * 2 ^ bs.length
    cases b <;> simp <;> omega

theorem bitsOfNat_bitsVal (bs : List Bool) : bitsOfNat bs.length (bitsVal bs) = bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    simp only [bitsVal, List.foldr_cons, List.length_cons, bitsOfNat]
    change decide ((2 * bitsVal bs + b.toNat) % 2 = 1) ::
        bitsOfNat bs.length ((2 * bitsVal bs + b.toNat) / 2) = b :: bs
    cases b
    · simp only [Bool.toNat_false, add_zero]
      have h1 : (2 * bitsVal bs) % 2 = 0 := by omega
      have h2 : (2 * bitsVal bs) / 2 = bitsVal bs := by omega
      rw [h1, h2]
      simp [ih]
    · simp only [Bool.toNat_true]
      have h1 : (2 * bitsVal bs + 1) % 2 = 1 := by omega
      have h2 : (2 * bitsVal bs + 1) / 2 = bitsVal bs := by omega
      simp [h1, h2, ih]

theorem bitsVal_inj {l₁ l₂ : List Bool} (hlen : l₁.length = l₂.length)
    (hval : bitsVal l₁ = bitsVal l₂) : l₁ = l₂ := by
  rw [← bitsOfNat_bitsVal l₁, ← bitsOfNat_bitsVal l₂, hlen, hval]

theorem take_bitsOfNat_add (a b k : ℕ) :
    (bitsOfNat (a + b) k).take a = bitsOfNat a (k % 2 ^ a) := by
  induction a generalizing k with
  | zero => simp [bitsOfNat]
  | succ a ih =>
    rw [Nat.add_right_comm a 1 b]
    simp only [bitsOfNat, List.take_succ_cons]
    have hm : (k % 2 ^ (a + 1)) % 2 = k % 2 := by
      rw [Nat.pow_succ', Nat.mod_mod_of_dvd _ (dvd_mul_right 2 _)]
    have hd : (k % 2 ^ (a + 1)) / 2 = (k / 2) % 2 ^ a := by
      have hlt : 2 * (k / 2 % 2 ^ a) + k % 2 < 2 * 2 ^ a := by
        have := Nat.mod_lt (k / 2) (by positivity : 0 < 2 ^ a)
        have := Nat.mod_lt k zero_lt_two
        omega
      have hk : k = (2 * (k / 2 % 2 ^ a) + k % 2) + (k / 2 / 2 ^ a) * (2 * 2 ^ a) := by
        have h1 := Nat.div_add_mod k 2
        have h2 := Nat.div_add_mod (k / 2) (2 ^ a)
        nlinarith
      have hmod : k % 2 ^ (a + 1) = 2 * (k / 2 % 2 ^ a) + k % 2 := by
        rw [Nat.pow_succ']
        conv_lhs => rw [hk]
        rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt]
      have hkmod2 := Nat.mod_lt k zero_lt_two
      omega
    rw [hm, hd, ih (k / 2)]

theorem drop_bitsOfNat_add (a b k : ℕ) :
    (bitsOfNat (a + b) k).drop a = bitsOfNat b (k / 2 ^ a) := by
  induction a generalizing k with
  | zero => simp
  | succ a ih =>
    rw [Nat.add_right_comm a 1 b]
    simp only [bitsOfNat, List.drop_succ_cons]
    rw [ih (k / 2), Nat.div_div_eq_div_mul, ← Nat.pow_succ']

private theorem foldl_nextFixedBits_false (acc bs : List Bool) :
    bs.foldl (fun (st : Bool × List Bool) bit => (st.1 && bit, st.2 ++ [st.1 ^^ bit]))
      (false, acc) = (false, acc ++ bs) := by
  induction bs generalizing acc with
  | nil => simp
  | cons b bs ih =>
    simp only [List.foldl_cons, Bool.false_and, Bool.false_xor]
    rw [ih, List.append_assoc, List.singleton_append]

private theorem foldl_nextFixedBits_true (acc bs : List Bool) :
    bs.foldl (fun (st : Bool × List Bool) bit => (st.1 && bit, st.2 ++ [st.1 ^^ bit]))
      (true, acc) =
      let r := bs.foldl (fun (st : Bool × List Bool) bit => (st.1 && bit, st.2 ++ [st.1 ^^ bit]))
        (true, [])
      (r.1, acc ++ r.2) := by
  induction bs generalizing acc with
  | nil => simp
  | cons b bs ih =>
    simp only [List.foldl_cons, Bool.true_and, Bool.true_xor]
    cases b
    · simp only [Bool.not_false]
      rw [foldl_nextFixedBits_false, foldl_nextFixedBits_false]
      simp [List.append_assoc]
    · simp only [Bool.not_true]
      have hL := ih (acc ++ [false])
      have hR := ih [false]
      dsimp only at hL hR
      simp only [List.nil_append] at *
      rw [hL, hR]
      simp [List.append_assoc]

theorem nextFixedBits_false_cons (bs : List Bool) :
    nextFixedBits (false :: bs) = some (true :: bs) := by
  simp [nextFixedBits, foldl_nextFixedBits_false]

theorem nextFixedBits_true_cons (bs : List Bool) :
    nextFixedBits (true :: bs) = (nextFixedBits bs).map (false :: ·) := by
  dsimp only [nextFixedBits]
  simp only [List.foldl_cons, Bool.true_and, Bool.true_xor, Bool.not_true, List.nil_append]
  rw [foldl_nextFixedBits_true [false]]
  dsimp only
  split_ifs <;> simp

theorem nextFixedBits_bitsOfNat {L k : ℕ} (hk : k < 2 ^ L) :
    nextFixedBits (bitsOfNat L k) =
      if k + 1 < 2 ^ L then some (bitsOfNat L (k + 1)) else none := by
  induction L generalizing k with
  | zero =>
    have : k = 0 := by simpa using hk
    subst this
    simp [bitsOfNat, nextFixedBits]
  | succ L ih =>
    simp only [bitsOfNat]
    have hk2 : k / 2 < 2 ^ L := by
      rw [Nat.pow_succ'] at hk
      omega
    rcases Nat.mod_two_eq_zero_or_one k with h0 | h1
    · have hlt : k + 1 < 2 ^ (L + 1) := by
        rw [Nat.pow_succ'] at hk ⊢
        omega
      have hd0 : decide (k % 2 = 1) = false := by simp [h0]
      have hd1 : decide ((k + 1) % 2 = 1) = true := by simp [Nat.add_mod, h0]
      have hdiv : (k + 1) / 2 = k / 2 := by omega
      rw [hd0, nextFixedBits_false_cons, ite_eq_left hlt, hd1, hdiv]
    · have hd1 : decide (k % 2 = 1) = true := by simp [h1]
      have hd0 : decide ((k + 1) % 2 = 1) = false := by simp [Nat.add_mod, h1]
      have hdiv : (k + 1) / 2 = k / 2 + 1 := by omega
      have hiff : k / 2 + 1 < 2 ^ L ↔ k + 1 < 2 ^ (L + 1) := by
        rw [Nat.pow_succ']
        omega
      rw [hd1, nextFixedBits_true_cons, ih hk2]
      split_ifs with hlt1 hlt2 hlt2
      · simp [hd0, hdiv]
      · exact absurd (hiff.mp hlt1) hlt2
      · exact absurd (hiff.mpr hlt2) hlt1
      · rfl

@[fun_prop]
theorem computableInPolyTime_nextFixedBits :
    ComputableInPolyTime nextFixedBits encBits (encOption encBits) := by
  let stepF : (Bool × List Bool) → Bool → (Bool × List Bool) :=
    fun st bit => (st.1 && bit, st.2 ++ [st.1 ^^ bit])
  have hstep : ComputableInPolyTime (fun p : (Bool × List Bool) × Bool => stepF p.1 p.2)
      (encPair (encPair encBool encBits) encBool) (encPair encBool encBits) := by
    dsimp only [stepF]
    fun_prop
  have hfold : ComputableInPolyTime (fun bs : List Bool => bs.foldl stepF (true, []))
      encBits (encPair encBool encBits) :=
    ComputableInPolyTime.foldl_of_bounded_growth (encA := encBool) (encL := encBits)
      (encB := encPair encBool encBits) (list := id) (step := stepF)
      (.of_eq fun _ => rfl) (.const (true, [])) hstep (growth := 1) fun st b => by
        simp only [stepF, encPair_apply, encBool_apply, List.length_append, length_frame,
          encBits_apply, List.length_singleton]
        omega
  have hcond : ComputableInPolyTime (fun bs : List Bool => (bs.foldl stepF (true, [])).1)
      encBits encBool := (ComputableInPolyTime.fst encBool encBits).comp hfold
  have hres : ComputableInPolyTime
      (fun bs : List Bool => some (bs.foldl stepF (true, [])).2)
      encBits (encOption encBits) :=
    (ComputableInPolyTime.optionSome encBits).comp
      ((ComputableInPolyTime.snd encBool encBits).comp hfold)
  have hfn : (fun bs : List Bool =>
      if (bs.foldl stepF (true, [])).1 = true then (none : Option (List Bool))
      else some (bs.foldl stepF (true, [])).2) = nextFixedBits := by
    funext bs
    simp [nextFixedBits, stepF]
  rw [← hfn]
  exact ComputableInPolyTime.ite' hcond (.const none) hres

/-! ### Path-Sum Checking and Remark 1 Lower Bound -/

private theorem onesGap_range_eq_count {n w : ℕ} {gs : List GateCode} (y : List Bool)
    (_hw : 0 < w) (hn : n ≤ w) (hgs : ∀ g ∈ gs, g.WellFormed w)
    (hylen : y.length = n) :
    (QuantumCircuitDesc.outputProb (w, gs) y : ℝ) =
      (onesGap (List.range n) (gs ++ GateCode.flipCodes (patternZeros ((List.range n).zip y)))
        (List.replicate w false) : ℝ) / 2 ^ hadamardCount gs := by
  have hpw : patternWires ((List.range n).zip y) = List.range n := by
    unfold patternWires
    rw [List.map_fst_zip (by simp [hylen])]
  have hnodup : (patternWires ((List.range n).zip y)).Nodup := by
    rw [hpw]
    exact List.nodup_range
  have hvalid : ∀ p ∈ (List.range n).zip y, p.1 < w := by
    intro p hp
    have h1 := List.of_mem_zip hp |>.1
    have h2 := List.mem_range.mp h1
    omega
  have hfn : List.ofFn (inputState w []) = List.replicate w false := by
    refine List.ext_getElem (by simp) fun i hi _ => ?_
    simp [inputState]
  rw [QuantumCircuitDesc.outputProb_eq, hylen,
    patternProb_eq_onesGap gs hgs hnodup hvalid [], hpw, hfn]

private theorem sum_outputProb_finset_le_one {n : ℕ} (U : QuantumCircuitDesc)
    (hn : n ≤ U.1) (F : Finset (List Bool)) (hF : ∀ y ∈ F, y.length = n) :
    ∑ y ∈ F, U.outputProb y ≤ 1 := by
  let μ : PMF (List Bool) :=
    (Circuit.measure (Circuit.ofCodes U.1 U.2) (inputState U.1 [])).map
      (fun z => (List.range n).map (readBit z))
  have hS : ∀ j ∈ List.range n, j < U.1 := fun j hj => lt_of_lt_of_le (List.mem_range.mp hj) hn
  have happly : ∀ y ∈ F, ENNReal.ofReal (U.outputProb y) = μ y := by
    intro y hy
    have hlen : y.length = (List.range n).length := by simp [hF y hy]
    have hm := measure_map_readBit_apply (gs := U.2) (x := []) hS hlen
    dsimp only [μ]
    rw [hm, QuantumCircuitDesc.outputProb_eq, hF y hy]
  have hsum_enn : ∑ y ∈ F, ENNReal.ofReal (U.outputProb y) ≤ 1 := by
    calc ∑ y ∈ F, ENNReal.ofReal (U.outputProb y)
        = ∑ y ∈ F, μ y := Finset.sum_congr rfl happly
      _ ≤ ∑' y, μ y := sum_le_tsum F
      _ = 1 := μ.tsum_coe
  rw [← ENNReal.ofReal_sum_of_nonneg fun y _ => QuantumCircuitDesc.outputProb_nonneg U y]
    at hsum_enn
  exact (ENNReal.ofReal_le_ofReal_iff zero_le_one).mp (by simpa using hsum_enn)

/-- Check one pair of Hadamard paths `(pi1, pi2)` for `y` on circuit `(w, gs)`, returning
`(isValid, isNeg)`. -/
@[expose] def onesPairCheck (n w : ℕ) (gs : List GateCode) (y pi1 pi2 : List Bool) :
    Bool × Bool :=
  let gs' := gs ++ GateCode.flipCodes (patternZeros ((List.range n).zip y))
  let r1 := pathRun gs' (List.replicate w false) pi1
  let r2 := pathRun gs' (List.replicate w false) pi2
  let ok := decide (r1.1 = r2.1) && ((List.range n).all fun j => r1.1.getD j false)
  (ok, r1.2 ^^ r2.2)

theorem onesTerm_eq_onesPairCheck (n w : ℕ) (gs : List GateCode) (y pi1 pi2 : List Bool) :
    onesTerm (List.range n)
        (gs ++ GateCode.flipCodes (patternZeros ((List.range n).zip y)))
        (List.replicate w false) pi1 pi2 =
      let pr := onesPairCheck n w gs y pi1 pi2
      if pr.1 then (if pr.2 then -1 else 1) else 0 := by
  dsimp only [onesPairCheck, onesTerm]
  rcases pathRun _ _ pi1 with ⟨s1, σ1⟩
  rcases pathRun _ _ pi2 with ⟨s2, σ2⟩
  simp

@[fun_prop]
theorem computableInPolyTime_onesPairCheck :
    ComputableInPolyTime
      (fun p : (ℕ × ℕ) × (List GateCode × (List Bool × (List Bool × List Bool))) =>
        onesPairCheck p.1.1 p.1.2 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
      (encPair (encPair encUnary encUnary)
        (encPair (encList encGateCode) (encPair encBits (encPair encBits encBits))))
      (encPair encBool encBool) := by
  let encIn := encPair (encPair encUnary encUnary)
    (encPair (encList encGateCode) (encPair encBits (encPair encBits encBits)))
  have hn : ComputableInPolyTime (fun p => p.1.1) encIn encUnary := by fun_prop
  have hw : ComputableInPolyTime (fun p => p.1.2) encIn encUnary := by fun_prop
  have hgs : ComputableInPolyTime (fun p => p.2.1) encIn (encList encGateCode) := by fun_prop
  have hy : ComputableInPolyTime (fun p => p.2.2.1) encIn encBits := by fun_prop
  have hpi1 : ComputableInPolyTime (fun p => p.2.2.2.1) encIn encBits := by fun_prop
  have hpi2 : ComputableInPolyTime (fun p => p.2.2.2.2) encIn encBits := by fun_prop
  have hzip : ComputableInPolyTime
      (fun p => (List.range p.1.1).zip p.2.2.1)
      encIn (encList (encPair encUnary encBool)) :=
    (ComputableInPolyTime.zip encUnary encBool).comp
      ((ComputableInPolyTime.range.comp hn).prod (ComputableInPolyTime.bitsToList.comp hy))
  have hzeros : ComputableInPolyTime
      (fun p => patternZeros ((List.range p.1.1).zip p.2.2.1))
      encIn (encList encUnary) := by
    have htest : ComputableInPolyTime (fun q : ℕ × Bool => !q.2)
        (encPair encUnary encBool) encBool :=
      ComputableInPolyTime.bool_not.comp (ComputableInPolyTime.snd _ _)
    have hfilt := (ComputableInPolyTime.filter htest).comp hzip
    have hfst : ComputableInPolyTime (Prod.fst (α := ℕ) (β := Bool))
        (encPair encUnary encBool) encUnary := by fun_prop
    exact (ComputableInPolyTime.map hfst).comp hfilt
  have hflip : ComputableInPolyTime
      (fun p => GateCode.flipCodes (patternZeros ((List.range p.1.1).zip p.2.2.1)))
      encIn (encList encGateCode) := by
    have hm : ComputableInPolyTime (fun j : ℕ => ((false, j, []) : GateCode))
        encUnary encGateCode := by
      have hf : ComputableInPolyTime (fun _ : ℕ => false) encUnary encBool := .const false
      have hn' : ComputableInPolyTime (fun _ : ℕ => ([] : List ℕ))
          encUnary (encList encUnary) := .const []
      exact hf.prod (ComputableInPolyTime.id'.prod hn')
    exact (ComputableInPolyTime.map hm).comp hzeros
  have hgs' : ComputableInPolyTime
      (fun p => p.2.1 ++ GateCode.flipCodes (patternZeros ((List.range p.1.1).zip p.2.2.1)))
      encIn (encList encGateCode) :=
    ComputableInPolyTime.listAppend' hgs hflip
  have hrep : ComputableInPolyTime (fun p => List.replicate p.1.2 false) encIn encBits := by
    fun_prop
  have hfold1 : ComputableInPolyTime
      (fun p => (p.2.1 ++ GateCode.flipCodes (patternZeros ((List.range p.1.1).zip p.2.2.1))).foldl
        pathStep (List.replicate p.1.2 false, p.2.2.2.1, false))
      encIn (encPair encBits (encPair encBits encBool)) :=
    computableInPolyTime_foldl_pathStep hgs' (hrep.prod (hpi1.prod (.const false)))
  have hfold2 : ComputableInPolyTime
      (fun p => (p.2.1 ++ GateCode.flipCodes (patternZeros ((List.range p.1.1).zip p.2.2.1))).foldl
        pathStep (List.replicate p.1.2 false, p.2.2.2.2, false))
      encIn (encPair encBits (encPair encBits encBool)) :=
    computableInPolyTime_foldl_pathStep hgs' (hrep.prod (hpi2.prod (.const false)))
  have hr1s : ComputableInPolyTime (fun p => (pathRun
      (p.2.1 ++ GateCode.flipCodes (patternZeros ((List.range p.1.1).zip p.2.2.1)))
      (List.replicate p.1.2 false) p.2.2.2.1).1) encIn encBits :=
    polyEq _ ((ComputableInPolyTime.fst _ _).comp hfold1) fun _ => rfl
  have hr1b : ComputableInPolyTime (fun p => (pathRun
      (p.2.1 ++ GateCode.flipCodes (patternZeros ((List.range p.1.1).zip p.2.2.1)))
      (List.replicate p.1.2 false) p.2.2.2.1).2) encIn encBool :=
    polyEq _ ((ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp hfold1))
      fun _ => rfl
  have hr2s : ComputableInPolyTime (fun p => (pathRun
      (p.2.1 ++ GateCode.flipCodes (patternZeros ((List.range p.1.1).zip p.2.2.1)))
      (List.replicate p.1.2 false) p.2.2.2.2).1) encIn encBits :=
    polyEq _ ((ComputableInPolyTime.fst _ _).comp hfold2) fun _ => rfl
  have hr2b : ComputableInPolyTime (fun p => (pathRun
      (p.2.1 ++ GateCode.flipCodes (patternZeros ((List.range p.1.1).zip p.2.2.1)))
      (List.replicate p.1.2 false) p.2.2.2.2).2) encIn encBool :=
    polyEq _ ((ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp hfold2))
      fun _ => rfl
  have heq : ComputableInPolyTime (fun p => decide ((pathRun
      (p.2.1 ++ GateCode.flipCodes (patternZeros ((List.range p.1.1).zip p.2.2.1)))
      (List.replicate p.1.2 false) p.2.2.2.1).1 = (pathRun
      (p.2.1 ++ GateCode.flipCodes (patternZeros ((List.range p.1.1).zip p.2.2.1)))
      (List.replicate p.1.2 false) p.2.2.2.2).1)) encIn encBool := hr1s.decide_eq' hr2s
  have hall : ComputableInPolyTime (fun p => (List.range p.1.1).all fun j => (pathRun
      (p.2.1 ++ GateCode.flipCodes (patternZeros ((List.range p.1.1).zip p.2.2.1)))
      (List.replicate p.1.2 false) p.2.2.2.1).1.getD j false) encIn encBool :=
    ComputableInPolyTime.allWithInput (ComputableInPolyTime.range.comp hn)
      (ComputableInPolyTime.bitsGetDWithInput (hr1s.comp (.fst _ _)) (.snd _ _) false)
  exact polyEq _ ((ComputableInPolyTime.bool_and' heq hall).prod
    (ComputableInPolyTime.bool_xor.comp (hr1b.prod hr2b))) fun _ => rfl

private theorem hadamardCount_append_flipCodes (gs : List GateCode) (S : List ℕ) :
    hadamardCount (gs ++ GateCode.flipCodes S) = hadamardCount gs := by
  simp only [hadamardCount_eq_countP, List.countP_append, GateCode.flipCodes]
  have h0 : List.countP (fun g : GateCode => g.1) (S.map fun i => (false, i, [])) = 0 := by
    induction S with
    | nil => rfl
    | cons _ _ ih => simp [ih]
  omega

private theorem onesGap_eq_bitsOfNat_sum {n : ℕ} (U : QuantumCircuitDesc) (y : List Bool) :
    let h := hadamardCount U.2
    onesGap (List.range n) (U.2 ++ GateCode.flipCodes (patternZeros ((List.range n).zip y)))
        (List.replicate U.1 false) =
      ∑ k ∈ Finset.range (2 ^ (2 * h)),
        let piPair := bitsOfNat (2 * h) k
        let pr := onesPairCheck n U.1 U.2 y (piPair.take h) (piPair.drop h)
        if pr.1 then (if pr.2 then (-1 : ℤ) else 1) else 0 := by
  intro h
  set gs' := U.2 ++ GateCode.flipCodes (patternZeros ((List.range n).zip y))
  have hhc : hadamardCount gs' = h := hadamardCount_append_flipCodes _ _
  rw [onesGap]
  have hprod :
      (∑ π : Fin (hadamardCount gs') → Bool, ∑ π' : Fin (hadamardCount gs') → Bool,
        onesTerm (List.range n) gs' (List.replicate U.1 false) (List.ofFn π) (List.ofFn π')) =
      ∑ p : (Fin (hadamardCount gs') → Bool) × (Fin (hadamardCount gs') → Bool),
        onesTerm (List.range n) gs' (List.replicate U.1 false)
          (List.ofFn p.1) (List.ofFn p.2) :=
    (Fintype.sum_prod_type' (fun (π : Fin (hadamardCount gs') → Bool)
      (π' : Fin (hadamardCount gs') → Bool) =>
      onesTerm (List.range n) gs' (List.replicate U.1 false)
        (List.ofFn π) (List.ofFn π'))).symm
  rw [hprod]
  refine Finset.sum_bij
    (fun p _ => bitsVal (List.ofFn p.1) + 2 ^ h * bitsVal (List.ofFn p.2))
    (fun p _ => by
      rw [Finset.mem_range, show 2 * h = h + h by omega, pow_add]
      have h1 : bitsVal (List.ofFn p.1) < 2 ^ h := by
        simpa [List.length_ofFn, hhc] using bitsVal_lt_two_pow (List.ofFn p.1)
      have h2 : bitsVal (List.ofFn p.2) < 2 ^ h := by
        simpa [List.length_ofFn, hhc] using bitsVal_lt_two_pow (List.ofFn p.2)
      nlinarith)
    (fun p₁ _ p₂ _ heq => by
      have h1a : bitsVal (List.ofFn p₁.1) < 2 ^ h := by
        simpa [List.length_ofFn, hhc] using bitsVal_lt_two_pow (List.ofFn p₁.1)
      have h1b : bitsVal (List.ofFn p₂.1) < 2 ^ h := by
        simpa [List.length_ofFn, hhc] using bitsVal_lt_two_pow (List.ofFn p₂.1)
      have hmod := congrArg (· % 2 ^ h) heq
      have hdiv := congrArg (· / 2 ^ h) heq
      rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt h1a, Nat.mod_eq_of_lt h1b] at hmod
      rw [Nat.add_mul_div_left _ _ (by positivity : 0 < 2 ^ h),
        Nat.add_mul_div_left _ _ (by positivity : 0 < 2 ^ h),
        Nat.div_eq_of_lt h1a, Nat.div_eq_of_lt h1b, zero_add, zero_add] at hdiv
      have hp1 := List.ofFn_injective (bitsVal_inj (by simp) hmod)
      have hp2 := List.ofFn_injective (bitsVal_inj (by simp) hdiv)
      exact Prod.ext hp1 hp2)
    (fun k hk => by
      rw [Finset.mem_range] at hk
      refine ⟨(fun i : Fin (hadamardCount gs') => (bitsOfNat h (k % 2 ^ h)).getD i.1 false,
        fun i : Fin (hadamardCount gs') => (bitsOfNat h (k / 2 ^ h)).getD i.1 false),
        Finset.mem_univ _, ?_⟩
      have ha : List.ofFn
          (fun i : Fin (hadamardCount gs') => (bitsOfNat h (k % 2 ^ h)).getD i.1 false) =
          bitsOfNat h (k % 2 ^ h) := by
        refine List.ext_getElem (by simp [hhc]) fun i hi _ => ?_
        rw [List.getElem_ofFn, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (by simpa [hhc] using hi)]
        rfl
      have hb : List.ofFn
          (fun i : Fin (hadamardCount gs') => (bitsOfNat h (k / 2 ^ h)).getD i.1 false) =
          bitsOfNat h (k / 2 ^ h) := by
        refine List.ext_getElem (by simp [hhc]) fun i hi _ => ?_
        rw [List.getElem_ofFn, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (by simpa [hhc] using hi)]
        rfl
      have hmod_lt : k % 2 ^ h < 2 ^ h := Nat.mod_lt _ (by positivity)
      have hdiv_lt : k / 2 ^ h < 2 ^ h := by
        rw [show 2 * h = h + h by omega, pow_add] at hk
        exact Nat.div_lt_of_lt_mul hk
      rw [ha, hb, bitsVal_bitsOfNat, bitsVal_bitsOfNat, Nat.mod_eq_of_lt hmod_lt,
        Nat.mod_eq_of_lt hdiv_lt]
      exact Nat.mod_add_div k (2 ^ h))
    (fun p _ => by
      have h1a : bitsVal (List.ofFn p.1) < 2 ^ h := by
        simpa [List.length_ofFn, hhc] using bitsVal_lt_two_pow (List.ofFn p.1)
      have h1b : bitsVal (List.ofFn p.2) < 2 ^ h := by
        simpa [List.length_ofFn, hhc] using bitsVal_lt_two_pow (List.ofFn p.2)
      have hp1len : (List.ofFn p.1).length = h := by simp [hhc]
      have hp2len : (List.ofFn p.2).length = h := by simp [hhc]
      have htake : (bitsOfNat (2 * h)
          (bitsVal (List.ofFn p.1) + 2 ^ h * bitsVal (List.ofFn p.2))).take h =
          List.ofFn p.1 := by
        rw [show 2 * h = h + h by omega, take_bitsOfNat_add, Nat.add_mul_mod_self_left,
          Nat.mod_eq_of_lt h1a, ← hp1len, bitsOfNat_bitsVal]
      have hdrop : (bitsOfNat (2 * h)
          (bitsVal (List.ofFn p.1) + 2 ^ h * bitsVal (List.ofFn p.2))).drop h =
          List.ofFn p.2 := by
        rw [show 2 * h = h + h by omega, drop_bitsOfNat_add,
          Nat.add_mul_div_left _ _ (by positivity : 0 < 2 ^ h), Nat.div_eq_of_lt h1a, zero_add,
          ← hp2len, bitsOfNat_bitsVal]
      dsimp only
      rw [htake, hdrop, onesTerm_eq_onesPairCheck])

private theorem outputProb_ge_one_div_iff {n B : ℕ} (hB : 0 < B) (U : QuantumCircuitDesc)
    (hw : 0 < U.1) (hn : n ≤ U.1) (hgs : ∀ g ∈ U.2, g.WellFormed U.1)
    (y : List Bool) (hylen : y.length = n) :
    1 / (B : ℝ) ≤ U.outputProb y ↔
      let h := hadamardCount U.2
      B * (Finset.filter (fun k : ℕ =>
          let piPair := bitsOfNat (2 * h) k
          let pr := onesPairCheck n U.1 U.2 y (piPair.take h) (piPair.drop h)
          pr.1 && pr.2) (Finset.range (2 ^ (2 * h)))).card + 2 ^ h ≤
      B * (Finset.filter (fun k : ℕ =>
          let piPair := bitsOfNat (2 * h) k
          let pr := onesPairCheck n U.1 U.2 y (piPair.take h) (piPair.drop h)
          pr.1 && !pr.2) (Finset.range (2 ^ (2 * h)))).card := by
  dsimp only
  set h := hadamardCount U.2
  set pos := (Finset.filter (fun k : ℕ =>
      let piPair := bitsOfNat (2 * h) k
      let pr := onesPairCheck n U.1 U.2 y (piPair.take h) (piPair.drop h)
      pr.1 && !pr.2) (Finset.range (2 ^ (2 * h)))).card
  set neg := (Finset.filter (fun k : ℕ =>
      let piPair := bitsOfNat (2 * h) k
      let pr := onesPairCheck n U.1 U.2 y (piPair.take h) (piPair.drop h)
      pr.1 && pr.2) (Finset.range (2 ^ (2 * h)))).card
  have hsum : onesGap (List.range n)
      (U.2 ++ GateCode.flipCodes (patternZeros ((List.range n).zip y)))
      (List.replicate U.1 false) = (pos : ℤ) - (neg : ℤ) := by
    rw [onesGap_eq_bitsOfNat_sum]
    have hsplit : ∀ k ∈ Finset.range (2 ^ (2 * h)),
        (if (onesPairCheck n U.1 U.2 y ((bitsOfNat (2 * h) k).take h)
            ((bitsOfNat (2 * h) k).drop h)).1 then
          if (onesPairCheck n U.1 U.2 y ((bitsOfNat (2 * h) k).take h)
            ((bitsOfNat (2 * h) k).drop h)).2 then (-1 : ℤ) else 1
        else 0) =
        (if (onesPairCheck n U.1 U.2 y ((bitsOfNat (2 * h) k).take h)
            ((bitsOfNat (2 * h) k).drop h)).1 &&
            !(onesPairCheck n U.1 U.2 y ((bitsOfNat (2 * h) k).take h)
            ((bitsOfNat (2 * h) k).drop h)).2 then (1 : ℤ) else 0) -
        (if (onesPairCheck n U.1 U.2 y ((bitsOfNat (2 * h) k).take h)
            ((bitsOfNat (2 * h) k).drop h)).1 &&
            (onesPairCheck n U.1 U.2 y ((bitsOfNat (2 * h) k).take h)
            ((bitsOfNat (2 * h) k).drop h)).2 then (1 : ℤ) else 0) := by
      intro k _
      cases (onesPairCheck n U.1 U.2 y ((bitsOfNat (2 * h) k).take h)
          ((bitsOfNat (2 * h) k).drop h)).1 <;>
        cases (onesPairCheck n U.1 U.2 y ((bitsOfNat (2 * h) k).take h)
          ((bitsOfNat (2 * h) k).drop h)).2 <;> simp
    rw [Finset.sum_congr rfl hsplit, Finset.sum_sub_distrib,
      ← Finset.sum_filter, ← Finset.sum_filter]
    simp [pos, neg]
  rw [show U.outputProb y = QuantumCircuitDesc.outputProb (U.1, U.2) y from rfl,
    onesGap_range_eq_count y hw hn hgs hylen, hsum]
  have hB' : (0 : ℝ) < B := Nat.cast_pos.mpr hB
  have h2h' : (0 : ℝ) < (2 : ℝ) ^ h := by positivity
  rw [div_le_div_iff₀ hB' h2h']
  push_cast
  constructor
  · intro hreal
    have hZ : (B : ℤ) * (neg : ℤ) + (2 ^ h : ℤ) ≤ (B : ℤ) * (pos : ℤ) := by
      exact_mod_cast (by linarith : (B : ℝ) * (neg : ℝ) + (2 : ℝ) ^ h ≤ (B : ℝ) * (pos : ℝ))
    exact_mod_cast hZ
  · intro hnat
    have hreal : (B : ℝ) * (neg : ℝ) + (2 : ℝ) ^ h ≤ (B : ℝ) * (pos : ℝ) := by
      exact_mod_cast hnat
    linarith

private abbrev RemPhaseA := (ℕ × ℕ) × List Bool
private abbrev RemStepInfo := ((ℕ × ℕ) × (ℕ × List GateCode)) × (ℕ × List Bool)
private abbrev RemPhaseB := RemStepInfo × (List Bool × (ℕ × ℕ))
private abbrev RemState := RemPhaseA ⊕ RemPhaseB

private abbrev encRemA : RemPhaseA ↪ List Bool :=
  encPair (encPair encUnary encUnary) encBits

private abbrev encRemInfo : RemStepInfo ↪ List Bool :=
  encPair (encPair (encPair encUnary encUnary) (encPair encUnary (encList encGateCode)))
    (encPair encUnary encBits)

private abbrev encRemB : RemPhaseB ↪ List Bool :=
  encPair encRemInfo (encPair encBits (encPair encNat encNat))

private abbrev encRemS : RemState ↪ List Bool := encSum encRemA encRemB

private def decRemA : Decoder encRemA :=
  Decoder.pair (Decoder.pair Decoder.unary Decoder.unary) Decoder.bits

private def decRemInfo : Decoder encRemInfo :=
  Decoder.pair (Decoder.pair (Decoder.pair Decoder.unary Decoder.unary) quantumCircuitDecoder)
    (Decoder.pair Decoder.unary Decoder.bits)

private def decRemB : Decoder encRemB :=
  Decoder.pair decRemInfo (Decoder.pair Decoder.bits (Decoder.pair Decoder.nat Decoder.nat))

private def decRemS : Decoder encRemS := Decoder.sum decRemA decRemB

private def remInitS (p : ℕ × List Bool) : RemState := Sum.inl ((p.1, 1), p.2)

private def remPhaseBToOnesArgs (st : RemPhaseB) :
    (ℕ × ℕ) × (List GateCode × (List Bool × (List Bool × List Bool))) :=
  ((st.1.1.1.2, st.1.1.2.1), (st.1.1.2.2, (st.1.2.2,
    (st.2.1.take st.1.2.1, st.2.1.drop st.1.2.1))))

private def remNextAccStep (q : (ℕ × ℕ) × (Bool × Bool)) : ℕ × ℕ :=
  (if q.2.1 && !q.2.2 then q.1.1 + 1 else q.1.1,
   if q.2.1 && q.2.2 then q.1.2 + 1 else q.1.2)

private def remNextAcc (st : RemPhaseB) : ℕ × ℕ :=
  let a := remPhaseBToOnesArgs st
  remNextAccStep (st.2.2, onesPairCheck a.1.1 a.1.2 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2)

private def remAfterPass (B : ℕ) (q : RemPhaseB × (ℕ × ℕ)) : Bool :=
  decide (B * q.2.2 + 2 ^ q.1.1.2.1 ≤ B * q.2.1)

private def remAfterSomePi (r : (RemPhaseB × (ℕ × ℕ)) × List Bool) : Option RemState :=
  some (Sum.inr (r.1.1.1, (r.2, r.1.2)))

private def remAfterNextYInfo (B : ℕ) (r : (RemPhaseB × (ℕ × ℕ)) × List Bool) : RemStepInfo :=
  let q := r.1
  let rem' := if remAfterPass B q = true then q.1.1.1.1.1 - 1 else q.1.1.1.1.1
  (((rem', q.1.1.1.1.2), q.1.1.1.2), (q.1.1.2.1, r.2))

private def remAfterNextYSome (B : ℕ) (r : (RemPhaseB × (ℕ × ℕ)) × List Bool) : Option RemState :=
  some (Sum.inr (remAfterNextYInfo B r, (List.replicate (2 * r.1.1.1.2.1) false, (0, 0))))

private def remAfterNextY (B : ℕ) (q : RemPhaseB × (ℕ × ℕ)) : Option RemState :=
  (nextFixedBits q.1.1.2.2).elim none (fun y' => remAfterNextYSome B (q, y'))

private def remStepAfterAcc (B : ℕ) (q : RemPhaseB × (ℕ × ℕ)) : Option RemState :=
  (nextFixedBits q.1.2.1).elim
    (if remAfterPass B q && decide (q.1.1.1.1.1 = 0) then none else remAfterNextY B q)
    (fun piPair' => remAfterSomePi (q, piPair'))

private def remStepAInfo (q : (ℕ × ℕ) × QCOutputDesc) : RemStepInfo :=
  (((q.1.1, q.2.1), q.2.2), (hadamardCount q.2.2.2, List.replicate q.2.1 false))

private def remStepAFromQC (q : RemPhaseA × QCOutputDesc) : Option RemState :=
  some (Sum.inr (remStepAInfo (q.1.1, q.2),
    (List.replicate (2 * hadamardCount q.2.2.2) false, (0, 0))))

private def remStepAOnOut (q : RemPhaseA × List Bool) : Option RemState :=
  (decodeQCOutputDesc? q.2).elim none (fun d => remStepAFromQC (q.1, d))

private def remStepANone (st : RemPhaseA) : Option RemState :=
  some (Sum.inl ((st.1.1, st.1.2 + 1), st.2))

private def remStepAFromOpt (q : RemPhaseA × Option (List Bool)) : Option RemState :=
  q.2.elim (remStepANone q.1) (fun out => remStepAOnOut (q.1, out))

private def remStepA (st : RemPhaseA) : Option RemState :=
  remStepAFromOpt (st, universalTMRunFor st.2 st.1.2)

private def remStepS (B : ℕ) : RemState → Option RemState :=
  Sum.elim remStepA (fun st => remStepAfterAcc B (st, remNextAcc st))

private def remFinS : RemState → List Bool :=
  Sum.elim (fun _ => []) (fun st => st.1.2.2)

private theorem computableInPolyTime_remInitS :
    ComputableInPolyTime remInitS (encPair encUnary encBits) encRemS := by
  have ha : ComputableInPolyTime (fun p : ℕ × List Bool => ((p.1, 1), p.2))
      (encPair encUnary encBits) encRemA :=
    ((ComputableInPolyTime.fst _ _).prod (.const 1)).prod (ComputableInPolyTime.snd _ _)
  exact (ComputableInPolyTime.sumInl encRemA encRemB).comp ha

private theorem computableInPolyTime_hadamardCount :
    ComputableInPolyTime hadamardCount (encList encGateCode) encUnary := by
  have hc : ComputableInPolyTime
      (List.countP fun g : GateCode => g.1) (encList encGateCode) encUnary := by fun_prop
  exact polyEq hadamardCount hc fun gs => (hadamardCount_eq_countP gs).symm

private theorem computableInPolyTime_remFinS :
    ComputableInPolyTime remFinS encRemS encBits := by
  have hgA : ComputableInPolyTime (fun _ : RemPhaseA => ([] : List Bool)) encRemA encBits :=
    .const []
  have hgB : ComputableInPolyTime (fun st : RemPhaseB => st.1.2.2) encRemB encBits :=
    (ComputableInPolyTime.snd encUnary encBits).comp
      ((ComputableInPolyTime.snd _ (encPair encUnary encBits)).comp
        (ComputableInPolyTime.fst encRemInfo _))
  exact ComputableInPolyTime.sumElim hgA hgB

private theorem computableInPolyTime_remStepAInfo :
    ComputableInPolyTime remStepAInfo
      (encPair (encPair encUnary encUnary) encQCOutputDesc) encRemInfo := by
  let encI := encPair (encPair encUnary encUnary) encQCOutputDesc
  have h1 : ComputableInPolyTime (fun q : (ℕ × ℕ) × QCOutputDesc => q.1.1) encI encUnary :=
    (ComputableInPolyTime.fst encUnary encUnary).comp
      (ComputableInPolyTime.fst (encPair encUnary encUnary) encQCOutputDesc)
  have h2 : ComputableInPolyTime (fun q : (ℕ × ℕ) × QCOutputDesc => q.2) encI encQCOutputDesc :=
    ComputableInPolyTime.snd (encPair encUnary encUnary) encQCOutputDesc
  have hn : ComputableInPolyTime (fun q : (ℕ × ℕ) × QCOutputDesc => q.2.1) encI encUnary :=
    (ComputableInPolyTime.fst encUnary encQuantumCircuit).comp h2
  have hU : ComputableInPolyTime (fun q : (ℕ × ℕ) × QCOutputDesc => q.2.2) encI
      encQuantumCircuit :=
    (ComputableInPolyTime.snd encUnary encQuantumCircuit).comp h2
  have hgs : ComputableInPolyTime (fun q : (ℕ × ℕ) × QCOutputDesc => q.2.2.2) encI
      (encList encGateCode) :=
    (ComputableInPolyTime.snd encUnary (encList encGateCode)).comp hU
  have hh : ComputableInPolyTime (fun q : (ℕ × ℕ) × QCOutputDesc => hadamardCount q.2.2.2) encI
      encUnary :=
    computableInPolyTime_hadamardCount.comp hgs
  have hy : ComputableInPolyTime
      (fun q : (ℕ × ℕ) × QCOutputDesc => List.replicate q.2.1 false) encI encBits :=
    (ComputableInPolyTime.bitsReplicate false).comp hn
  exact ((h1.prod hn).prod hU).prod (hh.prod hy)

private theorem computableInPolyTime_remStepAFromQC :
    ComputableInPolyTime remStepAFromQC (encPair encRemA encQCOutputDesc) (encOption encRemS) := by
  have hinfo : ComputableInPolyTime
      (fun q : RemPhaseA × QCOutputDesc => remStepAInfo (q.1.1, q.2))
      (encPair encRemA encQCOutputDesc) encRemInfo :=
    computableInPolyTime_remStepAInfo.comp
      (((ComputableInPolyTime.fst (encPair encUnary encUnary) encBits).comp
        (ComputableInPolyTime.fst encRemA encQCOutputDesc)).prod (ComputableInPolyTime.snd _ _))
  have hgs : ComputableInPolyTime (fun q : RemPhaseA × QCOutputDesc => q.2.2.2)
      (encPair encRemA encQCOutputDesc) (encList encGateCode) :=
    (ComputableInPolyTime.snd encUnary (encList encGateCode)).comp
      ((ComputableInPolyTime.snd encUnary encQuantumCircuit).comp (ComputableInPolyTime.snd _ _))
  have hh : ComputableInPolyTime (fun q : RemPhaseA × QCOutputDesc => hadamardCount q.2.2.2)
      (encPair encRemA encQCOutputDesc) encUnary :=
    computableInPolyTime_hadamardCount.comp hgs
  have h2h : ComputableInPolyTime (fun q : RemPhaseA × QCOutputDesc => 2 * hadamardCount q.2.2.2)
      (encPair encRemA encQCOutputDesc) encUnary :=
    polyEq (fun q : RemPhaseA × QCOutputDesc => 2 * hadamardCount q.2.2.2)
      (ComputableInPolyTime.unary_add.comp (hh.prod hh)) fun _ => (Nat.two_mul _).symm
  have hp0 : ComputableInPolyTime
      (fun q : RemPhaseA × QCOutputDesc => List.replicate (2 * hadamardCount q.2.2.2) false)
      (encPair encRemA encQCOutputDesc) encBits :=
    (ComputableInPolyTime.bitsReplicate false).comp h2h
  exact (ComputableInPolyTime.optionSome encRemS).comp
    ((ComputableInPolyTime.sumInr encRemA encRemB).comp (hinfo.prod (hp0.prod (.const (0, 0)))))

private theorem computableInPolyTime_remStepAOnOut :
    ComputableInPolyTime remStepAOnOut (encPair encRemA encBits) (encOption encRemS) := by
  have hdec : ComputableInPolyTime (fun q : RemPhaseA × List Bool => decodeQCOutputDesc? q.2)
      (encPair encRemA encBits) (encOption encQCOutputDesc) :=
    computableInPolyTime_decodeQCOutputDesc?.comp (ComputableInPolyTime.snd _ _)
  have hbody : ComputableInPolyTime
      (fun r : (RemPhaseA × List Bool) × QCOutputDesc => remStepAFromQC (r.1.1, r.2))
      (encPair (encPair encRemA encBits) encQCOutputDesc) (encOption encRemS) :=
    computableInPolyTime_remStepAFromQC.comp
      (((ComputableInPolyTime.fst encRemA encBits).comp
        (ComputableInPolyTime.fst (encPair encRemA encBits) encQCOutputDesc)).prod
        (ComputableInPolyTime.snd (encPair encRemA encBits) encQCOutputDesc))
  exact ComputableInPolyTime.optionElimWithInput hdec (.const none) hbody

private theorem computableInPolyTime_remStepANone :
    ComputableInPolyTime remStepANone encRemA (encOption encRemS) := by
  have h1 : ComputableInPolyTime (fun st : RemPhaseA => st.1) encRemA (encPair encUnary encUnary) :=
    ComputableInPolyTime.fst (encPair encUnary encUnary) encBits
  have hrem : ComputableInPolyTime (fun st : RemPhaseA => st.1.1) encRemA encUnary :=
    (ComputableInPolyTime.fst encUnary encUnary).comp h1
  have hk : ComputableInPolyTime (fun st : RemPhaseA => st.1.2) encRemA encUnary :=
    (ComputableInPolyTime.snd encUnary encUnary).comp h1
  have hP : ComputableInPolyTime (fun st : RemPhaseA => st.2) encRemA encBits :=
    ComputableInPolyTime.snd (encPair encUnary encUnary) encBits
  have hk1 : ComputableInPolyTime (fun st : RemPhaseA => st.1.2 + 1) encRemA encUnary :=
    polyEq (fun st : RemPhaseA => st.1.2 + 1)
      (ComputableInPolyTime.unary_add.comp (hk.prod (.const 1))) fun _ => rfl
  exact (ComputableInPolyTime.optionSome encRemS).comp
    ((ComputableInPolyTime.sumInl encRemA encRemB).comp ((hrem.prod hk1).prod hP))

private theorem computableInPolyTime_remStepAFromOpt :
    ComputableInPolyTime remStepAFromOpt (encPair encRemA (encOption encBits))
      (encOption encRemS) := by
  let encQ := encPair encRemA (encOption encBits)
  have hval : ComputableInPolyTime (fun q : RemPhaseA × Option (List Bool) => q.2)
      encQ (encOption encBits) := ComputableInPolyTime.snd _ _
  have hnone : ComputableInPolyTime (fun q : RemPhaseA × Option (List Bool) => remStepANone q.1)
      encQ (encOption encRemS) :=
    computableInPolyTime_remStepANone.comp (ComputableInPolyTime.fst _ _)
  have hbody : ComputableInPolyTime
      (fun r : (RemPhaseA × Option (List Bool)) × List Bool => remStepAOnOut (r.1.1, r.2))
      (encPair encQ encBits) (encOption encRemS) :=
    computableInPolyTime_remStepAOnOut.comp
      (((ComputableInPolyTime.fst encRemA (encOption encBits)).comp
        (ComputableInPolyTime.fst encQ encBits)).prod (ComputableInPolyTime.snd encQ encBits))
  exact ComputableInPolyTime.optionElimWithInput hval hnone hbody

private theorem computableInPolyTime_remStepARun :
    ComputableInPolyTime (fun st : RemPhaseA => universalTMRunFor st.2 st.1.2)
      encRemA (encOption encBits) := by
  have hk : ComputableInPolyTime (fun st : RemPhaseA => st.1.2) encRemA encUnary :=
    (ComputableInPolyTime.snd encUnary encUnary).comp
      (ComputableInPolyTime.fst (encPair encUnary encUnary) encBits)
  have hP : ComputableInPolyTime (fun st : RemPhaseA => st.2) encRemA encBits :=
    ComputableInPolyTime.snd (encPair encUnary encUnary) encBits
  exact (hP.prod hk).trans computableInPolyTime_universalTMRunFor

private theorem computableInPolyTime_remStepA :
    ComputableInPolyTime remStepA encRemA (encOption encRemS) := by
  unfold remStepA
  exact (ComputableInPolyTime.id'.prod computableInPolyTime_remStepARun).trans
    computableInPolyTime_remStepAFromOpt

private theorem computableInPolyTime_remPhaseBToOnesArgs :
    ComputableInPolyTime remPhaseBToOnesArgs encRemB
      (encPair (encPair encUnary encUnary)
        (encPair (encList encGateCode) (encPair encBits (encPair encBits encBits)))) := by
  have hinfo : ComputableInPolyTime (fun st : RemPhaseB => st.1) encRemB encRemInfo :=
    ComputableInPolyTime.fst _ _
  have hi1 : ComputableInPolyTime (fun i : RemStepInfo => i.1) encRemInfo _ :=
    ComputableInPolyTime.fst _ _
  have hi2 : ComputableInPolyTime (fun i : RemStepInfo => i.2) encRemInfo _ :=
    ComputableInPolyTime.snd _ _
  have hi11 : ComputableInPolyTime (fun i : RemStepInfo => i.1.1) encRemInfo _ :=
    (ComputableInPolyTime.fst _ encQuantumCircuit).comp hi1
  have hi12 : ComputableInPolyTime (fun i : RemStepInfo => i.1.2) encRemInfo encQuantumCircuit :=
    (ComputableInPolyTime.snd _ encQuantumCircuit).comp hi1
  have hn : ComputableInPolyTime (fun st : RemPhaseB => st.1.1.1.2) encRemB encUnary :=
    ((ComputableInPolyTime.snd encUnary encUnary).comp hi11).comp hinfo
  have hw : ComputableInPolyTime (fun st : RemPhaseB => st.1.1.2.1) encRemB encUnary :=
    ((ComputableInPolyTime.fst encUnary (encList encGateCode)).comp hi12).comp hinfo
  have hgs : ComputableInPolyTime (fun st : RemPhaseB => st.1.1.2.2)
      encRemB (encList encGateCode) :=
    ((ComputableInPolyTime.snd encUnary (encList encGateCode)).comp hi12).comp hinfo
  have hh : ComputableInPolyTime (fun st : RemPhaseB => st.1.2.1) encRemB encUnary :=
    ((ComputableInPolyTime.fst encUnary encBits).comp hi2).comp hinfo
  have hy : ComputableInPolyTime (fun st : RemPhaseB => st.1.2.2) encRemB encBits :=
    ((ComputableInPolyTime.snd encUnary encBits).comp hi2).comp hinfo
  have hpi : ComputableInPolyTime (fun st : RemPhaseB => st.2.1) encRemB encBits :=
    (ComputableInPolyTime.fst encBits _).comp (ComputableInPolyTime.snd encRemInfo _)
  exact (hn.prod hw).prod
    (hgs.prod (hy.prod ((ComputableInPolyTime.bitsTakeWithInput hpi hh).prod
      (ComputableInPolyTime.bitsDropWithInput hpi hh))))

private theorem computableInPolyTime_remNextAccStep :
    ComputableInPolyTime remNextAccStep (encPair (encPair encNat encNat) (encPair encBool encBool))
      (encPair encNat encNat) := by
  let encS := encPair (encPair encNat encNat) (encPair encBool encBool)
  have hpos : ComputableInPolyTime (fun q : (ℕ × ℕ) × (Bool × Bool) => q.1.1) encS encNat :=
    (ComputableInPolyTime.fst encNat encNat).comp
      (ComputableInPolyTime.fst (encPair encNat encNat) (encPair encBool encBool))
  have hneg : ComputableInPolyTime (fun q : (ℕ × ℕ) × (Bool × Bool) => q.1.2) encS encNat :=
    (ComputableInPolyTime.snd encNat encNat).comp
      (ComputableInPolyTime.fst (encPair encNat encNat) (encPair encBool encBool))
  have hok : ComputableInPolyTime (fun q : (ℕ × ℕ) × (Bool × Bool) => q.2.1) encS encBool :=
    (ComputableInPolyTime.fst encBool encBool).comp
      (ComputableInPolyTime.snd (encPair encNat encNat) (encPair encBool encBool))
  have hsgn : ComputableInPolyTime (fun q : (ℕ × ℕ) × (Bool × Bool) => q.2.2) encS encBool :=
    (ComputableInPolyTime.snd encBool encBool).comp
      (ComputableInPolyTime.snd (encPair encNat encNat) (encPair encBool encBool))
  have hpos1 := ComputableInPolyTime.ite'
    (ComputableInPolyTime.bool_and' hok (ComputableInPolyTime.bool_not.comp hsgn))
    (ComputableInPolyTime.binary_add' hpos (.const 1)) hpos
  have hneg1 := ComputableInPolyTime.ite'
    (ComputableInPolyTime.bool_and' hok hsgn)
    (ComputableInPolyTime.binary_add' hneg (.const 1)) hneg
  exact hpos1.prod hneg1

private theorem computableInPolyTime_remNextAcc :
    ComputableInPolyTime remNextAcc encRemB (encPair encNat encNat) := by
  have hacc : ComputableInPolyTime (fun st : RemPhaseB => st.2.2) encRemB (encPair encNat encNat) :=
    (ComputableInPolyTime.snd encBits _).comp (ComputableInPolyTime.snd encRemInfo _)
  have hpr := computableInPolyTime_onesPairCheck.comp computableInPolyTime_remPhaseBToOnesArgs
  exact computableInPolyTime_remNextAccStep.comp (hacc.prod hpr)

private theorem computableInPolyTime_remAfterPass (B : ℕ) :
    ComputableInPolyTime (remAfterPass B) (encPair encRemB (encPair encNat encNat)) encBool := by
  let encQ := encPair encRemB (encPair encNat encNat)
  have hh : ComputableInPolyTime (fun q : RemPhaseB × (ℕ × ℕ) => q.1.1.2.1) encQ encUnary :=
    (ComputableInPolyTime.fst encUnary encBits).comp
      ((ComputableInPolyTime.snd _ (encPair encUnary encBits)).comp
        ((ComputableInPolyTime.fst encRemInfo _).comp (ComputableInPolyTime.fst _ _)))
  have hpos1 : ComputableInPolyTime (fun q : RemPhaseB × (ℕ × ℕ) => q.2.1) encQ encNat :=
    (ComputableInPolyTime.fst encNat encNat).comp (ComputableInPolyTime.snd _ _)
  have hneg1 : ComputableInPolyTime (fun q : RemPhaseB × (ℕ × ℕ) => q.2.2) encQ encNat :=
    (ComputableInPolyTime.snd encNat encNat).comp (ComputableInPolyTime.snd _ _)
  have hlt : ComputableInPolyTime (fun q : RemPhaseB × (ℕ × ℕ) =>
      decide (B * q.2.1 < B * q.2.2 + 2 ^ q.1.1.2.1)) encQ encBool :=
    ComputableInPolyTime.binary_lt'
      (ComputableInPolyTime.binary_mul' (.const B) hpos1)
      (ComputableInPolyTime.binary_add'
        (ComputableInPolyTime.binary_mul' (.const B) hneg1)
        (ComputableInPolyTime.binary_two_pow.comp hh))
  exact polyEq (remAfterPass B) (ComputableInPolyTime.bool_not.comp hlt) fun q => by
    dsimp only [Function.comp_apply, remAfterPass]
    by_cases hlt' : B * q.2.1 < B * q.2.2 + 2 ^ q.1.1.2.1
    · have hnot : ¬ (B * q.2.2 + 2 ^ q.1.1.2.1 ≤ B * q.2.1) := by omega
      simp [hlt', hnot]
    · have hle : B * q.2.2 + 2 ^ q.1.1.2.1 ≤ B * q.2.1 := by omega
      simp [hlt', hle]

private theorem computableInPolyTime_remAfterSomePi :
    ComputableInPolyTime remAfterSomePi
      (encPair (encPair encRemB (encPair encNat encNat)) encBits) (encOption encRemS) := by
  let encQ := encPair encRemB (encPair encNat encNat)
  have hrinfo : ComputableInPolyTime (fun r : (RemPhaseB × (ℕ × ℕ)) × List Bool => r.1.1.1)
      (encPair encQ encBits) encRemInfo :=
    (ComputableInPolyTime.fst encRemInfo _).comp
      ((ComputableInPolyTime.fst encRemB _).comp (ComputableInPolyTime.fst _ _))
  have hrpi : ComputableInPolyTime (fun r : (RemPhaseB × (ℕ × ℕ)) × List Bool => r.2)
      (encPair encQ encBits) encBits := ComputableInPolyTime.snd _ _
  have hracc : ComputableInPolyTime (fun r : (RemPhaseB × (ℕ × ℕ)) × List Bool => r.1.2)
      (encPair encQ encBits) (encPair encNat encNat) :=
    (ComputableInPolyTime.snd encRemB _).comp (ComputableInPolyTime.fst _ _)
  exact (ComputableInPolyTime.optionSome encRemS).comp
    ((ComputableInPolyTime.sumInr encRemA encRemB).comp (hrinfo.prod (hrpi.prod hracc)))

private theorem computableInPolyTime_remAfterNextYInfo (B : ℕ) :
    ComputableInPolyTime (remAfterNextYInfo B)
      (encPair (encPair encRemB (encPair encNat encNat)) encBits) encRemInfo := by
  let encQ := encPair encRemB (encPair encNat encNat)
  have hfstQ : ComputableInPolyTime
      (fun r : (RemPhaseB × (ℕ × ℕ)) × List Bool => r.1) (encPair encQ encBits) encQ :=
    ComputableInPolyTime.fst _ _
  have hi1 : ComputableInPolyTime (fun r : (RemPhaseB × (ℕ × ℕ)) × List Bool => r.1.1.1.1)
      (encPair encQ encBits) _ :=
    (ComputableInPolyTime.fst _ (encPair encUnary encBits)).comp
      ((ComputableInPolyTime.fst encRemInfo _).comp
        ((ComputableInPolyTime.fst encRemB _).comp hfstQ))
  have hrem : ComputableInPolyTime (fun r : (RemPhaseB × (ℕ × ℕ)) × List Bool => r.1.1.1.1.1.1)
      (encPair encQ encBits) encUnary :=
    (ComputableInPolyTime.fst encUnary encUnary).comp
      ((ComputableInPolyTime.fst _ encQuantumCircuit).comp hi1)
  have hn : ComputableInPolyTime (fun r : (RemPhaseB × (ℕ × ℕ)) × List Bool => r.1.1.1.1.1.2)
      (encPair encQ encBits) encUnary :=
    (ComputableInPolyTime.snd encUnary encUnary).comp
      ((ComputableInPolyTime.fst _ encQuantumCircuit).comp hi1)
  have hU : ComputableInPolyTime (fun r : (RemPhaseB × (ℕ × ℕ)) × List Bool => r.1.1.1.1.2)
      (encPair encQ encBits) encQuantumCircuit :=
    (ComputableInPolyTime.snd _ encQuantumCircuit).comp hi1
  have hh : ComputableInPolyTime (fun r : (RemPhaseB × (ℕ × ℕ)) × List Bool => r.1.1.1.2.1)
      (encPair encQ encBits) encUnary :=
    (ComputableInPolyTime.fst encUnary encBits).comp
      ((ComputableInPolyTime.snd _ (encPair encUnary encBits)).comp
        ((ComputableInPolyTime.fst encRemInfo _).comp
          ((ComputableInPolyTime.fst encRemB _).comp hfstQ)))
  have hy : ComputableInPolyTime (fun r : (RemPhaseB × (ℕ × ℕ)) × List Bool => r.2)
      (encPair encQ encBits) encBits := ComputableInPolyTime.snd _ _
  have hrrem' := ComputableInPolyTime.ite' ((computableInPolyTime_remAfterPass B).comp hfstQ)
    (ComputableInPolyTime.unary_sub.comp (hrem.prod (.const 1))) hrem
  exact ((hrrem'.prod hn).prod hU).prod (hh.prod hy)

private theorem computableInPolyTime_remAfterNextY (B : ℕ) :
    ComputableInPolyTime (remAfterNextY B) (encPair encRemB (encPair encNat encNat))
      (encOption encRemS) := by
  let encQ := encPair encRemB (encPair encNat encNat)
  have hy : ComputableInPolyTime (fun q : RemPhaseB × (ℕ × ℕ) => q.1.1.2.2) encQ encBits :=
    (ComputableInPolyTime.snd encUnary encBits).comp
      ((ComputableInPolyTime.snd _ (encPair encUnary encBits)).comp
        ((ComputableInPolyTime.fst encRemInfo _).comp (ComputableInPolyTime.fst _ _)))
  have hh : ComputableInPolyTime (fun r : (RemPhaseB × (ℕ × ℕ)) × List Bool => r.1.1.1.2.1)
      (encPair encQ encBits) encUnary :=
    (ComputableInPolyTime.fst encUnary encBits).comp
      ((ComputableInPolyTime.snd _ (encPair encUnary encBits)).comp
        ((ComputableInPolyTime.fst encRemInfo _).comp
          ((ComputableInPolyTime.fst encRemB _).comp (ComputableInPolyTime.fst encQ encBits))))
  have h2h : ComputableInPolyTime
      (fun r : (RemPhaseB × (ℕ × ℕ)) × List Bool => 2 * r.1.1.1.2.1)
      (encPair encQ encBits) encUnary :=
    polyEq (fun r : (RemPhaseB × (ℕ × ℕ)) × List Bool => 2 * r.1.1.1.2.1)
      (ComputableInPolyTime.unary_add.comp (hh.prod hh)) fun _ => (Nat.two_mul _).symm
  have hrep : ComputableInPolyTime
      (fun r : (RemPhaseB × (ℕ × ℕ)) × List Bool => List.replicate (2 * r.1.1.1.2.1) false)
      (encPair encQ encBits) encBits :=
    (ComputableInPolyTime.bitsReplicate false).comp h2h
  have hsome : ComputableInPolyTime (remAfterNextYSome B)
      (encPair encQ encBits) (encOption encRemS) :=
    (ComputableInPolyTime.optionSome encRemS).comp
      ((ComputableInPolyTime.sumInr encRemA encRemB).comp
        ((computableInPolyTime_remAfterNextYInfo B).prod (hrep.prod (.const (0, 0)))))
  exact ComputableInPolyTime.optionElimWithInput (computableInPolyTime_nextFixedBits.comp hy)
    (.const none) hsome

private theorem computableInPolyTime_remStepAfterAcc (B : ℕ) :
    ComputableInPolyTime (remStepAfterAcc B) (encPair encRemB (encPair encNat encNat))
      (encOption encRemS) := by
  let encQ := encPair encRemB (encPair encNat encNat)
  have hpi : ComputableInPolyTime (fun q : RemPhaseB × (ℕ × ℕ) => q.1.2.1) encQ encBits :=
    (ComputableInPolyTime.fst encBits _).comp
      ((ComputableInPolyTime.snd encRemInfo _).comp (ComputableInPolyTime.fst _ _))
  have hrem : ComputableInPolyTime (fun q : RemPhaseB × (ℕ × ℕ) => q.1.1.1.1.1) encQ encUnary :=
    (ComputableInPolyTime.fst encUnary encUnary).comp
      ((ComputableInPolyTime.fst _ encQuantumCircuit).comp
        ((ComputableInPolyTime.fst _ (encPair encUnary encBits)).comp
          ((ComputableInPolyTime.fst encRemInfo _).comp (ComputableInPolyTime.fst _ _))))
  have hnonePi := ComputableInPolyTime.ite'
    (ComputableInPolyTime.bool_and' (computableInPolyTime_remAfterPass B)
      (hrem.decide_eq' (.const 0)))
    (.const none) (computableInPolyTime_remAfterNextY B)
  exact ComputableInPolyTime.optionElimWithInput (computableInPolyTime_nextFixedBits.comp hpi)
    hnonePi computableInPolyTime_remAfterSomePi

private theorem computableInPolyTime_remStepS (B : ℕ) :
    ComputableInPolyTime (remStepS B) encRemS (encOption encRemS) :=
  ComputableInPolyTime.sumElim computableInPolyTime_remStepA
    ((computableInPolyTime_remStepAfterAcc B).comp
      (ComputableInPolyTime.id'.prod computableInPolyTime_remNextAcc))

private theorem filter_card_add_ite (f : ℕ → Bool) (m : ℕ) :
    (if f m then (Finset.filter (fun k => f k) (Finset.range m)).card + 1
     else (Finset.filter (fun k => f k) (Finset.range m)).card) =
      (Finset.filter (fun k => f k) (Finset.range (m + 1))).card := by
  rw [Finset.range_add_one, Finset.filter_insert]
  split_ifs <;> simp [Finset.card_insert_of_notMem, Nat.add_comm]

private def remPosAcc (n : ℕ) (U : QuantumCircuitDesc) (j m : ℕ) : ℕ :=
  let h := hadamardCount U.2
  (Finset.filter (fun k : ℕ =>
    let piPair := bitsOfNat (2 * h) k
    let pr := onesPairCheck n U.1 U.2 (bitsOfNat n j) (piPair.take h) (piPair.drop h)
    pr.1 && !pr.2) (Finset.range m)).card

private def remNegAcc (n : ℕ) (U : QuantumCircuitDesc) (j m : ℕ) : ℕ :=
  let h := hadamardCount U.2
  (Finset.filter (fun k : ℕ =>
    let piPair := bitsOfNat (2 * h) k
    let pr := onesPairCheck n U.1 U.2 (bitsOfNat n j) (piPair.take h) (piPair.drop h)
    pr.1 && pr.2) (Finset.range m)).card

private theorem remPosAcc_zero (n : ℕ) (U : QuantumCircuitDesc) (j : ℕ) :
    remPosAcc n U j 0 = 0 := by simp [remPosAcc]

private theorem remNegAcc_zero (n : ℕ) (U : QuantumCircuitDesc) (j : ℕ) :
    remNegAcc n U j 0 = 0 := by simp [remNegAcc]

private theorem remNextAcc_eq (rem n : ℕ) (U : QuantumCircuitDesc) (j m : ℕ) :
    remNextAcc ((((rem, n), U), (hadamardCount U.2, bitsOfNat n j)),
      (bitsOfNat (2 * hadamardCount U.2) m, (remPosAcc n U j m, remNegAcc n U j m))) =
      (remPosAcc n U j (m + 1), remNegAcc n U j (m + 1)) := by
  dsimp only [remNextAcc, remNextAccStep, remPhaseBToOnesArgs, remPosAcc, remNegAcc]
  refine Prod.ext (filter_card_add_ite (fun k =>
    let piPair := bitsOfNat (2 * hadamardCount U.2) k
    let pr := onesPairCheck n U.1 U.2 (bitsOfNat n j)
      (piPair.take (hadamardCount U.2)) (piPair.drop (hadamardCount U.2))
    pr.1 && !pr.2) m)
    (filter_card_add_ite (fun k =>
    let piPair := bitsOfNat (2 * hadamardCount U.2) k
    let pr := onesPairCheck n U.1 U.2 (bitsOfNat n j)
      (piPair.take (hadamardCount U.2)) (piPair.drop (hadamardCount U.2))
    pr.1 && pr.2) m)

private theorem outputProb_ge_one_div_iff_acc {n B : ℕ} (hB : 0 < B) (U : QuantumCircuitDesc)
    (hw : 0 < U.1) (hn : n ≤ U.1) (hgs : ∀ g ∈ U.2, g.WellFormed U.1) (j : ℕ) :
    1 / (B : ℝ) ≤ U.outputProb (bitsOfNat n j) ↔
      B * remNegAcc n U j (2 ^ (2 * hadamardCount U.2)) + 2 ^ hadamardCount U.2 ≤
        B * remPosAcc n U j (2 ^ (2 * hadamardCount U.2)) :=
  outputProb_ge_one_div_iff hB U hw hn hgs (bitsOfNat n j) (length_bitsOfNat n j)

private theorem remAfterPass_eq {n B h M : ℕ} (hB : 0 < B) {U : QuantumCircuitDesc}
    (hU : U.WellFormed n) (hh : h = hadamardCount U.2) (hM : M = 2 ^ (2 * h))
    (rem j : ℕ) (pi : List Bool) (acc : ℕ × ℕ) :
    remAfterPass B (((((rem, n), U), (h, bitsOfNat n j)), (pi, acc)),
      (remPosAcc n U j M, remNegAcc n U j M)) =
      decide (1 / (B : ℝ) ≤ U.outputProb (bitsOfNat n j)) := by
  subst hh hM
  dsimp only [remAfterPass]
  rw [decide_eq_decide]
  exact (outputProb_ge_one_div_iff_acc hB U hU.1 hU.2.1 hU.2.2 j).symm

private noncomputable def remTrajPt (B : ℕ) (p : ℕ × List Bool) (x : List Bool)
    (U : QuantumCircuitDesc) (s_halt step : ℕ) : RemState :=
  let n := x.length
  let h := hadamardCount U.2
  let M := 2 ^ (2 * h)
  let pass (j : ℕ) : Bool := decide (1 / (B : ℝ) ≤ U.outputProb (bitsOfNat n j))
  if step < s_halt then Sum.inl ((p.1, step + 1), p.2)
  else
    let t := step - s_halt
    let j := t / M
    let m := t % M
    let rem := p.1 - ((Finset.range j).filter fun i => pass i = true).card
    Sum.inr ((((rem, n), U), (h, bitsOfNat n j)),
      (bitsOfNat (2 * h) m, (remPosAcc n U j m, remNegAcc n U j m)))

private theorem remTrajPt_succ {B : ℕ} (hB_pos : 0 < B) (p : ℕ × List Bool) (x : List Bool)
    (U : QuantumCircuitDesc) (s_halt : ℕ)
    (hs_none : ∀ s < s_halt, universalTMRunFor p.2 s = none)
    (hs_halt : ∃ out, universalTMRunFor p.2 s_halt = some out ∧
      decodeQCOutputDesc? out = some (x.length, U))
    (hU_wf : U.WellFormed x.length)
    (hp_eq : p.1 = (Finset.filter (fun j : ℕ =>
      decide (1 / (B : ℝ) ≤ U.outputProb (bitsOfNat x.length j)))
      (Finset.range (bitsVal x))).card)
    {step : ℕ}
    (hlt : step < s_halt + bitsVal x * 2 ^ (2 * hadamardCount U.2) +
      (2 ^ (2 * hadamardCount U.2) - 1)) :
    remStepS B (remTrajPt B p x U s_halt step) =
      some (remTrajPt B p x U s_halt (step + 1)) := by
  by_cases hA1 : step + 1 < s_halt
  · have hA0 : step < s_halt := by omega
    have hnone := hs_none (step + 1) hA1
    dsimp only [remTrajPt]
    rw [ite_eq_left hA0, ite_eq_left hA1]
    simp [remStepS, remStepA, remStepAFromOpt, remStepANone, hnone]
  · by_cases hA0 : step < s_halt
    · have heq : step + 1 = s_halt := by omega
      obtain ⟨out, hout, hdec⟩ := hs_halt
      dsimp only [remTrajPt]
      rw [ite_eq_left hA0, ite_eq_right hA1]
      simp only [remStepS, Sum.elim_inl, remStepA, remStepAFromOpt,
        remStepAOnOut, remStepAFromQC, remStepAInfo]
      rw [heq, hout, Option.elim_some, hdec, Option.elim_some]
      simp [bitsOfNat_zero, remPosAcc_zero, remNegAcc_zero]
    · have hA1' : ¬ (step + 1 < s_halt) := by omega
      dsimp only [remTrajPt]
      rw [ite_eq_right hA0, ite_eq_right hA1']
      dsimp only [remStepS, Sum.elim_inr]
      set n := x.length
      set h := hadamardCount U.2
      set M := 2 ^ (2 * h)
      have hMpos : 0 < M := by positivity
      set t := step - s_halt
      set j := t / M
      set m := t % M
      rw [remNextAcc_eq]
      have hm_lt : m < M := Nat.mod_lt t hMpos
      have ht1 : step + 1 - s_halt = t + 1 := by omega
      have hpi_next := nextFixedBits_bitsOfNat (L := 2 * h) (k := m) hm_lt
      dsimp only [remStepAfterAcc]
      rw [hpi_next]
      by_cases hm1 : m + 1 < M
      · rw [ite_eq_left hm1, Option.elim_some]
        dsimp only [remAfterSomePi]
        have hdiv : (step + 1 - s_halt) / M = j := by
          rw [ht1, show t = M * j + m from (Nat.div_add_mod t M).symm,
            add_assoc, Nat.mul_add_div hMpos, Nat.div_eq_of_lt hm1, add_zero]
        have hmod : (step + 1 - s_halt) % M = m + 1 := by
          rw [ht1, show t = M * j + m from (Nat.div_add_mod t M).symm,
            add_assoc, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hm1]
        rw [hdiv, hmod]
      · rw [ite_eq_right hm1, Option.elim_none]
        have hm_eq : m + 1 = M := by omega
        have ht1_eq : step + 1 - s_halt = (j + 1) * M := by
          have hdm := Nat.div_add_mod t M
          rw [ht1, ← hdm, Nat.mul_comm M j, add_assoc, hm_eq]
          ring
        have hdiv : (step + 1 - s_halt) / M = j + 1 := by rw [ht1_eq, Nat.mul_div_left _ hMpos]
        have hmod : (step + 1 - s_halt) % M = 0 := by rw [ht1_eq, Nat.mul_mod_left]
        have hj_lt_K : j < bitsVal x := by
          have hdm := Nat.div_add_mod t M
          rw [Nat.mul_comm M j] at hdm
          have hle : j * M + m < bitsVal x * M + (M - 1) := by omega
          by_contra hge
          push Not at hge
          have hmul : bitsVal x * M ≤ j * M := Nat.mul_le_mul_right M hge
          omega
        have hj_lt_pow : j < 2 ^ n := lt_trans hj_lt_K (bitsVal_lt_two_pow x)
        have hy_next := nextFixedBits_bitsOfNat (L := n) (k := j) hj_lt_pow
        have hj1_lt_pow : j + 1 < 2 ^ n := lt_of_le_of_lt hj_lt_K (bitsVal_lt_two_pow x)
        rw [ite_eq_left hj1_lt_pow] at hy_next
        dsimp only [remAfterNextY, remAfterNextYSome, remAfterNextYInfo]
        rw [hm_eq]
        simp only [remAfterPass_eq hB_pos hU_wf
          (rfl : h = hadamardCount U.2) (rfl : M = 2 ^ (2 * h))]
        have hrem_pos : ∀ (hpj : 1 / (B : ℝ) ≤ U.outputProb (bitsOfNat n j)),
            p.1 - (Finset.filter (fun i =>
              decide (1 / (B : ℝ) ≤ U.outputProb (bitsOfNat n i)))
              (Finset.range j)).card ≠ 0 := by
          intro hpj
          have hsub : Finset.filter (fun i =>
                decide (1 / (B : ℝ) ≤ U.outputProb (bitsOfNat n i))) (Finset.range (j + 1)) ⊆
              Finset.filter (fun i =>
                decide (1 / (B : ℝ) ≤ U.outputProb (bitsOfNat n i)))
                (Finset.range (bitsVal x)) := by
            intro i hi
            simp only [Finset.mem_filter, Finset.mem_range] at hi ⊢
            exact ⟨lt_of_lt_of_le hi.1 hj_lt_K, hi.2⟩
          have hcard := Finset.card_le_card hsub
          rw [Finset.range_add_one, Finset.filter_insert,
            ite_eq_left (decide_eq_true hpj), Finset.card_insert_of_notMem (by simp)] at hcard
          omega
        rcases le_or_gt (1 / (B : ℝ)) (U.outputProb (bitsOfNat n j)) with hpj | hpj
        · have hne0 := hrem_pos hpj
          simp only [decide_eq_true hpj, Bool.true_and, decide_eq_false hne0, Bool.false_eq_true,
            ↓reduceIte, hy_next, Option.elim_some, hdiv, hmod, Option.some.injEq, Sum.inr.injEq,
            Prod.mk.injEq, bitsOfNat_zero, remPosAcc_zero, remNegAcc_zero, and_true]
          rw [Finset.range_add_one, Finset.filter_insert, ite_eq_left (decide_eq_true hpj),
            Finset.card_insert_of_notMem (by simp)]
          omega
        · have hnot : ¬ (1 / (B : ℝ) ≤ U.outputProb (bitsOfNat n j)) := not_le_of_gt hpj
          simp only [decide_eq_false hnot, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
            hy_next, Option.elim_some, hdiv, hmod, Option.some.injEq, Sum.inr.injEq, Prod.mk.injEq,
            bitsOfNat_zero, remPosAcc_zero, remNegAcc_zero, and_true]
          rw [Finset.range_add_one, Finset.filter_insert, ite_eq_right (by simpa using hnot)]

private theorem remTrajPt_done {B : ℕ} (hB_pos : 0 < B) (p : ℕ × List Bool) (x : List Bool)
    (U : QuantumCircuitDesc) (s_halt : ℕ) (hU_wf : U.WellFormed x.length)
    (hU_prob : 1 / (B : ℝ) ≤ U.outputProb x)
    (hp_eq : p.1 = (Finset.filter (fun j : ℕ =>
      decide (1 / (B : ℝ) ≤ U.outputProb (bitsOfNat x.length j)))
      (Finset.range (bitsVal x))).card) :
    remStepS B (remTrajPt B p x U s_halt
      (s_halt + bitsVal x * 2 ^ (2 * hadamardCount U.2) +
        (2 ^ (2 * hadamardCount U.2) - 1))) = none := by
  dsimp only [remTrajPt]
  set n := x.length
  set h := hadamardCount U.2
  set M := 2 ^ (2 * h)
  have hMpos : 0 < M := by positivity
  set m := M - 1
  have hm_lt : m < M := Nat.sub_lt hMpos zero_lt_one
  have hr_ge : ¬ (s_halt + bitsVal x * M + m < s_halt) := by omega
  rw [ite_eq_right hr_ge]
  have ht_eq : (s_halt + bitsVal x * M + m) - s_halt = M * bitsVal x + m := by
    rw [Nat.add_assoc, Nat.add_sub_cancel_left, Nat.mul_comm]
  have hdiv : ((s_halt + bitsVal x * M + m) - s_halt) / M = bitsVal x := by
    rw [ht_eq, Nat.mul_add_div hMpos, Nat.div_eq_of_lt hm_lt, add_zero]
  have hmod : ((s_halt + bitsVal x * M + m) - s_halt) % M = m := by
    rw [ht_eq, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hm_lt]
  rw [hdiv, hmod]
  dsimp only [remStepS, Sum.elim_inr]
  rw [remNextAcc_eq]
  dsimp only [remStepAfterAcc]
  have hpi_next := nextFixedBits_bitsOfNat (L := 2 * h) (k := m) hm_lt
  have hm_not : ¬ (m + 1 < M) := by omega
  rw [ite_eq_right hm_not] at hpi_next
  rw [hpi_next, Option.elim_none, show m + 1 = M by omega]
  have hprob_x : 1 / (B : ℝ) ≤ U.outputProb (bitsOfNat n (bitsVal x)) := by
    simpa [n, bitsOfNat_bitsVal] using hU_prob
  have hrem0 : p.1 - (Finset.filter (fun i =>
      decide (1 / (B : ℝ) ≤ U.outputProb (bitsOfNat n i)))
      (Finset.range (bitsVal x))).card = 0 := by rw [hp_eq, Nat.sub_self]
  simp only [remAfterPass_eq hB_pos hU_wf (rfl : h = hadamardCount U.2)
    (rfl : M = 2 ^ (2 * h)), decide_eq_true hprob_x, hrem0, decide_true, Bool.and_self,
    ↓reduceIte]

/-- **Remark 1 (lower bound)**: for any fixed `ε > 0`, `C(x) ≤ QC^{t,ε}(x) + c` where `c`
depends only on `ε` (and not on `t` or `x`). -/
theorem plainC_le_QCTimeBounded_add (ε : ℝ) (hε : 0 < ε) :
    ∃ c : ℕ, ∀ (t : ℕ → ℕ) (x : List Bool), plainC x ≤ QCTimeBounded t ε x + c := by
  classical
  obtain ⟨B, hB_pos, hB_le⟩ : ∃ B : ℕ, 0 < B ∧ 1 / (B : ℝ) ≤ ε := by
    obtain ⟨B, hB⟩ := exists_nat_one_div_lt hε
    exact ⟨B + 1, Nat.succ_pos B, by exact_mod_cast hB.le⟩
  let R : ℕ × List Bool → Prop := fun p =>
    p.1 < B ∧ ∃ x : List Bool, ∃ U : QuantumCircuitDesc, ∃ s_halt : ℕ,
      1 ≤ s_halt ∧
      (∀ s < s_halt, universalTMRunFor p.2 s = none) ∧
      (∃ out, universalTMRunFor p.2 s_halt = some out ∧
        decodeQCOutputDesc? out = some (x.length, U)) ∧
      U.WellFormed x.length ∧
      1 / (B : ℝ) ≤ U.outputProb x ∧
      p.1 = (Finset.filter (fun j : ℕ =>
        decide (1 / (B : ℝ) ≤ U.outputProb (bitsOfNat x.length j)))
        (Finset.range (bitsVal x))).card
  choose xW UW sW hsW_pos hsW_none hsW_halt hUW_wf hUW_prob hpW_eq using fun p (hp : R p) => hp.2
  let rFun : ℕ × List Bool → ℕ := fun p =>
    if hp : R p then
      sW p hp + bitsVal (xW p hp) * 2 ^ (2 * hadamardCount (UW p hp).2) +
        (2 ^ (2 * hadamardCount (UW p hp).2) - 1)
    else 0
  let mkTraj : ∀ p (hp : R p), ℕ → RemState := fun p hp step =>
    remTrajPt B p (xW p hp) (UW p hp) (sW p hp) step
  let lFun : ℕ × List Bool → ℕ := fun p =>
    if hp : R p then
      (Finset.range (rFun p + 1)).sup fun i => (encRemS (mkTraj p hp i)).length + 1
    else 1
  have hmk0 : ∀ p (hp : R p), mkTraj p hp 0 = remInitS p := fun p hp => by
    have h0 := hsW_pos p hp
    simp [mkTraj, remTrajPt, remInitS]; omega
  have hmks : ∀ p (hp : R p), ∀ step < rFun p,
      remStepS B (mkTraj p hp step) = some (mkTraj p hp (step + 1)) := fun p hp step hlt => by
    dsimp only [rFun] at hlt
    rw [dite_eq_left hp] at hlt
    exact remTrajPt_succ hB_pos p (xW p hp) (UW p hp) (sW p hp) (hsW_none p hp) (hsW_halt p hp)
      (hUW_wf p hp) (hpW_eq p hp) hlt
  have hmkDone : ∀ p (hp : R p), remStepS B (mkTraj p hp (rFun p)) = none := fun p hp => by
    dsimp only [mkTraj, rFun]
    rw [dite_eq_left hp]
    exact remTrajPt_done hB_pos p (xW p hp) (UW p hp) (sW p hp) (hUW_wf p hp)
      (hUW_prob p hp) (hpW_eq p hp)
  have htraj_exists : ∀ p, R p → ∃ traj : ℕ → RemState,
      traj 0 = remInitS p ∧
      (∀ step < rFun p, remStepS B (traj step) = some (traj (step + 1))) ∧
      remStepS B (traj (rFun p)) = none ∧
      ∀ step ≤ rFun p, (encRemS (traj step)).length + 1 ≤ lFun p := fun p hp =>
    ⟨mkTraj p hp, hmk0 p hp, hmks p hp, hmkDone p hp, fun step hstep => by
      dsimp only [lFun]
      rw [dite_eq_left hp]
      exact Finset.le_sup (f := fun i => (encRemS (mkTraj p hp i)).length + 1)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hstep))⟩
  obtain ⟨c_tm, d_tm, k, State, hfinSt, tm, htm⟩ :=
    exists_iterateWhile_option decRemS computableInPolyTime_remInitS
      (computableInPolyTime_remStepS B) computableInPolyTime_remFinS htraj_exists
  obtain ⟨c_sim, ⟨Sim⟩⟩ := DescriptionMethod.exists_simulation_ofMultiTapeTM tm
  refine ⟨2 * B + 1 + c_sim, fun t x => ?_⟩
  rcases eq_or_ne (QCTimeBounded t ε x) ⊤ with htop | hne
  · simp [htop]
  · obtain ⟨k0, hk0⟩ := WithTop.ne_top_iff_exists.mp hne
    have hle_k0 : QCTimeBounded t ε x ≤ k0 := le_of_eq hk0.symm
    obtain ⟨P, U, hPlen, ⟨out, hout, hdec, hwf⟩, hprob⟩ := QCTimeBounded_le_natCast_iff.mp hle_k0
    have hP_pos : ∃ s ≥ 1, (universalTMRunFor P s).isSome := by
      have ht_pos : 1 ≤ t x.length := by
        rcases Nat.eq_zero_or_pos (t x.length) with h0 | hp <;> [simp [h0] at hout; omega]
      exact ⟨t x.length, ht_pos, Option.isSome_iff_exists.mpr ⟨out, hout⟩⟩
    let s_halt := Nat.find hP_pos
    have hs_spec := Nat.find_spec hP_pos
    have hs_le : s_halt ≤ t x.length :=
      Nat.find_le ⟨by rcases Nat.eq_zero_or_pos (t x.length) with h0 | hp <;>
        [simp [h0] at hout; omega], Option.isSome_iff_exists.mpr ⟨out, hout⟩⟩
    obtain ⟨out', hout'⟩ := Option.isSome_iff_exists.mp hs_spec.2
    have hout_eq : out' = out :=
      Option.some.inj ((universalTMRunFor_mono P hs_le hout').symm.trans hout)
    subst hout_eq
    have hs_none : ∀ s < s_halt, universalTMRunFor P s = none := by
      intro s hs
      rcases Nat.eq_zero_or_pos s with rfl | hs0
      · exact universalTMRunFor_zero P
      · have hnot := Nat.find_min hP_pos hs
        cases hb : universalTMRunFor P s with
        | none => rfl
        | some v => exact absurd ⟨hs0, by simp [hb]⟩ hnot
    let idx := (Finset.filter (fun j : ℕ =>
      decide (1 / (B : ℝ) ≤ U.outputProb (bitsOfNat x.length j)))
      (Finset.range (bitsVal x))).card
    have hidx_lt : idx < B := by
      let F_idx := Finset.filter (fun j : ℕ =>
        decide (1 / (B : ℝ) ≤ U.outputProb (bitsOfNat x.length j)))
        (Finset.range (bitsVal x + 1))
      let F := F_idx.image (bitsOfNat x.length)
      have hinj : Set.InjOn (bitsOfNat x.length) F_idx := by
        intro a ha b hb hab
        simp only [F_idx, Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at ha hb
        have ha_lt : a < 2 ^ x.length :=
          lt_of_le_of_lt (Nat.le_of_lt_succ ha.1) (bitsVal_lt_two_pow x)
        have hb_lt : b < 2 ^ x.length :=
          lt_of_le_of_lt (Nat.le_of_lt_succ hb.1) (bitsVal_lt_two_pow x)
        have h1 := congrArg bitsVal hab
        rw [bitsVal_bitsOfNat, bitsVal_bitsOfNat, Nat.mod_eq_of_lt ha_lt,
          Nat.mod_eq_of_lt hb_lt] at h1
        exact h1
      have hcardF : F.card = idx + 1 := by
        rw [Finset.card_image_of_injOn hinj]
        dsimp only [F_idx, idx]
        rw [Finset.range_add_one, Finset.filter_insert,
          ite_eq_left (decide_eq_true (by
            simpa [bitsOfNat_bitsVal] using hB_le.trans hprob)),
          Finset.card_insert_of_notMem (by simp)]
      have hsum_le : ∑ y ∈ F, U.outputProb y ≤ 1 := sum_outputProb_finset_le_one U hwf.2.1 F
        fun y hy => by
          obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hy
          exact length_bitsOfNat _ _
      have hsum_ge : (F.card : ℝ) * (1 / (B : ℝ)) ≤ ∑ y ∈ F, U.outputProb y := by
        calc (F.card : ℝ) * (1 / (B : ℝ))
            = ∑ _y ∈ F, (1 / (B : ℝ)) := by simp
          _ ≤ ∑ y ∈ F, U.outputProb y := by
            refine Finset.sum_le_sum fun y hy => ?_
            obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hy
            have hj' := (Finset.mem_filter.mp hj).2
            simpa using hj'
      have hle_B : (idx + 1 : ℝ) ≤ B := by
        have h1 : (idx + 1 : ℝ) * (1 / (B : ℝ)) ≤ 1 := by
          simpa [hcardF] using hsum_ge.trans hsum_le
        have hBpos : (0 : ℝ) < B := Nat.cast_pos.mpr hB_pos
        linarith [(div_le_iff₀ hBpos).mp (by simpa [one_div, div_eq_mul_inv] using h1)]
      exact_mod_cast (by linarith : (idx : ℝ) < B)
    have hR : R (idx, P) :=
      ⟨hidx_lt, x, U, s_halt, hs_spec.1, hs_none, ⟨out', hout', hdec⟩, hwf,
        hB_le.trans hprob, rfl⟩
    obtain ⟨traj, htraj0, htrajs, _, hcomp, _⟩ := htm (idx, P) hR
    have huniq : ∀ step ≤ rFun (idx, P), traj step = mkTraj (idx, P) hR step := by
      intro step hstep
      induction step with
      | zero => rw [htraj0, hmk0]
      | succ step ih =>
        have h1 := htrajs step (by omega)
        have h2 := ih (by omega)
        have h3 := hmks (idx, P) hR step (by omega)
        rw [h2] at h1
        exact Option.some.inj (h1.symm.trans h3)
    have hfin_end : remFinS (traj (rFun (idx, P))) = x := by
      rw [huniq _ le_rfl]
      dsimp only [rFun]
      rw [dite_eq_left hR]
      have hns : ¬ (sW (idx, P) hR + bitsVal (xW (idx, P) hR) *
          2 ^ (2 * hadamardCount (UW (idx, P) hR).2) +
          (2 ^ (2 * hadamardCount (UW (idx, P) hR).2) - 1) < sW (idx, P) hR) := by omega
      dsimp only [mkTraj, remTrajPt]
      rw [ite_eq_right hns]
      set M := 2 ^ (2 * hadamardCount (UW (idx, P) hR).2)
      have hMpos : 0 < M := by positivity
      have hm_lt : M - 1 < M := Nat.sub_lt hMpos zero_lt_one
      have hdiv : (sW (idx, P) hR + bitsVal (xW (idx, P) hR) * M + (M - 1) -
          sW (idx, P) hR) / M = bitsVal (xW (idx, P) hR) := by
        rw [Nat.add_assoc, Nat.add_sub_cancel_left, Nat.mul_comm (bitsVal (xW (idx, P) hR)) M,
          Nat.mul_add_div hMpos, Nat.div_eq_of_lt hm_lt, add_zero]
      dsimp only [remFinS, Sum.elim_inr]
      rw [hdiv]
      have hx_eq : xW (idx, P) hR = x := by
        obtain ⟨out2, hout2, hdec2⟩ := hsW_halt (idx, P) hR
        have h12 : out2 = out' := by
          rcases le_total (sW (idx, P) hR) s_halt with hle | hle
          · exact Option.some.inj ((universalTMRunFor_mono P hle hout2).symm.trans hout')
          · exact (Option.some.inj ((universalTMRunFor_mono P hle hout').symm.trans hout2)).symm
        rw [h12, hdec] at hdec2
        have hpair := Prod.ext_iff.mp (Option.some.inj hdec2)
        have hlen_eq : (xW (idx, P) hR).length = x.length := hpair.1.symm
        have hU_eq : UW (idx, P) hR = U := hpair.2.symm
        have hval_eq : bitsVal (xW (idx, P) hR) = bitsVal x := by
          by_contra hne
          have hprob2 : 1 / (B : ℝ) ≤
              U.outputProb (bitsOfNat x.length (bitsVal (xW (idx, P) hR))) := by
            rw [← hlen_eq, bitsOfNat_bitsVal, ← hU_eq]
            exact hUW_prob (idx, P) hR
          have hprob1 : 1 / (B : ℝ) ≤ U.outputProb (bitsOfNat x.length (bitsVal x)) := by
            rw [bitsOfNat_bitsVal]
            exact hB_le.trans hprob
          have hcard2 := hpW_eq (idx, P) hR
          rw [hU_eq, hlen_eq] at hcard2
          conv_lhs at hcard2 => dsimp only [idx]
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have hsub : insert (bitsVal (xW (idx, P) hR))
                (Finset.filter (fun j : ℕ =>
                  decide (1 / (B : ℝ) ≤ U.outputProb (bitsOfNat x.length j)))
                  (Finset.range (bitsVal (xW (idx, P) hR)))) ⊆
                Finset.filter (fun j : ℕ =>
                  decide (1 / (B : ℝ) ≤ U.outputProb (bitsOfNat x.length j)))
                  (Finset.range (bitsVal x)) := by
              intro j hj
              rcases Finset.mem_insert.mp hj with rfl | hj'
              · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, decide_eq_true hprob2⟩
              · have hjk := Finset.mem_filter.mp hj'
                exact Finset.mem_filter.mpr
                  ⟨Finset.mem_range.mpr ((Finset.mem_range.mp hjk.1).trans hlt), hjk.2⟩
            have hle_c := Finset.card_le_card hsub
            rw [Finset.card_insert_of_notMem (by simp)] at hle_c
            omega
          · have hsub : insert (bitsVal x)
                (Finset.filter (fun j : ℕ =>
                  decide (1 / (B : ℝ) ≤ U.outputProb (bitsOfNat x.length j)))
                  (Finset.range (bitsVal x))) ⊆
                Finset.filter (fun j : ℕ =>
                  decide (1 / (B : ℝ) ≤ U.outputProb (bitsOfNat x.length j)))
                  (Finset.range (bitsVal (xW (idx, P) hR))) := by
              intro j hj
              rcases Finset.mem_insert.mp hj with rfl | hj'
              · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hgt, decide_eq_true hprob1⟩
              · have hjk := Finset.mem_filter.mp hj'
                exact Finset.mem_filter.mpr
                  ⟨Finset.mem_range.mpr ((Finset.mem_range.mp hjk.1).trans hgt), hjk.2⟩
            have hle_c := Finset.card_le_card hsub
            rw [Finset.card_insert_of_notMem (by simp)] at hle_c
            omega
        exact bitsVal_inj hlen_eq hval_eq
      rw [hx_eq, bitsOfNat_bitsVal]
    rw [hfin_end] at hcomp
    have hcomp_tm : (ofMultiTapeTM tm).Produces (encPair encUnary encBits (idx, P)) x :=
      DescriptionMethod.ofMultiTapeTM_produces_iff.mpr hcomp
    have hcomp_univ : universalTM.Produces (Sim.compile (encPair encUnary encBits (idx, P))) x :=
      Sim.produces_compile hcomp_tm
    have hle_ecomp : universalTM.ecomplexity x ≤
        ((Sim.compile (encPair encUnary encBits (idx, P))).length : ℕ∞) :=
      DescriptionMethod.ecomplexity_le_length hcomp_univ
    have hlen_compile : (Sim.compile (encPair encUnary encBits (idx, P))).length ≤
        (encPair encUnary encBits (idx, P)).length + c_sim :=
      Sim.length_compile_le _
    have hlen_pair : (encPair encUnary encBits (idx, P)).length ≤ 2 * B + 1 + P.length := by
      simp only [encPair_apply, List.length_append, length_frame, encUnary_apply,
        List.length_replicate, encBits_apply]
      omega
    have htot :
        (Sim.compile (encPair encUnary encBits (idx, P))).length ≤ k0 + (2 * B + 1 + c_sim) :=
      by omega
    have hle_k0_cast : plainC x ≤ ((k0 + (2 * B + 1 + c_sim) : ℕ) : ℕ∞) := by
      change universalTM.ecomplexity x ≤ _
      exact hle_ecomp.trans (Nat.cast_le.mpr htot)
    have hk0' : (k0 : ℕ∞) = QCTimeBounded t ε x := hk0
    rw [Nat.cast_add, hk0'] at hle_k0_cast
    exact hle_k0_cast

end Papers.arxiv_2510_01953

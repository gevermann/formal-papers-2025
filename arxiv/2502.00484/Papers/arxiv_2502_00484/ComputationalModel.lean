module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Laurent Gourvès, Michael Lampis, Nikolaos
   Melissinos, Aris Pagourtzis, "Satisfactory Budget Division", arXiv:2502.00484,
   https://arxiv.org/abs/2502.00484. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Classes.NP.Witness
public import CslibFrontier.Computability.Complexity.Reduction
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import Papers.arxiv_2502_00484.Defs
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Fold
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Gcd
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Foundations.Data.Nat.BinarySize
import CslibFrontier.Foundations.Data.Nat.Bits
import CslibFrontier.Foundations.Data.Rat.Basic
import CslibFrontier.Tactic.EncLen
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Certified Multi-Tape Turing-Machine Computational Model for Budget Division

This module connects the real-valued satisfactory budget division model (`Defs.lean`) to the
multi-tape Turing-machine complexity framework of `Cslib` and `CslibFrontier` (`Cslib.Complexity.P`,
`Cslib.Complexity.NP`, `Cslib.Complexity.PolyTimeReducible`, `Cslib.Complexity.NPHard`,
`Cslib.Complexity.NPComplete`, and `Turing.MultiTapeTM.ComputableInPolyTime`) for the algorithmic
and complexity results of Sections 3, 4, 5, and Appendix 7.3 of Gourvès, Lampis, Melissinos, and
Pagourtzis (`arXiv:2502.00484`):

* **Rational encoding primitives**: `decoderIntBin`, `decoderRat`, unary rational encoding
  `encRatUnary` (with `computableInPolyTime_ratUnary_to_rat` and
  `computableInPolyTime_ratUnary_divNat`), and binary polynomial-time rational list summation
  `computableInPolyTime_rat_listSum`.
* **Encoded budget-division instances**: `RatBudgetInstance` and `MinBudgetInstance`, equipped with
  both standard binary numerical encodings (`encRatBudgetInstance`, `encMinBudgetInstance`) and
  Garey–Johnson unary numerical encodings (`encRatBudgetUnary`, `encMinBudgetUnary`) for strong
  NP-completeness (Theorems 4, 6, 7, 9, 11) and pseudopolynomial-time decidability (Theorem 5).
* **Exact `ℚ ↔ ℝ` bridge via Observation 1**: `toRealInstance`,
  `minBudgetSat_toRealInstance_iff`, `allAgentsSat_toRealInstance_iff`, and exact rational minimum
  budget `ratMinTotalBudget` — every real-valued feasible solution rounds down to a demand-valued
  solution in `{0} ∪ {d^i_j} ⊆ ℚ`, so feasibility, all-agents satisfaction, minimum total budget,
  and maximum utilitarian satisfaction over `ℝ` agree identically with their rational counterparts.
* **Decision languages & NP membership**: Definition 2 (`ALL-AGENTS-SAT(τ)`,
  `techreport.tex:825-826`) and Section 5 (`MIN-BUDGET-SAT(τ)`, `techreport.tex:1166-1425`) in both
  general and tight variants, with uniform `∈ NP` proofs under both binary and unary encodings, plus
  the optimization-to-decision hardness bridge `P_eq_NP_of_polyTime_minBudget`.
-/

public section

namespace Papers.arxiv_2502_00484

open Cslib Cslib.Complexity Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

/-! ### Rational decoders, unary rational encoding, and polynomial-time rational list sum -/

/-- Total polynomial-time decoder for sign-magnitude binary integers `encIntBin`. -/
def decoderIntBin : Decoder encIntBin where
  decode w := if w.headD false then -(ofBits w.tail : ℤ) else (ofBits w.tail : ℤ)
  decode_enc z := by
    have hbits : ofBits z.natAbs.bits = z.natAbs := Nat.foldr_bit_bits z.natAbs
    simp only [encIntBin_apply, List.headD_cons, List.tail_cons, hbits]
    by_cases h : z < 0
    · simp only [decide_eq_true h, ↓reduceIte]; omega
    · simp only [decide_eq_false h, Bool.false_eq_true, ↓reduceIte]; omega
  computable :=
    (intBin_signMagnitude' (headD (encA := encBool) (encL := encBits) false)
      (bitsToNat.comp bitsTail)).exists_degree

/-- Total polynomial-time decoder for binary-encoded rationals `encRat`. -/
def decoderRat : Decoder encRat where
  decode w :=
    let p := (decoderIntBin.pair Decoder.nat).decode w
    Rat.divInt p.1 (p.2 : ℤ)
  decode_enc q := by
    have hp : (decoderIntBin.pair Decoder.nat).decode (encRat q) = (q.num, q.den) :=
      (decoderIntBin.pair Decoder.nat).decode_enc (q.num, q.den)
    dsimp only
    rw [hp, Rat.divInt_eq_div, Int.cast_natCast, Rat.num_div_den]
  computable := by
    have hp := (decoderIntBin.pair Decoder.nat).computableInPolyTime
    exact (rat_divInt' hp.fst' (intBin_natCast.comp hp.snd')).exists_degree

/-- Raw unary representation `((q < 0, |q.num|), q.den)` of a rational number `q : ℚ`. -/
abbrev encRatUnaryData : (Bool × ℕ) × ℕ ↪ List Bool :=
  encPair (encPair encBool encUnary) encUnary

/-- Unary numerical encoding of `ℚ` (encoding the sign bit, unary `|q.num|`, and unary `q.den`),
following Garey and Johnson for strong NP-completeness and pseudopolynomial-time algorithms. -/
def encRatUnary : ℚ ↪ List Bool where
  toFun q := encRatUnaryData ((decide (q.num < 0), q.num.natAbs), q.den)
  inj' q₁ q₂ h := by
    have hp := encRatUnaryData.injective h
    have h1 := congrArg Prod.fst hp
    have hden : q₁.den = q₂.den := congrArg Prod.snd hp
    have hlt : q₁.num < 0 ↔ q₂.num < 0 := decide_eq_decide.mp (congrArg Prod.fst h1)
    have habs : q₁.num.natAbs = q₂.num.natAbs := congrArg Prod.snd h1
    exact Rat.ext (by omega) hden

/-- Unfolding of `encRatUnary`. -/
theorem encRatUnary_apply (q : ℚ) :
    encRatUnary q = encRatUnaryData ((decide (q.num < 0), q.num.natAbs), q.den) := by
  rfl

/-- Exact encoded bit length of `encRatUnary q`. -/
theorem length_encRatUnary (q : ℚ) :
    (encRatUnary q).length = 2 * q.num.natAbs + q.den + 7 := by
  have hb : ∀ b : Bool, (encBool b).length = 1 := fun b => by cases b <;> rfl
  simp only [encRatUnary_apply, length_encPair, hb, encUnary_apply, List.length_replicate]
  omega

/-- The denominator `q.den` is bounded above by `(encRatUnary q).length`. -/
theorem den_le_length_encRatUnary (q : ℚ) : q.den ≤ (encRatUnary q).length := by
  rw [length_encRatUnary]; omega

/-- Extracting the unary denominator `q.den` from `encRatUnary q` runs in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_ratUnary_den :
    ComputableInPolyTime Rat.den encRatUnary encUnary := by
  have hraw : ComputableInPolyTime
      (fun q : ℚ => ((decide (q.num < 0), q.num.natAbs), q.den)) encRatUnary encRatUnaryData :=
    ComputableInPolyTime.of_eq fun _ => rfl
  exact hraw.snd'

/-- Converting a unary-encoded rational (`encRatUnary`) to standard binary encoding (`encRat`)
is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_ratUnary_to_rat :
    ComputableInPolyTime (fun q : ℚ => q) encRatUnary encRat := by
  have hraw : ComputableInPolyTime
      (fun q : ℚ => ((decide (q.num < 0), q.num.natAbs), q.den)) encRatUnary encRatUnaryData :=
    ComputableInPolyTime.of_eq fun _ => rfl
  have hnum : ComputableInPolyTime
      (fun q : ℚ => if decide (q.num < 0) then -(q.num.natAbs : ℤ) else (q.num.natAbs : ℤ))
      encRatUnary encIntBin :=
    intBin_signMagnitude' hraw.fst'.fst' (unary_to_binary.comp hraw.fst'.snd')
  have hden : ComputableInPolyTime Rat.den encRatUnary encNat :=
    unary_to_binary.comp hraw.snd'
  refine (hnum.prod hden).of_enc_eq fun q => ?_
  rw [encRat_apply]
  refine congrArg encRatData (Prod.ext ?_ rfl)
  by_cases h : q.num < 0
  · simp only [decide_eq_true h, ↓reduceIte]; omega
  · simp only [decide_eq_false h, Bool.false_eq_true, ↓reduceIte]; omega

/-- Forming the nonnegative rational quotient `(a : ℚ) / (b : ℚ)` from two unary naturals `(a, b)`
is computable in polynomial time with output in `encRatUnary`. -/
@[fun_prop]
theorem computableInPolyTime_ratUnary_divNat :
    ComputableInPolyTime (fun p : ℕ × ℕ => (p.1 : ℚ) / (p.2 : ℚ))
      (encPair encUnary encUnary) encRatUnary := by
  have ha_u := fst encUnary encUnary
  have hb_u := snd encUnary encUnary
  have ha_b := unary_to_binary.comp ha_u
  have hb_b := unary_to_binary.comp hb_u
  have hg : ComputableInPolyTime (fun p : ℕ × ℕ => Nat.gcd p.1 p.2)
      (encPair encUnary encUnary) encNat :=
    binary_gcd' ha_b hb_b
  have hnum_u : ComputableInPolyTime
      (fun p : ℕ × ℕ => if p.2 == 0 then 0 else min p.1 (p.1 / Nat.gcd p.1 p.2))
      (encPair encUnary encUnary) encUnary :=
    ite (unary_beq hb_u (const 0)) (const 0) (binary_min_unary' ha_u (binary_div' ha_b hg))
  have hden_u : ComputableInPolyTime
      (fun p : ℕ × ℕ => if p.2 == 0 then 1 else min p.2 (p.2 / Nat.gcd p.1 p.2))
      (encPair encUnary encUnary) encUnary :=
    ite (unary_beq hb_u (const 0)) (const 1) (binary_min_unary' hb_u (binary_div' hb_b hg))
  have hpair : ComputableInPolyTime
      (fun p : ℕ × ℕ =>
        ((false, if p.2 == 0 then 0 else min p.1 (p.1 / Nat.gcd p.1 p.2)),
          if p.2 == 0 then 1 else min p.2 (p.2 / Nat.gcd p.1 p.2)))
      (encPair encUnary encUnary) encRatUnaryData :=
    ((const false).prod hnum_u).prod hden_u
  refine hpair.of_enc_eq fun ⟨a, b⟩ => ?_
  rw [encRatUnary_apply]
  have hnn : ¬ (((a : ℚ) / (b : ℚ)).num < 0) :=
    not_lt.mpr (Rat.num_nonneg.mpr (by positivity))
  have hdiv : ((a : ℚ) / (b : ℚ)) = Rat.divInt (a : ℤ) (b : ℤ) := by
    rw [Rat.divInt_eq_div, Int.cast_natCast, Int.cast_natCast]
  by_cases hb0 : b = 0
  · subst hb0; simp
  · refine congrArg encRatUnaryData (Prod.ext (Prod.ext (decide_eq_false hnn) ?_) ?_)
    · have hb0' : (b : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hb0
      simp only [beq_iff_eq, hb0, ↓reduceIte, hdiv, Rat.natAbs_num_divInt, Int.natAbs_natCast,
        hb0', Nat.min_eq_right (Nat.div_le_self _ _)]
    · have hb0' : (b : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hb0
      simp only [beq_iff_eq, hb0, ↓reduceIte, hdiv, Rat.den_divInt, Int.natAbs_natCast, hb0',
        Int.gcd, Nat.gcd_comm a b, Nat.min_eq_right (Nat.div_le_self _ _)]

/-- Compositional helper for `computableInPolyTime_ratUnary_divNat`. -/
theorem computableInPolyTime_ratUnary_divNat' {α : Type} {enc : α ↪ List Bool} {a b : α → ℕ}
    (ha : ComputableInPolyTime a enc encUnary) (hb : ComputableInPolyTime b enc encUnary) :
    ComputableInPolyTime (fun x => (a x : ℚ) / (b x : ℚ)) enc encRatUnary := by
  have hab : ComputableInPolyTime (fun x => (a x, b x)) enc (encPair encUnary encUnary) :=
    ha.prod hb
  exact ComputableInPolyTime.comp
    (g := fun x => (a x, b x)) (f := fun p : ℕ × ℕ => (p.1 : ℚ) / (p.2 : ℚ))
    computableInPolyTime_ratUnary_divNat hab

/-- Numerator and denominator bounds for a left-fold sum of rationals of bounded height `M ≥ 1`. -/
private lemma rat_foldl_add_bounds {M : ℕ} (hM : 1 ≤ M) :
    ∀ (ys : List ℚ) (acc : ℚ) (k : ℕ),
      acc.num.natAbs ≤ k * M ^ k → acc.den ≤ M ^ k →
      (∀ q ∈ ys, q.num.natAbs ≤ M ∧ q.den ≤ M) →
      let s := ys.foldl (· + ·) acc
      s.num.natAbs ≤ (k + ys.length) * M ^ (k + ys.length) ∧
        s.den ≤ M ^ (k + ys.length)
  | [], acc, k, hn, hd, _ => by simpa using ⟨hn, hd⟩
  | q :: ys, acc, k, hn, hd, hys => by
    have ⟨hqn, hqd⟩ := hys q List.mem_cons_self
    have hacc_n : (acc + q).num.natAbs ≤ (k + 1) * M ^ (k + 1) := by
      calc
        (acc + q).num.natAbs ≤ acc.num.natAbs * q.den + q.num.natAbs * acc.den :=
          Rat.natAbs_num_add_le acc q
        _ ≤ (k * M ^ k) * M + M * M ^ k :=
          Nat.add_le_add (Nat.mul_le_mul hn hqd) (Nat.mul_le_mul hqn hd)
        _ = (k + 1) * M ^ (k + 1) := by rw [pow_succ]; ring
    have hacc_d : (acc + q).den ≤ M ^ (k + 1) := by
      calc
        (acc + q).den ≤ acc.den * q.den := Rat.den_add_le acc q
        _ ≤ M ^ k * M := Nat.mul_le_mul hd hqd
        _ = M ^ (k + 1) := (pow_succ M k).symm
    have ih := rat_foldl_add_bounds hM ys (acc + q) (k + 1) hacc_n hacc_d
      (fun r hr => hys r (List.mem_cons_of_mem _ hr))
    simpa [List.foldl_cons, Nat.add_assoc, Nat.add_comm 1 ys.length] using ih

/-- Exact polynomial-time binary summation of a list of rationals `List.sum : List ℚ → ℚ`. -/
@[fun_prop]
theorem computableInPolyTime_rat_listSum :
    ComputableInPolyTime (fun xs : List ℚ => xs.sum) (encList encRat) encRat := by
  have hfold : ComputableInPolyTime
      (fun xs : List ℚ => xs.foldl (· + ·) (0 : ℚ)) (encList encRat) encRat := by
    refine foldl' (encA := encRat) (encL := encList encRat) (encB := encRat)
      (list := id) (init := fun _ => (0 : ℚ)) (step := (· + ·)) id' (const 0) rat_add
      (B := fun xs =>
        let L := (encList encRat xs).length
        3 * L * L + 2 * L + 9)
      (by
        dsimp only
        exact (((((PolyBounded.const 3).mul .self).mul .self).add
          ((PolyBounded.const 2).mul .self)).add (.const 9)))
      fun xs i hi => ?_
    dsimp only
    set L := (encList encRat xs).length
    have hbound_elem : ∀ q ∈ xs.take i, q.num.natAbs ≤ 2 ^ L ∧ q.den ≤ 2 ^ L := by
      intro q hq
      have hmem : q ∈ xs := List.mem_of_mem_take hq
      have hqL : (encRat q).length ≤ L :=
        SizedListEncoding.length_elem_le (encA := encRat) (encL := encList encRat) xs q hmem
      have hpow : 2 ^ (encRat q).length ≤ 2 ^ L := Nat.pow_le_pow_right (by decide) hqL
      exact ⟨(natAbs_num_lt_two_pow_length_encRat q).le.trans hpow,
        (den_lt_two_pow_length_encRat q).le.trans hpow⟩
    have ⟨hsn, hsd⟩ := rat_foldl_add_bounds (M := 2 ^ L) (Nat.one_le_two_pow)
      (xs.take i) 0 0 (by simp) (by simp) hbound_elem
    simp only [zero_add] at hsn hsd
    have hlen_le : (xs.take i).length ≤ L :=
      (List.length_take_le' i xs).trans
        (SizedListEncoding.length_le (encA := encRat) (encL := encList encRat) xs)
    have hnum_pow : ((xs.take i).foldl (· + ·) 0).num.natAbs < 2 ^ ((L + 1) * L) := by
      by_cases h0 : (xs.take i).length = 0
      · have hnil : xs.take i = [] := List.eq_nil_of_length_eq_zero h0
        rw [hnil]; simp
      · have hk_lt : (xs.take i).length < 2 ^ L :=
          (Nat.lt_two_pow_self (n := (xs.take i).length)).trans_le
            (Nat.pow_le_pow_right (by decide) hlen_le)
        calc
          ((xs.take i).foldl (· + ·) 0).num.natAbs
            ≤ (xs.take i).length * (2 ^ L) ^ (xs.take i).length := hsn
          _ < 2 ^ L * (2 ^ L) ^ (xs.take i).length :=
            Nat.mul_lt_mul_of_pos_right hk_lt (by positivity)
          _ ≤ 2 ^ L * (2 ^ L) ^ L :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_right Nat.one_le_two_pow hlen_le)
          _ = 2 ^ ((L + 1) * L) := by rw [← pow_mul, ← pow_add]; congr 1; ring
    have hden_pow : ((xs.take i).foldl (· + ·) 0).den ≤ 2 ^ (L * L) := by
      calc
        ((xs.take i).foldl (· + ·) 0).den ≤ (2 ^ L) ^ (xs.take i).length := hsd
        _ ≤ (2 ^ L) ^ L := Nat.pow_le_pow_right Nat.one_le_two_pow hlen_le
        _ = 2 ^ (L * L) := (pow_mul 2 L L).symm
    have hnum_sz : ((xs.take i).foldl (· + ·) 0).num.natAbs.size ≤ (L + 1) * L :=
      Nat.size_le.mpr hnum_pow
    have hden_sz : ((xs.take i).foldl (· + ·) 0).den.size ≤ L * L + 1 :=
      Nat.size_le.mpr (hden_pow.trans_lt (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _)))
    calc
      (encRat ((xs.take i).foldl (· + ·) 0)).length
        = 2 * ((xs.take i).foldl (· + ·) 0).num.natAbs.size +
            ((xs.take i).foldl (· + ·) 0).den.size + 3 := length_encRat _
      _ ≤ 2 * ((L + 1) * L) + (L * L + 1) + 3 := by omega
      _ ≤ 3 * L * L + 2 * L + 9 := by linarith
  exact hfold.of_enc_eq fun xs => congrArg encRat List.sum_eq_foldl

/-- Compositional rule for `computableInPolyTime_rat_listSum`. -/
@[fun_prop]
theorem computableInPolyTime_rat_listSum' {α : Type} {enc : α ↪ List Bool} {f : α → List ℚ}
    (hf : ComputableInPolyTime f enc (encList encRat)) :
    ComputableInPolyTime (fun x => (f x).sum) enc encRat :=
  computableInPolyTime_rat_listSum.comp hf

/-- Computing the maximum of a list of nonnegative rationals (defaulting to `0` on `[]`) runs in
polynomial time under binary encoding `encList encRat`. -/
@[fun_prop]
theorem computableInPolyTime_rat_listMax0 :
    ComputableInPolyTime (fun xs : List ℚ => xs.foldl max (0 : ℚ)) (encList encRat) encRat := by
  have hstep : ComputableInPolyTime (fun p : ℚ × ℚ => max p.1 p.2)
      (encPair encRat encRat) encRat := by
    have hfn : (fun p : ℚ × ℚ => max p.1 p.2) =
        fun p => if decide (p.1 ≤ p.2) then p.2 else p.1 :=
      funext fun p => by simp [max_def]
    rw [hfn]
    exact ite (rat_le' (fst _ _) (snd _ _)) (snd _ _) (fst _ _)
  refine foldl' (encA := encRat) (encL := encList encRat) (encB := encRat)
    (list := id) (init := fun _ => (0 : ℚ)) (step := max) id' (const 0) hstep
    (B := fun xs => (encList encRat xs).length + 4)
    (PolyBounded.self.add (.const 4)) fun xs i _ => ?_
  have hmem : (xs.take i).foldl max (0 : ℚ) = 0 ∨ (xs.take i).foldl max (0 : ℚ) ∈ xs.take i := by
    have haux : ∀ (l : List ℚ) (acc : ℚ), l.foldl max acc = acc ∨ l.foldl max acc ∈ l := by
      intro l
      induction l with
      | nil => intro acc; exact Or.inl rfl
      | cons a l ih =>
        intro acc
        rw [List.foldl_cons]
        rcases ih (max acc a) with heq | hmem
        · rw [heq]
          rcases max_choice acc a with h1 | h2
          · exact Or.inl h1
          · exact Or.inr (h2.symm ▸ List.mem_cons_self)
        · exact Or.inr (List.mem_cons_of_mem _ hmem)
    exact haux (xs.take i) 0
  rcases hmem with h0 | hm
  · change (encRat ((xs.take i).foldl max 0)).length ≤ _
    rw [h0, length_encRat]
    simp
  · have h := SizedListEncoding.length_elem_le (encA := encRat) (encL := encList encRat)
      xs _ (List.mem_of_mem_take hm)
    exact h.trans (Nat.le_add_right _ 4)

/-! ### Encoded budget-division instances (`RatBudgetInstance` and `MinBudgetInstance`) -/

/-- Finite rational representation of a satisfactory budget division instance: the number of
projects `numProjects` (`m`) together with the `n × m` rational demand matrix `demands` (one list of
length `numProjects` per agent). -/
@[ext]
structure RatBudgetInstance where
  /-- Number of projects `m`. -/
  numProjects : ℕ
  /-- List of agents' rational demand vectors `(d^i_1, …, d^i_m)`. -/
  demands : List (List ℚ)
  deriving DecidableEq, Repr, Inhabited

/-- Standard binary multi-tape Turing-machine encoding of `RatBudgetInstance` (`numProjects` in
unary as the dimension of the allocation vector, all numerical demands `d^i_j` in binary `encRat`).
-/
enc_structure encRatBudgetInstance : RatBudgetInstance where
  numProjects : encUnary,
  demands : (encList (encList encRat))

attribute [local fun_prop] encRatBudgetInstance_numProjects_polyTime
  encRatBudgetInstance_demands_polyTime encRatBudgetInstance_mk_polyTime

/-- Garey–Johnson unary numerical encoding of `RatBudgetInstance` (`numProjects` in unary and all
numerical demands `d^i_j` in `encRatUnary`), used for strong NP-completeness (Theorems 4, 6) and
pseudopolynomial-time membership in `P` (Theorem 5). -/
enc_structure encRatBudgetUnary : RatBudgetInstance where
  numProjects : encUnary,
  demands : (encList (encList encRatUnary))

attribute [local fun_prop] encRatBudgetUnary_numProjects_polyTime
  encRatBudgetUnary_demands_polyTime encRatBudgetUnary_mk_polyTime

/-- Converting `RatBudgetInstance` from unary numerical encoding to standard binary encoding is
computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_budgetUnary_to_binary :
    ComputableInPolyTime (fun I : RatBudgetInstance => I)
      encRatBudgetUnary encRatBudgetInstance := by
  have hconv : ComputableInPolyTime
      (fun I : RatBudgetInstance =>
        (⟨I.numProjects, I.demands.map fun row => row.map fun q => q⟩ : RatBudgetInstance))
      encRatBudgetUnary encRatBudgetInstance :=
    encRatBudgetInstance_mk_polyTime (by fun_prop)
      ((map (map computableInPolyTime_ratUnary_to_rat)).comp
        (encRatBudgetUnary_demands_polyTime id'))
  refine hconv.of_enc_eq fun I => congrArg encRatBudgetInstance ?_
  cases I
  simp

/-- Encoded input `(inst, budget)` for the Section 5 minimum-total-budget decision problem
(`techreport.tex:1166-1425`): asks whether all agents of `inst` can be satisfied by a nonnegative
allocation of total cost at most `budget`. -/
@[ext]
structure MinBudgetInstance where
  /-- The underlying budget division instance. -/
  inst : RatBudgetInstance
  /-- The target total budget `B ∈ ℚ`. -/
  budget : ℚ
  deriving DecidableEq, Repr, Inhabited

/-- Standard binary encoding of `MinBudgetInstance`. -/
enc_structure encMinBudgetInstance : MinBudgetInstance where
  inst : encRatBudgetInstance,
  budget : encRat

attribute [local fun_prop] encMinBudgetInstance_inst_polyTime
  encMinBudgetInstance_budget_polyTime encMinBudgetInstance_mk_polyTime

/-- Garey–Johnson unary numerical encoding of `MinBudgetInstance`. -/
enc_structure encMinBudgetUnary : MinBudgetInstance where
  inst : encRatBudgetUnary,
  budget : encRatUnary

attribute [local fun_prop] encMinBudgetUnary_inst_polyTime
  encMinBudgetUnary_budget_polyTime encMinBudgetUnary_mk_polyTime

/-- Converting `MinBudgetInstance` from unary numerical encoding to standard binary encoding is
computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_minBudgetUnary_to_binary :
    ComputableInPolyTime (fun M : MinBudgetInstance => M) encMinBudgetUnary encMinBudgetInstance :=
  encMinBudgetInstance_mk_polyTime
    (computableInPolyTime_budgetUnary_to_binary.comp (encMinBudgetUnary_inst_polyTime id'))
    (computableInPolyTime_ratUnary_to_rat.comp (encMinBudgetUnary_budget_polyTime id'))

/-! ### Validity, tightness, polynomial-time checkers, and exact `ℚ ↔ ℝ` bridge -/

namespace RatBudgetInstance

/-- Number of agents `n = I.demands.length`. -/
@[expose]
def numAgents (I : RatBudgetInstance) : ℕ :=
  I.demands.length

/-- Row-count characterization of `numAgents`. -/
theorem numAgents_eq_length (I : RatBudgetInstance) : I.numAgents = I.demands.length := rfl

/-- Structural and budget-feasibility well-formedness of a `RatBudgetInstance`: every agent's row
has length `numProjects`, nonnegative entries, and total sum at most `1`
(`techreport.tex:112-116`). -/
@[expose]
def IsValid (I : RatBudgetInstance) : Prop :=
  ∀ row ∈ I.demands, row.length = I.numProjects ∧ (∀ q ∈ row, 0 ≤ q) ∧ row.sum ≤ 1

/-- Tightness of a valid `RatBudgetInstance`: every agent has total demand `∑_j d^i_j = 1`
(`techreport.tex:117`). -/
@[expose]
def IsTight (I : RatBudgetInstance) : Prop :=
  I.IsValid ∧ ∀ row ∈ I.demands, row.sum = 1

/-- Computable Boolean checker for `RatBudgetInstance.IsValid`. -/
def isValidBool (I : RatBudgetInstance) : Bool :=
  I.demands.all fun row =>
    (row.length == I.numProjects) && row.all (fun q => decide (0 ≤ q)) && decide (row.sum ≤ 1)

/-- Computable Boolean checker for `RatBudgetInstance.IsTight`. -/
def isTightBool (I : RatBudgetInstance) : Bool :=
  I.isValidBool && I.demands.all fun row => decide (row.sum = 1)

/-- `isValidBool` decides `IsValid`. -/
@[simp]
theorem isValidBool_eq_true_iff (I : RatBudgetInstance) : I.isValidBool = true ↔ I.IsValid := by
  simp [isValidBool, IsValid, and_assoc]

/-- `isTightBool` decides `IsTight`. -/
@[simp]
theorem isTightBool_eq_true_iff (I : RatBudgetInstance) : I.isTightBool = true ↔ I.IsTight := by
  simp [isTightBool, IsTight]

/-- Checking `isValidBool` runs in polynomial time under `encRatBudgetInstance`. -/
@[fun_prop]
theorem computableInPolyTime_isValidBool :
    ComputableInPolyTime isValidBool encRatBudgetInstance encBool := by
  unfold isValidBool
  refine allWithInput (encA := encList encRat) (encRatBudgetInstance_demands_polyTime id') ?_
  have hI := fst encRatBudgetInstance (encList encRat)
  have hrow := snd encRatBudgetInstance (encList encRat)
  have hlen : ComputableInPolyTime
      (fun p : RatBudgetInstance × List ℚ => p.2.length == p.1.numProjects)
      (encPair encRatBudgetInstance (encList encRat)) encBool :=
    unary_beq ((length_list encRat).comp hrow) (encRatBudgetInstance_numProjects_polyTime hI)
  have hnn : ComputableInPolyTime
      (fun p : RatBudgetInstance × List ℚ => p.2.all fun q => decide (0 ≤ q))
      (encPair encRatBudgetInstance (encList encRat)) encBool :=
    allWithInput (encA := encRat) hrow (rat_le' (const 0) (snd _ _))
  have hsum : ComputableInPolyTime
      (fun p : RatBudgetInstance × List ℚ => decide (p.2.sum ≤ 1))
      (encPair encRatBudgetInstance (encList encRat)) encBool :=
    rat_le' (computableInPolyTime_rat_listSum' hrow) (const 1)
  exact bool_and' (bool_and' hlen hnn) hsum

/-- Checking `isTightBool` runs in polynomial time under `encRatBudgetInstance`. -/
@[fun_prop]
theorem computableInPolyTime_isTightBool :
    ComputableInPolyTime isTightBool encRatBudgetInstance encBool := by
  unfold isTightBool
  refine bool_and' computableInPolyTime_isValidBool ?_
  refine allWithInput (encA := encList encRat) (encRatBudgetInstance_demands_polyTime id') ?_
  exact rat_eq' (computableInPolyTime_rat_listSum' (snd _ _)) (const 1)

/-- Agent `i`'s rational demand for project `j` (totalized with `0` outside bounds). -/
def demandAt (I : RatBudgetInstance) (i j : ℕ) : ℚ :=
  (I.demands.getD i []).getD j 0

/-- Exact element formula for `demandAt` under `I.IsValid`. -/
theorem demandAt_eq_getElem {I : RatBudgetInstance} (h : I.IsValid) {i j : ℕ}
    (hi : i < I.numAgents) (hj : j < I.numProjects) :
    I.demandAt i j = I.demands[i][j]'((h I.demands[i] (List.getElem_mem hi)).1 ▸ hj) := by
  have hi' : i < I.demands.length := hi
  have hj' : j < I.demands[i].length := (h I.demands[i] (List.getElem_mem hi')).1 ▸ hj
  simp [demandAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi',
    List.getElem?_eq_getElem hj']
  rfl

/-- Row-lookup formula for `demandAt` when `i < I.demands.length`. -/
theorem demandAt_eq_row_getD {I : RatBudgetInstance} {i : ℕ}
    (hi : i < I.demands.length) (j : ℕ) :
    I.demandAt i j = I.demands[i].getD j 0 := by
  simp [demandAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]

private lemma fin_sum_cast_eq_list_sum (row : List ℚ) {m : ℕ} (hlen : row.length = m) :
    (∑ j : Fin m, ((row.getD j.val 0 : ℚ) : ℝ)) = (row.sum : ℝ) := by
  induction row generalizing m with
  | nil =>
    have hm0 : m = 0 := hlen.symm; subst hm0; simp
  | cons q qs ih =>
    rcases m with _ | m'
    · simp at hlen
    · rw [Fin.sum_univ_succ, List.sum_cons, Rat.cast_add]
      have hih := ih (m := m') (by simp at hlen; omega)
      simp only [List.getD_eq_getElem?_getD, Fin.val_zero, List.getElem?_cons_zero,
        Option.getD_some, Fin.val_succ, List.getElem?_cons_succ] at hih ⊢
      rw [hih]

/-- Canonical real-valued `BudgetDivisionInstance I.numAgents I.numProjects` associated to any valid
rational instance `I : RatBudgetInstance`. -/
def toRealInstance (I : RatBudgetInstance) (h : I.IsValid) :
    BudgetDivisionInstance I.numAgents I.numProjects where
  demand i j := (I.demandAt i.val j.val : ℝ)
  demand_nonneg i j := by
    rw [demandAt_eq_getElem h i.isLt j.isLt]
    exact_mod_cast (h I.demands[i.val] (List.getElem_mem i.isLt)).2.1 _ (List.getElem_mem _)
  sum_demand_le_one i := by
    have hrow := h I.demands[i.val] (List.getElem_mem i.isLt)
    simp_rw [demandAt_eq_row_getD (show i.val < I.demands.length from i.isLt)]
    rw [fin_sum_cast_eq_list_sum I.demands[i.val] hrow.1]
    exact_mod_cast hrow.2.2

/-- Demand coordinate unfolding of `toRealInstance`. -/
@[simp]
theorem toRealInstance_demand {I : RatBudgetInstance} (h : I.IsValid)
    (i : Fin I.numAgents) (j : Fin I.numProjects) :
    (I.toRealInstance h).demand i j = (I.demandAt i.val j.val : ℝ) := by
  rfl

/-- `I.toRealInstance h` is tight iff `I.IsTight`. -/
theorem toRealInstance_isTight_iff {I : RatBudgetInstance} (h : I.IsValid) :
    (I.toRealInstance h).IsTight ↔ I.IsTight := by
  constructor
  · intro ht
    refine ⟨h, fun row hmem => ?_⟩
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hmem
    have hti := ht ⟨i, hi⟩
    dsimp only [toRealInstance] at hti
    simp_rw [demandAt_eq_row_getD hi] at hti
    rw [fin_sum_cast_eq_list_sum I.demands[i] (h I.demands[i] (List.getElem_mem hi)).1] at hti
    exact_mod_cast hti
  · rintro ⟨_, hsum⟩ i
    have hi : i.val < I.demands.length := i.isLt
    dsimp only [toRealInstance]
    simp_rw [demandAt_eq_row_getD hi]
    rw [fin_sum_cast_eq_list_sum I.demands[i.val] (h _ (List.getElem_mem hi)).1,
      hsum _ (List.getElem_mem hi), Rat.cast_one]

/-- Number of projects on which a rational allocation list `xs` covers a demand row `row`. -/
def ratCoverCount (xs row : List ℚ) : ℕ :=
  ((xs.zip row).filter fun p => decide (p.2 ≤ p.1)).length

/-- Agreement of `ratCoverCount` and real `coverCount` for equal-length rational vectors. -/
theorem ratCoverCount_eq_coverCount {m : ℕ} {xs row : List ℚ}
    (hxs : xs.length = m) (hrow : row.length = m) :
    ratCoverCount xs row =
      coverCount (fun j : Fin m => ((xs.getD j.val 0 : ℚ) : ℝ))
        (fun j : Fin m => ((row.getD j.val 0 : ℚ) : ℝ)) := by
  classical
  induction xs generalizing row m with
  | nil =>
    have hm0 : m = 0 := hxs.symm
    subst hm0
    have hr0 : row = [] := List.eq_nil_of_length_eq_zero hrow
    subst hr0
    simp [ratCoverCount, coverCount_eq_card_filter]
  | cons a xs ih =>
    rcases m with _ | m'
    · simp at hxs
    · rcases row with _ | ⟨b, row⟩
      · simp at hrow
      · have hrec := ih (m := m') (by simp at hxs; omega) (by simp at hrow; omega)
        rw [coverCount_eq_card_filter, Finset.card_filter, Fin.sum_univ_succ]
        rw [coverCount_eq_card_filter, Finset.card_filter] at hrec
        simp only [ratCoverCount, List.zip_cons_cons, List.filter_cons, decide_eq_true_eq,
          List.getD_eq_getElem?_getD, Fin.val_zero, List.getElem?_cons_zero, Option.getD_some,
          Fin.val_succ, List.getElem?_cons_succ, Rat.cast_le] at hrec ⊢
        split_ifs <;> simp [hrec, Nat.add_comm]

/-- Computable Boolean checker testing whether `xs : List ℚ` is a nonnegative allocation on
`I.numProjects` projects with total budget `xs.sum ≤ B`. -/
def isRatAllocBool (I : RatBudgetInstance) (B : ℚ) (xs : List ℚ) : Bool :=
  (xs.length == I.numProjects) && xs.all (fun q => decide (0 ≤ q)) && decide (xs.sum ≤ B)

/-- Computable Boolean checker testing whether `xs : List ℚ` satisfies every agent in `I` on at
least `k` projects. -/
def satisfiesAllNatBool (I : RatBudgetInstance) (k : ℕ) (xs : List ℚ) : Bool :=
  I.demands.all fun row => decide (k ≤ ratCoverCount xs row)

/-- Converting a rational allocation `xs` (`xs.length = I.numProjects`) into a real vector
`Fin I.numProjects → ℝ`. -/
@[expose] def listToRealAlloc (m : ℕ) (xs : List ℚ) (j : Fin m) : ℝ :=
  ((xs.getD j.val 0 : ℚ) : ℝ)

/-- Total budget of `listToRealAlloc m xs` equals `(xs.sum : ℝ)` when `xs.length = m`. -/
theorem totalBudget_listToRealAlloc {m : ℕ} {xs : List ℚ} (hxs : xs.length = m) :
    totalBudget (listToRealAlloc m xs) = (xs.sum : ℝ) := by
  rw [totalBudget_eq_sum]
  exact fin_sum_cast_eq_list_sum xs hxs

/-- **Exact `ℚ ↔ ℝ` bridge via Observation 1**: for every valid rational instance `I`, rational
budget `B`, and threshold pair `(τ, k)` with `∀ c : ℕ, τ ≤ (c : ℝ) ↔ k ≤ c`, `I.toRealInstance`
admits a real allocation satisfying `MinBudgetSat τ B` if and only if there exists a rational list
`xs : List ℚ` accepted by `isRatAllocBool B` and `satisfiesAllNatBool k`, and moreover `xs` can
always be chosen with every entry in `{0} ∪ {d^i_j}` (so its binary encoded length is polynomial in
`(encRatBudgetInstance I).length`). -/
theorem minBudgetSat_toRealInstance_iff {I : RatBudgetInstance} (h : I.IsValid)
    {τ : ℝ} {k : ℕ} (hτ : ∀ c : ℕ, τ ≤ (c : ℝ) ↔ k ≤ c) (B : ℚ) :
    (I.toRealInstance h).MinBudgetSat τ (B : ℝ) ↔
      ∃ xs : List ℚ,
        I.isRatAllocBool B xs = true ∧
        I.satisfiesAllNatBool k xs = true ∧
        (∀ q ∈ xs, q = 0 ∨ ∃ row ∈ I.demands, q ∈ row) := by
  constructor
  · rintro ⟨x, hx_alloc, hx_bud, hx_sat⟩
    obtain ⟨z, hz_alloc, hz_sat_on, hz_dem, hz_bud⟩ :=
      (I.toRealInstance h).exists_demand_valued_solution (τ := τ) (S := Set.univ) hx_alloc
        (fun i _ => hx_sat i)
    have hz_sat : (I.toRealInstance h).SatisfiesAll τ z := fun i => hz_sat_on i (Set.mem_univ i)
    have hq_ex : ∀ j : Fin I.numProjects,
        ∃ q : ℚ, (q : ℝ) = z j ∧ (q = 0 ∨ ∃ row ∈ I.demands, q ∈ row) := by
      intro j
      rcases hz_dem j with h0 | ⟨i, hi⟩
      · exact ⟨0, by simp [h0], Or.inl rfl⟩
      · refine ⟨I.demandAt i.val j.val, hi.symm,
          Or.inr ⟨I.demands[i.val], List.getElem_mem i.isLt, ?_⟩⟩
        rw [demandAt_eq_getElem h i.isLt j.isLt]
        exact List.getElem_mem _
    choose qf hqf_eq hqf_mem using hq_ex
    let xs : List ℚ := List.ofFn qf
    have hxs_len : xs.length = I.numProjects := List.length_ofFn
    have hxs_get : ∀ j : Fin I.numProjects, xs.getD j.val 0 = qf j := by
      intro j
      simp [xs, List.getD_eq_getElem?_getD, j.isLt]
    have hreal_eq : listToRealAlloc I.numProjects xs = z :=
      funext fun j => by unfold listToRealAlloc; rw [hxs_get j, hqf_eq j]
    have hxs_nn : ∀ q ∈ xs, 0 ≤ q := by
      intro q hq
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hq
      have h0 : (0 : ℝ) ≤ (qf j : ℝ) := (hqf_eq j).symm ▸ hz_alloc j
      exact_mod_cast h0
    have hxs_sum : xs.sum ≤ B := by
      have hsr : (xs.sum : ℝ) ≤ (B : ℝ) := by
        rw [← totalBudget_listToRealAlloc hxs_len, hreal_eq]
        exact hz_bud.trans hx_bud
      exact_mod_cast hsr
    have hxs_cov : ∀ row ∈ I.demands, k ≤ ratCoverCount xs row := by
      intro row hmem
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hmem
      have hrow_len : I.demands[i].length = I.numProjects := (h _ (List.getElem_mem hi)).1
      rw [ratCoverCount_eq_coverCount hxs_len hrow_len]
      have hdem_eq : (fun j : Fin I.numProjects => ((I.demands[i].getD j.val 0 : ℚ) : ℝ)) =
          (I.toRealInstance h).demand ⟨i, hi⟩ := by
        funext j
        simp [toRealInstance, demandAt, List.getD_eq_getElem?_getD, hi]
      change k ≤ coverCount (listToRealAlloc I.numProjects xs) _
      rw [hreal_eq, hdem_eq, ← hτ]
      have hsi := hz_sat ⟨i, hi⟩
      rwa [BudgetDivisionInstance.satisfies_iff_covers, covers_iff] at hsi
    refine ⟨xs, ?_, ?_, ?_⟩
    · simp only [isRatAllocBool, Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
        decide_eq_true_eq]
      exact ⟨⟨hxs_len, hxs_nn⟩, hxs_sum⟩
    · simp only [satisfiesAllNatBool, List.all_eq_true, decide_eq_true_eq]
      exact hxs_cov
    · intro q hq
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hq
      exact hqf_mem j
  · rintro ⟨xs, ha, hs, _⟩
    simp only [isRatAllocBool, Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
      decide_eq_true_eq] at ha
    rcases ha with ⟨⟨hxs_len, hxs_nn⟩, hxs_sum⟩
    simp only [satisfiesAllNatBool, List.all_eq_true, decide_eq_true_eq] at hs
    refine ⟨listToRealAlloc I.numProjects xs, ?_, ?_, ?_⟩
    · intro j
      dsimp [listToRealAlloc]
      have hj : j.val < xs.length := by have := j.isLt; omega
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some,
        Rat.cast_nonneg]
      exact hxs_nn _ (List.getElem_mem hj)
    · rw [totalBudget_listToRealAlloc hxs_len]
      exact_mod_cast hxs_sum
    · intro i
      have hi : i.val < I.demands.length := i.isLt
      rw [BudgetDivisionInstance.satisfies_iff_covers, covers_iff, hτ]
      have hcov : k ≤ ratCoverCount xs I.demands[i.val] := hs I.demands[i.val] (List.getElem_mem hi)
      have hrow_len : I.demands[i.val].length = I.numProjects := (h _ (List.getElem_mem hi)).1
      have hcc := ratCoverCount_eq_coverCount hxs_len hrow_len
      have hdem_eq : (fun j : Fin I.numProjects => ((I.demands[i.val].getD j.val 0 : ℚ) : ℝ)) =
          (I.toRealInstance h).demand i :=
        funext fun j => congrArg Rat.cast (demandAt_eq_row_getD hi j.val).symm
      rw [hcc, hdem_eq] at hcov
      exact hcov

/-- Sound-only converse without the demand-membership side condition. -/
theorem minBudgetSat_toRealInstance_of_bool {I : RatBudgetInstance} (h : I.IsValid)
    {τ : ℝ} {k : ℕ} (hτ : ∀ c : ℕ, τ ≤ (c : ℝ) ↔ k ≤ c) {B : ℚ} {xs : List ℚ}
    (ha : I.isRatAllocBool B xs = true) (hs : I.satisfiesAllNatBool k xs = true) :
    (I.toRealInstance h).MinBudgetSat τ (B : ℝ) := by
  simp only [isRatAllocBool, Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
    decide_eq_true_eq] at ha
  rcases ha with ⟨⟨hxs_len, hxs_nn⟩, hxs_sum⟩
  simp only [satisfiesAllNatBool, List.all_eq_true, decide_eq_true_eq] at hs
  refine ⟨listToRealAlloc I.numProjects xs, fun j => ?_, ?_, fun i => ?_⟩
  · have hj : j.val < xs.length := by have := j.isLt; omega
    simp only [listToRealAlloc, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj,
      Option.getD_some, Rat.cast_nonneg]
    exact hxs_nn _ (List.getElem_mem hj)
  · rw [totalBudget_listToRealAlloc hxs_len]; exact_mod_cast hxs_sum
  · have hi : i.val < I.demands.length := i.isLt
    rw [BudgetDivisionInstance.satisfies_iff_covers, covers_iff, hτ]
    have hcov := hs I.demands[i.val] (List.getElem_mem hi)
    have hcc := ratCoverCount_eq_coverCount hxs_len (h _ (List.getElem_mem hi)).1
    have hdem_eq : (fun j : Fin I.numProjects => ((I.demands[i.val].getD j.val 0 : ℚ) : ℝ)) =
        (I.toRealInstance h).demand i :=
      funext fun j => congrArg Rat.cast (demandAt_eq_row_getD hi j.val).symm
    rw [hcc, hdem_eq] at hcov
    exact hcov

/-- Specialization of `minBudgetSat_toRealInstance_iff` to unit budget `B = 1` (`AllAgentsSat`). -/
theorem allAgentsSat_toRealInstance_iff {I : RatBudgetInstance} (h : I.IsValid)
    {τ : ℝ} {k : ℕ} (hτ : ∀ c : ℕ, τ ≤ (c : ℝ) ↔ k ≤ c) :
    (I.toRealInstance h).AllAgentsSat τ ↔
      ∃ xs : List ℚ,
        I.isRatAllocBool 1 xs = true ∧
        I.satisfiesAllNatBool k xs = true := by
  have heq :
      (I.toRealInstance h).AllAgentsSat τ ↔
        (I.toRealInstance h).MinBudgetSat τ ((1 : ℚ) : ℝ) := by
    simp [BudgetDivisionInstance.allAgentsSat_iff_exists,
      BudgetDivisionInstance.minBudgetSat_iff_exists,
      isBudgetFeasible_iff, and_assoc]
  rw [heq]
  exact ⟨fun hm => by
      obtain ⟨xs, ha, hs, _⟩ := (minBudgetSat_toRealInstance_iff h hτ 1).mp hm
      exact ⟨xs, ha, hs⟩,
    fun ⟨xs, ha, hs⟩ => minBudgetSat_toRealInstance_of_bool h hτ ha hs⟩

/-- Polynomial encoded bit-length bound for any demand-valued witness `xs : List ℚ`. -/
theorem length_encList_demand_witness_le (I : RatBudgetInstance) {xs : List ℚ}
    (hlen : xs.length = I.numProjects)
    (hmem : ∀ q ∈ xs, q = 0 ∨ ∃ row ∈ I.demands, q ∈ row) :
    (encList encRat xs).length ≤
      (encRatBudgetInstance I).length * (2 * (encRatBudgetInstance I).length + 9) := by
  set L := (encRatBudgetInstance I).length
  have hm_le : I.numProjects ≤ L := by
    have : (encUnary I.numProjects).length ≤ L := by
      dsimp [L]; enc_len [encRatBudgetInstance_apply]
    simpa using this
  have hdem_le : (encList (encList encRat) I.demands).length ≤ L := by
    dsimp [L]; enc_len [encRatBudgetInstance_apply]
  have helem : ∀ q ∈ xs, (encRat q).length ≤ L + 4 := by
    intro q hq
    rcases hmem q hq with rfl | ⟨row, hrow, hqr⟩
    · rw [length_encRat]; simp
    · have h1 := SizedListEncoding.length_elem_le (encA := encRat) (encL := encList encRat)
        row q hqr
      have h2 := SizedListEncoding.length_elem_le (encA := encList encRat)
        (encL := encList (encList encRat)) I.demands row hrow
      omega
  have hlist := length_encList_le encRat xs (b := L + 4) helem
  rw [hlen] at hlist
  exact hlist.trans (Nat.mul_le_mul hm_le (by omega))

/-- Polynomial-time certificate for `ratCoverCount`. -/
@[fun_prop]
theorem computableInPolyTime_ratCoverCount :
    ComputableInPolyTime (fun p : List ℚ × List ℚ => ratCoverCount p.1 p.2)
      (encPair (encList encRat) (encList encRat)) encUnary := by
  unfold ratCoverCount
  have hz : ComputableInPolyTime (fun p : List ℚ × List ℚ => p.1.zip p.2)
      (encPair (encList encRat) (encList encRat)) (encList (encPair encRat encRat)) := by
    fun_prop
  have hf : ComputableInPolyTime
      (fun p : List ℚ × List ℚ => (p.1.zip p.2).filter fun q => decide (q.2 ≤ q.1))
      (encPair (encList encRat) (encList encRat)) (encList (encPair encRat encRat)) :=
    (filter (rat_le' (snd _ _) (fst _ _))).comp hz
  exact (length_list (encPair encRat encRat)).comp hf

/-- Polynomial-time certificate for `isRatAllocBool`. -/
@[fun_prop]
theorem computableInPolyTime_isRatAllocBool :
    ComputableInPolyTime
      (fun p : (RatBudgetInstance × ℚ) × List ℚ => p.1.1.isRatAllocBool p.1.2 p.2)
      (encPair (encPair encRatBudgetInstance encRat) (encList encRat)) encBool := by
  unfold isRatAllocBool
  have hI := (fst (encPair encRatBudgetInstance encRat) (encList encRat)).fst'
  have hB := (fst (encPair encRatBudgetInstance encRat) (encList encRat)).snd'
  have hxs := snd (encPair encRatBudgetInstance encRat) (encList encRat)
  have hlen := unary_beq ((length_list encRat).comp hxs)
    (encRatBudgetInstance_numProjects_polyTime hI)
  have hnn : ComputableInPolyTime
      (fun p : (RatBudgetInstance × ℚ) × List ℚ => p.2.all fun q => decide (0 ≤ q))
      (encPair (encPair encRatBudgetInstance encRat) (encList encRat)) encBool :=
    allWithInput (encA := encRat) hxs (rat_le' (const 0) (snd _ _))
  have hsum := rat_le' (computableInPolyTime_rat_listSum' hxs) hB
  exact bool_and' (bool_and' hlen hnn) hsum

/-- Polynomial-time certificate for `satisfiesAllNatBool`. -/
@[fun_prop]
theorem computableInPolyTime_satisfiesAllNatBool :
    ComputableInPolyTime
      (fun p : (RatBudgetInstance × ℕ) × List ℚ => p.1.1.satisfiesAllNatBool p.1.2 p.2)
      (encPair (encPair encRatBudgetInstance encUnary) (encList encRat)) encBool := by
  unfold satisfiesAllNatBool
  let encIn := encPair (encPair encRatBudgetInstance encUnary) (encList encRat)
  have hdem : ComputableInPolyTime
      (fun p : (RatBudgetInstance × ℕ) × List ℚ => p.1.1.demands)
      encIn (encList (encList encRat)) :=
    encRatBudgetInstance_demands_polyTime (fst _ _).fst'
  refine allWithInput (encA := encList encRat) hdem ?_
  have hk : ComputableInPolyTime
      (fun q : ((RatBudgetInstance × ℕ) × List ℚ) × List ℚ => q.1.1.2)
      (encPair encIn (encList encRat)) encUnary := (fst _ _).fst'.snd'
  have hxs : ComputableInPolyTime
      (fun q : ((RatBudgetInstance × ℕ) × List ℚ) × List ℚ => q.1.2)
      (encPair encIn (encList encRat)) (encList encRat) := (fst _ _).snd'
  have hrow : ComputableInPolyTime
      (fun q : ((RatBudgetInstance × ℕ) × List ℚ) × List ℚ => q.2)
      (encPair encIn (encList encRat)) (encList encRat) := snd _ _
  exact unary_le' hk (computableInPolyTime_ratCoverCount.comp (hxs.prod hrow))

/-- Coordinate lookup of `listToRealAlloc`. -/
theorem listToRealAlloc_getD (m : ℕ) (xs : List ℚ) (j : Fin m) :
    listToRealAlloc m xs j = ((xs.getD j.val 0 : ℚ) : ℝ) := rfl

/-- Exact rationality of `(I.toRealInstance h).minTotalBudget τ` for any valid `I` and `τ ≤ m`. -/
theorem exists_rat_eq_minTotalBudget {I : RatBudgetInstance} (h : I.IsValid)
    {τ : ℝ} (hτ : τ ≤ (I.numProjects : ℝ)) :
    ∃ q : ℚ, 0 ≤ q ∧ (q : ℝ) = (I.toRealInstance h).minTotalBudget τ := by
  obtain ⟨z, hz_a, _, hz_d, hz_eq⟩ := (I.toRealInstance h).exists_attains_minTotalBudget hτ
  have hq : ∀ j : Fin I.numProjects, ∃ q : ℚ, 0 ≤ q ∧ (q : ℝ) = z j := by
    intro j
    rcases hz_d j with h0 | ⟨i, hi⟩
    · exact ⟨0, le_rfl, by simp [h0]⟩
    · refine ⟨I.demandAt i.val j.val, ?_, hi.symm⟩
      have h0 : (0 : ℝ) ≤ (I.demandAt i.val j.val : ℝ) := (I.toRealInstance h).demand_nonneg i j
      exact_mod_cast h0
  choose qf hqf_nn hqf_eq using hq
  refine ⟨∑ j : Fin I.numProjects, qf j, Finset.sum_nonneg fun j _ => hqf_nn j, ?_⟩
  rw [← hz_eq, totalBudget_eq_sum, Rat.cast_sum]
  exact Finset.sum_congr rfl fun j _ => hqf_eq j

/-- Exact rational minimum total budget of a `RatBudgetInstance` at threshold function
`τ : ℕ → ℝ` (returns `0` if `I` is invalid or `τ m > m`). -/
noncomputable def ratMinTotalBudget (τ : ℕ → ℝ) (I : RatBudgetInstance) : ℚ := by
  classical
  exact if h : I.IsValid ∧ τ I.numProjects ≤ (I.numProjects : ℝ) then
    (exists_rat_eq_minTotalBudget h.1 h.2).choose
  else 0

/-- Specification of `ratMinTotalBudget`: for every valid `I` with `τ m ≤ m`, its cast to `ℝ`
equals `(I.toRealInstance h).minTotalBudget (τ m)`. -/
theorem ratMinTotalBudget_spec {τ : ℕ → ℝ} {I : RatBudgetInstance} (h : I.IsValid)
    (hτ : τ I.numProjects ≤ (I.numProjects : ℝ)) :
    0 ≤ I.ratMinTotalBudget τ ∧
      ((I.ratMinTotalBudget τ : ℚ) : ℝ) =
        (I.toRealInstance h).minTotalBudget (τ I.numProjects) := by
  classical
  have hcond : I.IsValid ∧ τ I.numProjects ≤ (I.numProjects : ℝ) := ⟨h, hτ⟩
  unfold ratMinTotalBudget
  rw [dite_eq_left hcond]
  exact (exists_rat_eq_minTotalBudget h hτ).choose_spec

/-- Exact decision equivalence for `ratMinTotalBudget`: for valid `I`, `τ m ≤ m`, and `B : ℚ`,
`(I.toRealInstance h).MinBudgetSat (τ m) B ↔ I.ratMinTotalBudget τ ≤ B`. -/
theorem minBudgetSat_iff_ratMinTotalBudget_le {τ : ℕ → ℝ} {I : RatBudgetInstance} (h : I.IsValid)
    (hτ : τ I.numProjects ≤ (I.numProjects : ℝ)) (B : ℚ) :
    (I.toRealInstance h).MinBudgetSat (τ I.numProjects) (B : ℝ) ↔
      I.ratMinTotalBudget τ ≤ B := by
  obtain ⟨_, heq⟩ := ratMinTotalBudget_spec h hτ
  rw [← Rat.cast_le (K := ℝ), heq, (I.toRealInstance h).minTotalBudget_le_iff hτ,
    BudgetDivisionInstance.minBudgetSat_iff_exists]

end RatBudgetInstance

/-! ### Canonical decision languages (Sections 4 and 5) and uniform NP membership -/

/-- **Definition 2** (`ALL-AGENTS-SAT(1)`, `techreport.tex:825-830`): valid rational instances with
`m ≥ 1` admitting a budget-feasible solution satisfying all agents at `τ = 1`. -/
@[expose]
def AllAgentsSatOne : Set RatBudgetInstance :=
  {I | ∃ h : I.IsValid, 1 ≤ I.numProjects ∧ (I.toRealInstance h).AllAgentsSat 1}

/-- **Definition 2** (`ALL-AGENTS-SAT(m)`, `techreport.tex:825-832`): valid rational instances
admitting a budget-feasible solution satisfying all agents at `τ = m`. -/
@[expose]
def AllAgentsSatAll : Set RatBudgetInstance :=
  {I | ∃ h : I.IsValid, (I.toRealInstance h).AllAgentsSat (I.numProjects : ℝ)}

/-- **Definition 2** (`ALL-AGENTS-SAT(m / 2)`, `techreport.tex:825-826`): valid rational instances
admitting a budget-feasible solution satisfying all agents at `τ = m / 2`. -/
@[expose]
def AllAgentsSatHalf : Set RatBudgetInstance :=
  {I | ∃ h : I.IsValid, (I.toRealInstance h).AllAgentsSat ((I.numProjects : ℝ) / 2)}

/-- **Definition 2** (`ALL-AGENTS-SAT(m - c)`, `techreport.tex:825-826, 1035-1037`): valid rational
instances with `m ≥ c` admitting a budget-feasible solution satisfying all agents at `τ = m - c`. -/
@[expose]
def AllAgentsSatAllBut (c : ℕ) : Set RatBudgetInstance :=
  {I | ∃ h : I.IsValid, c ≤ I.numProjects ∧
    (I.toRealInstance h).AllAgentsSat ((I.numProjects : ℝ) - (c : ℝ))}

/-- Tight-instance restriction of `ALL-AGENTS-SAT(m - c)` (`∑_j d^i_j = 1` for every agent `i`,
`techreport.tex:864-867, 1035-1037`). -/
@[expose]
def TightAllAgentsSatAllBut (c : ℕ) : Set RatBudgetInstance :=
  {I | ∃ h : I.IsValid, I.IsTight ∧ c ≤ I.numProjects ∧
    (I.toRealInstance h).AllAgentsSat ((I.numProjects : ℝ) - (c : ℝ))}

/-- **Definition 2** (`ALL-AGENTS-SAT(m - 1)`, `techreport.tex:847-849`): valid rational instances
with `m ≥ 1` admitting a budget-feasible solution satisfying all agents at `τ = m - 1`. -/
abbrev AllAgentsSatAllButOne : Set RatBudgetInstance :=
  AllAgentsSatAllBut 1

/-- Tight-instance restriction of `ALL-AGENTS-SAT(m - 1)` (`techreport.tex:864-867`, Theorem 5). -/
abbrev TightAllAgentsSatAllButOne : Set RatBudgetInstance :=
  TightAllAgentsSatAllBut 1

/-- Section 5.1 decision problem `MIN-BUDGET-SAT(m / 2)` (`techreport.tex:1237-1286`, Theorem 7):
pairs `(I, B)` where `I` is valid and admits an allocation of total cost `≤ B` satisfying all
agents at `τ = m / 2`. -/
@[expose]
def MinBudgetSatHalf : Set MinBudgetInstance :=
  {M | ∃ h : M.inst.IsValid,
    (M.inst.toRealInstance h).MinBudgetSat ((M.inst.numProjects : ℝ) / 2) (M.budget : ℝ)}

/-- Tight-instance restriction of `MinBudgetSatHalf` (`techreport.tex:1257-1265`, Theorem 7). -/
@[expose]
def TightMinBudgetSatHalf : Set MinBudgetInstance :=
  {M | ∃ h : M.inst.IsValid, M.inst.IsTight ∧
    (M.inst.toRealInstance h).MinBudgetSat ((M.inst.numProjects : ℝ) / 2) (M.budget : ℝ)}

/-- Section 5.2 decision problem `MIN-BUDGET-SAT(m - 1)` (`techreport.tex:1366-1375`, Theorem 9). -/
@[expose]
def MinBudgetSatAllButOne : Set MinBudgetInstance :=
  {M | ∃ h : M.inst.IsValid, 1 ≤ M.inst.numProjects ∧
    (M.inst.toRealInstance h).MinBudgetSat ((M.inst.numProjects : ℝ) - 1) (M.budget : ℝ)}

/-- Tight-instance restriction of `MinBudgetSatAllButOne` (`techreport.tex:1366-1375`, Theorem 9).
-/
@[expose]
def TightMinBudgetSatAllButOne : Set MinBudgetInstance :=
  {M | ∃ h : M.inst.IsValid, M.inst.IsTight ∧ 1 ≤ M.inst.numProjects ∧
    (M.inst.toRealInstance h).MinBudgetSat ((M.inst.numProjects : ℝ) - 1) (M.budget : ℝ)}

/-- Section 5.3 decision problem `MIN-BUDGET-SAT(1)` (`techreport.tex:1400-1412`, Theorem 11). -/
@[expose]
def MinBudgetSatOne : Set MinBudgetInstance :=
  {M | ∃ h : M.inst.IsValid, 1 ≤ M.inst.numProjects ∧
    (M.inst.toRealInstance h).MinBudgetSat 1 (M.budget : ℝ)}

/-- Tight-instance restriction of `MinBudgetSatOne` (`techreport.tex:1400-1412`, Theorem 11). -/
@[expose]
def TightMinBudgetSatOne : Set MinBudgetInstance :=
  {M | ∃ h : M.inst.IsValid, M.inst.IsTight ∧ 1 ≤ M.inst.numProjects ∧
    (M.inst.toRealInstance h).MinBudgetSat 1 (M.budget : ℝ)}

/-- Section 5.3 decision problem `MIN-BUDGET-SAT(m)` (`techreport.tex:1424`, Table 4). -/
@[expose]
def MinBudgetSatAll : Set MinBudgetInstance :=
  {M | ∃ h : M.inst.IsValid,
    (M.inst.toRealInstance h).MinBudgetSat (M.inst.numProjects : ℝ) (M.budget : ℝ)}

/-- Membership characterization for `AllAgentsSatOne`. -/
theorem mem_allAgentsSatOne_iff {I : RatBudgetInstance} :
    I ∈ AllAgentsSatOne ↔ ∃ h : I.IsValid, 1 ≤ I.numProjects ∧
      (I.toRealInstance h).AllAgentsSat 1 := Iff.rfl

/-- Membership characterization for `AllAgentsSatAll`. -/
theorem mem_allAgentsSatAll_iff {I : RatBudgetInstance} :
    I ∈ AllAgentsSatAll ↔
      ∃ h : I.IsValid, (I.toRealInstance h).AllAgentsSat (I.numProjects : ℝ) := Iff.rfl

/-- Membership characterization for `MinBudgetSatAll`. -/
theorem mem_minBudgetSatAll_iff {M : MinBudgetInstance} :
    M ∈ MinBudgetSatAll ↔ ∃ h : M.inst.IsValid,
      (M.inst.toRealInstance h).MinBudgetSat (M.inst.numProjects : ℝ) (M.budget : ℝ) := Iff.rfl

/-- Membership characterization for `TightMinBudgetSatHalf`. -/
theorem mem_tightMinBudgetSatHalf_iff {M : MinBudgetInstance} :
    M ∈ TightMinBudgetSatHalf ↔ ∃ h : M.inst.IsValid, M.inst.IsTight ∧
      (M.inst.toRealInstance h).MinBudgetSat ((M.inst.numProjects : ℝ) / 2) (M.budget : ℝ) :=
  Iff.rfl

/-- Membership characterization for `TightMinBudgetSatAllButOne`. -/
theorem mem_tightMinBudgetSatAllButOne_iff {M : MinBudgetInstance} :
    M ∈ TightMinBudgetSatAllButOne ↔ ∃ h : M.inst.IsValid, M.inst.IsTight ∧
      1 ≤ M.inst.numProjects ∧
      (M.inst.toRealInstance h).MinBudgetSat ((M.inst.numProjects : ℝ) - 1) (M.budget : ℝ) :=
  Iff.rfl

/-- Membership characterization for `TightMinBudgetSatOne`. -/
theorem mem_tightMinBudgetSatOne_iff {M : MinBudgetInstance} :
    M ∈ TightMinBudgetSatOne ↔ ∃ h : M.inst.IsValid, M.inst.IsTight ∧
      1 ≤ M.inst.numProjects ∧
      (M.inst.toRealInstance h).MinBudgetSat 1 (M.budget : ℝ) := Iff.rfl

/-- Uniform binary & unary `NP` membership lemma for `ALL-AGENTS-SAT` variants. -/
theorem mem_NP_allAgentsSat_scheme
    (guard : RatBudgetInstance → Bool) (kfn : RatBudgetInstance → ℕ)
    (hguard : ComputableInPolyTime guard encRatBudgetInstance encBool)
    (hkfn : ComputableInPolyTime kfn encRatBudgetInstance encUnary)
    (τfn : ℕ → ℝ)
    (hτ : ∀ I : RatBudgetInstance, guard I = true →
      ∀ cnt : ℕ, τfn I.numProjects ≤ (cnt : ℝ) ↔ kfn I ≤ cnt) :
    let L : Set RatBudgetInstance :=
      {I | ∃ h : I.IsValid, guard I = true ∧ (I.toRealInstance h).AllAgentsSat (τfn I.numProjects)}
    L ∈ NP encRatBudgetInstance ∧ L ∈ NP encRatBudgetUnary := by
  intro L
  have hbin : L ∈ NP encRatBudgetInstance := by
    let check : RatBudgetInstance × List ℚ → Bool := fun p =>
      p.1.isValidBool && guard p.1 && p.1.isRatAllocBool 1 p.2 &&
        p.1.satisfiesAllNatBool (kfn p.1) p.2
    have hcheck : ComputableInPolyTime check
        (encPair encRatBudgetInstance (encList encRat)) encBool := by
      have hI := fst encRatBudgetInstance (encList encRat)
      have hxs := snd encRatBudgetInstance (encList encRat)
      have h1 := RatBudgetInstance.computableInPolyTime_isValidBool.comp hI
      have h2 := hguard.comp hI
      have h3 := RatBudgetInstance.computableInPolyTime_isRatAllocBool.comp
        ((hI.prod (const 1)).prod hxs)
      have h4 := RatBudgetInstance.computableInPolyTime_satisfiesAllNatBool.comp
        ((hI.prod (hkfn.comp hI)).prod hxs)
      exact bool_and' (bool_and' (bool_and' h1 h2) h3) h4
    let poly : Polynomial ℕ := 2 * Polynomial.X ^ 2 + 9 * Polynomial.X
    refine mem_NP_of_check (p := poly) decoderRat.list hcheck (fun I xs hc => ?_) (fun I hI => ?_)
    · simp only [check, Bool.and_eq_true, RatBudgetInstance.isValidBool_eq_true_iff] at hc
      rcases hc with ⟨⟨⟨hv, hg⟩, ha⟩, hs⟩
      refine ⟨hv, hg, ?_⟩
      exact (I.allAgentsSat_toRealInstance_iff hv (hτ I hg)).mpr ⟨xs, ha, hs⟩
    · rcases hI with ⟨hv, hg, hsat⟩
      have hmb : (I.toRealInstance hv).MinBudgetSat (τfn I.numProjects) ((1 : ℚ) : ℝ) := by
        rcases hsat with ⟨x, ⟨hxa, hxb⟩, hxs⟩
        exact ⟨x, hxa, by simpa using hxb, hxs⟩
      obtain ⟨xs, ha, hs, hmem⟩ := (I.minBudgetSat_toRealInstance_iff hv (hτ I hg) 1).mp hmb
      have hlen : xs.length = I.numProjects := by
        simp only [RatBudgetInstance.isRatAllocBool, Bool.and_eq_true, beq_iff_eq] at ha
        exact ha.1.1
      refine ⟨xs, ?_, ?_⟩
      · simp [check, hv, hg, ha, hs]
      · have hw := I.length_encList_demand_witness_le hlen hmem
        simp only [poly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat,
          Polynomial.eval_pow, Polynomial.eval_X]
        linarith [show (encRatBudgetInstance I).length * (2 * (encRatBudgetInstance I).length + 9) =
          2 * (encRatBudgetInstance I).length ^ 2 + 9 * (encRatBudgetInstance I).length by ring]
  have hunary : L ∈ NP encRatBudgetUnary := by
    have hred : PolyTimeReducible encRatBudgetUnary encRatBudgetInstance L L :=
      ⟨id, computableInPolyTime_budgetUnary_to_binary, fun _ => Iff.rfl⟩
    exact hred.mem_NP hbin
  exact ⟨hbin, hunary⟩

/-- Uniform binary & unary `NP` membership lemma for `MIN-BUDGET-SAT` variants. -/
theorem mem_NP_minBudgetSat_scheme
    (guard : RatBudgetInstance → Bool) (kfn : RatBudgetInstance → ℕ)
    (hguard : ComputableInPolyTime guard encRatBudgetInstance encBool)
    (hkfn : ComputableInPolyTime kfn encRatBudgetInstance encUnary)
    (τfn : ℕ → ℝ)
    (hτ : ∀ I : RatBudgetInstance, guard I = true →
      ∀ cnt : ℕ, τfn I.numProjects ≤ (cnt : ℝ) ↔ kfn I ≤ cnt) :
    let L : Set MinBudgetInstance :=
      {M | ∃ h : M.inst.IsValid, guard M.inst = true ∧
        (M.inst.toRealInstance h).MinBudgetSat (τfn M.inst.numProjects) (M.budget : ℝ)}
    L ∈ NP encMinBudgetInstance ∧ L ∈ NP encMinBudgetUnary := by
  intro L
  have hbin : L ∈ NP encMinBudgetInstance := by
    let check : MinBudgetInstance × List ℚ → Bool := fun p =>
      p.1.inst.isValidBool && guard p.1.inst && p.1.inst.isRatAllocBool p.1.budget p.2 &&
        p.1.inst.satisfiesAllNatBool (kfn p.1.inst) p.2
    have hcheck : ComputableInPolyTime check
        (encPair encMinBudgetInstance (encList encRat)) encBool := by
      have hM := fst encMinBudgetInstance (encList encRat)
      have hI := encMinBudgetInstance_inst_polyTime hM
      have hB := encMinBudgetInstance_budget_polyTime hM
      have hxs := snd encMinBudgetInstance (encList encRat)
      have h1 := RatBudgetInstance.computableInPolyTime_isValidBool.comp hI
      have h2 := hguard.comp hI
      have h3 := RatBudgetInstance.computableInPolyTime_isRatAllocBool.comp ((hI.prod hB).prod hxs)
      have h4 := RatBudgetInstance.computableInPolyTime_satisfiesAllNatBool.comp
        ((hI.prod (hkfn.comp hI)).prod hxs)
      exact bool_and' (bool_and' (bool_and' h1 h2) h3) h4
    let poly : Polynomial ℕ := 2 * Polynomial.X ^ 2 + 9 * Polynomial.X
    refine mem_NP_of_check (p := poly) decoderRat.list hcheck (fun M xs hc => ?_) (fun M hM => ?_)
    · simp only [check, Bool.and_eq_true, RatBudgetInstance.isValidBool_eq_true_iff] at hc
      rcases hc with ⟨⟨⟨hv, hg⟩, ha⟩, hs⟩
      exact ⟨hv, hg, RatBudgetInstance.minBudgetSat_toRealInstance_of_bool hv (hτ M.inst hg) ha hs⟩
    · rcases hM with ⟨hv, hg, hmb⟩
      obtain ⟨xs, ha, hs, hmem⟩ :=
        (M.inst.minBudgetSat_toRealInstance_iff hv (hτ M.inst hg) M.budget).mp hmb
      have hlen : xs.length = M.inst.numProjects := by
        simp only [RatBudgetInstance.isRatAllocBool, Bool.and_eq_true, beq_iff_eq] at ha
        exact ha.1.1
      refine ⟨xs, by simp [check, hv, hg, ha, hs], ?_⟩
      have hw := M.inst.length_encList_demand_witness_le hlen hmem
      have hIL : (encRatBudgetInstance M.inst).length ≤ (encMinBudgetInstance M).length := by
        enc_len [encMinBudgetInstance_apply]
      have hmono : (encRatBudgetInstance M.inst).length *
          (2 * (encRatBudgetInstance M.inst).length + 9) ≤
          (encMinBudgetInstance M).length * (2 * (encMinBudgetInstance M).length + 9) :=
        Nat.mul_le_mul hIL (by omega)
      simp only [poly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat,
        Polynomial.eval_pow, Polynomial.eval_X]
      have hring : (encMinBudgetInstance M).length * (2 * (encMinBudgetInstance M).length + 9) =
          2 * (encMinBudgetInstance M).length ^ 2 + 9 * (encMinBudgetInstance M).length := by ring
      exact hw.trans (hring ▸ hmono)
  have hunary : L ∈ NP encMinBudgetUnary := by
    have hred : PolyTimeReducible encMinBudgetUnary encMinBudgetInstance L L :=
      ⟨id, computableInPolyTime_minBudgetUnary_to_binary, fun _ => Iff.rfl⟩
    exact hred.mem_NP hbin
  exact ⟨hbin, hunary⟩

/-- `ALL-AGENTS-SAT(m - c)` belongs to `NP` under both binary and unary numerical encodings for
every fixed `c : ℕ`. -/
theorem mem_NP_allAgentsSatAllBut (c : ℕ) :
    AllAgentsSatAllBut c ∈ NP encRatBudgetInstance ∧
      AllAgentsSatAllBut c ∈ NP encRatBudgetUnary := by
  have h := mem_NP_allAgentsSat_scheme
    (guard := fun I => decide (c ≤ I.numProjects))
    (kfn := fun I => I.numProjects - c)
    (unary_le' (const c) (encRatBudgetInstance_numProjects_polyTime id'))
    (unary_sub' (encRatBudgetInstance_numProjects_polyTime id') (const c))
    (τfn := fun m => (m : ℝ) - (c : ℝ))
    (fun I hg cnt => by
      have hcm : c ≤ I.numProjects := of_decide_eq_true hg
      have hcast : ((I.numProjects - c : ℕ) : ℝ) = (I.numProjects : ℝ) - (c : ℝ) :=
        Nat.cast_sub hcm
      rw [← hcast]
      exact Nat.cast_le)
  simpa [AllAgentsSatAllBut] using h

/-- `TightAllAgentsSatAllBut c` belongs to `NP` under both binary and unary numerical encodings for
every fixed `c : ℕ`. -/
theorem mem_NP_tightAllAgentsSatAllBut (c : ℕ) :
    TightAllAgentsSatAllBut c ∈ NP encRatBudgetInstance ∧
      TightAllAgentsSatAllBut c ∈ NP encRatBudgetUnary := by
  have h := mem_NP_allAgentsSat_scheme
    (guard := fun I => I.isTightBool && decide (c ≤ I.numProjects))
    (kfn := fun I => I.numProjects - c)
    (bool_and' RatBudgetInstance.computableInPolyTime_isTightBool
      (unary_le' (const c) (encRatBudgetInstance_numProjects_polyTime id')))
    (unary_sub' (encRatBudgetInstance_numProjects_polyTime id') (const c))
    (τfn := fun m => (m : ℝ) - (c : ℝ))
    (fun I hg cnt => by
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hg
      rw [← Nat.cast_sub hg.2]
      exact Nat.cast_le)
  simpa [TightAllAgentsSatAllBut, and_assoc] using h

/-- Arithmetic helper: `(m : ℝ) / 2 ≤ (cnt : ℝ) ↔ (m + 1) / 2 ≤ cnt`. -/
theorem half_le_natCast_iff (m cnt : ℕ) : (m : ℝ) / 2 ≤ (cnt : ℝ) ↔ (m + 1) / 2 ≤ cnt := by
  have h2 : (m : ℝ) / 2 ≤ (cnt : ℝ) ↔ (m : ℝ) ≤ ((2 * cnt : ℕ) : ℝ) := by
    push_cast; constructor <;> intro h <;> linarith
  rw [h2, Nat.cast_le]
  omega

/-- Computing `n / 2` in unary is polynomial-time. -/
private theorem computableInPolyTime_unary_half :
    ComputableInPolyTime (fun n : ℕ => n / 2) encUnary encUnary :=
  (binary_min_unary' id' (binary_div' unary_to_binary (const 2))).of_enc_eq
    fun n => congrArg encUnary (Nat.min_eq_right (Nat.div_le_self n 2)).symm

/-- `MinBudgetSatHalf` and `TightMinBudgetSatHalf` belong to `NP` under both binary and unary
encodings. -/
theorem mem_NP_minBudgetSatHalf :
    (MinBudgetSatHalf ∈ NP encMinBudgetInstance ∧ MinBudgetSatHalf ∈ NP encMinBudgetUnary) ∧
    (TightMinBudgetSatHalf ∈ NP encMinBudgetInstance ∧
      TightMinBudgetSatHalf ∈ NP encMinBudgetUnary) := by
  have hk : ComputableInPolyTime (fun I : RatBudgetInstance => (I.numProjects + 1) / 2)
      encRatBudgetInstance encUnary :=
    computableInPolyTime_unary_half.comp
      (unary_add' (encRatBudgetInstance_numProjects_polyTime id') (const 1))
  have h1 := mem_NP_minBudgetSat_scheme (fun _ => true) (fun I => (I.numProjects + 1) / 2)
    (const true) hk (fun m => (m : ℝ) / 2) (fun I _ cnt => half_le_natCast_iff I.numProjects cnt)
  have h2 := mem_NP_minBudgetSat_scheme RatBudgetInstance.isTightBool
    (fun I => (I.numProjects + 1) / 2) RatBudgetInstance.computableInPolyTime_isTightBool hk
    (fun m => (m : ℝ) / 2) (fun I _ cnt => half_le_natCast_iff I.numProjects cnt)
  exact ⟨by simpa [MinBudgetSatHalf] using h1, by simpa [TightMinBudgetSatHalf] using h2⟩

/-- `MinBudgetSatAllButOne` and `TightMinBudgetSatAllButOne` belong to `NP` under both binary and
unary encodings. -/
theorem mem_NP_minBudgetSatAllButOne :
    (MinBudgetSatAllButOne ∈ NP encMinBudgetInstance ∧
      MinBudgetSatAllButOne ∈ NP encMinBudgetUnary) ∧
    (TightMinBudgetSatAllButOne ∈ NP encMinBudgetInstance ∧
      TightMinBudgetSatAllButOne ∈ NP encMinBudgetUnary) := by
  have hm : ComputableInPolyTime RatBudgetInstance.numProjects encRatBudgetInstance encUnary :=
    encRatBudgetInstance_numProjects_polyTime id'
  have hk := unary_sub' hm (const 1)
  have h1 := mem_NP_minBudgetSat_scheme (fun I => decide (1 ≤ I.numProjects))
    (fun I => I.numProjects - 1) (unary_le' (const 1) hm) hk (fun m => (m : ℝ) - 1)
    (fun I hg cnt => by
      have hm1 : 1 ≤ I.numProjects := of_decide_eq_true hg
      have hc : ((I.numProjects - 1 : ℕ) : ℝ) = (I.numProjects : ℝ) - 1 := by
        rw [Nat.cast_sub hm1, Nat.cast_one]
      rw [← hc]; exact Nat.cast_le)
  have h2 := mem_NP_minBudgetSat_scheme (fun I => I.isTightBool && decide (1 ≤ I.numProjects))
    (fun I => I.numProjects - 1)
    (bool_and' RatBudgetInstance.computableInPolyTime_isTightBool (unary_le' (const 1) hm)) hk
    (fun m => (m : ℝ) - 1)
    (fun I hg cnt => by
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hg
      have hc : ((I.numProjects - 1 : ℕ) : ℝ) = (I.numProjects : ℝ) - 1 := by
        rw [Nat.cast_sub hg.2, Nat.cast_one]
      rw [← hc]; exact Nat.cast_le)
  exact ⟨by simpa [MinBudgetSatAllButOne] using h1,
    by simpa [TightMinBudgetSatAllButOne, and_assoc] using h2⟩

/-- `MinBudgetSatOne` and `TightMinBudgetSatOne` belong to `NP` under both binary and unary
encodings. -/
theorem mem_NP_minBudgetSatOne :
    (MinBudgetSatOne ∈ NP encMinBudgetInstance ∧ MinBudgetSatOne ∈ NP encMinBudgetUnary) ∧
    (TightMinBudgetSatOne ∈ NP encMinBudgetInstance ∧
      TightMinBudgetSatOne ∈ NP encMinBudgetUnary) := by
  have hm : ComputableInPolyTime RatBudgetInstance.numProjects encRatBudgetInstance encUnary :=
    encRatBudgetInstance_numProjects_polyTime id'
  have h1 := mem_NP_minBudgetSat_scheme (fun I => decide (1 ≤ I.numProjects)) (fun _ => 1)
    (unary_le' (const 1) hm) (const 1) (fun _ => 1)
    (fun _ _ cnt => by exact_mod_cast Iff.rfl)
  have h2 := mem_NP_minBudgetSat_scheme (fun I => I.isTightBool && decide (1 ≤ I.numProjects))
    (fun _ => 1)
    (bool_and' RatBudgetInstance.computableInPolyTime_isTightBool (unary_le' (const 1) hm))
    (const 1) (fun _ => 1) (fun _ _ cnt => by exact_mod_cast Iff.rfl)
  exact ⟨by simpa [MinBudgetSatOne] using h1,
    by simpa [TightMinBudgetSatOne, and_assoc] using h2⟩

/-- Lifting strong NP-hardness (under unary encoding) to standard binary NP-hardness for
`RatBudgetInstance` problems. -/
theorem npHard_binary_of_unary {L : Set RatBudgetInstance} (h : NPHard encRatBudgetUnary L) :
    NPHard encRatBudgetInstance L := fun _ encA A hA =>
  PolyTimeReducible.trans (h encA A hA)
    ⟨id, computableInPolyTime_budgetUnary_to_binary, fun _ => Iff.rfl⟩

/-- Lifting strong NP-hardness (under unary encoding) to standard binary NP-hardness for
`MinBudgetInstance` problems. -/
theorem npHard_minBudget_binary_of_unary {L : Set MinBudgetInstance}
    (h : NPHard encMinBudgetUnary L) :
    NPHard encMinBudgetInstance L := fun _ encA A hA =>
  PolyTimeReducible.trans (h encA A hA)
    ⟨id, computableInPolyTime_minBudgetUnary_to_binary, fun _ => Iff.rfl⟩

/-- Optimization-to-decision complexity bridge for Section 5: if a minimum-budget decision problem
`L` is `NPComplete`, then no polynomial-time algorithm computes `ratMinTotalBudget τ` (even just on
tight instances!) unless `P = NP`. -/
theorem P_eq_NP_of_polyTime_minBudget
    {τ : ℕ → ℝ} {guard : RatBudgetInstance → Bool}
    (hguard : ComputableInPolyTime guard encRatBudgetInstance encBool)
    (hτ_le : ∀ I : RatBudgetInstance, I.IsValid → guard I = true →
      τ I.numProjects ≤ (I.numProjects : ℝ))
    {L : Set MinBudgetInstance}
    (hL_eq : L = {M | ∃ h : M.inst.IsValid, guard M.inst = true ∧
      (M.inst.toRealInstance h).MinBudgetSat (τ M.inst.numProjects) (M.budget : ℝ)})
    (hnpc : NPComplete encMinBudgetInstance L)
    {f : RatBudgetInstance → ℚ}
    (hf_poly : ComputableInPolyTime f encRatBudgetInstance encRat)
    (hf_spec : ∀ (I : RatBudgetInstance) (h : I.IsValid), guard I = true →
      ((f I : ℚ) : ℝ) = (I.toRealInstance h).minTotalBudget (τ I.numProjects))
    {α : Type} (enc : α ↪ List Bool) :
    P enc = NP enc := by
  have hmemP : L ∈ P encMinBudgetInstance := by
    let dec : MinBudgetInstance → Bool := fun M =>
      M.inst.isValidBool && guard M.inst && decide (f M.inst ≤ M.budget)
    have hdec : ComputableInPolyTime dec encMinBudgetInstance encBool := by
      have hI : ComputableInPolyTime MinBudgetInstance.inst encMinBudgetInstance
          encRatBudgetInstance := encMinBudgetInstance_inst_polyTime id'
      have hB : ComputableInPolyTime MinBudgetInstance.budget encMinBudgetInstance encRat :=
        encMinBudgetInstance_budget_polyTime id'
      exact bool_and'
        (bool_and' (RatBudgetInstance.computableInPolyTime_isValidBool.comp hI) (hguard.comp hI))
        (rat_le' (hf_poly.comp hI) hB)
    refine ⟨dec, hdec, fun M => ?_⟩
    rw [hL_eq]
    simp only [Set.mem_ofPred_eq, dec, Bool.and_eq_true, RatBudgetInstance.isValidBool_eq_true_iff,
      decide_eq_true_eq]
    constructor
    · rintro ⟨hv, hg, hmb⟩
      refine ⟨⟨hv, hg⟩, ?_⟩
      have hle := (M.inst.minBudgetSat_iff_ratMinTotalBudget_le hv (hτ_le M.inst hv hg) M.budget).mp
        hmb
      have heq : f M.inst = M.inst.ratMinTotalBudget τ := by
        exact_mod_cast (hf_spec M.inst hv hg).trans
          (M.inst.ratMinTotalBudget_spec hv (hτ_le M.inst hv hg)).2.symm
      exact heq ▸ hle
    · rintro ⟨⟨hv, hg⟩, hle⟩
      refine ⟨hv, hg, ?_⟩
      rw [M.inst.minBudgetSat_iff_ratMinTotalBudget_le hv (hτ_le M.inst hv hg)]
      have heq : f M.inst = M.inst.ratMinTotalBudget τ := by
        exact_mod_cast (hf_spec M.inst hv hg).trans
          (M.inst.ratMinTotalBudget_spec hv (hτ_le M.inst hv hg)).2.symm
      exact heq ▸ hle
  exact hnpc.P_eq_NP_of_mem_P hmemP enc

end Papers.arxiv_2502_00484

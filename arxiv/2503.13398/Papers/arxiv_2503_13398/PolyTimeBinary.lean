module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jean-Lou De Carufel, Anil Maheshwari, Saeed
   Odak, Bodhayan Roy, Michiel Smid, Marc Vicuna, "Deciding if a DAG is Interesting is Hard",
   arXiv:2503.13398 (v1), https://arxiv.org/abs/2503.13398v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2503_13398.Basic
public import PaperLib.Computability.Complexity.NotAllEqualSAT.PolyTime

import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition

/-!
# Polynomial-Time Combinators and Binary Arithmetic

Provides shared `ComputableInPolyTime` arithmetic/list combinators and polynomial-time binary
arithmetic on `Computability.encodeBinaryNat` (`Nat.bits`) used by the Section 2 (`thm:ip`) and
Section 3 (`thm:kip`) Karp reductions of De Carufel, Maheshwari, Odak, Roy, Smid, and Vicuna
(`arXiv:2503.13398v1`, "Deciding if a DAG is Interesting is Hard").

## Main declarations

- `Papers.arxiv_2503_13398.natOfBits`, `Papers.arxiv_2503_13398.stripTrailingFalse`,
  `Papers.arxiv_2503_13398.binaryAdd`, `Papers.arxiv_2503_13398.binaryMulConst`,
  `Papers.arxiv_2503_13398.binaryPowConst`
- `Papers.arxiv_2503_13398.computableInPolyTime_binaryAdd`,
  `Papers.arxiv_2503_13398.computableInPolyTime_unaryToBinary`,
  `Papers.arxiv_2503_13398.computableInPolyTime_binaryMulConst`,
  `Papers.arxiv_2503_13398.computableInPolyTime_binaryPowConst`
- `Papers.arxiv_2503_13398.computableInPolyTime_encodeBinaryNatToken`

## Source correspondence

- `main.tex` (Section 2 lines 291–293 & 405; Section 3 lines
  471–473 & 493–503: polynomial-time binary construction of the threshold parameters
  $t = (2^5 \cdot 3^2 \cdot 5! \cdot (6!)^3)^m \cdot (7^{87})^{m^2}$ and
  $t = (k+1)!^{2n+m-\tau}$).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2503_13398

open Computability

/-! ### Section 1: Shared Polynomial-Time Arithmetic and List Combinators -/

section PolyCombinators

variable {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}

lemma pfst [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) ea Prod.fst := computableInPolyTime_fst ea eb

lemma psnd [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) eb Prod.snd := computableInPolyTime_snd ea eb

lemma pconst [Finite αΓ] (b : β) :
    ComputableInPolyTime ea eb (fun _ ↦ b) := computableInPolyTime_const ea eb b

lemma padd {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x + g x) :=
  (hf.prodMk hg).comp computableInPolyTime_add_unary

lemma psub {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x - g x) :=
  (hf.prodMk hg).comp computableInPolyTime_sub_unary

lemma pmul {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x * g x) :=
  (hf.prodMk hg).comp computableInPolyTime_mul_unary

lemma pdiv {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x / g x) :=
  (hf.prodMk hg).comp computableInPolyTime_div_unary

lemma pmod {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x % g x) :=
  (hf.prodMk hg).comp computableInPolyTime_mod_unary

lemma plt {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x < g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_lt_unary

lemma ple {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x ≤ g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_le_unary

lemma peq {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x = g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_eq_unary

lemma papp {f g : α → List Bool} (hf : ComputableInPolyTime ea id f)
    (hg : ComputableInPolyTime ea id g) :
    ComputableInPolyTime ea (id : List Bool → List Bool) (fun x ↦ f x ++ g x) :=
  (hf.prodMk hg).comp computableInPolyTime_list_append

lemma pgetD {f : α → List Bool} {g : α → ℕ}
    (hf : ComputableInPolyTime ea (id : List Bool → List Bool) f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ (f x).getD (g x) false) :=
  (hf.prodMk hg).comp computableInPolyTime_list_getD

lemma plengthBool {f : α → List Bool}
    (hf : ComputableInPolyTime ea (id : List Bool → List Bool) f) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ (f x).length) :=
  hf.comp (computableInPolyTime_length (id : List Bool → List Bool))

lemma pmax {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ max (f x) (g x)) :=
  (ComputableInPolyTime.ite (ple hf hg) hg hf).of_eq fun x ↦ by
    split_ifs with h <;> simp_all [max_def]

end PolyCombinators

/-! ### Section 2: LSB-First Bit Lists, Canonical Normalization, and Addition -/

/-- Decode an LSB-first bit list into a natural number. -/
def natOfBits : List Bool → ℕ
  | [] => 0
  | b :: bs => (if b then 1 else 0) + 2 * natOfBits bs

@[simp]
lemma natOfBits_nil : natOfBits [] = 0 := rfl

@[simp]
lemma natOfBits_cons (b : Bool) (bs : List Bool) :
    natOfBits (b :: bs) = (if b then 1 else 0) + 2 * natOfBits bs := rfl

/-- `natOfBits` is the left inverse of `Computability.encodeBinaryNat`. -/
theorem natOfBits_encodeBinaryNat (n : ℕ) : natOfBits (encodeBinaryNat n) = n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases eq_or_ne n 0 with rfl | hn0
    · simp
    · have hcons : encodeBinaryNat n = decide (n % 2 = 1) :: encodeBinaryNat (n / 2) := by
        rw [encodeBinaryNat_def, encodeBinaryNat_def]
        rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
        · rw [show 2 * k / 2 = k by omega, show (2 * k) % 2 = 0 by omega,
            Nat.bit0_bits k (by omega)]
          rfl
        · rw [show (2 * k + 1) / 2 = k by omega, show (2 * k + 1) % 2 = 1 by omega,
            Nat.bit1_bits k]
          rfl
      rw [hcons, natOfBits_cons, ih (n / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero hn0) (by decide))]
      by_cases hmod : n % 2 = 1 <;> simp [hmod] <;> omega

/-- Strip redundant trailing `false` bits from an LSB-first bit list. -/
def stripTrailingFalse : List Bool → List Bool
  | [] => []
  | b :: bs =>
    match stripTrailingFalse bs with
    | [] => if b then [true] else []
    | bs' => b :: bs'

@[simp]
lemma stripTrailingFalse_nil : stripTrailingFalse [] = [] := rfl

/-- `stripTrailingFalse` preserves `natOfBits`. -/
theorem natOfBits_stripTrailingFalse : ∀ bs : List Bool,
    natOfBits (stripTrailingFalse bs) = natOfBits bs
  | [] => rfl
  | b :: bs => by
    simp only [stripTrailingFalse]
    have ih := natOfBits_stripTrailingFalse bs
    cases h : stripTrailingFalse bs with
    | nil =>
      rw [h] at ih
      cases b <;> simp at ih ⊢ <;> omega
    | cons c cs =>
      rw [h] at ih
      simp [ih]

/-- `stripTrailingFalse bs` equals the canonical `encodeBinaryNat (natOfBits bs)`. -/
theorem stripTrailingFalse_eq_encodeBinaryNat : ∀ bs : List Bool,
    stripTrailingFalse bs = encodeBinaryNat (natOfBits bs)
  | [] => by simp
  | b :: bs => by
    simp only [stripTrailingFalse, stripTrailingFalse_eq_encodeBinaryNat bs]
    cases h : encodeBinaryNat (natOfBits bs) with
    | nil =>
      have hzero : natOfBits bs = 0 := by
        rw [← natOfBits_encodeBinaryNat (natOfBits bs), h, natOfBits_nil]
      cases b
      · simp [hzero]
      · simp [hzero, encodeBinaryNat_def, Nat.one_bits]
    | cons c cs =>
      have hne : natOfBits bs ≠ 0 := by
        intro hz
        rw [hz, encodeBinaryNat_zero] at h
        cases h
      have htot : (if b then 1 else 0) + 2 * natOfBits bs ≠ 0 := by omega
      have hbits : encodeBinaryNat ((if b then 1 else 0) + 2 * natOfBits bs) =
          b :: encodeBinaryNat (natOfBits bs) := by
        rw [encodeBinaryNat_def, encodeBinaryNat_def]
        cases b
        · simpa using Nat.bit0_bits (natOfBits bs) hne
        · simpa [Nat.add_comm] using Nat.bit1_bits (natOfBits bs)
      rw [natOfBits_cons, hbits, h]

/-- Bitwise ripple-carry addition of two LSB-first bit lists (before stripping trailing zeros). -/
def rawBinaryAdd : Bool → List Bool → List Bool → List Bool
  | false, [], [] => []
  | true, [], [] => [true]
  | c, [], b :: bs =>
    let s := (if c then 1 else 0) + (if b then 1 else 0)
    decide (s % 2 = 1) :: rawBinaryAdd (decide (2 ≤ s)) [] bs
  | c, a :: as, [] =>
    let s := (if c then 1 else 0) + (if a then 1 else 0)
    decide (s % 2 = 1) :: rawBinaryAdd (decide (2 ≤ s)) as []
  | c, a :: as, b :: bs =>
    let s := (if c then 1 else 0) + (if a then 1 else 0) + (if b then 1 else 0)
    decide (s % 2 = 1) :: rawBinaryAdd (decide (2 ≤ s)) as bs

lemma natOfBits_rawBinaryAdd : ∀ (c : Bool) (as bs : List Bool),
    natOfBits (rawBinaryAdd c as bs) = (if c then 1 else 0) + natOfBits as + natOfBits bs
  | false, [], [] => by simp [rawBinaryAdd]
  | true, [], [] => by simp [rawBinaryAdd]
  | c, [], b :: bs => by
    simp only [rawBinaryAdd, natOfBits_cons, natOfBits_nil, natOfBits_rawBinaryAdd _ [] bs]
    cases c <;> cases b <;> simp; omega
  | c, a :: as, [] => by
    simp only [rawBinaryAdd, natOfBits_cons, natOfBits_nil, natOfBits_rawBinaryAdd _ as []]
    cases c <;> cases a <;> simp; omega
  | c, a :: as, b :: bs => by
    simp only [rawBinaryAdd, natOfBits_cons, natOfBits_rawBinaryAdd _ as bs]
    cases c <;> cases a <;> cases b <;> simp <;> omega

lemma length_rawBinaryAdd_le : ∀ (c : Bool) (as bs : List Bool),
    (rawBinaryAdd c as bs).length ≤ max as.length bs.length + 1
  | false, [], [] => by simp [rawBinaryAdd]
  | true, [], [] => by simp [rawBinaryAdd]
  | c, [], b :: bs => by
    simp only [rawBinaryAdd, List.length_cons, List.length_nil, Nat.zero_max]
    have := length_rawBinaryAdd_le (decide (2 ≤ (if c then 1 else 0) + (if b then 1 else 0))) [] bs
    simp only [List.length_nil, Nat.zero_max] at this
    omega
  | c, a :: as, [] => by
    simp only [rawBinaryAdd, List.length_cons, List.length_nil, Nat.max_zero]
    have := length_rawBinaryAdd_le (decide (2 ≤ (if c then 1 else 0) + (if a then 1 else 0))) as []
    simp only [List.length_nil, Nat.max_zero] at this
    omega
  | c, a :: as, b :: bs => by
    simp only [rawBinaryAdd, List.length_cons]
    have := length_rawBinaryAdd_le
      (decide (2 ≤ (if c then 1 else 0) + (if a then 1 else 0) + (if b then 1 else 0))) as bs
    omega

/-- Canonical binary addition on LSB-first bit lists. -/
def binaryAdd (as bs : List Bool) : List Bool :=
  stripTrailingFalse (rawBinaryAdd false as bs)

/-- `binaryAdd` agrees with `+` on `Computability.encodeBinaryNat`. -/
theorem binaryAdd_encodeBinaryNat (a b : ℕ) :
    binaryAdd (encodeBinaryNat a) (encodeBinaryNat b) = encodeBinaryNat (a + b) := by
  rw [binaryAdd, stripTrailingFalse_eq_encodeBinaryNat, natOfBits_rawBinaryAdd,
    natOfBits_encodeBinaryNat, natOfBits_encodeBinaryNat]
  simp

/-! ### Section 3: Polynomial-Time Bitwise Addition, Multiplication, and Exponentiation -/

private def rawAddIterStep (p : ((List Bool × List Bool) × ℕ) × List Bool) : List Bool :=
  let q := p.1
  let st := p.2
  let c := st.headD false
  let a := q.1.1.getD q.2 false
  let b := q.1.2.getD q.2 false
  if decide (q.2 = max q.1.1.length q.1.2.length) && !c then
    st
  else
    let s := (if c then 1 else 0) + (if a then 1 else 0) + (if b then 1 else 0)
    decide (2 ≤ s) :: decide (s % 2 = 1) :: st.tail

private lemma poly_rawAddIterStep :
    ComputableInPolyTime
      (encodeProdList
        (encodeProdList (encodeProdList (id : List Bool → List Bool) (id : List Bool → List Bool))
          unaryUnit)
        (id : List Bool → List Bool))
      (id : List Bool → List Bool)
      rawAddIterStep := by
  let encPair := encodeProdList (id : List Bool → List Bool) (id : List Bool → List Bool)
  let encQ := encodeProdList encPair unaryUnit
  let enc := encodeProdList encQ (id : List Bool → List Bool)
  have hq : ComputableInPolyTime enc encQ Prod.fst := pfst
  have hst : ComputableInPolyTime enc (id : List Bool → List Bool) Prod.snd := psnd
  have hp : ComputableInPolyTime enc encPair (fun p ↦ p.1.1) := hq.comp pfst
  have has : ComputableInPolyTime enc (id : List Bool → List Bool) (fun p ↦ p.1.1.1) :=
    hp.comp pfst
  have hbs : ComputableInPolyTime enc (id : List Bool → List Bool) (fun p ↦ p.1.1.2) :=
    hp.comp psnd
  have hi : ComputableInPolyTime enc unaryUnit (fun p ↦ p.1.2) := hq.comp psnd
  have hc : ComputableInPolyTime enc encodeBool (fun p ↦ p.2.headD false) :=
    hst.comp computableInPolyTime_list_headD
  have ha : ComputableInPolyTime enc encodeBool (fun p ↦ p.1.1.1.getD p.1.2 false) :=
    pgetD has hi
  have hb : ComputableInPolyTime enc encodeBool (fun p ↦ p.1.1.2.getD p.1.2 false) :=
    pgetD hbs hi
  have hmax : ComputableInPolyTime enc unaryUnit (fun p ↦ max p.1.1.1.length p.1.1.2.length) :=
    pmax (plengthBool has) (plengthBool hbs)
  have hdone : ComputableInPolyTime enc encodeBool
      (fun p ↦ decide (p.1.2 = max p.1.1.1.length p.1.1.2.length) && !(p.2.headD false)) :=
    (peq hi hmax).and hc.not
  have hsum : ComputableInPolyTime enc unaryUnit
      (fun p ↦ (if p.2.headD false then 1 else 0) +
        (if p.1.1.1.getD p.1.2 false then 1 else 0) +
        (if p.1.1.2.getD p.1.2 false then 1 else 0)) :=
    padd (padd (ComputableInPolyTime.ite hc (pconst 1) (pconst 0))
      (ComputableInPolyTime.ite ha (pconst 1) (pconst 0)))
      (ComputableInPolyTime.ite hb (pconst 1) (pconst 0))
  have hcarry : ComputableInPolyTime enc encodeBool
      (fun p ↦ decide (2 ≤ (if p.2.headD false then 1 else 0) +
        (if p.1.1.1.getD p.1.2 false then 1 else 0) +
        (if p.1.1.2.getD p.1.2 false then 1 else 0))) :=
    ple (pconst 2) hsum
  have hbit : ComputableInPolyTime enc encodeBool
      (fun p ↦ decide (((if p.2.headD false then 1 else 0) +
        (if p.1.1.1.getD p.1.2 false then 1 else 0) +
        (if p.1.1.2.getD p.1.2 false then 1 else 0)) % 2 = 1)) :=
    peq (pmod hsum (pconst 2)) (pconst 1)
  have htail : ComputableInPolyTime enc (id : List Bool → List Bool) (fun p ↦ p.2.tail) :=
    hst.comp computableInPolyTime_list_tail
  have hstep1 := (hbit.prodMk htail).comp computableInPolyTime_list_cons
  have hstep2 := (hcarry.prodMk hstep1).comp computableInPolyTime_list_cons
  exact (ComputableInPolyTime.ite hdone hst hstep2).of_eq fun p ↦ by
    dsimp only [rawAddIterStep, Function.comp_apply]

private def rawAddCarryBits : Bool → List Bool → List Bool → Bool × List Bool
  | c, [], [] => (c, [])
  | c, [], b :: bs =>
    let s := (if c then 1 else 0) + (if b then 1 else 0)
    let r := rawAddCarryBits (decide (2 ≤ s)) [] bs
    (r.1, decide (s % 2 = 1) :: r.2)
  | c, a :: as, [] =>
    let s := (if c then 1 else 0) + (if a then 1 else 0)
    let r := rawAddCarryBits (decide (2 ≤ s)) as []
    (r.1, decide (s % 2 = 1) :: r.2)
  | c, a :: as, b :: bs =>
    let s := (if c then 1 else 0) + (if a then 1 else 0) + (if b then 1 else 0)
    let r := rawAddCarryBits (decide (2 ≤ s)) as bs
    (r.1, decide (s % 2 = 1) :: r.2)

private lemma rawBinaryAdd_eq_rawAddCarryBits : ∀ (c : Bool) (as bs : List Bool),
    rawBinaryAdd c as bs =
      (rawAddCarryBits c as bs).2 ++ if (rawAddCarryBits c as bs).1 then [true] else []
  | false, [], [] => by simp [rawBinaryAdd, rawAddCarryBits]
  | true, [], [] => by simp [rawBinaryAdd, rawAddCarryBits]
  | c, [], b :: bs => by
    simp only [rawBinaryAdd, rawAddCarryBits, rawBinaryAdd_eq_rawAddCarryBits _ [] bs,
      List.cons_append]
  | c, a :: as, [] => by
    simp only [rawBinaryAdd, rawAddCarryBits, rawBinaryAdd_eq_rawAddCarryBits _ as [],
      List.cons_append]
  | c, a :: as, b :: bs => by
    simp only [rawBinaryAdd, rawAddCarryBits, rawBinaryAdd_eq_rawAddCarryBits _ as bs,
      List.cons_append]

private lemma iterUnary_rawAddIterStep_ne_nil (c : Bool) (q : List Bool × List Bool) (m : ℕ) :
    iterUnary rawAddIterStep (fun _ ↦ [c]) q m ≠ [] := by
  induction m with
  | zero => rw [iterUnary_zero]; simp
  | succ m ih =>
    rw [iterUnary_succ]
    dsimp only [rawAddIterStep]
    split_ifs <;> simp [ih]

private lemma headD_append_of_ne_nil {xs ys : List Bool} (h : xs ≠ []) :
    (xs ++ ys).headD false = xs.headD false := by
  cases xs with
  | nil => exact absurd rfl h
  | cons _ _ => rfl

private lemma tail_append_of_ne_nil {xs ys : List Bool} (h : xs ≠ []) :
    (xs ++ ys).tail = xs.tail ++ ys := by
  cases xs with
  | nil => exact absurd rfl h
  | cons _ _ => rfl

private lemma iterUnary_rawAddIterStep_shift (c : Bool) (as bs : List Bool) (m : ℕ)
    (hne_ab : as ≠ [] ∨ bs ≠ []) :
    let s := (if c then 1 else 0) + (if as.headD false then 1 else 0) +
      (if bs.headD false then 1 else 0)
    iterUnary rawAddIterStep (fun _ ↦ [c]) (as, bs) (m + 1) =
      iterUnary rawAddIterStep (fun _ ↦ [decide (2 ≤ s)]) (as.tail, bs.tail) m ++
        [decide (s % 2 = 1)] := by
  dsimp only
  induction m with
  | zero =>
    rw [iterUnary_succ, iterUnary_zero, iterUnary_zero]
    dsimp only [rawAddIterStep]
    cases c <;> cases as <;> cases bs <;> simp_all
  | succ m ih =>
    rw [iterUnary_succ, ih, iterUnary_succ]
    have hne := iterUnary_rawAddIterStep_ne_nil
      (decide (2 ≤ (if c then 1 else 0) + (if as.headD false then 1 else 0) +
        (if bs.headD false then 1 else 0))) (as.tail, bs.tail) m
    have hget1 : as.getD (m + 1) false = as.tail.getD m false := by cases as <;> simp
    have hget2 : bs.getD (m + 1) false = bs.tail.getD m false := by cases bs <;> simp
    have hmax : decide (m + 1 = max as.length bs.length) =
        decide (m = max as.tail.length bs.tail.length) := by
      cases as <;> cases bs <;> simp_all; rfl
    dsimp only [rawAddIterStep]
    rw [headD_append_of_ne_nil hne, tail_append_of_ne_nil hne, hget1, hget2, hmax]
    split_ifs <;> rfl

private lemma iterUnary_rawAddIterStep_max : ∀ (c : Bool) (as bs : List Bool),
    iterUnary rawAddIterStep (fun _ ↦ [c]) (as, bs) (max as.length bs.length) =
      (rawAddCarryBits c as bs).1 :: (rawAddCarryBits c as bs).2.reverse
  | c, [], [] => by
    simp only [List.length_nil, Nat.max_self, rawAddCarryBits, List.reverse_nil]
    rw [iterUnary_zero]
  | c, [], b :: bs => by
    have hmax : max ([] : List Bool).length (b :: bs).length =
        max ([] : List Bool).length bs.length + 1 := by simp
    rw [hmax, iterUnary_rawAddIterStep_shift _ _ _ _ (Or.inr (List.cons_ne_nil _ _))]
    simp only [List.headD_nil, List.headD_cons, List.tail_nil, List.tail_cons, Bool.false_eq_true,
      ↓reduceIte, Nat.add_zero]
    rw [iterUnary_rawAddIterStep_max]
    simp only [rawAddCarryBits, List.reverse_cons, List.cons_append]
    rfl
  | c, a :: as, [] => by
    have hmax : max (a :: as).length ([] : List Bool).length =
        max as.length ([] : List Bool).length + 1 := by simp
    rw [hmax, iterUnary_rawAddIterStep_shift _ _ _ _ (Or.inl (List.cons_ne_nil _ _))]
    simp only [List.headD_nil, List.headD_cons, List.tail_nil, List.tail_cons, Bool.false_eq_true,
      ↓reduceIte, Nat.add_zero]
    rw [iterUnary_rawAddIterStep_max]
    simp only [rawAddCarryBits, List.reverse_cons, List.cons_append]
    rfl
  | c, a :: as, b :: bs => by
    have hmax : max (a :: as).length (b :: bs).length = max as.length bs.length + 1 := by simp
    rw [hmax, iterUnary_rawAddIterStep_shift _ _ _ _ (Or.inl (List.cons_ne_nil _ _))]
    simp only [List.headD_cons, List.tail_cons]
    rw [iterUnary_rawAddIterStep_max]
    simp only [rawAddCarryBits, List.reverse_cons, List.cons_append]
    rfl

private lemma iterUnary_rawAddIterStep_succ_max (c : Bool) (as bs : List Bool) :
    iterUnary rawAddIterStep (fun _ ↦ [c]) (as, bs) (max as.length bs.length + 1) =
      [false] ++ (rawBinaryAdd c as bs).reverse := by
  rw [iterUnary_succ, iterUnary_rawAddIterStep_max, rawBinaryAdd_eq_rawAddCarryBits]
  dsimp only [rawAddIterStep]
  simp only [List.headD_cons, List.tail_cons, decide_true, Bool.true_and,
    List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_max_left _ _),
    List.getElem?_eq_none (Nat.le_max_right _ _), Option.getD_none]
  cases (rawAddCarryBits c as bs).1 <;> simp

private lemma length_iterUnary_rawAddIterStep (p : List Bool × List Bool) (k : ℕ) :
    (iterUnary rawAddIterStep (fun _ ↦ [false]) p k).length ≤ k + 1 := by
  induction k with
  | zero => rw [iterUnary_zero]; simp
  | succ k ih =>
    rw [iterUnary_succ]
    dsimp only [rawAddIterStep]
    by_cases hcond :
        (decide (k = max p.1.length p.2.length) &&
          !(iterUnary rawAddIterStep (fun _ ↦ [false]) p k).headD false) = true
    · simp only [hcond, ↓reduceIte]; exact Nat.le_succ_of_le ih
    · simp only [hcond, Bool.false_eq_true, ↓reduceIte, List.length_cons, List.length_tail]; omega

private lemma poly_rawBinaryAdd :
    ComputableInPolyTime
      (encodeProdList (id : List Bool → List Bool) (id : List Bool → List Bool))
      (id : List Bool → List Bool)
      (fun p ↦ rawBinaryAdd false p.1 p.2) := by
  let enc := encodeProdList (id : List Bool → List Bool) (id : List Bool → List Bool)
  have hbound : ComputableInPolyTime enc unaryUnit (fun p ↦ max p.1.length p.2.length + 1) :=
    padd (pmax (plengthBool pfst) (plengthBool psnd)) (pconst 1)
  have hiter := ComputableInPolyTime.iterate_unary hbound (pconst [false]) poly_rawAddIterStep
    (Polynomial.X + Polynomial.C 2) fun p k hk ↦ by
      have hlen := length_iterUnary_rawAddIterStep p k
      have henc : (enc p).length = p.1.length + p.2.length := by
        simp [enc, encodeProdList_def]
      simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
      omega
  refine ((hiter.comp computableInPolyTime_list_tail).comp computableInPolyTime_list_reverse).of_eq
    fun p ↦ ?_
  dsimp only [Function.comp_apply]
  rw [iterUnary_rawAddIterStep_succ_max]
  simp

private def stripIterStep (p : (List Bool × ℕ) × List Bool) : List Bool :=
  let q := p.1
  let st := p.2
  let seen := st.headD false
  let b := q.1.reverse.getD q.2 false
  if seen || b then
    true :: b :: st.tail
  else
    st

private lemma poly_stripIterStep :
    ComputableInPolyTime
      (encodeProdList (encodeProdList (id : List Bool → List Bool) unaryUnit)
        (id : List Bool → List Bool))
      (id : List Bool → List Bool)
      stripIterStep := by
  let encQ := encodeProdList (id : List Bool → List Bool) unaryUnit
  let enc := encodeProdList encQ (id : List Bool → List Bool)
  have hq : ComputableInPolyTime enc encQ Prod.fst := pfst
  have hst : ComputableInPolyTime enc (id : List Bool → List Bool) Prod.snd := psnd
  have hrev : ComputableInPolyTime enc (id : List Bool → List Bool) (fun p ↦ p.1.1.reverse) :=
    (hq.comp pfst).comp computableInPolyTime_list_reverse
  have hi : ComputableInPolyTime enc unaryUnit (fun p ↦ p.1.2) := hq.comp psnd
  have hseen : ComputableInPolyTime enc encodeBool (fun p ↦ p.2.headD false) :=
    hst.comp computableInPolyTime_list_headD
  have hb : ComputableInPolyTime enc encodeBool (fun p ↦ p.1.1.reverse.getD p.1.2 false) :=
    pgetD hrev hi
  have htail : ComputableInPolyTime enc (id : List Bool → List Bool) (fun p ↦ p.2.tail) :=
    hst.comp computableInPolyTime_list_tail
  have hcons1 := (hb.prodMk htail).comp computableInPolyTime_list_cons
  have hcons2 := ((pconst true).prodMk hcons1).comp computableInPolyTime_list_cons
  exact (ComputableInPolyTime.ite (hseen.or hb) hcons2 hst).of_eq fun p ↦ by
    dsimp only [stripIterStep, Function.comp_apply]

private lemma stripIterStep_cons_eq (x : List Bool) (b : Bool) :
    (if (decide (x ≠ []) || b) = true then
      true :: b :: x
    else
      decide (x ≠ []) :: x) =
    decide ((match x with | [] => if b then [true] else [] | bs' => b :: bs') ≠ []) ::
      (match x with | [] => if b then [true] else [] | bs' => b :: bs') := by
  cases x <;> cases b <;> rfl

private lemma iterUnary_stripIterStep_aux (L : List Bool) (k : ℕ) (hk : k ≤ L.length) :
    let pref := (L.reverse.take k).reverse
    iterUnary stripIterStep (fun _ ↦ [false]) L k =
      decide (stripTrailingFalse pref ≠ []) :: stripTrailingFalse pref := by
  induction k with
  | zero =>
    rw [iterUnary_zero]
    simp
  | succ k ih =>
    rw [iterUnary_succ]
    have hk' : k < L.length := Nat.lt_of_succ_le hk
    rw [ih (Nat.le_of_succ_le hk)]
    have htake : (L.reverse.take (k + 1)).reverse =
        L.reverse[k]'(by simp [hk']) :: (L.reverse.take k).reverse := by
      rw [List.take_add_one, List.getElem?_eq_getElem (by simp [hk']), Option.toList_some,
        List.reverse_append, List.reverse_singleton, List.singleton_append]
    have hget : L.reverse.getD k false = L.reverse[k]'(by simp [hk']) := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [hk']), Option.getD_some]
    dsimp only [stripIterStep]
    rw [htake, hget, List.headD_cons, List.tail_cons]
    exact stripIterStep_cons_eq (stripTrailingFalse (L.reverse.take k).reverse) _

private lemma length_iterUnary_stripIterStep (L : List Bool) (k : ℕ) :
    (iterUnary stripIterStep (fun _ ↦ [false]) L k).length ≤ k + 1 := by
  induction k with
  | zero => rw [iterUnary_zero]; simp
  | succ k ih =>
    rw [iterUnary_succ]
    dsimp only [stripIterStep]
    split_ifs
    · simp only [List.length_cons, List.length_tail]; omega
    · omega

private lemma poly_stripTrailingFalse :
    ComputableInPolyTime (id : List Bool → List Bool) (id : List Bool → List Bool)
      stripTrailingFalse := by
  have hiter := ComputableInPolyTime.iterate_unary
    (computableInPolyTime_length (id : List Bool → List Bool))
    (pconst [false]) poly_stripIterStep (Polynomial.X + Polynomial.C 2) fun L k hk ↦ by
      have := length_iterUnary_stripIterStep L k
      simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
      omega
  refine (hiter.comp computableInPolyTime_list_tail).of_eq fun L ↦ ?_
  dsimp only [Function.comp_apply, id_eq]
  rw [iterUnary_stripIterStep_aux L L.length le_rfl]
  have htake : (L.reverse.take L.length).reverse = L := by
    rw [show L.length = L.reverse.length by simp, List.take_length, List.reverse_reverse]
  simp [htake]

/-- `binaryAdd` is computable in polynomial time. -/
theorem computableInPolyTime_binaryAdd :
    ComputableInPolyTime
      (encodeProdList (id : List Bool → List Bool) (id : List Bool → List Bool))
      (id : List Bool → List Bool)
      (fun p ↦ binaryAdd p.1 p.2) :=
  poly_rawBinaryAdd.comp poly_stripTrailingFalse

/-- Converting a unary natural number to `encodeBinaryNat n` is computable in polynomial time. -/
theorem computableInPolyTime_unaryToBinary :
    ComputableInPolyTime unaryUnit (id : List Bool → List Bool) encodeBinaryNat := by
  have hstep : ComputableInPolyTime
      (encodeProdList (encodeProdList unaryUnit unaryUnit) (id : List Bool → List Bool))
      (id : List Bool → List Bool)
      (fun p ↦ binaryAdd p.2 [true]) :=
    (psnd.prodMk (pconst [true])).comp computableInPolyTime_binaryAdd
  have hrec : ∀ n m : ℕ, iterUnary (fun p ↦ binaryAdd p.2 [true]) (fun _ ↦ []) n m =
      encodeBinaryNat m := by
    intro n m
    induction m with
    | zero => rw [iterUnary_zero]; simp
    | succ m ihm =>
      rw [iterUnary_succ, ihm, show ([true] : List Bool) = encodeBinaryNat 1 by
        simp [encodeBinaryNat_def, Nat.one_bits], binaryAdd_encodeBinaryNat]
  have hiter := ComputableInPolyTime.iterate_unary
    (computableInPolyTime_id unaryUnit) (pconst []) hstep
    (Polynomial.X + Polynomial.C 2) fun n k hk ↦ by
      dsimp only [id_eq] at hk
      rw [hrec n k]
      have hlen := length_encodeBinaryNat_le k
      have hlog : Nat.log 2 k ≤ k := Nat.log_le_self 2 k
      rw [length_unaryUnit]
      simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
      omega
  exact hiter.of_eq fun n ↦ hrec n n

/-- Multiply an LSB-first bit list by a fixed constant `C : ℕ` via repeated `binaryAdd`. -/
def binaryMulConst : ℕ → List Bool → List Bool
  | 0, _ => []
  | C + 1, bs => binaryAdd bs (binaryMulConst C bs)

/-- `binaryMulConst C` maps `encodeBinaryNat n` to `encodeBinaryNat (C * n)`. -/
theorem binaryMulConst_encodeBinaryNat (C n : ℕ) :
    binaryMulConst C (encodeBinaryNat n) = encodeBinaryNat (C * n) := by
  induction C with
  | zero => simp [binaryMulConst]
  | succ C ih =>
    rw [binaryMulConst, ih, binaryAdd_encodeBinaryNat, Nat.succ_mul, Nat.add_comm]

/-- Multiplication by a fixed natural-number constant `C` is computable in polynomial time on
LSB-first bit lists. -/
theorem computableInPolyTime_binaryMulConst (C : ℕ) :
    ComputableInPolyTime (id : List Bool → List Bool) (id : List Bool → List Bool)
      (binaryMulConst C) := by
  induction C with
  | zero => exact pconst []
  | succ C ih =>
    exact ((computableInPolyTime_id (id : List Bool → List Bool)).prodMk ih).comp
      computableInPolyTime_binaryAdd

/-- Raise a fixed constant `C : ℕ` to a unary exponent `e : ℕ` in canonical binary representation.
-/
def binaryPowConst (C e : ℕ) : List Bool :=
  iterUnary (fun p ↦ binaryMulConst C p.2) (fun _ ↦ [true]) e e

/-- `binaryPowConst C e` computes the canonical binary encoding `encodeBinaryNat (C ^ e)`. -/
theorem binaryPowConst_eq_encodeBinaryNat (C e : ℕ) :
    binaryPowConst C e = encodeBinaryNat (C ^ e) := by
  dsimp only [binaryPowConst]
  have hrec : ∀ m : ℕ, iterUnary (fun p ↦ binaryMulConst C p.2) (fun _ ↦ [true]) e m =
      encodeBinaryNat (C ^ m) := by
    intro m
    induction m with
    | zero => rw [iterUnary_zero]; simp [encodeBinaryNat_def, Nat.one_bits]
    | succ m ihm =>
      rw [iterUnary_succ, ihm, binaryMulConst_encodeBinaryNat, pow_succ']
  exact hrec e

/-- Computing `encodeBinaryNat (C ^ e)` from unary `e` is polynomial-time for every fixed `C : ℕ`.
-/
theorem computableInPolyTime_binaryPowConst (C : ℕ) :
    ComputableInPolyTime unaryUnit (id : List Bool → List Bool)
      (fun e ↦ encodeBinaryNat (C ^ e)) := by
  have hstep : ComputableInPolyTime
      (encodeProdList (encodeProdList unaryUnit unaryUnit) (id : List Bool → List Bool))
      (id : List Bool → List Bool)
      (fun p ↦ binaryMulConst C p.2) :=
    psnd.comp (computableInPolyTime_binaryMulConst C)
  have hrec : ∀ e m : ℕ, iterUnary (fun p ↦ binaryMulConst C p.2) (fun _ ↦ [true]) e m =
      encodeBinaryNat (C ^ m) := by
    intro e m
    induction m with
    | zero => rw [iterUnary_zero]; simp [encodeBinaryNat_def, Nat.one_bits]
    | succ m ihm =>
      rw [iterUnary_succ, ihm, binaryMulConst_encodeBinaryNat, pow_succ']
  have hiter := ComputableInPolyTime.iterate_unary
    (computableInPolyTime_id unaryUnit) (pconst [true]) hstep
    (Polynomial.C (Nat.log 2 C + 1) * Polynomial.X + Polynomial.C 2) fun e k hk ↦ by
      dsimp only [id_eq] at hk
      rw [hrec e k]
      have hlen := length_encodeBinaryNat_le (C ^ k)
      have hlog : Nat.log 2 (C ^ k) ≤ k * (Nat.log 2 C + 1) := by
        rcases eq_or_ne C 0 with rfl | hC
        · cases k <;> simp
        · have hlt : Nat.log 2 (C ^ k) < k * (Nat.log 2 C + 1) + 1 := by
            refine (Nat.log_lt_iff_lt_pow (by decide) (pow_ne_zero k hC)).mpr ?_
            have hbase : C < 2 ^ (Nat.log 2 C + 1) := Nat.lt_pow_succ_log_self (by decide) C
            have hpow : C ^ k ≤ (2 ^ (Nat.log 2 C + 1)) ^ k := Nat.pow_le_pow_left hbase.le k
            have hpow2 : (2 ^ (Nat.log 2 C + 1)) ^ k < 2 ^ (k * (Nat.log 2 C + 1) + 1) := by
              rw [← pow_mul, Nat.mul_comm]
              exact Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _)
            omega
          omega
      rw [length_unaryUnit]
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      nlinarith
  exact hiter.of_eq fun e ↦ binaryPowConst_eq_encodeBinaryNat C e

/-- Encode a single binary bit list as a delimited token in `encodeBinaryNatList`. -/
def encodeBinaryNatToken (bs : List Bool) : List Bool :=
  bs.flatMap (fun b ↦ [true, b]) ++ [false, false]

/-- `encodeBinaryNatToken` is computable in polynomial time on bit lists. -/
theorem computableInPolyTime_encodeBinaryNatToken :
    ComputableInPolyTime (id : List Bool → List Bool) (id : List Bool → List Bool)
      encodeBinaryNatToken := by
  have hmap : ComputableInPolyTime (id : List Bool → List Bool) (id : List Bool → List Bool)
      (fun bs ↦ bs.flatMap fun b ↦ [true, b]) := by
    have hidx := computableInPolyTime_length (id : List Bool → List Bool)
    have hitem : ComputableInPolyTime
        (encodeProdList (id : List Bool → List Bool) unaryUnit)
        (id : List Bool → List Bool)
        (fun p ↦ [true, p.1.getD p.2 false]) := by
      have hb := pgetD pfst psnd
      have h1 := (hb.prodMk (pconst [])).comp computableInPolyTime_list_cons
      exact ((pconst true).prodMk h1).comp computableInPolyTime_list_cons
    refine (hidx.build_flatMap_bool hitem).of_eq fun bs ↦ ?_
    dsimp only [id_eq]
    induction bs with
    | nil => rfl
    | cons b bs ih =>
      simp only [List.getD_eq_getElem?_getD] at ih ⊢
      rw [List.length_cons, List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map]
      simp [ih]
  exact papp hmap (pconst [false, false])

end Papers.arxiv_2503_13398

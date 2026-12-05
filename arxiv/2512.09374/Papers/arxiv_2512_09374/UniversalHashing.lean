module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. Arvind, Srijan Chakraborty, Samir Datta,
   "Derandomizing Isolation In Catalytic Logspace", arXiv:2512.09374,
   https://arxiv.org/abs/2512.09374. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpaceLib
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.FunPropLists
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.Division
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.BinaryAddition
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.BinaryComparison
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.OCountedIteration
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.OLoops
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.NumberTheory.Bertrand
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Carter–Wegman Universal Hashing (`log2.tex`)

This module formalizes:

* **Binary long division in simultaneous polynomial time and linear space**:
  `natDivMod_inO`, `natDiv_inO`, and `natMod_inO` (`O((len + 1)^3)` time, `O(len + 1)` space).
* **Carter–Wegman Universal Hashing (`lemma:hash`, `log2.tex:41-49`)**:
  `isPrimeBool`, `cwPrime`, `cwHash`, `universal_hashing_lemma` (exact `≤ 1 / r` collision
  probability for all `m, r ≥ 1`, `u ≠ v < m`, and integer shifts `δ : ℤ`), `cwHashBits`,
  `card_bad_cwHashBits_le`, and simultaneous time/space certificates `isPrimeBool_inO`,
  `cwPrime_inO`, and `cwHashBits_inO` (plus `ComputableInSpace` corollaries).
-/

public section

namespace Papers.arxiv_2512_09374

open _root_.Turing _root_.Turing.MultiTapeTM

/-! ### 0. Encoding-Length & Power Helpers -/

section EncNatHelpers

private theorem encNat_len_eq_size (n : ℕ) : (encNat n).length = n.size := by
  rw [encNat_apply, Nat.size_eq_bits_len]

private theorem lt_two_pow_encNat (n : ℕ) : n < 2 ^ (encNat n).length := by
  rw [encNat_len_eq_size]; exact Nat.lt_size_self n

private theorem encNat_len_le_of_lt_pow {n k : ℕ} (h : n < 2 ^ k) : (encNat n).length ≤ k := by
  rw [encNat_len_eq_size]; exact Nat.size_le.mpr h

private theorem encNat_len_le_of_le {a b : ℕ} (h : a ≤ b) :
    (encNat a).length ≤ (encNat b).length := by
  rw [encNat_len_eq_size, encNat_len_eq_size]; exact Nat.size_le_size h

private theorem encNat_len_add_le (a b : ℕ) :
    (encNat (a + b)).length ≤ (encNat a).length + (encNat b).length + 1 := by
  refine encNat_len_le_of_lt_pow ?_
  have ha := lt_two_pow_encNat a
  have hb := lt_two_pow_encNat b
  have h1 : 2 ^ (encNat a).length ≤ 2 ^ ((encNat a).length + (encNat b).length) :=
    Nat.pow_le_pow_right two_pos (Nat.le_add_right _ _)
  have h2 : 2 ^ (encNat b).length ≤ 2 ^ ((encNat a).length + (encNat b).length) :=
    Nat.pow_le_pow_right two_pos (Nat.le_add_left _ _)
  rw [pow_succ]; omega

private theorem encNat_len_mul_le (a b : ℕ) :
    (encNat (a * b)).length ≤ (encNat a).length + (encNat b).length := by
  refine encNat_len_le_of_lt_pow ?_
  rw [pow_add]
  exact Nat.mul_lt_mul'' (lt_two_pow_encNat a) (lt_two_pow_encNat b)

private theorem sq_le_of_mul_le {a b k : ℕ} (h : a ≤ k * b) : a ^ 2 ≤ k ^ 2 * b ^ 2 := by
  calc a ^ 2 ≤ (k * b) ^ 2 := Nat.pow_le_pow_left h 2
    _ = k ^ 2 * b ^ 2 := Nat.mul_pow k b 2

private theorem cube_le_of_mul_le {a b k : ℕ} (h : a ≤ k * b) : a ^ 3 ≤ k ^ 3 * b ^ 3 := by
  calc a ^ 3 ≤ (k * b) ^ 3 := Nat.pow_le_pow_left h 3
    _ = k ^ 3 * b ^ 3 := Nat.mul_pow k b 3

private theorem sq_le_cube_of_mul_le {a b k : ℕ} (hb : 1 ≤ b) (h : a ≤ k * b) :
    a ^ 2 ≤ k ^ 2 * b ^ 3 := by
  have h23 : b ^ 2 ≤ b ^ 3 := Nat.pow_le_pow_right hb (by omega)
  exact (sq_le_of_mul_le h).trans (Nat.mul_le_mul_left _ h23)

end EncNatHelpers

/-! ### 1. Binary Long Division in Simultaneous Time and Linear Space -/

section BinaryDivInO

private theorem bitsReverse_inO :
    ComputableInO (List.reverse : List Bool → List Bool) encBits encBits
      (fun l => (l.length + 1) ^ 2) (fun l => l.length + 1) := by
  have hstep : ComputableInO (fun p : List Bool × Bool => p.2 :: p.1)
      (encPair encBits encBool) encBits
      (fun p => (encPair encBits encBool p).length + 1)
      (fun p => (encPair encBits encBool p).length + 1) := by
    have h1 := (ComputableInO.snd encBits encBool).append (ComputableInO.fst encBits encBool)
      (enc₂ := encBits) (encOut := encBits) (g := fun p : List Bool × Bool => p.2 :: p.1)
      (fun _ => rfl)
    refine h1.mono 4 (fun p => ?_) (fun p => ?_)
    · simp only [length_encPair, encBool_apply, encBits_apply, List.length_singleton]; omega
    · simp only [length_encPair, encBool_apply, encBits_apply, List.length_singleton]; omega
  have hrev : ∀ (l acc : List Bool), l.foldl (fun a b => b :: a) acc = l.reverse ++ acc := by
    intro l
    induction l with
    | nil => intro acc; simp
    | cons x xs ih => intro acc; simp [ih, List.reverse_cons, List.append_assoc]
  have hfold := ComputableInO.foldl (encIn := encBits) (encA := encBool) (encL := encBits)
    (encB := encBits) (list := id) (init := fun _ => ([] : List Bool))
    (step := fun acc b => b :: acc)
    (ComputableInO.of_eq (f := id) fun _ => rfl)
    (ComputableInO.const ([] : List Bool)) hstep
    (R := fun l => 4 * l.length + 8)
    (Q := fun l => 4 * l.length + 8)
    (B := fun l => l.length)
    (fun l i hi => by
      simp only [id_eq] at hi ⊢
      rw [hrev, length_encPair, encBits_apply, encBool_apply, List.length_append,
        List.length_reverse, List.length_nil, add_zero, List.length_singleton,
        List.length_take_of_le hi.le]
      omega)
    (fun l i hi => by
      simp only [id_eq] at hi ⊢
      rw [hrev, length_encPair, encBits_apply, encBool_apply, List.length_append,
        List.length_reverse, List.length_nil, add_zero, List.length_singleton,
        List.length_take_of_le hi.le]
      omega)
    (fun l i hi => by
      simp only [id_eq] at hi ⊢
      rw [hrev, encBits_apply, List.length_append, List.length_reverse, List.length_nil, add_zero,
        List.length_take_of_le hi]
      exact hi)
  refine (hfold.mono 16 (fun l => ?_) (fun l => ?_)).of_enc_eq fun l => ?_
  · simp only [id_eq, encBits_apply]; nlinarith
  · simp only [id_eq, encBits_apply]; omega
  · simp only [id_eq, hrev, List.append_nil]

private theorem divModStep_inO :
    ComputableInO (fun p : (ℕ × (ℕ × ℕ)) × Bool => BinaryDiv.divModStep p.1.1 p.1.2 p.2)
      (encPair (encPair encNat (encPair encNat encNat)) encBool) (encPair encNat encNat)
      (fun p => ((encPair (encPair encNat (encPair encNat encNat)) encBool p).length + 1) ^ 2)
      (fun p => (encPair (encPair encNat (encPair encNat encNat)) encBool p).length + 1) := by
  let encS := encPair encNat (encPair encNat encNat)
  let encA := encPair encS encBool
  have hs := ComputableInO.fst encS encBool
  have hb := (ComputableInO.fst encNat (encPair encNat encNat)).comp_linear hs
  have hqr := (ComputableInO.snd encNat (encPair encNat encNat)).comp_linear hs
  have hq := (ComputableInO.fst encNat encNat).comp_linear hqr
  have hr := (ComputableInO.snd encNat encNat).comp_linear hqr
  have hd : ComputableInO (fun p : (ℕ × (ℕ × ℕ)) × Bool => if p.2 then 1 else 0)
      encA encNat (fun p => (encA p).length + 1) (fun p => (encA p).length + 1) := by
    have h := (ComputableInO.snd encS encBool).ite
      (ComputableInO.const (encMid := encNat) 1) (ComputableInO.const (encMid := encNat) 0)
    refine h.mono 4 (fun p => ?_) (fun p => ?_)
    · dsimp only [encA]; split_ifs <;> omega
    · dsimp only [encA]; split_ifs <;> omega
  have hr2 := ComputableInO.natAdd.comp (hr.prod hr)
  have hr' := ComputableInO.natAdd.comp (hr2.prod hd)
  have hq' := ComputableInO.natAdd.comp (hq.prod hq)
  have hz := ComputableInO.natIsZero' hb
  have hle := ComputableInDegree.natLe.inO_one.comp (hb.prod hr')
  have hq1 := ComputableInO.natAdd.comp (hq'.prod (ComputableInO.const (encMid := encNat) 1))
  have hsub := ComputableInO.natSub.comp (hb.prod hr')
  have hfit := hq1.prod hsub
  have hall := hz.ite ((ComputableInO.const (encMid := encNat) 0).prod hr')
    (hle.ite hfit (hq'.prod hr'))
  refine (hall.mono 2048 (fun p => ?_) (fun p => ?_)).of_enc_eq fun p => ?_
  · rcases p with ⟨⟨bv, qv, rv⟩, bit⟩
    have ha1 := encNat_len_add_le rv rv
    have ha2 : (encNat (rv + rv + if bit = true then 1 else 0)).length ≤
        (encNat (rv + rv)).length + 2 := by
      have := encNat_len_add_le (rv + rv) (if bit = true then 1 else 0)
      have hb : (encNat (if bit = true then 1 else 0)).length ≤ 1 := by
        cases bit <;> simp [encNat_apply]
      omega
    have ha3 := encNat_len_add_le qv qv
    have h0_le : (encNat 0).length = 0 := by decide
    have h1_le : (encNat 1).length = 1 := by decide
    dsimp only [encA, encS]
    set L :=
      (encPair (encPair encNat (encPair encNat encNat)) encBool ((bv, qv, rv), bit)).length + 1
    have hLdef : L = 2 * (2 * (encNat bv).length + 1 +
        (2 * (encNat qv).length + 1 + (encNat rv).length)) + 3 := by
      dsimp only [L]; simp only [length_encPair, encBool_apply, List.length_singleton]
    have hL1 : 1 ≤ L := Nat.succ_pos _
    have hL_le_sq : L ≤ L ^ 2 := Nat.le_self_pow two_ne_zero L
    cases bit
    · simp only [Bool.false_eq_true, ↓reduceIte, add_zero] at ha2 ⊢
      have hs1 := sq_le_of_mul_le (b := L) (k := 8)
        (a := 2 * (encNat rv).length + 1 + (encNat rv).length + 1) (by omega)
      have hs2 := sq_le_of_mul_le (b := L) (k := 8)
        (a := 2 * (encNat (rv + rv)).length + 1 + 1) (by omega)
      have hs3 := sq_le_of_mul_le (b := L) (k := 8)
        (a := 2 * (encNat qv).length + 1 + (encNat qv).length + 1) (by omega)
      have hs4 := sq_le_of_mul_le (b := L) (k := 8)
        (a := 2 * (encNat (qv + qv)).length + 1 + 1 + 1) (by omega)
      have hs5 := sq_le_of_mul_le (b := L) (k := 16)
        (a := 2 * (encNat bv).length + 1 + (encNat (rv + rv)).length + 1) (by omega)
      simp only [Function.comp_apply, length_encPair, encBool_apply, List.length_singleton,
        Bool.false_eq_true, ↓reduceIte, add_zero, h0_le, h1_le]
      change _ ≤ 2048 * (L ^ 2 + 1)
      split_ifs <;> omega
    · simp only [↓reduceIte] at ha2 ⊢
      have hs1 := sq_le_of_mul_le (b := L) (k := 8)
        (a := 2 * (encNat rv).length + 1 + (encNat rv).length + 1) (by omega)
      have hs2 := sq_le_of_mul_le (b := L) (k := 8)
        (a := 2 * (encNat (rv + rv)).length + 1 + 1 + 1) (by omega)
      have hs3 := sq_le_of_mul_le (b := L) (k := 8)
        (a := 2 * (encNat qv).length + 1 + (encNat qv).length + 1) (by omega)
      have hs4 := sq_le_of_mul_le (b := L) (k := 8)
        (a := 2 * (encNat (qv + qv)).length + 1 + 1 + 1) (by omega)
      have hs5 := sq_le_of_mul_le (b := L) (k := 16)
        (a := 2 * (encNat bv).length + 1 + (encNat (rv + rv + 1)).length + 1) (by omega)
      simp only [Function.comp_apply, length_encPair, encBool_apply, List.length_singleton,
        ↓reduceIte, h1_le]
      change _ ≤ 2048 * (L ^ 2 + 1)
      split_ifs <;> omega
  · rcases p with ⟨⟨bv, qv, rv⟩, bit⟩
    have ha1 := encNat_len_add_le rv rv
    have ha3 := encNat_len_add_le qv qv
    have h0_le : (encNat 0).length = 0 := by decide
    have h1_le : (encNat 1).length = 1 := by decide
    have ha2 : (encNat (rv + rv + 1)).length ≤ (encNat (rv + rv)).length + 2 := by
      have := encNat_len_add_le (rv + rv) 1; omega
    dsimp only [encA, encS]
    cases bit
    · simp only [Function.comp_apply, length_encPair, encBool_apply, List.length_singleton,
        Bool.false_eq_true, ↓reduceIte, add_zero, h0_le, h1_le]
      split_ifs <;> omega
    · simp only [Function.comp_apply, length_encPair, encBool_apply, List.length_singleton,
        ↓reduceIte, h1_le]
      split_ifs <;> omega
  · simp only [BinaryDiv.divModStep, Function.comp_apply, two_mul, decide_eq_true_eq]

/-- **Binary long division `(a / b, a % b)` in simultaneous `O((len + 1)^3)` time and `O(len + 1)`
space** on binary naturals `encNat`. -/
theorem natDivMod_inO :
    ComputableInO (fun p : ℕ × ℕ => (p.1 / p.2, p.1 % p.2))
      (encPair encNat encNat) (encPair encNat encNat)
      (fun p => ((encPair encNat encNat p).length + 1) ^ 3)
      (fun p => (encPair encNat encNat p).length + 1) := by
  have hbits : ComputableInO Nat.bits encNat encBits (fun n => (encNat n).length)
      (fun n => (encNat n).length) := ComputableInO.of_eq fun _ => rfl
  have hlist := bitsReverse_inO.comp (hbits.comp_linear (ComputableInO.fst encNat encNat))
  have hstate (p : ℕ × ℕ) (i : ℕ) :
      (encPair encNat encNat
        ((p.1.bits.reverse.take i).foldl (BinaryDiv.divModStep p.2) (0, 0))).length ≤
        3 * (encPair encNat encNat p).length + 1 := by
    have hlen := BinaryDiv.length_encPair_foldl_divModStep_le p.2 (p.1.bits.reverse.take i)
    have htake : (p.1.bits.reverse.take i).length ≤ (encPair encNat encNat p).length := by
      calc (p.1.bits.reverse.take i).length
          ≤ p.1.bits.reverse.length := List.length_take_le' _ _
        _ = (encNat p.1).length := by simp [encNat_apply]
        _ ≤ (encPair encNat encNat p).length := length_le_encPair_left encNat encNat p
    omega
  have hround (p : ℕ × ℕ) (i : ℕ) (hi : i < p.1.bits.reverse.length) :
      (encPair (encPair encNat (encPair encNat encNat)) encBool
        ((p.2, (p.1.bits.reverse.take i).foldl (BinaryDiv.divModStep p.2) (0, 0)),
          p.1.bits.reverse[i])).length + 1 ≤
        16 * ((encPair encNat encNat p).length + 1) := by
    have hs := hstate p i
    have h2 := length_le_encPair_right encNat encNat p
    simp only [length_encPair, encBool_apply, List.length_singleton] at hs h2 ⊢
    omega
  have hfold := ComputableInO.foldlWith (encIn := encPair encNat encNat) (encP := encNat)
    (encA := encBool) (encL := encBits) (encB := encPair encNat encNat)
    (ComputableInO.snd encNat encNat) hlist (ComputableInO.const (0, 0)) divModStep_inO
    (R := fun p => (16 * ((encPair encNat encNat p).length + 1)) ^ 2)
    (Q := fun p => 16 * ((encPair encNat encNat p).length + 1))
    (B := fun p => 3 * (encPair encNat encNat p).length + 1)
    (fun p i hi => Nat.pow_le_pow_left (hround p i hi) 2)
    (fun p i hi => hround p i hi)
    (fun p i _ => hstate p i)
  refine (hfold.mono 1024 (fun p => ?_) (fun p => ?_)).of_enc_eq fun p => ?_
  · have h1 := length_le_encPair_left encNat encNat p
    have h2 := length_le_encPair_right encNat encNat p
    have hrlen : p.1.bits.reverse.length = (encNat p.1).length := by simp [encNat_apply]
    set L := (encPair encNat encNat p).length + 1
    have hL1 : 1 ≤ L := Nat.succ_pos _
    have hL13 : L ≤ L ^ 3 := Nat.le_self_pow (by omega) L
    have hs1 := sq_le_cube_of_mul_le (b := L) (k := 1) hL1
      (a := p.1.bits.length + 1) (by rw [← encNat_apply]; omega)
    have h16 : (16 * L) ^ 2 = 256 * L ^ 2 := by ring
    have hmul : (p.1.bits.reverse.length + 1) *
        (256 * L ^ 2 + (3 * (encPair encNat encNat p).length + 1) +
        (encNat p.2).length + p.1.bits.reverse.length) ≤ 265 * L ^ 3 := by
      have hA : p.1.bits.reverse.length + 1 ≤ L := by omega
      have hB : 256 * L ^ 2 + (3 * (encPair encNat encNat p).length + 1) +
          (encNat p.2).length + p.1.bits.reverse.length ≤ 265 * L ^ 2 := by
        have hL12 : L ≤ L ^ 2 := Nat.le_self_pow two_ne_zero L
        omega
      calc (p.1.bits.reverse.length + 1) *
              (256 * L ^ 2 + (3 * (encPair encNat encNat p).length + 1) +
                (encNat p.2).length + p.1.bits.reverse.length)
          ≤ L * (265 * L ^ 2) := Nat.mul_le_mul hA hB
        _ = 265 * L ^ 3 := by ring
    simp only [Function.comp_apply, encBits_apply] at *
    rw [h16]
    omega
  · have h1 := length_le_encPair_left encNat encNat p
    have h2 := length_le_encPair_right encNat encNat p
    have hbl : p.1.bits.length = (encNat p.1).length := by simp [encNat_apply]
    have hrlen : p.1.bits.reverse.length = (encNat p.1).length := by simp [encNat_apply]
    simp only [Function.comp_apply, encBits_apply, hbl, hrlen] at *
    omega
  · dsimp only [Function.comp_apply]; rw [BinaryDiv.divMod_eq]

/-- Binary quotient in simultaneous `O((len + 1)^3)` time and `O(len + 1)` space. -/
theorem natDiv_inO :
    ComputableInO (fun p : ℕ × ℕ => p.1 / p.2) (encPair encNat encNat) encNat
      (fun p => ((encPair encNat encNat p).length + 1) ^ 3)
      (fun p => (encPair encNat encNat p).length + 1) :=
  (ComputableInO.fst encNat encNat).comp_linear natDivMod_inO

/-- Binary remainder in simultaneous `O((len + 1)^3)` time and `O(len + 1)` space. -/
theorem natMod_inO :
    ComputableInO (fun p : ℕ × ℕ => p.1 % p.2) (encPair encNat encNat) encNat
      (fun p => ((encPair encNat encNat p).length + 1) ^ 3)
      (fun p => (encPair encNat encNat p).length + 1) :=
  (ComputableInO.snd encNat encNat).comp_linear natDivMod_inO

end BinaryDivInO

/-! ### 2. Universal Hashing (`lemma:hash`, `log2.tex:41-49`) -/

section UniversalHashing

/-- Computable trial-division primality predicate. -/
@[expose] def isPrimeBool (k : ℕ) : Bool :=
  decide (2 ≤ k) && !((List.range k).any fun d => decide (2 ≤ d ∧ k % d = 0))

theorem isPrimeBool_eq_true_iff (k : ℕ) : isPrimeBool k = true ↔ Nat.Prime k := by
  unfold isPrimeBool
  simp only [Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false, List.mem_range,
    decide_eq_true_eq, not_and]
  constructor
  · rintro ⟨hk2, hnodiv⟩
    rw [Nat.prime_def_lt]
    refine ⟨hk2, fun d hdlt hdvd => ?_⟩
    by_cases hd2 : 2 ≤ d
    · exact absurd (Nat.mod_eq_zero_of_dvd hdvd) (hnodiv d hdlt hd2)
    · have hd0 : d ≠ 0 := fun h0 => by subst h0; simp at hdvd; omega
      omega
  · intro hp
    refine ⟨hp.two_le, fun d hdlt hd2 hmod => ?_⟩
    have hdvd : d ∣ k := Nat.dvd_of_mod_eq_zero hmod
    rcases hp.eq_one_or_self_of_dvd d hdvd with h1 | hself <;> omega

/-- Search step finding the first prime strictly above `B` within `(B, 2 * B]`. -/
@[expose] def primeSearchStep (p : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ :=
  let B := p.1
  let d := p.2.1
  let ans := p.2.2
  (B, d + 1, if ans = 0 && isPrimeBool (B + d) then B + d else ans)

/-- Base threshold `B = max (max m (r^2 + 1)) 2` for `cwPrime`. -/
@[expose] def cwPrimeBase (m r : ℕ) : ℕ := max (max m (r ^ 2 + 1)) 2

/-- Least prime `p` strictly above `cwPrimeBase m r` (hence `max m (r^2 + 1) < p ≤ 2 * B`). -/
@[expose] def cwPrime (m r : ℕ) : ℕ :=
  let B := cwPrimeBase m r
  (primeSearchStep^[B] (B, 1, 0)).2.2

private theorem iterate_primeSearchStep (B k : ℕ) :
    (primeSearchStep^[k] (B, 1, 0)).1 = B ∧
    (primeSearchStep^[k] (B, 1, 0)).2.1 = 1 + k ∧
    (((primeSearchStep^[k] (B, 1, 0)).2.2 = 0 ∧
      ∀ d, 1 ≤ d → d ≤ k → ¬ Nat.Prime (B + d)) ∨
    (∃ d, 1 ≤ d ∧ d ≤ k ∧ (primeSearchStep^[k] (B, 1, 0)).2.2 = B + d ∧ Nat.Prime (B + d))) := by
  induction k with
  | zero =>
    refine ⟨rfl, rfl, Or.inl ⟨rfl, fun d h1 h0 => by omega⟩⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    obtain ⟨h1, h2, h3⟩ := ih
    set st := primeSearchStep^[k] (B, 1, 0)
    have hst1 : st.1 = B := h1
    have hst2 : st.2.1 = 1 + k := h2
    refine ⟨by simp [primeSearchStep, hst1], by simp [primeSearchStep, hst2]; omega, ?_⟩
    rcases h3 with ⟨h0, hnone⟩ | ⟨d, hd1, hdk, hans, hpr⟩
    · simp only [primeSearchStep, hst1, hst2, h0, decide_true, Bool.true_and]
      by_cases hp : Nat.Prime (B + (1 + k))
      · have hbt : isPrimeBool (B + (1 + k)) = true := (isPrimeBool_eq_true_iff _).mpr hp
        simp only [hbt, ↓reduceIte]
        exact Or.inr ⟨1 + k, by omega, by omega, rfl, hp⟩
      · have hbf : isPrimeBool (B + (1 + k)) = false :=
          Bool.eq_false_iff.mpr fun ht => hp ((isPrimeBool_eq_true_iff _).mp ht)
        simp only [hbf, Bool.false_eq_true, ↓reduceIte]
        refine Or.inl ⟨trivial, fun d hd1 hdk => ?_⟩
        by_cases hlast : d = k + 1
        · subst hlast; simpa [Nat.add_comm] using hp
        · exact hnone d hd1 (by omega)
    · have hne0 : st.2.2 ≠ 0 := by rw [hans]; have := hpr.pos; omega
      simp only [primeSearchStep, hst1, hst2, hne0, decide_false, Bool.false_and,
        Bool.false_eq_true, ↓reduceIte]
      exact Or.inr ⟨d, hd1, by omega, hans, hpr⟩

/-- `cwPrime m r` is prime and satisfies `max m (r^2 + 1) < cwPrime m r ≤ 2 * cwPrimeBase m r`. -/
theorem cwPrime_spec (m r : ℕ) :
    Nat.Prime (cwPrime m r) ∧
    cwPrimeBase m r < cwPrime m r ∧
    cwPrime m r ≤ 2 * cwPrimeBase m r := by
  set B := cwPrimeBase m r
  have hBne : B ≠ 0 := by dsimp only [B, cwPrimeBase]; omega
  obtain ⟨p, hp, hBp, hp2B⟩ := Nat.exists_prime_lt_and_le_two_mul B hBne
  obtain ⟨_, _, h3⟩ := iterate_primeSearchStep B B
  rcases h3 with ⟨_, hnone⟩ | ⟨d, hd1, hdB, hans, hpr⟩
  · exfalso
    have := hnone (p - B) (by omega) (by omega)
    have heq : B + (p - B) = p := by omega
    rw [heq] at this
    exact this hp
  · unfold cwPrime
    dsimp only [B] at hans ⊢
    rw [hans]
    exact ⟨hpr, by omega, by omega⟩

theorem cwPrime_gt_m (m r : ℕ) : m < cwPrime m r := by
  have := (cwPrime_spec m r).2.1
  unfold cwPrimeBase at this
  omega

theorem cwPrime_gt_sq (m r : ℕ) : r ^ 2 < cwPrime m r := by
  have := (cwPrime_spec m r).2.1
  unfold cwPrimeBase at this
  omega

theorem cwPrime_two_le (m r : ℕ) : 2 ≤ cwPrime m r :=
  (cwPrime_spec m r).1.two_le

/-- Carter–Wegman affine hash function `h_{a,b}(u) = (((a + 1) * u + b) % p) % r` (`lemma:hash`,
`log2.tex:41-49`), indexed by `(a, b) ∈ Fin (p - 1) × Fin p`. -/
@[expose] def cwHash (m r a b u : ℕ) : ℕ :=
  (((a + 1) * u + b) % cwPrime m r) % r

theorem cwHash_lt (m : ℕ) {r : ℕ} (hr : 0 < r) (a b u : ℕ) : cwHash m r a b u < r :=
  Nat.mod_lt _ hr

/-- Counting bound on pairs `(x, y) ∈ Fin p × Fin p` with `x ≠ y` and `(x % r : ℤ) = δ + (y % r)`
when `r^2 < p` and `r ≥ 1`. -/
private theorem card_mod_shift_pairs_le {p r : ℕ} (hr : 0 < r) (hp : r ^ 2 < p) (δ : ℤ) :
    r * (Finset.univ.filter fun xy : Fin p × Fin p =>
      xy.1 ≠ xy.2 ∧ ((xy.1.val % r : ℕ) : ℤ) = δ + ((xy.2.val % r : ℕ) : ℤ)).card ≤
      p * (p - 1) := by
  set q := p / r
  set rem := p % r
  have hp_eq : p = q * r + rem := (Nat.div_add_mod p r).symm.trans (by ring)
  have hrem_lt : rem < r := Nat.mod_lt p hr
  have hq_ge : r ≤ q := by
    have : r * r < q * r + rem := by rw [← hp_eq]; simpa [sq] using hp
    nlinarith
  have hbucket : ∀ k < r,
      (Finset.univ.filter fun x : Fin p => x.val % r = k).card =
        if k < rem then q + 1 else q := by
    intro k hk
    let n := if k < rem then q + 1 else q
    refine Finset.card_eq_of_bijective (fun i hi => ⟨i * r + k, ?_⟩) ?_ ?_ ?_
    · change i < n at hi
      dsimp only [n] at hi
      split_ifs at hi <;> nlinarith
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      refine ⟨x.val / r, ?_, Fin.ext (by
        have := Nat.div_add_mod x.val r; rw [hx] at this; linarith)⟩
      change x.val / r < n
      dsimp only [n]
      have hdiv_eq : (x.val / r) * r + k = x.val := by
        have := Nat.div_add_mod x.val r; rw [hx] at this; linarith
      have hxlt : (x.val / r) * r + k < q * r + rem := by rw [← hp_eq, hdiv_eq]; exact x.isLt
      split_ifs with hkr
      · by_contra hge
        have : q + 1 ≤ x.val / r := by omega
        nlinarith
      · by_contra hge
        have : q ≤ x.val / r := by omega
        nlinarith
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hk]
    · intro i j _ _ h
      have hv := congrArg Fin.val h
      dsimp only at hv
      have hmul : i * r = j * r := by omega
      exact Nat.eq_of_mul_eq_mul_right hr hmul
  by_cases hδ0 : δ = 0
  · subst hδ0
    have hsum_eq : (Finset.univ.filter fun xy : Fin p × Fin p =>
        xy.1 ≠ xy.2 ∧ ((xy.1.val % r : ℕ) : ℤ) = 0 + ((xy.2.val % r : ℕ) : ℤ)).card =
        ∑ k ∈ Finset.range r,
          let c := if k < rem then q + 1 else q
          c * (c - 1) := by
      have hpart : (Finset.univ.filter fun xy : Fin p × Fin p =>
          xy.1 ≠ xy.2 ∧ ((xy.1.val % r : ℕ) : ℤ) = 0 + ((xy.2.val % r : ℕ) : ℤ)) =
          (Finset.range r).biUnion fun k =>
            (Finset.univ.filter fun x : Fin p => x.val % r = k).offDiag := by
        ext ⟨x, y⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, zero_add, Nat.cast_inj,
          Finset.mem_biUnion, Finset.mem_range, Finset.mem_offDiag]
        constructor
        · rintro ⟨hne, hmod⟩
          exact ⟨y.val % r, Nat.mod_lt _ hr, hmod, rfl, hne⟩
        · rintro ⟨k, _, hx, hy, hne⟩
          exact ⟨hne, hx.trans hy.symm⟩
      rw [hpart, Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun k hk => ?_
        rw [Finset.offDiag_card, hbucket k (Finset.mem_range.mp hk)]
        dsimp only
        have hc : ∀ c : ℕ, c * c - c = c * (c - 1) := fun c => by
          cases c with
          | zero => simp
          | succ m => simp [Nat.mul_succ]
        exact hc _
      · intro k₁ _ k₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        rintro ⟨x, y⟩ h1 h2
        simp only [Finset.mem_offDiag, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
        exact hne (h1.1.symm.trans h2.1)
    rw [hsum_eq]
    have hval : ∑ k ∈ Finset.range r, (if k < rem then (q + 1) * q else q * (q - 1)) =
        rem * ((q + 1) * q) + (r - rem) * (q * (q - 1)) := by
      have hsplit : Finset.range r = Finset.range rem ∪ (Finset.range r \ Finset.range rem) := by
        ext k; simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_range]; omega
      rw [hsplit, Finset.sum_union disjoint_sdiff_self_right]
      have hs1 : ∑ k ∈ Finset.range rem, (if k < rem then (q + 1) * q else q * (q - 1)) =
          rem * ((q + 1) * q) := by
        rw [Finset.sum_congr rfl (g := fun _ => (q + 1) * q) (fun k hk => by
          have hlt : k < rem := Finset.mem_range.mp hk; simp [hlt]),
          Finset.sum_const, Finset.card_range, smul_eq_mul]
      have hs2 : ∑ k ∈ Finset.range r \ Finset.range rem,
          (if k < rem then (q + 1) * q else q * (q - 1)) = (r - rem) * (q * (q - 1)) := by
        rw [Finset.sum_congr rfl (g := fun _ => q * (q - 1)) (fun k hk => by
          simp only [Finset.mem_sdiff, Finset.mem_range] at hk
          have hge : ¬k < rem := by omega
          simp [hge]),
          Finset.sum_const, Finset.card_sdiff, Finset.inter_eq_left.mpr
            (Finset.range_mono hrem_lt.le), Finset.card_range, Finset.card_range, smul_eq_mul]
      rw [hs1, hs2]
    have hsimp : (∑ k ∈ Finset.range r,
        let c := if k < rem then q + 1 else q; c * (c - 1)) =
        ∑ k ∈ Finset.range r, (if k < rem then (q + 1) * q else q * (q - 1)) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      split_ifs <;> simp
    rw [hsimp, hval]
    have h1 : 1 ≤ q := le_trans hr hq_ge
    have h2 : 1 ≤ p := by nlinarith
    have hrem0 : (0 : ℤ) ≤ (rem : ℤ) * ((rem : ℤ) - 1) := by
      cases rem with
      | zero => simp
      | succ m =>
        have hm : (0 : ℤ) ≤ (m : ℤ) := Int.natCast_nonneg m
        push_cast; nlinarith
    have hqr0 : (0 : ℤ) ≤ (q : ℤ) * (r : ℤ) * ((r : ℤ) - 1) := by
      have hqr_nn : (0 : ℤ) ≤ (q : ℤ) * (r : ℤ) := by positivity
      have hr1 : (0 : ℤ) ≤ (r : ℤ) - 1 := by omega
      exact mul_nonneg hqr_nn hr1
    zify [hrem_lt.le, h1, h2]
    rw [hp_eq]
    push_cast
    linarith
  · set d := δ.natAbs
    have hd_pos : 1 ≤ d := Int.natAbs_pos.mpr hδ0
    by_cases hdr : r ≤ d
    · have hemp : (Finset.univ.filter fun xy : Fin p × Fin p =>
          xy.1 ≠ xy.2 ∧ ((xy.1.val % r : ℕ) : ℤ) = δ + ((xy.2.val % r : ℕ) : ℤ)) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro xy _ ⟨_, hmod⟩
        have hx : xy.1.val % r < r := Nat.mod_lt _ hr
        have hy : xy.2.val % r < r := Nat.mod_lt _ hr
        have habs : (d : ℤ) = |δ| := Int.natCast_natAbs δ
        omega
      rw [hemp]; simp
    · have hd_lt : d < r := by omega
      have hcard_le : (Finset.univ.filter fun xy : Fin p × Fin p =>
          xy.1 ≠ xy.2 ∧ ((xy.1.val % r : ℕ) : ℤ) = δ + ((xy.2.val % r : ℕ) : ℤ)).card ≤
          ∑ k ∈ Finset.range (r - d),
            (if k < rem then q + 1 else q) * (if k + d < rem then q + 1 else q) := by
        have hsub : (Finset.univ.filter fun xy : Fin p × Fin p =>
            xy.1 ≠ xy.2 ∧ ((xy.1.val % r : ℕ) : ℤ) = δ + ((xy.2.val % r : ℕ) : ℤ)) ⊆
            (Finset.range (r - d)).biUnion fun k =>
              if 0 ≤ δ then
                (Finset.univ.filter fun x : Fin p => x.val % r = k + d) ×ˢ
                  (Finset.univ.filter fun y : Fin p => y.val % r = k)
              else
                (Finset.univ.filter fun x : Fin p => x.val % r = k) ×ˢ
                  (Finset.univ.filter fun y : Fin p => y.val % r = k + d) := by
          intro ⟨x, y⟩ hxy
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
            Finset.mem_range] at hxy ⊢
          have hx : x.val % r < r := Nat.mod_lt _ hr
          have hy : y.val % r < r := Nat.mod_lt _ hr
          by_cases hpos : 0 ≤ δ
          · have hδd : δ = (d : ℤ) := (Int.natAbs_of_nonneg hpos).symm
            refine ⟨y.val % r, by omega, ?_⟩
            simp only [hpos, ↓reduceIte, Finset.mem_product, Finset.mem_filter, Finset.mem_univ,
              true_and]
            exact ⟨by omega, trivial⟩
          · have hδd : δ = -(d : ℤ) := by
              have := Int.ofNat_natAbs_of_nonpos (show δ ≤ 0 by omega); omega
            refine ⟨x.val % r, by omega, ?_⟩
            simp only [hpos, ↓reduceIte, Finset.mem_product, Finset.mem_filter, Finset.mem_univ,
              true_and]
            omega
        refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans ?_)
        refine Finset.sum_le_sum fun k hk => ?_
        have hkr : k < r - d := Finset.mem_range.mp hk
        by_cases hpos : 0 ≤ δ
        · simp only [hpos, ↓reduceIte, Finset.card_product]
          rw [hbucket (k + d) (by omega), hbucket k (by omega), mul_comm]
        · simp only [hpos, ↓reduceIte, Finset.card_product]
          rw [hbucket k (by omega), hbucket (k + d) (by omega)]
      have hterm : ∀ k ∈ Finset.range (r - d),
          (if k < rem then q + 1 else q) * (if k + d < rem then q + 1 else q) =
            q * q + q * ((if k < rem then 1 else 0) + (if k + d < rem then 1 else 0)) +
              (if k + d < rem then 1 else 0) := by
        intro k _
        by_cases h1 : k < rem <;> by_cases h2 : k + d < rem
        · simp only [h1, h2, ↓reduceIte]; ring
        · simp only [h1, h2, ↓reduceIte]; ring
        · exfalso; omega
        · simp only [h1, h2, ↓reduceIte]; ring
      have hsum_bound : ∑ k ∈ Finset.range (r - d),
          (if k < rem then q + 1 else q) * (if k + d < rem then q + 1 else q) ≤
          (r - 1) * (q * q) + q * (2 * rem) + rem := by
        rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_add_distrib,
          Finset.sum_const, Finset.card_range, smul_eq_mul, ← Finset.mul_sum]
        have hsA : ∑ k ∈ Finset.range (r - d), (if k < rem then 1 else 0) ≤ rem := by
          calc ∑ k ∈ Finset.range (r - d), (if k < rem then 1 else 0)
              = ((Finset.range (r - d)).filter (· < rem)).card := by
                rw [Finset.sum_boole]; simp
            _ ≤ (Finset.range rem).card := Finset.card_le_card fun k hk => by
                simp only [Finset.mem_filter, Finset.mem_range] at hk ⊢; exact hk.2
            _ = rem := Finset.card_range rem
        have hsB : ∑ k ∈ Finset.range (r - d), (if k + d < rem then 1 else 0) ≤ rem := by
          calc ∑ k ∈ Finset.range (r - d), (if k + d < rem then 1 else 0)
              = ((Finset.range (r - d)).filter (fun k => k + d < rem)).card := by
                rw [Finset.sum_boole]; simp
            _ ≤ (Finset.range rem).card := Finset.card_le_card fun k hk => by
                simp only [Finset.mem_filter, Finset.mem_range] at hk ⊢; omega
            _ = rem := Finset.card_range rem
        have hsumAB : ∑ k ∈ Finset.range (r - d),
            ((if k < rem then 1 else 0) + (if k + d < rem then 1 else 0)) ≤ 2 * rem := by
          rw [Finset.sum_add_distrib]; omega
        have h1 : (r - d) * (q * q) ≤ (r - 1) * (q * q) := Nat.mul_le_mul_right _ (by omega)
        have h2 : q * (∑ k ∈ Finset.range (r - d),
            ((if k < rem then 1 else 0) + (if k + d < rem then 1 else 0))) ≤ q * (2 * rem) :=
          Nat.mul_le_mul_left _ hsumAB
        omega
      have hr2 : 2 ≤ r := by omega
      have hfin : r * ((r - 1) * (q * q) + q * (2 * rem) + rem) ≤ p * (p - 1) := by
        have h1 : 1 ≤ p := by nlinarith
        have hrem0 : (0 : ℤ) ≤ (rem : ℤ) * ((rem : ℤ) - 1) := by
          cases rem with
          | zero => simp
          | succ m =>
            have hm : (0 : ℤ) ≤ (m : ℤ) := Int.natCast_nonneg m
            push_cast; nlinarith
        zify [hr, h1]
        rw [hp_eq]
        push_cast
        nlinarith
      exact (Nat.mul_le_mul_left r (hcard_le.trans hsum_bound)).trans hfin

/-- **Lemma `lemma:hash` (Carter–Wegman Universal Hashing, `log2.tex:41-49`)**:
For any `m, r ≥ 1`, distinct `u, v < m`, and any integer shift `δ : ℤ`, the probability over
uniform `(a, b) ∈ Fin (p - 1) × Fin p` (`p = cwPrime m r`) that `h_{a,b}(u) = δ + h_{a,b}(v)`
is at most `1 / r`. -/
theorem universal_hashing_lemma {m r : ℕ} (hr : 0 < r) {u v : ℕ}
    (hu : u < m) (hv : v < m) (huv : u ≠ v) (δ : ℤ) :
    r * (Finset.univ.filter fun ab : Fin (cwPrime m r - 1) × Fin (cwPrime m r) =>
      ((cwHash m r ab.1.val ab.2.val u : ℕ) : ℤ) =
        δ + ((cwHash m r ab.1.val ab.2.val v : ℕ) : ℤ)).card ≤
      (cwPrime m r - 1) * cwPrime m r := by
  set p := cwPrime m r
  have hp : Nat.Prime p := (cwPrime_spec m r).1
  have : Fact p.Prime := ⟨hp⟩
  have hpm : m < p := cwPrime_gt_m m r
  have hpsq : r ^ 2 < p := cwPrime_gt_sq m r
  have hp2 : 2 ≤ p := hp.two_le
  let φ : Fin (p - 1) × Fin p → Fin p × Fin p := fun ab =>
    (⟨((ab.1.val + 1) * u + ab.2.val) % p, Nat.mod_lt _ hp.pos⟩,
     ⟨((ab.1.val + 1) * v + ab.2.val) % p, Nat.mod_lt _ hp.pos⟩)
  have hφ_ne : ∀ ab, (φ ab).1 ≠ (φ ab).2 := by
    intro ⟨a, b⟩ heq
    have hv_eq : ((a.val + 1) * u + b.val) % p = ((a.val + 1) * v + b.val) % p :=
      congrArg Fin.val heq
    have hz : (((a.val + 1) * u + b.val : ℕ) : ZMod p) =
        (((a.val + 1) * v + b.val : ℕ) : ZMod p) := by
      rwa [ZMod.natCast_eq_natCast_iff']
    have hmul : ((a.val + 1 : ℕ) : ZMod p) * ((u : ZMod p) - (v : ZMod p)) = 0 := by
      push_cast at hz ⊢
      linear_combination hz
    have ha_ne : ((a.val + 1 : ℕ) : ZMod p) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]
      intro hdvd
      have hle := Nat.le_of_dvd (Nat.succ_pos _) hdvd
      have := a.isLt; omega
    have huv_z : (u : ZMod p) = (v : ZMod p) :=
      sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left ha_ne)
    have hmod : u % p = v % p := (ZMod.natCast_eq_natCast_iff' u v p).mp huv_z
    rw [Nat.mod_eq_of_lt (hu.trans hpm), Nat.mod_eq_of_lt (hv.trans hpm)] at hmod
    exact huv hmod
  have hφ_inj : Function.Injective φ := by
    intro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ heq
    have h1 : (((a₁.val + 1) * u + b₁.val : ℕ) : ZMod p) =
        (((a₂.val + 1) * u + b₂.val : ℕ) : ZMod p) :=
      (ZMod.natCast_eq_natCast_iff' _ _ p).mpr (congrArg (fun q => q.1.val) heq)
    have h2 : (((a₁.val + 1) * v + b₁.val : ℕ) : ZMod p) =
        (((a₂.val + 1) * v + b₂.val : ℕ) : ZMod p) :=
      (ZMod.natCast_eq_natCast_iff' _ _ p).mpr (congrArg (fun q => q.2.val) heq)
    have hdiff : (((a₁.val + 1 : ℕ) : ZMod p) - ((a₂.val + 1 : ℕ) : ZMod p)) *
        ((u : ZMod p) - (v : ZMod p)) = 0 := by
      push_cast at h1 h2 ⊢
      linear_combination h1 - h2
    have huv_ne : (u : ZMod p) - (v : ZMod p) ≠ 0 := by
      intro hz
      have hmod := (ZMod.natCast_eq_natCast_iff' u v p).mp (sub_eq_zero.mp hz)
      rw [Nat.mod_eq_of_lt (hu.trans hpm), Nat.mod_eq_of_lt (hv.trans hpm)] at hmod
      exact huv hmod
    have ha_z : ((a₁.val + 1 : ℕ) : ZMod p) = ((a₂.val + 1 : ℕ) : ZMod p) :=
      sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_right huv_ne)
    have ha_mod := (ZMod.natCast_eq_natCast_iff' _ _ p).mp ha_z
    rw [Nat.mod_eq_of_lt (by have := a₁.isLt; omega),
      Nat.mod_eq_of_lt (by have := a₂.isLt; omega)] at ha_mod
    have ha_eq : a₁ = a₂ := Fin.ext (by omega)
    subst ha_eq
    have hb_z : (b₁.val : ZMod p) = (b₂.val : ZMod p) := by
      push_cast at h1; linear_combination h1
    have hb_mod := (ZMod.natCast_eq_natCast_iff' _ _ p).mp hb_z
    rw [Nat.mod_eq_of_lt b₁.isLt, Nat.mod_eq_of_lt b₂.isLt] at hb_mod
    exact Prod.ext rfl (Fin.ext hb_mod)
  have hcard : (Finset.univ.filter fun ab : Fin (p - 1) × Fin p =>
      ((cwHash m r ab.1.val ab.2.val u : ℕ) : ℤ) =
        δ + ((cwHash m r ab.1.val ab.2.val v : ℕ) : ℤ)).card ≤
      (Finset.univ.filter fun xy : Fin p × Fin p =>
        xy.1 ≠ xy.2 ∧ ((xy.1.val % r : ℕ) : ℤ) = δ + ((xy.2.val % r : ℕ) : ℤ)).card := by
    refine Finset.card_le_card_of_injOn φ ?_ (fun _ _ _ _ h => hφ_inj h)
    intro ab hab
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hab ⊢
    exact ⟨hφ_ne ab, hab⟩
  calc r * (Finset.univ.filter fun ab : Fin (p - 1) × Fin p =>
          ((cwHash m r ab.1.val ab.2.val u : ℕ) : ℤ) =
            δ + ((cwHash m r ab.1.val ab.2.val v : ℕ) : ℤ)).card
      ≤ r * (Finset.univ.filter fun xy : Fin p × Fin p =>
          xy.1 ≠ xy.2 ∧ ((xy.1.val % r : ℕ) : ℤ) = δ + ((xy.2.val % r : ℕ) : ℤ)).card :=
        Nat.mul_le_mul_left r hcard
    _ ≤ p * (p - 1) := card_mod_shift_pairs_le hr hpsq δ
    _ = (p - 1) * p := Nat.mul_comm p (p - 1)

/-- Seed space cardinality `M = (p - 1) * p` of the Carter–Wegman family for `(m, r)`. -/
@[expose] def cwSeedSpace (m r : ℕ) : ℕ := (cwPrime m r - 1) * cwPrime m r

theorem cwSeedSpace_pos (m r : ℕ) : 0 < cwSeedSpace m r := by
  have hp := cwPrime_two_le m r
  unfold cwSeedSpace
  exact Nat.mul_pos (by omega) (by omega)

/-- Evaluate `cwHash` from an arbitrary `b`-bit seed integer `s : ℕ` by reducing modulo
`cwSeedSpace m r = (p - 1) * p` and unpacking `(a, b_seed) = (idx / p, idx % p)`. -/
@[expose] def cwHashBits (m r s u : ℕ) : ℕ :=
  let p := cwPrime m r
  let idx := s % ((p - 1) * p)
  cwHash m r (idx / p) (idx % p) u

theorem cwHashBits_lt (m : ℕ) {r : ℕ} (hr : 0 < r) (s u : ℕ) : cwHashBits m r s u < r :=
  cwHash_lt m hr _ _ u

/-- **Power-of-two seed-space bad-density transfer**: if `Bad` holds on at most `B` seeds in
`Fin (p - 1) × Fin p` (`M = (p - 1) * p`), then over `Fin (2 ^ b)`, the number of `b`-bit seeds
whose unpacked `(a, b_seed)` is bad is at most `((2 ^ b) / M + 1) * B`. -/
theorem card_bad_cwHashBits_le (m r b : ℕ)
    (Bad : Fin (cwPrime m r - 1) × Fin (cwPrime m r) → Prop) [DecidablePred Bad] :
    let p := cwPrime m r
    let M := (p - 1) * p
    (Finset.univ.filter fun s : Fin (2 ^ b) =>
      Bad (⟨(s.val % M) / p, Nat.div_lt_of_lt_mul (by
          rw [mul_comm]; exact Nat.mod_lt _ (cwSeedSpace_pos m r))⟩,
        ⟨(s.val % M) % p, Nat.mod_lt _ (cwPrime_spec m r).1.pos⟩)).card ≤
      (2 ^ b / M + 1) * (Finset.univ.filter Bad).card := by
  intro p M
  have hM : 0 < M := cwSeedSpace_pos m r
  have hp : 0 < p := (cwPrime_spec m r).1.pos
  let unpack : Fin (2 ^ b) → Fin (p - 1) × Fin p := fun s =>
    (⟨(s.val % M) / p, Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact Nat.mod_lt _ hM)⟩,
     ⟨(s.val % M) % p, Nat.mod_lt _ hp⟩)
  have hfiber : ∀ ab : Fin (p - 1) × Fin p,
      (Finset.univ.filter fun s : Fin (2 ^ b) => unpack s = ab).card ≤ 2 ^ b / M + 1 := by
    intro ⟨a, b0⟩
    let r0 := a.val * p + b0.val
    have hr0 : r0 < M := by
      have ha : a.val + 1 ≤ p - 1 := a.isLt
      have hb : b0.val < p := b0.isLt
      dsimp only [r0, M]; nlinarith
    refine (Finset.card_le_card_of_injOn (fun s : Fin (2 ^ b) => s.val / M)
      (t := Finset.range (2 ^ b / M + 1)) ?_ ?_).trans (by simp)
    · intro s _
      simp only [Finset.mem_coe, Finset.mem_range]
      exact Nat.lt_succ_of_le (Nat.div_le_div_right s.isLt.le)
    · intro s₁ hs₁ s₂ hs₂ hdiv
      dsimp only at hdiv
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hs₁ hs₂
      have hmod1 : s₁.val % M = r0 := by
        have h1 := congrArg (fun x => x.1.val) hs₁
        have h2 := congrArg (fun x => x.2.val) hs₁
        dsimp only [unpack] at h1 h2
        have := Nat.div_add_mod (s₁.val % M) p
        rw [h1, h2] at this; dsimp only [r0]; linarith
      have hmod2 : s₂.val % M = r0 := by
        have h1 := congrArg (fun x => x.1.val) hs₂
        have h2 := congrArg (fun x => x.2.val) hs₂
        dsimp only [unpack] at h1 h2
        have := Nat.div_add_mod (s₂.val % M) p
        rw [h1, h2] at this; dsimp only [r0]; linarith
      apply Fin.ext
      have e1 := Nat.div_add_mod s₁.val M
      have e2 := Nat.div_add_mod s₂.val M
      rw [hdiv, hmod1, ← hmod2] at e1
      linarith
  have hsub : (Finset.univ.filter fun s : Fin (2 ^ b) => Bad (unpack s)) ⊆
      (Finset.univ.filter Bad).biUnion fun ab =>
        Finset.univ.filter fun s : Fin (2 ^ b) => unpack s = ab := by
    intro s hs
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion] at hs ⊢
    exact ⟨unpack s, hs, rfl⟩
  calc (Finset.univ.filter fun s : Fin (2 ^ b) => Bad (unpack s)).card
      ≤ ∑ ab ∈ Finset.univ.filter Bad,
          (Finset.univ.filter fun s : Fin (2 ^ b) => unpack s = ab).card :=
        (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    _ ≤ ∑ _ ∈ Finset.univ.filter Bad, (2 ^ b / M + 1) :=
        Finset.sum_le_sum fun ab _ => hfiber ab
    _ = (2 ^ b / M + 1) * (Finset.univ.filter Bad).card := by
        rw [Finset.sum_const, smul_eq_mul, mul_comm]

/-! ### 3. Simultaneous Time & Space Bounds for `isPrimeBool`, `cwPrime`, and `cwHashBits` -/

/-- Simultaneous time `O((k + 1) * (log k + 1)^3)` and space `O(log k + 1)` for `isPrimeBool`. -/
theorem isPrimeBool_inO :
    ComputableInO isPrimeBool encNat encBool
      (fun k => (k + 1) * ((encNat k).length + 1) ^ 3)
      (fun k => (encNat k).length + 1) := by
  let encSt := encPair encNat (encPair encNat encBool)
  let step : ℕ × ℕ × Bool → ℕ × ℕ × Bool := fun st =>
    let k := st.1; let d := st.2.1; let found := st.2.2
    let isDiv := decide (2 ≤ d) && decide (d < k) && decide (k % d = 0)
    (k, d + 1, found || isDiv)
  have hstep_inO : ComputableInO step encSt encSt
      (fun st => ((encSt st).length + 1) ^ 3) (fun st => (encSt st).length + 1) := by
    have hk := ComputableInO.fst encNat (encPair encNat encBool)
    have h2 := ComputableInO.snd encNat (encPair encNat encBool)
    have hd := (ComputableInO.fst encNat encBool).comp_linear h2
    have hf := (ComputableInO.snd encNat encBool).comp_linear h2
    have hd2 := ComputableInDegree.natLe.inO_one.comp
      ((ComputableInO.const (encMid := encNat) 2).prod hd)
    have hdk := ComputableInDegree.natLt.inO_one.comp (hd.prod hk)
    have hmod := natMod_inO.comp (hk.prod hd)
    have hz := ComputableInO.natIsZero' hmod
    have hisDiv := ComputableInO.and' (ComputableInO.and' hd2 hdk) hz
    have hnewF := ComputableInO.or' hf hisDiv
    have hdSucc := ComputableInO.natSucc.comp hd
    have hall := hk.prod (hdSucc.prod hnewF)
    refine hall.mono 512 (fun st => ?_) (fun st => ?_)
    · have h1 := length_le_encPair_left encNat (encPair encNat encBool) st
      have h2' := length_le_encPair_right encNat (encPair encNat encBool) st
      have h3 := length_le_encPair_left encNat encBool st.2
      have h4 := length_le_encPair_right encNat encBool st.2
      have h2c : (encNat 2).length = 2 := by decide
      have hmod_le : (encNat (st.1 % st.2.1)).length ≤ (encNat st.1).length :=
        encNat_len_le_of_le (Nat.mod_le st.1 st.2.1)
      dsimp only [encSt] at *
      set L := (encPair encNat (encPair encNat encBool) st).length + 1
      have hL1 : 1 ≤ L := Nat.succ_pos _
      have hL_le : L ≤ L ^ 3 := Nat.le_self_pow (by omega) L
      have hc1 := cube_le_of_mul_le (b := L) (k := 4)
        (a := (encPair encNat encNat (st.1, st.2.1)).length + 1)
        (by simp only [length_encPair]; omega)
      have hs1 := sq_le_cube_of_mul_le (b := L) (k := 2) hL1
        (a := (encNat st.2.1).length + 1) (by omega)
      simp only [Function.comp_apply, length_encPair, encBool_apply, List.length_singleton,
        h2c] at hc1 hs1 ⊢
      change _ ≤ 512 * (L ^ 3 + 1)
      omega
    · have h1 := length_le_encPair_left encNat (encPair encNat encBool) st
      have h2' := length_le_encPair_right encNat (encPair encNat encBool) st
      have h3 := length_le_encPair_left encNat encBool st.2
      have h4 := length_le_encPair_right encNat encBool st.2
      have h2c : (encNat 2).length = 2 := by decide
      have hmod_le : (encNat (st.1 % st.2.1)).length ≤ (encNat st.1).length :=
        encNat_len_le_of_le (Nat.mod_le st.1 st.2.1)
      dsimp only [encSt] at *
      simp only [Function.comp_apply, length_encPair, encBool_apply, List.length_singleton,
        h2c] at *
      omega
  have hstep_iter : ∀ k j,
      (step^[j] (k, 0, false)).1 = k ∧
      (step^[j] (k, 0, false)).2.1 = j ∧
      (step^[j] (k, 0, false)).2.2 =
        (List.range j).any (fun d => decide (2 ≤ d ∧ d < k ∧ k % d = 0)) := by
    intro k j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Function.iterate_succ_apply', List.range_succ, List.any_append, List.any_cons,
        List.any_nil, Bool.or_false]
      obtain ⟨h1, h2, h3⟩ := ih
      refine ⟨by simp [step, h1], by simp [step, h2], ?_⟩
      dsimp only [step]
      rw [h1, h2, h3]
      by_cases c1 : 2 ≤ j <;> by_cases c2 : j < k <;> by_cases c3 : k % j = 0 <;>
        simp [c1, c2, c3]
  have hlen : ∀ k j, j ≤ k → (encSt (step^[j] (k, 0, false))).length ≤
      5 * ((encNat k).length + 1) := by
    intro k j hjk
    obtain ⟨h1, h2, _⟩ := hstep_iter k j
    have hj_le : (encNat j).length ≤ (encNat k).length := encNat_len_le_of_le hjk
    have hb_le : (encBool (step^[j] (k, 0, false)).2.2).length = 1 := by simp [encBool_apply]
    simp only [encSt, length_encPair, h1, h2, hb_le]
    omega
  have hinit : ComputableInO (fun k : ℕ => (k, 0, false)) encNat encSt
      (fun k => (encNat k).length + 1) (fun k => (encNat k).length + 1) := by
    have hid : ComputableInO (id : ℕ → ℕ) encNat encNat
        (fun k => (encNat k).length) (fun k => (encNat k).length) :=
      ComputableInO.of_eq fun _ => rfl
    have h := hid.prod ((ComputableInO.const (encIn := encNat) (encMid := encNat) 0).prod
      (ComputableInO.const (encIn := encNat) (encMid := encBool) false))
    exact h.mono 8 (fun _ => by omega) (fun _ => by omega)
  have hiter := ComputableInO.iterate (encIn := encNat) (encB := encSt) (n := id)
    (ComputableInO.of_eq (f := id) fun _ => rfl) hinit hstep_inO
    (R := fun k => (6 * ((encNat k).length + 1)) ^ 3)
    (Q := fun k => 6 * ((encNat k).length + 1))
    (B := fun k => 5 * ((encNat k).length + 1))
    (fun k j hjk => Nat.pow_le_pow_left (by have := hlen k j hjk; omega) 3)
    (fun k j hjk => by have := hlen k j hjk; omega)
    (fun k j hjk => hlen k j hjk)
  have hfound : ComputableInO
      (fun k => (List.range k).any fun d => decide (2 ≤ d ∧ k % d = 0)) encNat encBool
      (fun k => (k + 1) * ((encNat k).length + 1) ^ 3) (fun k => (encNat k).length + 1) := by
    have h1 := (ComputableInO.snd encNat encBool).comp_linear
      ((ComputableInO.snd encNat (encPair encNat encBool)).comp_linear hiter)
    refine (h1.mono 512 (fun k => ?_) (fun k => ?_)).of_enc_eq fun k => congrArg encBool ?_
    · set L := (encNat k).length + 1
      have hL1 : 1 ≤ L := Nat.succ_pos _
      have hL23 : L ^ 2 ≤ L ^ 3 := Nat.pow_le_pow_right hL1 (by omega)
      have hL13 : L ≤ L ^ 3 := Nat.le_self_pow (by omega) L
      have h6 : (6 * L) ^ 3 = 216 * L ^ 3 := by ring
      have h1 : L ≤ (k + 1) * L ^ 3 := hL13.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos k))
      have h2 : (k + 1) * ((6 * L) ^ 3 + 5 * L + L ^ 2) ≤ (k + 1) * (222 * L ^ 3) :=
        Nat.mul_le_mul_left (k + 1) (by omega)
      have h3 : (k + 1) * (222 * L ^ 3) = 222 * ((k + 1) * L ^ 3) := by ring
      dsimp only [id_eq]
      change (encNat k).length + L + (k + 1) * ((6 * L) ^ 3 + 5 * L + L ^ 2) ≤
        512 * ((k + 1) * L ^ 3 + 1)
      omega
    · simp only [id_eq]; omega
    · dsimp only [Function.comp_apply, id_eq]
      rw [(hstep_iter k k).2.2, Bool.eq_iff_iff]
      simp only [List.any_eq_true, List.mem_range, decide_eq_true_eq]
      exact ⟨fun ⟨d, hd, h1, h2⟩ => ⟨d, hd, h1, hd, h2⟩, fun ⟨d, hd, h1, _, h2⟩ => ⟨d, hd, h1, h2⟩⟩
  have hge2 : ComputableInO (fun k : ℕ => decide (2 ≤ k)) encNat encBool
      (fun k => (encNat k).length + 1) (fun k => (encNat k).length + 1) := by
    have h := ComputableInDegree.natLe.inO_one.comp
      ((ComputableInO.const (encMid := encNat) 2).prod (ComputableInO.of_eq (f := id) fun _ => rfl))
    have h2c : (encNat 2).length = 2 := by decide
    refine h.mono 8 (fun k => ?_) (fun k => ?_)
    · simp only [id_eq, length_encPair, h2c]; omega
    · simp only [id_eq, length_encPair, h2c]; omega
  refine (ComputableInO.and' hge2 (ComputableInO.not' hfound)).mono 8
    (fun k => ?_) (fun k => by omega)
  have hL : (encNat k).length + 1 ≤ (k + 1) * ((encNat k).length + 1) ^ 3 := by
    calc (encNat k).length + 1
        ≤ ((encNat k).length + 1) ^ 3 := Nat.le_self_pow (by omega) _
      _ ≤ (k + 1) * ((encNat k).length + 1) ^ 3 := Nat.le_mul_of_pos_left _ (Nat.succ_pos k)
  omega

/-- Simultaneous polynomial time in `max m (r^2 + 1)` and logarithmic space `O(log(m * r) + 1)` for
`cwPrime`. -/
theorem cwPrime_inO :
    ComputableInO (fun p : ℕ × ℕ => cwPrime p.1 p.2) (encPair encNat encNat) encNat
      (fun p => (cwPrimeBase p.1 p.2 + 1) ^ 2 * ((encPair encNat encNat p).length + 1) ^ 3)
      (fun p => (encPair encNat encNat p).length + 1) := by
  let encSt := encPair encNat (encPair encNat encNat)
  have hlen_base : ∀ p : ℕ × ℕ,
      (encNat (cwPrimeBase p.1 p.2)).length ≤ 2 * (encPair encNat encNat p).length + 4 := by
    intro p
    have h1 := length_le_encPair_left encNat encNat p
    have h2 := length_le_encPair_right encNat encNat p
    have hm := lt_two_pow_encNat p.1
    have hr := lt_two_pow_encNat p.2
    refine encNat_len_le_of_lt_pow ?_
    have hr2 : p.2 ^ 2 < 2 ^ (2 * (encNat p.2).length) := by
      rw [two_mul, pow_add, sq]; exact Nat.mul_lt_mul'' hr hr
    have hpow1 : 2 ^ (encNat p.1).length ≤ 2 ^ (2 * (encPair encNat encNat p).length + 2) :=
      Nat.pow_le_pow_right two_pos (by omega)
    have hpow2 : 2 ^ (2 * (encNat p.2).length) ≤ 2 ^ (2 * (encPair encNat encNat p).length + 2) :=
      Nat.pow_le_pow_right two_pos (by omega)
    have hpow3 : 4 ≤ 2 ^ (2 * (encPair encNat encNat p).length + 2) :=
      show 2 ^ 2 ≤ 2 ^ (2 * (encPair encNat encNat p).length + 2) from
        Nat.pow_le_pow_right two_pos (by omega)
    have hpow_step : 2 ^ (2 * (encPair encNat encNat p).length + 2) + 1 ≤
        2 ^ (2 * (encPair encNat encNat p).length + 4) := by
      have h1 : 2 ^ (2 * (encPair encNat encNat p).length + 2) * 2 ≤
          2 ^ (2 * (encPair encNat encNat p).length + 4) := by
        rw [← pow_succ]; exact Nat.pow_le_pow_right two_pos (by omega)
      omega
    unfold cwPrimeBase
    omega
  have hbase_inO : ComputableInO (fun p : ℕ × ℕ => cwPrimeBase p.1 p.2)
      (encPair encNat encNat) encNat
      (fun p => ((encPair encNat encNat p).length + 1) ^ 3)
      (fun p => (encPair encNat encNat p).length + 1) := by
    have hm := ComputableInO.fst encNat encNat
    have hr := ComputableInO.snd encNat encNat
    have hr2 := ComputableInO.natMul.comp (hr.prod hr)
    have hr2p1 := ComputableInO.natSucc.comp hr2
    have hlt1 := ComputableInDegree.natLt.inO_one.comp (hm.prod hr2p1)
    have hmax1 := hlt1.ite hr2p1 hm
    have hlt2 := ComputableInDegree.natLt.inO_one.comp
      (hmax1.prod (ComputableInO.const (encMid := encNat) 2))
    have hmax2 := hlt2.ite (ComputableInO.const (encMid := encNat) 2) hmax1
    refine (hmax2.mono 1024 (fun p => ?_) (fun p => ?_)).of_enc_eq fun p => congrArg encNat ?_
    · have h1 := length_le_encPair_left encNat encNat p
      have h2 := length_le_encPair_right encNat encNat p
      have h2c : (encNat 2).length = 2 := by decide
      have h1c : (encNat 1).length = 1 := by decide
      have hsq_len : (encNat (p.2 * p.2)).length ≤ 2 * (encNat p.2).length := by
        have := encNat_len_mul_le p.2 p.2; omega
      have hsq1_len : (encNat (p.2 * p.2 + 1)).length ≤ 2 * (encNat p.2).length + 2 := by
        have := encNat_len_add_le (p.2 * p.2) 1; omega
      set L := (encPair encNat encNat p).length + 1
      have hL1 : 1 ≤ L := Nat.succ_pos _
      have hL13 : L ≤ L ^ 3 := Nat.le_self_pow (by omega) L
      have hc1 := cube_le_of_mul_le (b := L) (k := 4)
        (a := (encPair encNat encNat (p.2, p.2)).length + 1) (by simp only [length_encPair]; omega)
      have hs1 := sq_le_cube_of_mul_le (b := L) (k := 4) hL1
        (a := (encNat (p.2 * p.2)).length + 1) (by omega)
      have hLdef : L = 2 * (encNat p.1).length + 1 + (encNat p.2).length + 1 := by
        dsimp only [L]; rw [length_encPair]
      simp only [Function.comp_apply, length_encPair, h2c] at hc1 hs1 ⊢
      change _ ≤ 1024 * (L ^ 3 + 1)
      split_ifs <;> omega
    · have h1 := length_le_encPair_left encNat encNat p
      have h2 := length_le_encPair_right encNat encNat p
      have h2c : (encNat 2).length = 2 := by decide
      have h1c : (encNat 1).length = 1 := by decide
      have hsq_len : (encNat (p.2 * p.2)).length ≤ 2 * (encNat p.2).length := by
        have := encNat_len_mul_le p.2 p.2; omega
      have hsq1_len : (encNat (p.2 * p.2 + 1)).length ≤ 2 * (encNat p.2).length + 2 := by
        have := encNat_len_add_le (p.2 * p.2) 1; omega
      simp only [Function.comp_apply, length_encPair, h2c]
      split_ifs <;> omega
    · simp only [Function.comp_apply, cwPrimeBase, sq, decide_eq_true_eq]
      split_ifs <;> omega
  have hstep_inO : ComputableInO primeSearchStep encSt encSt
      (fun st => (st.1 + st.2.1 + 1) * ((encSt st).length + 1) ^ 3)
      (fun st => (encSt st).length + 1) := by
    have hB := ComputableInO.fst encNat (encPair encNat encNat)
    have h2 := ComputableInO.snd encNat (encPair encNat encNat)
    have hd := (ComputableInO.fst encNat encNat).comp_linear h2
    have hans := (ComputableInO.snd encNat encNat).comp_linear h2
    have hsum := ComputableInO.natAdd.comp (hB.prod hd)
    have hpr := isPrimeBool_inO.comp hsum
    have hcond := ComputableInO.and' (ComputableInO.natIsZero' hans) hpr
    have hnewAns := hcond.ite hsum hans
    have hdSucc := ComputableInO.natSucc.comp hd
    have hall := hB.prod (hdSucc.prod hnewAns)
    refine (hall.mono 256 (fun st => ?_) (fun st => ?_)).of_enc_eq fun st => congrArg encSt ?_
    · have h1 := length_le_encPair_left encNat (encPair encNat encNat) st
      have h2' := length_le_encPair_right encNat (encPair encNat encNat) st
      have h3 := length_le_encPair_left encNat encNat st.2
      have h4 := length_le_encPair_right encNat encNat st.2
      have hsum_len := encNat_len_add_le st.1 st.2.1
      dsimp only [encSt] at *
      set L := (encPair encNat (encPair encNat encNat) st).length + 1
      set M := st.1 + st.2.1 + 1
      have hL1 : 1 ≤ L := Nat.succ_pos _
      have hM1 : 1 ≤ M := Nat.succ_pos _
      have hL_le : L ≤ M * L ^ 3 :=
        (Nat.le_self_pow (by omega) L).trans (Nat.le_mul_of_pos_left _ hM1)
      have hL3_le : L ^ 3 ≤ M * L ^ 3 := Nat.le_mul_of_pos_left _ hM1
      have hs1 := sq_le_cube_of_mul_le (b := L) (k := 4) hL1
        (a := (encPair encNat encNat (st.1, st.2.1)).length + 1)
        (by simp only [length_encPair]; omega)
      have hs2 := sq_le_cube_of_mul_le (b := L) (k := 2) hL1
        (a := (encNat st.2.1).length + 1) (by omega)
      have hcSum := cube_le_of_mul_le (b := L) (k := 3)
        (a := (encNat (st.1 + st.2.1)).length + 1) (by omega)
      have hmul_cube : (st.1 + st.2.1 + 1) * ((encNat (st.1 + st.2.1)).length + 1) ^ 3 ≤
          27 * ((st.1 + st.2.1 + 1) * L ^ 3) := by
        calc (st.1 + st.2.1 + 1) * ((encNat (st.1 + st.2.1)).length + 1) ^ 3
            ≤ (st.1 + st.2.1 + 1) * (27 * L ^ 3) := Nat.mul_le_mul_left _ hcSum
          _ = 27 * ((st.1 + st.2.1 + 1) * L ^ 3) := by ring
      have hLdef : L = 2 * (encNat st.1).length + 1 +
          (2 * (encNat st.2.1).length + 1 + (encNat st.2.2).length) + 1 := by
        dsimp only [L]; simp only [length_encPair]
      simp only [Function.comp_apply, length_encPair] at hs1 hs2 hcSum hmul_cube ⊢
      change _ ≤ 256 * ((st.1 + st.2.1 + 1) * L ^ 3 + 1)
      dsimp only [M] at hL_le hL3_le
      split_ifs <;> omega
    · have h1 := length_le_encPair_left encNat (encPair encNat encNat) st
      have h2' := length_le_encPair_right encNat (encPair encNat encNat) st
      have h3 := length_le_encPair_left encNat encNat st.2
      have h4 := length_le_encPair_right encNat encNat st.2
      have hsum_len := encNat_len_add_le st.1 st.2.1
      dsimp only [encSt] at *
      simp only [Function.comp_apply, length_encPair] at *
      split_ifs <;> omega
    · simp only [primeSearchStep, Function.comp_apply]
  have hinit : ComputableInO (fun p : ℕ × ℕ => (cwPrimeBase p.1 p.2, 1, 0))
      (encPair encNat encNat) encSt
      (fun p => ((encPair encNat encNat p).length + 1) ^ 3)
      (fun p => (encPair encNat encNat p).length + 1) := by
    have h := hbase_inO.prod
      ((ComputableInO.const (encMid := encNat) 1).prod (ComputableInO.const (encMid := encNat) 0))
    refine h.mono 8 (fun p => ?_) (fun _ => by omega)
    have hL13 : (encPair encNat encNat p).length + 1 ≤ ((encPair encNat encNat p).length + 1) ^ 3 :=
      Nat.le_self_pow (by omega) _
    omega
  have hstate_bd : ∀ p : ℕ × ℕ, ∀ k ≤ cwPrimeBase p.1 p.2,
      (primeSearchStep^[k] (cwPrimeBase p.1 p.2, 1, 0)).1 +
        (primeSearchStep^[k] (cwPrimeBase p.1 p.2, 1, 0)).2.1 + 1 ≤
        2 * (cwPrimeBase p.1 p.2 + 1) ∧
      (encSt (primeSearchStep^[k] (cwPrimeBase p.1 p.2, 1, 0))).length ≤
        32 * ((encPair encNat encNat p).length + 1) := by
    intro p k hk
    obtain ⟨h1, h2, h3⟩ := iterate_primeSearchStep (cwPrimeBase p.1 p.2) k
    have hans_le : (primeSearchStep^[k] (cwPrimeBase p.1 p.2, 1, 0)).2.2 ≤
        2 * cwPrimeBase p.1 p.2 := by
      rcases h3 with ⟨h0, _⟩ | ⟨d, _, hdk, hans, _⟩
      · omega
      · rw [hans]; omega
    have hBlen := hlen_base p
    have h2c : (encNat 2).length = 2 := by decide
    have h2Blen : (encNat (2 * cwPrimeBase p.1 p.2)).length ≤
        (encNat (cwPrimeBase p.1 p.2)).length + 2 := by
      have := encNat_len_mul_le 2 (cwPrimeBase p.1 p.2); omega
    have hd_len : (encNat (1 + k)).length ≤ (encNat (2 * cwPrimeBase p.1 p.2)).length :=
      encNat_len_le_of_le (by unfold cwPrimeBase at hk ⊢; omega)
    have ha_len : (encNat (primeSearchStep^[k] (cwPrimeBase p.1 p.2, 1, 0)).2.2).length ≤
        (encNat (2 * cwPrimeBase p.1 p.2)).length :=
      encNat_len_le_of_le hans_le
    refine ⟨by omega, ?_⟩
    dsimp only [encSt]
    simp only [length_encPair, h1, h2] at hBlen ⊢
    omega
  have hiter := ComputableInO.iterate (encIn := encPair encNat encNat) (encB := encSt)
    hbase_inO hinit hstep_inO
    (R := fun p =>
      2 * (cwPrimeBase p.1 p.2 + 1) * (33 * ((encPair encNat encNat p).length + 1)) ^ 3)
    (Q := fun p => 33 * ((encPair encNat encNat p).length + 1))
    (B := fun p => 32 * ((encPair encNat encNat p).length + 1))
    (fun p k hk => by
      obtain ⟨hs1, hs2⟩ := hstate_bd p k hk
      exact Nat.mul_le_mul hs1 (Nat.pow_le_pow_left (by omega) 3))
    (fun p k hk => by have := (hstate_bd p k hk).2; omega)
    (fun p k hk => (hstate_bd p k hk).2)
  have hout := (ComputableInO.snd encNat encNat).comp_linear
    ((ComputableInO.snd encNat (encPair encNat encNat)).comp_linear hiter)
  refine (hout.mono 100000 (fun p => ?_) (fun p => ?_)).of_enc_eq fun _ => rfl
  · have hBlen := hlen_base p
    set L := (encPair encNat encNat p).length + 1
    set B1 := cwPrimeBase p.1 p.2 + 1
    have hL1 : 1 ≤ L := Nat.succ_pos _
    have hB1 : 1 ≤ B1 := Nat.succ_pos _
    have hsq := sq_le_cube_of_mul_le (b := L) (k := 6) hL1
      (a := (encNat (cwPrimeBase p.1 p.2)).length + 1) (by omega)
    have hL13 : L ≤ L ^ 3 := Nat.le_self_pow (by omega) L
    have hB12 : B1 ≤ B1 ^ 2 := Nat.le_self_pow two_ne_zero B1
    have h33 : (33 * L) ^ 3 = 35937 * L ^ 3 := by ring
    have hprod1 : B1 * L ^ 3 ≤ B1 ^ 2 * L ^ 3 := Nat.mul_le_mul_right _ hB12
    have hprod2 : L ^ 3 ≤ B1 ^ 2 * L ^ 3 := Nat.le_mul_of_pos_left _ (by positivity)
    have hprod3 : B1 * (2 * B1 * (35937 * L ^ 3)) = 71874 * (B1 ^ 2 * L ^ 3) := by ring
    have hprod4 : B1 * (32 * L) ≤ 32 * (B1 * L ^ 3) := by
      have : B1 * (32 * L) = 32 * (B1 * L) := by ring
      rw [this]; exact Nat.mul_le_mul_left 32 (Nat.mul_le_mul_left B1 hL13)
    have hprod5 : B1 * ((encNat (cwPrimeBase p.1 p.2)).length + 1) ^ 2 ≤ 36 * (B1 * L ^ 3) := by
      calc B1 * ((encNat (cwPrimeBase p.1 p.2)).length + 1) ^ 2
          ≤ B1 * (36 * L ^ 3) := Nat.mul_le_mul_left B1 hsq
        _ = 36 * (B1 * L ^ 3) := by ring
    rw [h33]
    have hdist : B1 * (2 * B1 * (35937 * L ^ 3) + 32 * L +
        ((encNat (cwPrimeBase p.1 p.2)).length + 1) ^ 2) =
        B1 * (2 * B1 * (35937 * L ^ 3)) + B1 * (32 * L) +
          B1 * ((encNat (cwPrimeBase p.1 p.2)).length + 1) ^ 2 := by ring
    rw [hdist, hprod3]
    omega
  · have hBlen := hlen_base p
    omega

/-- Simultaneous polynomial time in `max m (r^2 + 1)` and linear space `O(len + 1)` for
`cwHashBits`. -/
theorem cwHashBits_inO :
    let enc4 := encPair (encPair encNat encNat) (encPair encNat encNat)
    ComputableInO (fun q : (ℕ × ℕ) × (ℕ × ℕ) => cwHashBits q.1.1 q.1.2 q.2.1 q.2.2) enc4 encNat
      (fun q => (cwPrimeBase q.1.1 q.1.2 + 1) ^ 2 * ((enc4 q).length + 1) ^ 3)
      (fun q => (enc4 q).length + 1) := by
  intro enc4
  have hmr := ComputableInO.fst (encPair encNat encNat) (encPair encNat encNat)
  have hsu := ComputableInO.snd (encPair encNat encNat) (encPair encNat encNat)
  have hr := (ComputableInO.snd encNat encNat).comp_linear hmr
  have hs := (ComputableInO.fst encNat encNat).comp_linear hsu
  have hu := (ComputableInO.snd encNat encNat).comp_linear hsu
  have hp := cwPrime_inO.comp hmr
  have hp1 := ComputableInO.natPred.comp hp
  have hM := ComputableInO.natMul.comp (hp1.prod hp)
  have hidx := natMod_inO.comp (hs.prod hM)
  have hdm := natDivMod_inO.comp (hidx.prod hp)
  have ha := (ComputableInO.fst encNat encNat).comp_linear hdm
  have hb := (ComputableInO.snd encNat encNat).comp_linear hdm
  have ha1 := ComputableInO.natSucc.comp ha
  have hau := ComputableInO.natMul.comp (ha1.prod hu)
  have haub := ComputableInO.natAdd.comp (hau.prod hb)
  have hmodp := natMod_inO.comp (haub.prod hp)
  have hmodr := natMod_inO.comp (hmodp.prod hr)
  have hp_len : ∀ q : (ℕ × ℕ) × (ℕ × ℕ),
      (encNat (cwPrime q.1.1 q.1.2)).length ≤ 4 * (enc4 q).length + 8 := by
    intro q
    have hspec := (cwPrime_spec q.1.1 q.1.2).2.2
    have h1 := length_le_encPair_left (encPair encNat encNat) (encPair encNat encNat) q
    have h2 := length_le_encPair_left encNat encNat q.1
    have h3 := length_le_encPair_right encNat encNat q.1
    have hm := lt_two_pow_encNat q.1.1
    have hr' := lt_two_pow_encNat q.1.2
    refine encNat_len_le_of_lt_pow ?_
    have hr2 : q.1.2 ^ 2 < 2 ^ (2 * (encNat q.1.2).length) := by
      rw [two_mul, pow_add, sq]; exact Nat.mul_lt_mul'' hr' hr'
    have hp1' : 2 ^ (encNat q.1.1).length ≤ 2 ^ (4 * (enc4 q).length + 4) :=
      Nat.pow_le_pow_right two_pos (by dsimp only [enc4] at *; omega)
    have hp2' : 2 ^ (2 * (encNat q.1.2).length) ≤ 2 ^ (4 * (enc4 q).length + 4) :=
      Nat.pow_le_pow_right two_pos (by dsimp only [enc4] at *; omega)
    have hp3' : 4 ≤ 2 ^ (4 * (enc4 q).length + 4) :=
      show 2 ^ 2 ≤ 2 ^ (4 * (enc4 q).length + 4) from Nat.pow_le_pow_right two_pos (by omega)
    have hB : cwPrimeBase q.1.1 q.1.2 < 2 ^ (4 * (enc4 q).length + 5) := by
      rw [pow_succ]; unfold cwPrimeBase; omega
    have h2B : 2 * cwPrimeBase q.1.1 q.1.2 < 2 ^ (4 * (enc4 q).length + 8) := by
      have : 2 ^ (4 * (enc4 q).length + 5) * 2 ≤ 2 ^ (4 * (enc4 q).length + 8) := by
        rw [← pow_succ]; exact Nat.pow_le_pow_right two_pos (by omega)
      omega
    omega
  refine (hmodr.mono 1000000 (fun q => ?_) (fun q => ?_)).of_enc_eq fun _ => rfl
  · have hpl := hp_len q
    have h1 := length_le_encPair_left (encPair encNat encNat) (encPair encNat encNat) q
    have h2 := length_le_encPair_right (encPair encNat encNat) (encPair encNat encNat) q
    have h3 := length_le_encPair_right encNat encNat q.1
    have h4 := length_le_encPair_left encNat encNat q.2
    have h5 := length_le_encPair_right encNat encNat q.2
    have h1c : (encNat 1).length = 1 := by decide
    dsimp only [enc4] at hpl ⊢
    set p := cwPrime q.1.1 q.1.2
    set L := (encPair (encPair encNat encNat) (encPair encNat encNat) q).length + 1
    set B2 := (cwPrimeBase q.1.1 q.1.2 + 1) ^ 2
    have hL1 : 1 ≤ L := Nat.succ_pos _
    have hB2 : 1 ≤ B2 := Nat.one_le_pow 2 _ (Nat.succ_pos _)
    have hL_le : L ≤ B2 * L ^ 3 :=
      (Nat.le_self_pow (by omega) L).trans (Nat.le_mul_of_pos_left _ hB2)
    have hL3_le : L ^ 3 ≤ B2 * L ^ 3 := Nat.le_mul_of_pos_left _ hB2
    have hp1l : (encNat (p - 1)).length ≤ (encNat p).length := encNat_len_le_of_le (Nat.sub_le _ _)
    have hMl : (encNat ((p - 1) * p)).length ≤ 2 * (encNat p).length := by
      have := encNat_len_mul_le (p - 1) p; omega
    have hidxl : (encNat (q.2.1 % ((p - 1) * p))).length ≤ (encNat q.2.1).length :=
      encNat_len_le_of_le (Nat.mod_le _ _)
    have hal : (encNat (q.2.1 % ((p - 1) * p) / p)).length ≤ (encNat q.2.1).length :=
      (encNat_len_le_of_le (Nat.div_le_self _ _)).trans hidxl
    have hbl : (encNat (q.2.1 % ((p - 1) * p) % p)).length ≤ (encNat q.2.1).length :=
      (encNat_len_le_of_le (Nat.mod_le _ _)).trans hidxl
    have ha1l : (encNat (q.2.1 % ((p - 1) * p) / p + 1)).length ≤ (encNat q.2.1).length + 2 := by
      have := encNat_len_add_le (q.2.1 % ((p - 1) * p) / p) 1; omega
    have haul : (encNat ((q.2.1 % ((p - 1) * p) / p + 1) * q.2.2)).length ≤
        (encNat q.2.1).length + (encNat q.2.2).length + 2 := by
      have := encNat_len_mul_le (q.2.1 % ((p - 1) * p) / p + 1) q.2.2; omega
    have haubl : (encNat ((q.2.1 % ((p - 1) * p) / p + 1) * q.2.2 +
        q.2.1 % ((p - 1) * p) % p)).length ≤
        2 * (encNat q.2.1).length + (encNat q.2.2).length + 3 := by
      have := encNat_len_add_le ((q.2.1 % ((p - 1) * p) / p + 1) * q.2.2)
        (q.2.1 % ((p - 1) * p) % p)
      omega
    have hmodpl : (encNat (((q.2.1 % ((p - 1) * p) / p + 1) * q.2.2 +
        q.2.1 % ((p - 1) * p) % p) % p)).length ≤
        2 * (encNat q.2.1).length + (encNat q.2.2).length + 3 :=
      (encNat_len_le_of_le (Nat.mod_le _ _)).trans haubl
    have hc_base : B2 * ((encPair encNat encNat q.1).length + 1) ^ 3 ≤ B2 * L ^ 3 :=
      Nat.mul_le_mul_left B2 (Nat.pow_le_pow_left (by omega) 3)
    have h01 := sq_le_cube_of_mul_le (b := L) (k := 16) hL1
      (a := (encNat p).length + 1) (by omega)
    have h02 := cube_le_of_mul_le (b := L) (k := 48)
      (a := (encPair encNat encNat (p - 1, p)).length + 1) (by simp only [length_encPair]; omega)
    have h03 := cube_le_of_mul_le (b := L) (k := 48)
      (a := (encPair encNat encNat (q.2.1, (p - 1) * p)).length + 1)
      (by simp only [length_encPair]; omega)
    have h04 := cube_le_of_mul_le (b := L) (k := 48)
      (a := (encPair encNat encNat (q.2.1 % ((p - 1) * p), p)).length + 1)
      (by simp only [length_encPair]; omega)
    have h05 := sq_le_cube_of_mul_le (b := L) (k := 16) hL1
      (a := (encNat (q.2.1 % ((p - 1) * p) / p)).length + 1) (by omega)
    have h06 := cube_le_of_mul_le (b := L) (k := 48)
      (a := (encPair encNat encNat (q.2.1 % ((p - 1) * p) / p + 1, q.2.2)).length + 1)
      (by simp only [length_encPair]; omega)
    have h07 := sq_le_cube_of_mul_le (b := L) (k := 48) hL1
      (a := (encPair encNat encNat ((q.2.1 % ((p - 1) * p) / p + 1) * q.2.2,
        q.2.1 % ((p - 1) * p) % p)).length + 1)
      (by simp only [length_encPair]; omega)
    have h08 := cube_le_of_mul_le (b := L) (k := 48)
      (a := (encPair encNat encNat ((q.2.1 % ((p - 1) * p) / p + 1) * q.2.2 +
        q.2.1 % ((p - 1) * p) % p, p)).length + 1)
      (by simp only [length_encPair]; omega)
    have h09 := cube_le_of_mul_le (b := L) (k := 48)
      (a := (encPair encNat encNat (((q.2.1 % ((p - 1) * p) / p + 1) * q.2.2 +
        q.2.1 % ((p - 1) * p) % p) % p, q.1.2)).length + 1)
      (by simp only [length_encPair]; omega)
    have hLdef : L = 2 * (2 * (encNat q.1.1).length + 1 + (encNat q.1.2).length) + 1 +
        (2 * (encNat q.2.1).length + 1 + (encNat q.2.2).length) + 1 := by
      dsimp only [L]; simp only [length_encPair]
    dsimp only [p] at hpl hp1l hMl hidxl hal hbl ha1l haul haubl hmodpl
    dsimp only [p] at h01 h02 h03 h04 h05 h06 h07 h08 h09
    simp only [length_encPair] at hpl hc_base h01 h02 h03 h04 h05 h06 h07 h08 h09
    simp only [Function.comp_apply, length_encPair]
    change _ ≤ 1000000 * (B2 * L ^ 3 + 1)
    omega
  · have hpl := hp_len q
    have h1 := length_le_encPair_left (encPair encNat encNat) (encPair encNat encNat) q
    have h2 := length_le_encPair_right (encPair encNat encNat) (encPair encNat encNat) q
    have h3 := length_le_encPair_right encNat encNat q.1
    have h4 := length_le_encPair_left encNat encNat q.2
    have h5 := length_le_encPair_right encNat encNat q.2
    have h1c : (encNat 1).length = 1 := by decide
    dsimp only [enc4] at hpl ⊢
    set p := cwPrime q.1.1 q.1.2
    have hp1l : (encNat (p - 1)).length ≤ (encNat p).length := encNat_len_le_of_le (Nat.sub_le _ _)
    have hMl : (encNat ((p - 1) * p)).length ≤ 2 * (encNat p).length := by
      have := encNat_len_mul_le (p - 1) p; omega
    have hidxl : (encNat (q.2.1 % ((p - 1) * p))).length ≤ (encNat q.2.1).length :=
      encNat_len_le_of_le (Nat.mod_le _ _)
    have hal : (encNat (q.2.1 % ((p - 1) * p) / p)).length ≤ (encNat q.2.1).length :=
      (encNat_len_le_of_le (Nat.div_le_self _ _)).trans hidxl
    have hbl : (encNat (q.2.1 % ((p - 1) * p) % p)).length ≤ (encNat q.2.1).length :=
      (encNat_len_le_of_le (Nat.mod_le _ _)).trans hidxl
    have ha1l : (encNat (q.2.1 % ((p - 1) * p) / p + 1)).length ≤ (encNat q.2.1).length + 2 := by
      have := encNat_len_add_le (q.2.1 % ((p - 1) * p) / p) 1; omega
    have haul : (encNat ((q.2.1 % ((p - 1) * p) / p + 1) * q.2.2)).length ≤
        (encNat q.2.1).length + (encNat q.2.2).length + 2 := by
      have := encNat_len_mul_le (q.2.1 % ((p - 1) * p) / p + 1) q.2.2; omega
    have haubl : (encNat ((q.2.1 % ((p - 1) * p) / p + 1) * q.2.2 +
        q.2.1 % ((p - 1) * p) % p)).length ≤
        2 * (encNat q.2.1).length + (encNat q.2.2).length + 3 := by
      have := encNat_len_add_le ((q.2.1 % ((p - 1) * p) / p + 1) * q.2.2)
        (q.2.1 % ((p - 1) * p) % p)
      omega
    have hmodpl : (encNat (((q.2.1 % ((p - 1) * p) / p + 1) * q.2.2 +
        q.2.1 % ((p - 1) * p) % p) % p)).length ≤
        2 * (encNat q.2.1).length + (encNat q.2.2).length + 3 :=
      (encNat_len_le_of_le (Nat.mod_le _ _)).trans haubl
    dsimp only [p] at hpl hp1l hMl hidxl hal hbl ha1l haul haubl hmodpl
    simp only [Function.comp_apply, length_encPair] at *
    omega

theorem isPrimeBool_inSpace :
    ComputableInSpace isPrimeBool encNat encBool fun k => (encNat k).length + 1 :=
  ComputableInSpace.of_inO isPrimeBool_inO

theorem cwPrime_inSpace :
    ComputableInSpace (fun p : ℕ × ℕ => cwPrime p.1 p.2) (encPair encNat encNat) encNat
      fun p => (encPair encNat encNat p).length + 1 :=
  ComputableInSpace.of_inO cwPrime_inO

theorem cwHashBits_inSpace :
    let enc4 := encPair (encPair encNat encNat) (encPair encNat encNat)
    ComputableInSpace (fun q : (ℕ × ℕ) × (ℕ × ℕ) => cwHashBits q.1.1 q.1.2 q.2.1 q.2.2) enc4 encNat
      fun q => (enc4 q).length + 1 :=
  ComputableInSpace.of_inO cwHashBits_inO

end UniversalHashing

/-! ### Semantic API Lemmas -/

theorem primeSearchStep_eq (p : ℕ × ℕ × ℕ) :
    primeSearchStep p =
      (p.1, p.2.1 + 1, if p.2.2 = 0 && isPrimeBool (p.1 + p.2.1) then p.1 + p.2.1 else p.2.2) :=
  rfl

theorem cwPrimeBase_eq (m r : ℕ) : cwPrimeBase m r = max (max m (r ^ 2 + 1)) 2 := rfl

theorem cwSeedSpace_eq (m r : ℕ) : cwSeedSpace m r = (cwPrime m r - 1) * cwPrime m r := rfl

theorem cwHashBits_eq (m r s u : ℕ) :
    cwHashBits m r s u =
      let p := cwPrime m r
      let idx := s % ((p - 1) * p)
      cwHash m r (idx / p) (idx % p) u := rfl

end Papers.arxiv_2512_09374

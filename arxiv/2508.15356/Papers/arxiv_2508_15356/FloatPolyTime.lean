module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ali Asadi, Léonard Brice, Krishnendu
   Chatterjee, K. S. Thejaswini, "ε-Stationary Nash Equilibria in Multi-player Stochastic Graph
   Games", arXiv:2508.15356v1, https://arxiv.org/abs/2508.15356v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_15356.ComplexityInstances
public import Papers.arxiv_2508_15356.StateElimination
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
import Mathlib.Tactic

/-!
# Polynomial-Time Floating-Point Arithmetic and State Elimination (FM13 Theorem 4)

This module proves polynomial-time computability (`Turing.MultiTapeTM.ComputableInPolyTime`) for:

* Primitive floating-point operations (`fpNorm`, `fpMul`, `fpAdd`, `fpDiv`, `fpSumList`).
* List-based state elimination `approxReachProbList`, proved equal to
  `StateElimination.approxReachProb` and completing the full polynomial-time statement of
  **Frederiksen–Miltersen [FM13] Theorem 4** (`Result: Approximate reachability value`,
  `main.tex:800-809`).
-/

public section

namespace Papers.arxiv_2508_15356

open Turing.MultiTapeTM

/-! ### Bit-size helpers and bounded binary-to-unary conversion -/

private theorem size_add_le (a b : ℕ) : (a + b).size ≤ max a.size b.size + 1 := by
  rw [Nat.size_le]
  have ha : a < 2 ^ a.size := Nat.lt_size_self a
  have hb : b < 2 ^ b.size := Nat.lt_size_self b
  have h1 : a < 2 ^ max a.size b.size :=
    ha.trans_le (Nat.pow_le_pow_right (by omega) (le_max_left _ _))
  have h2 : b < 2 ^ max a.size b.size :=
    hb.trans_le (Nat.pow_le_pow_right (by omega) (le_max_right _ _))
  rw [pow_succ]; omega

private theorem size_le_self (n : ℕ) : n.size ≤ n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [Nat.size_le]
    exact Nat.lt_two_pow_self

/-- Convert a binary natural `x` to unary, capped at unary `cap`: equals `min x cap`. -/
@[expose] def toUnaryCapped (x cap : ℕ) : ℕ :=
  (List.range cap).countP fun i => decide (i < x)

theorem toUnaryCapped_eq_min (x cap : ℕ) : toUnaryCapped x cap = min x cap := by
  unfold toUnaryCapped
  induction cap with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.countP_append, ih, List.countP_singleton]
    by_cases hk : k < x
    · simp only [hk, decide_true, ↓reduceIte]; omega
    · simp only [hk, decide_false, Bool.false_eq_true, ↓reduceIte]; omega

@[fun_prop]
theorem computableInPolyTime_toUnaryCapped {α : Type} {enc : α ↪ List Bool}
    {x cap : α → ℕ} (hx : ComputableInPolyTime x enc encNat)
    (hcap : ComputableInPolyTime cap enc encUnary) :
    ComputableInPolyTime (fun a => toUnaryCapped (x a) (cap a)) enc encUnary := by
  unfold toUnaryCapped
  refine ComputableInPolyTime.countPWithInput (encA := encUnary)
    (ComputableInPolyTime.range.comp hcap) ?_
  exact ComputableInPolyTime.binary_lt'
    (ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.snd enc encUnary))
    (hx.comp (ComputableInPolyTime.fst enc encUnary))

/-! ### Polynomial-time primitive floating-point operations -/

@[fun_prop]
theorem computableInPolyTime_fpNorm {α : Type} {enc : α ↪ List Bool}
    {ℓ m : α → ℕ} {e : α → ℤ}
    (hℓ : ComputableInPolyTime ℓ enc encUnary)
    (hm : ComputableInPolyTime m enc encNat)
    (he : ComputableInPolyTime e enc encIntBin) :
    ComputableInPolyTime (fun a => fpNorm (ℓ a) (m a) (e a)) enc encFloatNum := by
  simp_rw [fpNorm_eq]
  have hzero : ComputableInPolyTime (fun a => decide (m a = 0)) enc encBool := by fun_prop
  have hsz : ComputableInPolyTime (fun a => (m a).size) enc encUnary :=
    ComputableInPolyTime.binary_size.comp hm
  have hle : ComputableInPolyTime (fun a => decide ((m a).size ≤ ℓ a)) enc encBool := by fun_prop
  have hk : ComputableInPolyTime (fun a => (m a).size - ℓ a) enc encUnary := by fun_prop
  have hpow : ComputableInPolyTime (fun a => 2 ^ ((m a).size - ℓ a)) enc encNat :=
    ComputableInPolyTime.binary_two_pow.comp hk
  have hdiv : ComputableInPolyTime (fun a => m a / 2 ^ ((m a).size - ℓ a)) enc encNat :=
    ComputableInPolyTime.binary_div' hm hpow
  have hkZ : ComputableInPolyTime (fun a => (((m a).size - ℓ a : ℕ) : ℤ)) enc encIntBin :=
    ComputableInPolyTime.intBin_natCast_unary.comp hk
  have he' : ComputableInPolyTime (fun a => e a + (((m a).size - ℓ a : ℕ) : ℤ)) enc encIntBin :=
    ComputableInPolyTime.intBin_add' he hkZ
  have hbr2 : ComputableInPolyTime
      (fun a => if (m a).size ≤ ℓ a then ⟨m a, e a⟩
        else ⟨m a / 2 ^ ((m a).size - ℓ a), e a + (((m a).size - ℓ a : ℕ) : ℤ)⟩)
      enc encFloatNum := by
    have h1 : ComputableInPolyTime (fun a => FloatNum.mk (m a) (e a)) enc encFloatNum := by fun_prop
    have h2 : ComputableInPolyTime
        (fun a => FloatNum.mk (m a / 2 ^ ((m a).size - ℓ a))
          (e a + (((m a).size - ℓ a : ℕ) : ℤ))) enc encFloatNum :=
      computableInPolyTime_floatNum_mk hdiv he'
    simpa only [decide_eq_true_eq] using hle.ite h1 h2
  simpa only [decide_eq_true_eq] using hzero.ite (ComputableInPolyTime.const ⟨0, 0⟩) hbr2

@[fun_prop]
theorem computableInPolyTime_fpMul {α : Type} {enc : α ↪ List Bool}
    {ℓ : α → ℕ} {a b : α → FloatNum}
    (hℓ : ComputableInPolyTime ℓ enc encUnary)
    (ha : ComputableInPolyTime a enc encFloatNum)
    (hb : ComputableInPolyTime b enc encFloatNum) :
    ComputableInPolyTime (fun x => fpMul (ℓ x) (a x) (b x)) enc encFloatNum := by
  simp_rw [fpMul_eq]
  have hm : ComputableInPolyTime (fun x => (a x).mantissa * (b x).mantissa) enc encNat :=
    ComputableInPolyTime.binary_mul.comp
      ((computableInPolyTime_floatNum_mantissa ha).prod (computableInPolyTime_floatNum_mantissa hb))
  have he : ComputableInPolyTime (fun x => (a x).exp + (b x).exp) enc encIntBin :=
    ComputableInPolyTime.intBin_add' (computableInPolyTime_floatNum_exp ha)
      (computableInPolyTime_floatNum_exp hb)
  exact computableInPolyTime_fpNorm hℓ hm he

@[fun_prop]
theorem computableInPolyTime_fpAdd {α : Type} {enc : α ↪ List Bool}
    {ℓ : α → ℕ} {a b : α → FloatNum}
    (hℓ : ComputableInPolyTime ℓ enc encUnary)
    (ha : ComputableInPolyTime a enc encFloatNum)
    (hb : ComputableInPolyTime b enc encFloatNum) :
    ComputableInPolyTime (fun x => fpAdd (ℓ x) (a x) (b x)) enc encFloatNum := by
  have heq : (fun x => fpAdd (ℓ x) (a x) (b x)) =
      fun x =>
        if (a x).mantissa = 0 then fpNorm (ℓ x) (b x).mantissa (b x).exp
        else if (b x).mantissa = 0 then fpNorm (ℓ x) (a x).mantissa (a x).exp
        else
          let big := if (b x).exp ≤ (a x).exp then a x else b x
          let small := if (b x).exp ≤ (a x).exp then b x else a x
          let d := (big.exp - small.exp).toNat
          if d ≤ 2 * ℓ x then
            fpNorm (ℓ x) (big.mantissa * 2 ^ toUnaryCapped d (2 * ℓ x) + small.mantissa) small.exp
          else
            fpNorm (ℓ x) big.mantissa big.exp := by
    funext x
    rw [fpAdd_eq]
    by_cases ha0 : (a x).mantissa = 0
    · simp [ha0]
    · by_cases hb0 : (b x).mantissa = 0
      · simp [ha0, hb0]
      · simp only [ha0, hb0, ↓reduceIte]
        by_cases hle : (b x).exp ≤ (a x).exp
        · simp only [hle, ↓reduceIte]
          split_ifs with h3
          · rw [toUnaryCapped_eq_min, Nat.min_eq_left h3]
          · rfl
        · simp only [hle, ↓reduceIte]
          split_ifs with h3
          · rw [toUnaryCapped_eq_min, Nat.min_eq_left h3]
          · rfl
  rw [heq]
  have hbig : ComputableInPolyTime
      (fun x => if (b x).exp ≤ (a x).exp then a x else b x) enc encFloatNum := by
    have hle : ComputableInPolyTime (fun x => decide ((b x).exp ≤ (a x).exp)) enc encBool :=
      ComputableInPolyTime.intBin_le' (computableInPolyTime_floatNum_exp hb)
        (computableInPolyTime_floatNum_exp ha)
    simpa only [decide_eq_true_eq] using hle.ite ha hb
  have hsmall : ComputableInPolyTime
      (fun x => if (b x).exp ≤ (a x).exp then b x else a x) enc encFloatNum := by
    have hle : ComputableInPolyTime (fun x => decide ((b x).exp ≤ (a x).exp)) enc encBool :=
      ComputableInPolyTime.intBin_le' (computableInPolyTime_floatNum_exp hb)
        (computableInPolyTime_floatNum_exp ha)
    simpa only [decide_eq_true_eq] using hle.ite hb ha
  have hd : ComputableInPolyTime
      (fun x => ((if (b x).exp ≤ (a x).exp then a x else b x).exp -
        (if (b x).exp ≤ (a x).exp then b x else a x).exp).toNat) enc encNat :=
    ComputableInPolyTime.intBin_toNat.comp
      (ComputableInPolyTime.intBin_sub' (computableInPolyTime_floatNum_exp hbig)
        (computableInPolyTime_floatNum_exp hsmall))
  have h2ℓU : ComputableInPolyTime (fun x => 2 * ℓ x) enc encUnary := by fun_prop
  have h2ℓB : ComputableInPolyTime (fun x => 2 * ℓ x) enc encNat :=
    ComputableInPolyTime.unary_to_binary.comp h2ℓU
  have hdle : ComputableInPolyTime
      (fun x => decide (((if (b x).exp ≤ (a x).exp then a x else b x).exp -
        (if (b x).exp ≤ (a x).exp then b x else a x).exp).toNat ≤ 2 * ℓ x)) enc encBool := by
    have hlt : ComputableInPolyTime
        (fun x => decide (2 * ℓ x < ((if (b x).exp ≤ (a x).exp then a x else b x).exp -
          (if (b x).exp ≤ (a x).exp then b x else a x).exp).toNat)) enc encBool :=
      ComputableInPolyTime.binary_lt' h2ℓB hd
    have hnot : ComputableInPolyTime
        (fun x => !decide (2 * ℓ x < ((if (b x).exp ≤ (a x).exp then a x else b x).exp -
          (if (b x).exp ≤ (a x).exp then b x else a x).exp).toNat)) enc encBool := by fun_prop
    have heq_fn : (fun x => decide (((if (b x).exp ≤ (a x).exp then a x else b x).exp -
          (if (b x).exp ≤ (a x).exp then b x else a x).exp).toNat ≤ 2 * ℓ x)) =
        (fun x => !decide (2 * ℓ x < ((if (b x).exp ≤ (a x).exp then a x else b x).exp -
          (if (b x).exp ≤ (a x).exp then b x else a x).exp).toNat)) := by
      funext x
      by_cases h : 2 * ℓ x < ((if (b x).exp ≤ (a x).exp then a x else b x).exp -
          (if (b x).exp ≤ (a x).exp then b x else a x).exp).toNat
      · simp [h, Nat.not_le.mpr h]
      · simp [h, Nat.le_of_not_lt h]
    exact heq_fn ▸ hnot
  have hcap : ComputableInPolyTime
      (fun x => toUnaryCapped ((if (b x).exp ≤ (a x).exp then a x else b x).exp -
        (if (b x).exp ≤ (a x).exp then b x else a x).exp).toNat (2 * ℓ x)) enc encUnary :=
    computableInPolyTime_toUnaryCapped hd h2ℓU
  have hpow : ComputableInPolyTime
      (fun x => 2 ^ toUnaryCapped ((if (b x).exp ≤ (a x).exp then a x else b x).exp -
        (if (b x).exp ≤ (a x).exp then b x else a x).exp).toNat (2 * ℓ x)) enc encNat :=
    ComputableInPolyTime.binary_two_pow.comp hcap
  have hsumM : ComputableInPolyTime
      (fun x => (if (b x).exp ≤ (a x).exp then a x else b x).mantissa *
          2 ^ toUnaryCapped ((if (b x).exp ≤ (a x).exp then a x else b x).exp -
            (if (b x).exp ≤ (a x).exp then b x else a x).exp).toNat (2 * ℓ x) +
        (if (b x).exp ≤ (a x).exp then b x else a x).mantissa) enc encNat :=
    ComputableInPolyTime.binary_add'
      (ComputableInPolyTime.binary_mul.comp
        ((computableInPolyTime_floatNum_mantissa hbig).prod hpow))
      (computableInPolyTime_floatNum_mantissa hsmall)
  have hinner : ComputableInPolyTime
      (fun x =>
        let big := if (b x).exp ≤ (a x).exp then a x else b x
        let small := if (b x).exp ≤ (a x).exp then b x else a x
        let d := (big.exp - small.exp).toNat
        if d ≤ 2 * ℓ x then
          fpNorm (ℓ x) (big.mantissa * 2 ^ toUnaryCapped d (2 * ℓ x) + small.mantissa) small.exp
        else fpNorm (ℓ x) big.mantissa big.exp) enc encFloatNum := by
    simpa only [decide_eq_true_eq] using hdle.ite
      (computableInPolyTime_fpNorm hℓ hsumM (computableInPolyTime_floatNum_exp hsmall))
      (computableInPolyTime_fpNorm hℓ (computableInPolyTime_floatNum_mantissa hbig)
        (computableInPolyTime_floatNum_exp hbig))
  have hb0 : ComputableInPolyTime (fun x => decide ((b x).mantissa = 0)) enc encBool := by fun_prop
  have ha0 : ComputableInPolyTime (fun x => decide ((a x).mantissa = 0)) enc encBool := by fun_prop
  have hmid := hb0.ite
    (computableInPolyTime_fpNorm hℓ (computableInPolyTime_floatNum_mantissa ha)
      (computableInPolyTime_floatNum_exp ha))
    hinner
  simpa only [decide_eq_true_eq] using ha0.ite
    (computableInPolyTime_fpNorm hℓ (computableInPolyTime_floatNum_mantissa hb)
      (computableInPolyTime_floatNum_exp hb))
    hmid

@[fun_prop]
theorem computableInPolyTime_fpDiv {α : Type} {enc : α ↪ List Bool}
    {ℓ : α → ℕ} {a b : α → FloatNum}
    (hℓ : ComputableInPolyTime ℓ enc encUnary)
    (ha : ComputableInPolyTime a enc encFloatNum)
    (hb : ComputableInPolyTime b enc encFloatNum) :
    ComputableInPolyTime (fun x => fpDiv (ℓ x) (a x) (b x)) enc encFloatNum := by
  simp_rw [fpDiv_eq]
  have ha0 : ComputableInPolyTime (fun x => decide ((a x).mantissa = 0)) enc encBool := by fun_prop
  have hb0 : ComputableInPolyTime (fun x => decide ((b x).mantissa = 0)) enc encBool := by fun_prop
  have hor : ComputableInPolyTime (fun x => decide ((a x).mantissa = 0 ∨ (b x).mantissa = 0))
      enc encBool := by
    have h1 : ComputableInPolyTime
        (fun x => decide ((a x).mantissa = 0) || decide ((b x).mantissa = 0)) enc encBool := by
      fun_prop
    convert h1 using 1
  have hbsz : ComputableInPolyTime (fun x => (b x).mantissa.size) enc encUnary :=
    ComputableInPolyTime.binary_size.comp (computableInPolyTime_floatNum_mantissa hb)
  have hk : ComputableInPolyTime (fun x => ℓ x + (b x).mantissa.size) enc encUnary := by fun_prop
  have h2k : ComputableInPolyTime (fun x => 2 ^ (ℓ x + (b x).mantissa.size)) enc encNat :=
    ComputableInPolyTime.binary_two_pow.comp hk
  have hq0 : ComputableInPolyTime
      (fun x => ((a x).mantissa * 2 ^ (ℓ x + (b x).mantissa.size)) / (b x).mantissa) enc encNat :=
    ComputableInPolyTime.binary_div'
      (ComputableInPolyTime.binary_mul.comp
        ((computableInPolyTime_floatNum_mantissa ha).prod h2k))
      (computableInPolyTime_floatNum_mantissa hb)
  have hsh : ComputableInPolyTime
      (fun x => (((a x).mantissa * 2 ^ (ℓ x + (b x).mantissa.size)) / (b x).mantissa).size - ℓ x)
      enc encUnary :=
    ComputableInPolyTime.unary_sub' (ComputableInPolyTime.binary_size.comp hq0) hℓ
  have h2sh : ComputableInPolyTime
      (fun x => 2 ^ ((((a x).mantissa * 2 ^ (ℓ x + (b x).mantissa.size)) / (b x).mantissa).size -
        ℓ x)) enc encNat :=
    ComputableInPolyTime.binary_two_pow.comp hsh
  have hm : ComputableInPolyTime
      (fun x => (((a x).mantissa * 2 ^ (ℓ x + (b x).mantissa.size)) / (b x).mantissa) /
        2 ^ ((((a x).mantissa * 2 ^ (ℓ x + (b x).mantissa.size)) / (b x).mantissa).size - ℓ x))
      enc encNat :=
    ComputableInPolyTime.binary_div' hq0 h2sh
  have he : ComputableInPolyTime
      (fun x => (a x).exp - (b x).exp - ((ℓ x + (b x).mantissa.size : ℕ) : ℤ) +
        (((((a x).mantissa * 2 ^ (ℓ x + (b x).mantissa.size)) / (b x).mantissa).size - ℓ x : ℕ) :
          ℤ))
      enc encIntBin :=
    ComputableInPolyTime.intBin_add'
      (ComputableInPolyTime.intBin_sub'
        (ComputableInPolyTime.intBin_sub' (computableInPolyTime_floatNum_exp ha)
          (computableInPolyTime_floatNum_exp hb))
        (ComputableInPolyTime.intBin_natCast_unary.comp hk))
      (ComputableInPolyTime.intBin_natCast_unary.comp hsh)
  simpa only [decide_eq_true_eq] using hor.ite (ComputableInPolyTime.const ⟨0, 0⟩)
    (computableInPolyTime_floatNum_mk hm he)

/-! ### Unconditional exponent bounds and polynomial-time `fpSumList` -/

/-- Unconditional exponent bound for `fpAdd` requiring no `IsPrec` assumptions on inputs. -/
private theorem fpAdd_exp_natAbs_le_gen (ℓ : ℕ) (a b : FloatNum) :
    (fpAdd ℓ a b).exp.natAbs ≤
      max a.exp.natAbs b.exp.natAbs + a.mantissa.size + b.mantissa.size + 2 * ℓ + 1 := by
  rw [fpAdd_eq]
  by_cases ha0 : a.mantissa = 0
  · simp only [ha0, ↓reduceIte]
    have := fpNorm_exp_natAbs_le ℓ b.mantissa b.exp; omega
  · by_cases hb0 : b.mantissa = 0
    · simp only [ha0, hb0, ↓reduceIte]
      have := fpNorm_exp_natAbs_le ℓ a.mantissa a.exp; omega
    · simp only [ha0, hb0, ↓reduceIte]
      have hcore : ∀ (big small : FloatNum),
          (if (big.exp - small.exp).toNat ≤ 2 * ℓ then
            fpNorm ℓ (big.mantissa * 2 ^ (big.exp - small.exp).toNat + small.mantissa) small.exp
          else fpNorm ℓ big.mantissa big.exp).exp.natAbs ≤
            max big.exp.natAbs small.exp.natAbs + big.mantissa.size + small.mantissa.size +
              2 * ℓ + 1 := by
        intro big small
        split_ifs with hd
        · have h1 := fpNorm_exp_natAbs_le ℓ
            (big.mantissa * 2 ^ (big.exp - small.exp).toNat + small.mantissa) small.exp
          have hsz : (big.mantissa * 2 ^ (big.exp - small.exp).toNat + small.mantissa).size ≤
              big.mantissa.size + small.mantissa.size + 2 * ℓ + 1 := by
            have hmul : (big.mantissa * 2 ^ (big.exp - small.exp).toNat).size ≤
                big.mantissa.size + 2 * ℓ := by
              rw [Nat.size_le]
              calc big.mantissa * 2 ^ (big.exp - small.exp).toNat
                  < 2 ^ big.mantissa.size * 2 ^ (big.exp - small.exp).toNat :=
                    Nat.mul_lt_mul_of_pos_right (Nat.lt_size_self _) (Nat.two_pow_pos _)
                _ ≤ 2 ^ big.mantissa.size * 2 ^ (2 * ℓ) :=
                    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) hd)
                _ = 2 ^ (big.mantissa.size + 2 * ℓ) := (pow_add 2 _ _).symm
            have ha := size_add_le (big.mantissa * 2 ^ (big.exp - small.exp).toNat) small.mantissa
            omega
          omega
        · have := fpNorm_exp_natAbs_le ℓ big.mantissa big.exp; omega
      by_cases hle : b.exp ≤ a.exp
      · simpa only [hle, ↓reduceIte] using hcore a b
      · have := hcore b a
        rw [max_comm b.exp.natAbs a.exp.natAbs] at this
        simpa only [hle, ↓reduceIte] using this.trans (by omega)

/-- Unconditional 1-step encoded-length growth bound for `fpAdd`. -/
private theorem fpAdd_encFloatNum_length_le (ℓ : ℕ) (acc x : FloatNum) :
    (encFloatNum (fpAdd ℓ acc x)).length ≤
      (encFloatNum acc).length + (encFloatNum x).length + 4 * ℓ + 8 := by
  rw [length_encFloatNum, length_encFloatNum, length_encFloatNum]
  have hm : (fpAdd ℓ acc x).mantissa.size ≤ ℓ := Nat.size_le.mpr (fpAdd_isPrec ℓ acc x)
  have he : (fpAdd ℓ acc x).exp.natAbs ≤
      max acc.exp.natAbs x.exp.natAbs + (acc.mantissa.size + x.mantissa.size + 2 * ℓ + 1) := by
    have := fpAdd_exp_natAbs_le_gen ℓ acc x; omega
  have h1 := Nat.size_le_size he
  have h2 := size_add_le (max acc.exp.natAbs x.exp.natAbs)
    (acc.mantissa.size + x.mantissa.size + 2 * ℓ + 1)
  have h3 : (max acc.exp.natAbs x.exp.natAbs).size ≤ max acc.exp.natAbs.size x.exp.natAbs.size := by
    by_cases hle : acc.exp.natAbs ≤ x.exp.natAbs
    · rw [max_eq_right hle]; exact le_max_right _ _
    · rw [max_eq_left (by omega)]; exact le_max_left _ _
  have h4 := size_le_self (acc.mantissa.size + x.mantissa.size + 2 * ℓ + 1)
  omega

private theorem fpSumList_eq_foldl_reverse (ℓ : ℕ) (xs : List FloatNum) :
    fpSumList ℓ xs = xs.reverse.foldl (fun acc x => fpAdd ℓ x acc) ⟨0, 0⟩ := by
  induction xs with
  | nil => simp [fpSumList_nil]
  | cons x xs ih =>
    cases xs with
    | nil => simp [fpSumList_singleton, fpAdd_zero_right]
    | cons y ys =>
      rw [List.reverse_cons, List.foldl_append, List.foldl_cons, List.foldl_nil, ← ih]; rfl

@[fun_prop]
theorem computableInPolyTime_fpSumList {α : Type} {enc : α ↪ List Bool}
    {ℓ : α → ℕ} {xs : α → List FloatNum}
    (hℓ : ComputableInPolyTime ℓ enc encUnary)
    (hxs : ComputableInPolyTime xs enc (encList encFloatNum)) :
    ComputableInPolyTime (fun a => fpSumList (ℓ a) (xs a)) enc encFloatNum := by
  have heq : (fun a => fpSumList (ℓ a) (xs a)) =
      fun a => (xs a).reverse.foldl (fun acc x => fpAdd (ℓ a) x acc) ⟨0, 0⟩ :=
    funext fun a => fpSumList_eq_foldl_reverse (ℓ a) (xs a)
  rw [heq]
  have hrev : ComputableInPolyTime (fun a => (xs a).reverse) enc (encList encFloatNum) :=
    (ComputableInPolyTime.listReverse encFloatNum).comp hxs
  refine ComputableInPolyTime.foldlWithInput_of_bounded_growth
    (encA := encFloatNum) (encL := encList encFloatNum) (encB := encFloatNum)
    (list := fun a => (xs a).reverse) (init := fun _ => ⟨0, 0⟩)
    (step := fun a acc x => fpAdd (ℓ a) x acc)
    (ComputableInPolyTime.const (⟨0, 0⟩ : FloatNum))
    ⟨hrev, ?_, inferInstance, inferInstance⟩
    (growth := fun a => (encList encFloatNum (xs a).reverse).length + 4 * ℓ a + 8)
    ⟨?_, ?_⟩
  · exact computableInPolyTime_fpAdd
      (hℓ.comp ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)))
      (ComputableInPolyTime.snd _ _)
      ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _))
  · have h1 : PolyBounded (fun a => (enc a).length)
        (fun a => (encList encFloatNum (xs a).reverse).length) :=
      hrev.polyBounded_length
    have h2 : PolyBounded (fun a => (enc a).length) ℓ := hℓ.polyBounded
    exact (h1.add ((PolyBounded.const 4).mul h2)).add (.const 8)
  · intro a acc x hx
    have hlen := length_enc_le_encList_of_mem encFloatNum hx
    have hstep := fpAdd_encFloatNum_length_le (ℓ a) x acc
    omega

/-! ### List-based floating-point state elimination (`approxReachProbList`) -/

/-- Matrix of `FloatNum` entries represented as a list of rows. -/
abbrev FloatMat := List (List FloatNum)

/-- Encoding of `FloatMat` as a framed list of framed rows of `FloatNum`s. -/
abbrev encFloatMat : FloatMat ↪ List Bool := encList (encList encFloatNum)

/-- Safe entry lookup in a `FloatMat`. -/
@[expose] def matGet (A : FloatMat) (i j : ℕ) : FloatNum :=
  (A.getD i []).getD j ⟨0, 0⟩

theorem matGet_eq (A : FloatMat) (i j : ℕ) :
    matGet A i j = (A.getD i []).getD j ⟨0, 0⟩ := rfl

/-- Functional view `Fin n → Fin n → FloatNum` of a `FloatMat`. -/
@[expose] def matToFin {n : ℕ} (A : FloatMat) : Fin n → Fin n → FloatNum :=
  fun i j => matGet A i.1 j.1

theorem matToFin_apply {n : ℕ} (A : FloatMat) (i j : Fin n) :
    matToFin A i j = matGet A i.1 j.1 := rfl

@[fun_prop]
theorem computableInPolyTime_matGet {α : Type} {enc : α ↪ List Bool}
    {A : α → FloatMat} {i j : α → ℕ}
    (hA : ComputableInPolyTime A enc encFloatMat)
    (hi : ComputableInPolyTime i enc encUnary)
    (hj : ComputableInPolyTime j enc encUnary) :
    ComputableInPolyTime (fun a => matGet (A a) (i a) (j a)) enc encFloatNum := by
  unfold matGet
  exact ComputableInPolyTime.listGetDWithInput
    (ComputableInPolyTime.listGetDWithInput hA hi []) hj ⟨0, 0⟩

/-- One step of list-based backward reachability. -/
@[expose] def fpReachStepList (n : ℕ) (W : FloatMat) (mask : List Bool) : List Bool :=
  (List.range n).map fun v =>
    mask.getD v false ||
      (List.range n).any fun w => decide (0 < (matGet W v w).mantissa) && mask.getD w false

/-- List-based backward reachability mask after `n` steps. -/
@[expose] def fpReachMaskList (n : ℕ) (W : FloatMat) (isT : List Bool) : List Bool :=
  (fpReachStepList n W)^[n] isT

theorem fpReachMaskList_length (n : ℕ) (W : FloatMat) (isT : List Bool) :
    (fpReachMaskList n W isT).length ≤ max n isT.length := by
  unfold fpReachMaskList
  have h : ∀ k, ((fpReachStepList n W)^[k] isT).length ≤ max n isT.length := by
    intro k
    induction k with
    | zero => simp
    | succ k _ =>
      rw [Function.iterate_succ_apply']
      simp [fpReachStepList]
  exact h n

theorem fpReachMaskList_eq {n : ℕ} (W : FloatMat) (T : Finset (Fin n)) (isT : List Bool)
    (hisT : ∀ v : Fin n, isT.getD v.1 false = decide (v ∈ T)) (v : Fin n) :
    (fpReachMaskList n W isT).getD v.1 false = fpReachMask (matToFin W) T v := by
  have hstep : ∀ k (x : Fin n),
      ((fpReachStepList n W)^[k] isT).getD x.1 false =
        fpReachStep (matToFin W) (fun u => decide (u ∈ T)) k x := by
    intro k
    induction k with
    | zero => intro x; exact hisT x
    | succ k ih =>
      intro x
      rw [Function.iterate_succ_apply']
      set prev := (fpReachStepList n W)^[k] isT
      unfold fpReachStepList
      rw [fpReachStep_succ]
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range x.2]
      simp only [Option.map_some, Option.getD_some]
      rw [ih x]
      congr 1
      apply Bool.eq_iff_iff.mpr
      simp only [List.any_eq_true, List.mem_range, List.mem_finRange, true_and,
        Bool.and_eq_true, decide_eq_true_eq]
      constructor
      · rintro ⟨w, hwn, hpos, hmask⟩
        exact ⟨⟨w, hwn⟩, hpos, by rwa [← ih ⟨w, hwn⟩]⟩
      · rintro ⟨w, hpos, hmask⟩
        exact ⟨w.1, w.2, hpos, by rwa [ih w]⟩
  exact hstep n v

@[fun_prop]
theorem computableInPolyTime_fpReachStepList {α : Type} {enc : α ↪ List Bool}
    {n : α → ℕ} {W : α → FloatMat} {mask : α → List Bool}
    (hn : ComputableInPolyTime n enc encUnary)
    (hW : ComputableInPolyTime W enc encFloatMat)
    (hmask : ComputableInPolyTime mask enc (encList encBool)) :
    ComputableInPolyTime (fun a => fpReachStepList (n a) (W a) (mask a)) enc (encList encBool) := by
  unfold fpReachStepList
  refine ComputableInPolyTime.mapWithInput (encA := encUnary) (encB := encBool)
    (ComputableInPolyTime.range.comp hn) ?_
  have h1 : ComputableInPolyTime (fun p : α × ℕ => (mask p.1).getD p.2 false)
      (encPair enc encUnary) encBool :=
    ComputableInPolyTime.listGetDWithInput
      (hmask.comp (ComputableInPolyTime.fst enc encUnary))
      (ComputableInPolyTime.snd enc encUnary) false
  have h2 : ComputableInPolyTime
      (fun p : α × ℕ => (List.range (n p.1)).any fun w =>
        decide (0 < (matGet (W p.1) p.2 w).mantissa) && (mask p.1).getD w false)
      (encPair enc encUnary) encBool := by
    refine ComputableInPolyTime.anyWithInput (encA := encUnary)
      (ComputableInPolyTime.range.comp (hn.comp (ComputableInPolyTime.fst enc encUnary))) ?_
    have hgt : ComputableInPolyTime
        (fun q : (α × ℕ) × ℕ => decide (0 < (matGet (W q.1.1) q.1.2 q.2).mantissa))
        (encPair (encPair enc encUnary) encUnary) encBool := by
      have hm : ComputableInPolyTime (fun q : (α × ℕ) × ℕ => (matGet (W q.1.1) q.1.2 q.2).mantissa)
          (encPair (encPair enc encUnary) encUnary) encNat :=
        computableInPolyTime_floatNum_mantissa (computableInPolyTime_matGet
          (hW.comp ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)))
          ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _))
          (ComputableInPolyTime.snd _ _))
      exact ComputableInPolyTime.binary_lt' (ComputableInPolyTime.const 0) hm
    have hm2 : ComputableInPolyTime (fun q : (α × ℕ) × ℕ => (mask q.1.1).getD q.2 false)
        (encPair (encPair enc encUnary) encUnary) encBool :=
      ComputableInPolyTime.listGetDWithInput
        (hmask.comp ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)))
        (ComputableInPolyTime.snd _ _) false
    fun_prop
  fun_prop

@[fun_prop]
theorem computableInPolyTime_fpReachMaskList {α : Type} {enc : α ↪ List Bool}
    {n : α → ℕ} {W : α → FloatMat} {isT : α → List Bool}
    (hn : ComputableInPolyTime n enc encUnary)
    (hW : ComputableInPolyTime W enc encFloatMat)
    (hisT : ComputableInPolyTime isT enc (encList encBool)) :
    ComputableInPolyTime (fun a => fpReachMaskList (n a) (W a) (isT a)) enc (encList encBool) := by
  unfold fpReachMaskList
  refine (ComputableInPolyTime.iterateWith_spec (encPar := encPair encUnary encFloatMat)
    (encState := encList encBool)
    (par := fun a => (n a, W a)) (count := n) (init := isT)
    (step := fun p mask => fpReachStepList p.1 p.2 mask)
    (hn.prod hW) hn hisT ?_
    (fun a _ mask => mask.length ≤ max (n a) (isT a).length)
    (fun a => le_max_right _ _)
    (fun a _ _ _ _ => by simp [fpReachStepList])
    (size := fun a => 3 * (n a + (isT a).length)) ?_ ?_).1
  · exact computableInPolyTime_fpReachStepList
      ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))
      ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _))
      (ComputableInPolyTime.snd _ _)
  · exact (PolyBounded.const 3).mul (hn.polyBounded.add
      ((ComputableInPolyTime.length_list encBool).comp hisT).polyBounded)
  · intro a _ mask _ hlen
    have h1 := length_encList_le_of_forall encBool (l := mask) (B := 1) (fun b _ => by
      cases b <;> rfl)
    omega

/-- Initial list matrix setting unreachable and target rows to absorbing unit self-loops. -/
@[expose] def fpInitElimList (n : ℕ) (W : FloatMat) (isT isR : List Bool) : FloatMat :=
  (List.range n).map fun v =>
    (List.range n).map fun w =>
      if isR.getD v false && !(isT.getD v false) then matGet W v w
      else if w = v then ⟨1, 0⟩ else ⟨0, 0⟩

/-- One list-based subtraction-free state-elimination step eliminating state `u`. -/
@[expose] def fpElimStepList (ℓ n : ℕ) (A : FloatMat) (u : ℕ) : FloatMat :=
  let den := fpSumList ℓ (((List.range n).filter fun z => decide (z ≠ u)).map fun z => matGet A u z)
  (List.range n).map fun v =>
    (List.range n).map fun w =>
      if v = u then (if w = u then ⟨1, 0⟩ else ⟨0, 0⟩)
      else if w = u then ⟨0, 0⟩
      else fpAdd ℓ (matGet A v w) (fpMul ℓ (matGet A v u) (fpDiv ℓ (matGet A u w) den))

theorem list_map_val_finRange (n : ℕ) : (List.finRange n).map Fin.val = List.range n := by
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  simp

private theorem fpInitElimList_matToFin {n : ℕ} (W : FloatMat) (isT isR : List Bool)
    (v w : Fin n) :
    matToFin (n := n) (fpInitElimList n W isT isR) v w =
      fpInitElim (matToFin W) (fun x => isT.getD x.1 false) (fun x => isR.getD x.1 false) v w := by
  unfold matToFin fpInitElimList
  rw [fpInitElim_apply, fpAbsorbRow_apply]
  unfold matGet
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range v.2,
    List.getElem?_range w.2, Option.map_some, Option.getD_some, Fin.ext_iff]

private theorem fpElimStepList_matToFin {n : ℕ} (ℓ : ℕ) (A : FloatMat) (u v w : Fin n) :
    matToFin (n := n) (fpElimStepList ℓ n A u.1) v w =
      fpElimStep ℓ (matToFin A) u v w := by
  have hden : (((List.range n).filter fun z => decide (z ≠ u.1)).map fun z => matGet A u.1 z) =
      (((List.finRange n).filter fun z => decide (z ≠ u)).map fun z => matGet A u.1 z.1) := by
    have hmap : (List.finRange n).map Fin.val = List.range n := list_map_val_finRange n
    rw [← hmap, List.filter_map, List.map_map]
    congr 1
  unfold matToFin fpElimStepList
  rw [fpElimStep_apply, fpAbsorbRow_apply]
  dsimp only
  rw [hden]
  unfold matGet
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range v.2,
    List.getElem?_range w.2, Option.map_some, Option.getD_some, Fin.ext_iff]

@[fun_prop]
theorem computableInPolyTime_fpInitElimList {α : Type} {enc : α ↪ List Bool}
    {n : α → ℕ} {W : α → FloatMat} {isT isR : α → List Bool}
    (hn : ComputableInPolyTime n enc encUnary)
    (hW : ComputableInPolyTime W enc encFloatMat)
    (hisT : ComputableInPolyTime isT enc (encList encBool))
    (hisR : ComputableInPolyTime isR enc (encList encBool)) :
    ComputableInPolyTime (fun a => fpInitElimList (n a) (W a) (isT a) (isR a)) enc encFloatMat := by
  unfold fpInitElimList
  refine ComputableInPolyTime.mapWithInput (encA := encUnary) (encB := encList encFloatNum)
    (ComputableInPolyTime.range.comp hn) ?_
  refine ComputableInPolyTime.mapWithInput (encA := encUnary) (encB := encFloatNum)
    (ComputableInPolyTime.range.comp (hn.comp (ComputableInPolyTime.fst enc encUnary))) ?_
  have hcond : ComputableInPolyTime
      (fun q : (α × ℕ) × ℕ =>
        (isR q.1.1).getD q.1.2 false && !((isT q.1.1).getD q.1.2 false))
      (encPair (encPair enc encUnary) encUnary) encBool := by
    have hR : ComputableInPolyTime (fun q : (α × ℕ) × ℕ => (isR q.1.1).getD q.1.2 false)
        (encPair (encPair enc encUnary) encUnary) encBool :=
      ComputableInPolyTime.listGetDWithInput
        (hisR.comp ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)))
        ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)) false
    have hT : ComputableInPolyTime (fun q : (α × ℕ) × ℕ => (isT q.1.1).getD q.1.2 false)
        (encPair (encPair enc encUnary) encUnary) encBool :=
      ComputableInPolyTime.listGetDWithInput
        (hisT.comp ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)))
        ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)) false
    fun_prop
  have heq : ComputableInPolyTime (fun q : (α × ℕ) × ℕ => decide (q.2 = q.1.2))
      (encPair (encPair enc encUnary) encUnary) encBool := by fun_prop
  have hget : ComputableInPolyTime (fun q : (α × ℕ) × ℕ => matGet (W q.1.1) q.1.2 q.2)
      (encPair (encPair enc encUnary) encUnary) encFloatNum :=
    computableInPolyTime_matGet
      (hW.comp ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)))
      ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _))
      (ComputableInPolyTime.snd _ _)
  have hbr2 : ComputableInPolyTime
      (fun q : (α × ℕ) × ℕ => if decide (q.2 = q.1.2) then (⟨1, 0⟩ : FloatNum) else ⟨0, 0⟩)
      (encPair (encPair enc encUnary) encUnary) encFloatNum :=
    heq.ite (ComputableInPolyTime.const (⟨1, 0⟩ : FloatNum))
      (ComputableInPolyTime.const (⟨0, 0⟩ : FloatNum))
  simpa only [decide_eq_true_eq] using hcond.ite hget hbr2

@[fun_prop]
theorem computableInPolyTime_fpElimStepList {α : Type} {enc : α ↪ List Bool}
    {ℓ n u : α → ℕ} {A : α → FloatMat}
    (hℓ : ComputableInPolyTime ℓ enc encUnary)
    (hn : ComputableInPolyTime n enc encUnary)
    (hA : ComputableInPolyTime A enc encFloatMat)
    (hu : ComputableInPolyTime u enc encUnary) :
    ComputableInPolyTime (fun a => fpElimStepList (ℓ a) (n a) (A a) (u a)) enc encFloatMat := by
  unfold fpElimStepList
  have hden : ComputableInPolyTime
      (fun a => fpSumList (ℓ a)
        (((List.range (n a)).filter fun z => decide (z ≠ u a)).map fun z => matGet (A a) (u a) z))
      enc encFloatNum := by
    refine computableInPolyTime_fpSumList hℓ ?_
    refine ComputableInPolyTime.mapWithInput (encA := encUnary) (encB := encFloatNum)
      (ComputableInPolyTime.filterWithInput (encA := encUnary)
        (ComputableInPolyTime.range.comp hn) ?_) ?_
    · have heq : ComputableInPolyTime (fun p : α × ℕ => decide (p.2 = u p.1))
          (encPair enc encUnary) encBool := by fun_prop
      have hne : ComputableInPolyTime (fun p : α × ℕ => !decide (p.2 = u p.1))
          (encPair enc encUnary) encBool := by fun_prop
      convert hne using 1
    · exact computableInPolyTime_matGet
        (hA.comp (ComputableInPolyTime.fst enc encUnary))
        (hu.comp (ComputableInPolyTime.fst enc encUnary))
        (ComputableInPolyTime.snd enc encUnary)
  refine ComputableInPolyTime.mapWithInput (encA := encUnary) (encB := encList encFloatNum)
    (ComputableInPolyTime.range.comp hn) ?_
  refine ComputableInPolyTime.mapWithInput (encA := encUnary) (encB := encFloatNum)
    (ComputableInPolyTime.range.comp (hn.comp (ComputableInPolyTime.fst enc encUnary))) ?_
  have hvu : ComputableInPolyTime (fun q : (α × ℕ) × ℕ => decide (q.1.2 = u q.1.1))
      (encPair (encPair enc encUnary) encUnary) encBool := by fun_prop
  have hwu : ComputableInPolyTime (fun q : (α × ℕ) × ℕ => decide (q.2 = u q.1.1))
      (encPair (encPair enc encUnary) encUnary) encBool := by fun_prop
  have hA1 : ComputableInPolyTime (fun q : (α × ℕ) × ℕ => A q.1.1)
      (encPair (encPair enc encUnary) encUnary) encFloatMat :=
    hA.comp ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))
  have hℓ1 : ComputableInPolyTime (fun q : (α × ℕ) × ℕ => ℓ q.1.1)
      (encPair (encPair enc encUnary) encUnary) encUnary :=
    hℓ.comp ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))
  have hu1 : ComputableInPolyTime (fun q : (α × ℕ) × ℕ => u q.1.1)
      (encPair (encPair enc encUnary) encUnary) encUnary :=
    hu.comp ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))
  have hv1 : ComputableInPolyTime (fun q : (α × ℕ) × ℕ => q.1.2)
      (encPair (encPair enc encUnary) encUnary) encUnary :=
    (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
  have hw1 : ComputableInPolyTime (fun q : (α × ℕ) × ℕ => q.2)
      (encPair (encPair enc encUnary) encUnary) encUnary :=
    ComputableInPolyTime.snd _ _
  have hden1 : ComputableInPolyTime
      (fun q : (α × ℕ) × ℕ => fpSumList (ℓ q.1.1)
        (((List.range (n q.1.1)).filter fun z => decide (z ≠ u q.1.1)).map fun z =>
          matGet (A q.1.1) (u q.1.1) z))
      (encPair (encPair enc encUnary) encUnary) encFloatNum :=
    hden.comp ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))
  have hAvw := computableInPolyTime_matGet hA1 hv1 hw1
  have hAvu := computableInPolyTime_matGet hA1 hv1 hu1
  have hAuw := computableInPolyTime_matGet hA1 hu1 hw1
  have hbr3 := computableInPolyTime_fpAdd hℓ1 hAvw
    (computableInPolyTime_fpMul hℓ1 hAvu (computableInPolyTime_fpDiv hℓ1 hAuw hden1))
  have hbr2 := hwu.ite (ComputableInPolyTime.const (⟨0, 0⟩ : FloatNum)) hbr3
  have hbr1 : ComputableInPolyTime
      (fun q : (α × ℕ) × ℕ => if decide (q.2 = u q.1.1) then (⟨1, 0⟩ : FloatNum) else ⟨0, 0⟩)
      (encPair (encPair enc encUnary) encUnary) encFloatNum :=
    hwu.ite (ComputableInPolyTime.const (⟨1, 0⟩ : FloatNum))
      (ComputableInPolyTime.const (⟨0, 0⟩ : FloatNum))
  simpa only [decide_eq_true_eq] using hvu.ite hbr1 hbr2

/-- Single indexed elimination loop step over `idx = 0, ..., n - 1`. -/
@[expose] def fpElimLoopStep (ℓ n v : ℕ) (isT isR : List Bool) (s : ℕ × FloatMat) :
    ℕ × FloatMat :=
  let idx := s.1
  let A := s.2
  (idx + 1,
    if isR.getD idx false && !(isT.getD idx false) && decide (idx ≠ v) then
      fpElimStepList ℓ n A idx
    else A)

/-- List-based executable floating-point reachability approximation (`FM13 Theorem 4`). -/
@[expose] def approxReachProbList (ℓ n : ℕ) (W : FloatMat) (isT : List Bool) (v : ℕ) : FloatNum :=
  let isR := fpReachMaskList n W isT
  if isT.getD v false then ⟨1, 0⟩
  else if !(isR.getD v false) then ⟨0, 0⟩
  else
    let A0 := fpInitElimList n W isT isR
    let Af := ((fpElimLoopStep ℓ n v isT isR)^[n] (0, A0)).2
    let num := fpSumList ℓ (((List.range n).filter fun t => isT.getD t false).map fun t =>
      matGet Af v t)
    let den := fpSumList ℓ (((List.range n).filter fun w => decide (w ≠ v)).map fun w =>
      matGet Af v w)
    fpDiv ℓ num den

/-- Exact agreement of `approxReachProbList` with `StateElimination.approxReachProb`. -/
theorem approxReachProbList_eq {n : ℕ} (ℓ : ℕ) (W : FloatMat) (T : Finset (Fin n))
    (isT : List Bool) (hisT : ∀ x : Fin n, isT.getD x.1 false = decide (x ∈ T)) (v : Fin n) :
    approxReachProbList ℓ n W isT v.1 = approxReachProb ℓ (matToFin W) T v := by
  unfold approxReachProbList
  rw [approxReachProb_eq]
  have hisR : ∀ x : Fin n, (fpReachMaskList n W isT).getD x.1 false =
    fpReachMask (matToFin W) T x :=
    fun x => fpReachMaskList_eq W T isT hisT x
  simp only [hisT v, hisR v]
  split_ifs with h1 h2
  · rfl
  · rfl
  · set isR := fpReachMaskList n W isT
    set A0L := fpInitElimList n W isT isR
    set A0F := fpInitElim (matToFin W) (fun x => decide (x ∈ T)) (fpReachMask (matToFin W) T)
    have hloop : ∀ k (hk : k ≤ n),
        ((fpElimLoopStep ℓ n v.1 isT isR)^[k] (0, A0L)).1 = k ∧
        matToFin (n := n) ((fpElimLoopStep ℓ n v.1 isT isR)^[k] (0, A0L)).2 =
          (((List.finRange n).take k).filter fun u =>
            fpReachMask (matToFin W) T u && !decide (u ∈ T) && decide (u ≠ v)).foldl
            (fpElimStep ℓ) A0F := by
      intro k hk
      induction k with
      | zero =>
        refine ⟨rfl, ?_⟩
        funext x y
        simp only [Function.iterate_zero_apply, List.take_zero, List.filter_nil, List.foldl_nil]
        rw [fpInitElimList_matToFin]
        simp only [A0F, fpInitElim_apply, hisT x, hisR x]
      | succ k ih =>
        have hk' : k < n := by omega
        obtain ⟨hidx, hmat⟩ := ih (by omega)
        rw [Function.iterate_succ_apply']
        set sPrev := (fpElimLoopStep ℓ n v.1 isT isR)^[k] (0, A0L)
        unfold fpElimLoopStep
        dsimp only
        rw [hidx]
        refine ⟨rfl, ?_⟩
        have htake : (List.finRange n).take (k + 1) =
            (List.finRange n).take k ++ [⟨k, hk'⟩] := by
          rw [List.take_succ_eq_append_getElem (by simp [hk'])]
          simp
        rw [htake, List.filter_append, List.filter_cons, List.filter_nil, List.foldl_append]
        have hcond : (isR.getD k false && !(isT.getD k false) && decide (k ≠ v.1)) =
            (fpReachMask (matToFin W) T ⟨k, hk'⟩ && !decide ((⟨k, hk'⟩ : Fin n) ∈ T) &&
              decide ((⟨k, hk'⟩ : Fin n) ≠ v)) := by
          have hR := hisR ⟨k, hk'⟩
          have hT := hisT ⟨k, hk'⟩
          simp only [hR, hT, ne_eq, Fin.ext_iff]
        rw [hcond]
        split_ifs with hc
        · simp only [List.foldl_cons, List.foldl_nil]
          funext x y
          rw [fpElimStepList_matToFin (u := ⟨k, hk'⟩), hmat]
        · simp only [List.foldl_nil]
          exact hmat
    have hfinal := (hloop n le_rfl).2
    rw [List.take_of_length_le (by simp)] at hfinal
    set AfL := ((fpElimLoopStep ℓ n v.1 isT isR)^[n] (0, A0L)).2
    set AfF := ((List.finRange n).filter fun u =>
      fpReachMask (matToFin W) T u && !decide (u ∈ T) && decide (u ≠ v)).foldl (fpElimStep ℓ) A0F
    have hnum_list :
        (((List.range n).filter fun t => isT.getD t false).map fun t => matGet AfL v.1 t) =
        (((List.finRange n).filter fun t => decide (t ∈ T)).map fun t => AfF v t) := by
      have hmap : (List.finRange n).map Fin.val = List.range n := list_map_val_finRange n
      rw [← hmap, List.filter_map, List.map_map]
      have hf : (fun t : Fin n => isT.getD t.1 false) = fun t : Fin n => decide (t ∈ T) :=
        funext hisT
      rw [show (fun x => isT.getD x false) ∘ Fin.val = fun t : Fin n => decide (t ∈ T) from hf]
      congr 1; funext t
      exact congrFun (congrFun hfinal v) t
    have hden_list :
        (((List.range n).filter fun w => decide (w ≠ v.1)).map fun w => matGet AfL v.1 w) =
        (((List.finRange n).filter fun w => decide (w ≠ v)).map fun w => AfF v w) := by
      have hmap : (List.finRange n).map Fin.val = List.range n := list_map_val_finRange n
      rw [← hmap, List.filter_map, List.map_map]
      have hf : ((fun x => decide (x ≠ v.1)) ∘ Fin.val) = fun w : Fin n => decide (w ≠ v) := by
        funext w; simp [Fin.ext_iff]
      rw [hf]
      congr 1; funext w
      exact congrFun (congrFun hfinal v) w
    rw [hnum_list, hden_list]

/-! ### Polynomial-time proof for `approxReachProbList` (FM13 Theorem 4) -/

private theorem fpSumList_exp_natAbs_le_gen {ℓ M E : ℕ} (l : List FloatNum) (hℓM : ℓ ≤ M)
    (hm : ∀ x ∈ l, x.mantissa.size ≤ M) (he : ∀ x ∈ l, x.exp.natAbs ≤ E) :
    (fpSumList ℓ l).exp.natAbs ≤ E + l.length * (4 * M + 1) := by
  induction l with
  | nil => simp [fpSumList_nil]
  | cons x xs ih =>
    have hxM := hm x (List.mem_cons_self ..)
    have hxE := he x (List.mem_cons_self ..)
    cases xs with
    | nil =>
      simp only [fpSumList_singleton, List.length_singleton, Nat.one_mul]
      have h1 := fpNorm_exp_natAbs_le ℓ x.mantissa x.exp
      omega
    | cons y ys =>
      have hih := ih (fun z hz => hm z (List.mem_cons_of_mem _ hz))
        (fun z hz => he z (List.mem_cons_of_mem _ hz))
      have htail_m : (fpSumList ℓ (y :: ys)).mantissa.size ≤ M :=
        (Nat.size_le.mpr (fpSumList_isPrec ℓ _)).trans hℓM
      have hadd := fpAdd_exp_natAbs_le_gen ℓ x (fpSumList ℓ (y :: ys))
      simp only [fpSumList_cons_cons, List.length_cons, Nat.add_mul, Nat.one_mul] at hih ⊢
      omega

private theorem fpMul_exp_natAbs_le_gen {ℓ M : ℕ} {a b : FloatNum}
    (ha : a.mantissa.size ≤ M) (hb : b.mantissa.size ≤ M) :
    (fpMul ℓ a b).exp.natAbs ≤ a.exp.natAbs + b.exp.natAbs + 2 * M := by
  have hmul : (a.mantissa * b.mantissa).size ≤ 2 * M := by
    rw [Nat.size_le]
    calc a.mantissa * b.mantissa < 2 ^ a.mantissa.size * 2 ^ b.mantissa.size :=
          Nat.mul_lt_mul'' (Nat.lt_size_self _) (Nat.lt_size_self _)
      _ ≤ 2 ^ M * 2 ^ M := Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) ha)
          (Nat.pow_le_pow_right (by omega) hb)
      _ = 2 ^ (2 * M) := by rw [← pow_add]; congr 1; omega
  have h1 := fpNorm_exp_natAbs_le ℓ (a.mantissa * b.mantissa) (a.exp + b.exp)
  have h2 := Int.natAbs_add_le a.exp b.exp
  rw [fpMul_eq]; omega

private theorem fpDiv_exp_natAbs_le_gen {ℓ M : ℕ} {a b : FloatNum} (hℓM : ℓ ≤ M)
    (ha : a.mantissa.size ≤ M) (hb : b.mantissa.size ≤ M) :
    (fpDiv ℓ a b).exp.natAbs ≤ a.exp.natAbs + b.exp.natAbs + 4 * M := by
  rw [fpDiv_eq]
  split_ifs with h0
  · simp
  · dsimp only
    set k := ℓ + b.mantissa.size
    set q0 := (a.mantissa * 2 ^ k) / b.mantissa
    have hq0_sz : q0.size ≤ M + k := by
      rw [Nat.size_le]
      have hdiv : q0 ≤ a.mantissa * 2 ^ k := Nat.div_le_self _ _
      calc q0 ≤ a.mantissa * 2 ^ k := hdiv
        _ < 2 ^ a.mantissa.size * 2 ^ k :=
            Nat.mul_lt_mul_of_pos_right (Nat.lt_size_self _) (Nat.two_pow_pos k)
        _ ≤ 2 ^ M * 2 ^ k :=
            Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) ha)
        _ = 2 ^ (M + k) := (pow_add 2 M k).symm
    have hsh : q0.size - ℓ ≤ 2 * M := by omega
    have hk : k ≤ 2 * M := by omega
    omega

private theorem matGet_mem_or_zero {A : FloatMat} {i j : ℕ} :
    (∃ r ∈ A, matGet A i j ∈ r) ∨ matGet A i j = ⟨0, 0⟩ := by
  unfold matGet
  by_cases hi : i < A.length
  · have hrow : A.getD i [] = A[i] := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; rfl
    rw [hrow]
    by_cases hj : j < A[i].length
    · left
      refine ⟨A[i], List.getElem_mem hi, ?_⟩
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
      exact List.getElem_mem hj
    · right
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl
  · right
    have hrow : A.getD i [] = [] := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl
    rw [hrow]; rfl

private theorem fpElimStepList_bounds {ℓ n M E : ℕ} {A : FloatMat} (hℓM : ℓ ≤ M) (hM1 : 1 ≤ M)
    (hm : ∀ r ∈ A, ∀ x ∈ r, x.mantissa.size ≤ M)
    (he : ∀ r ∈ A, ∀ x ∈ r, x.exp.natAbs ≤ E) (u : ℕ) :
    (fpElimStepList ℓ n A u).length = n ∧
    (∀ r ∈ fpElimStepList ℓ n A u, r.length = n) ∧
    (∀ r ∈ fpElimStepList ℓ n A u, ∀ x ∈ r,
      x.mantissa.size ≤ M ∧ x.exp.natAbs ≤ 3 * E + (n + 4) * (4 * M + 1)) := by
  have hget_m : ∀ i j, (matGet A i j).mantissa.size ≤ M := fun i j => by
    rcases matGet_mem_or_zero (A := A) (i := i) (j := j) with ⟨r, hr, hx⟩ | h0
    · exact hm r hr _ hx
    · rw [h0]; simp
  have hget_e : ∀ i j, (matGet A i j).exp.natAbs ≤ E := fun i j => by
    rcases matGet_mem_or_zero (A := A) (i := i) (j := j) with ⟨r, hr, hx⟩ | h0
    · exact he r hr _ hx
    · rw [h0]; simp
  refine ⟨by simp [fpElimStepList], fun r hr => ?_, fun r hr x hx => ?_⟩
  · unfold fpElimStepList at hr
    obtain ⟨v, -, rfl⟩ := List.mem_map.mp hr
    simp
  · unfold fpElimStepList at hr
    obtain ⟨v, -, rfl⟩ := List.mem_map.mp hr
    obtain ⟨w, -, rfl⟩ := List.mem_map.mp hx
    set den := fpSumList ℓ (((List.range n).filter fun z => decide (z ≠ u)).map fun z =>
      matGet A u z)
    split_ifs
    · exact ⟨by simp; omega, by simp⟩
    · exact ⟨by simp, by simp⟩
    · exact ⟨by simp, by simp⟩
    · have hden_m : den.mantissa.size ≤ M := (Nat.size_le.mpr (fpSumList_isPrec ℓ _)).trans hℓM
      have hden_len : (((List.range n).filter fun z => decide (z ≠ u)).map fun z =>
          matGet A u z).length ≤ n := by
        rw [List.length_map]
        exact (List.length_filter_le _ _).trans (by simp)
      have hden_e : den.exp.natAbs ≤ E + n * (4 * M + 1) := by
        have h := fpSumList_exp_natAbs_le_gen (E := E)
          (((List.range n).filter fun z => decide (z ≠ u)).map fun z => matGet A u z) hℓM
          (fun y hy => by obtain ⟨z, -, rfl⟩ := List.mem_map.mp hy; exact hget_m u z)
          (fun y hy => by obtain ⟨z, -, rfl⟩ := List.mem_map.mp hy; exact hget_e u z)
        exact h.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hden_len) E)
      have hdiv_m : (fpDiv ℓ (matGet A u w) den).mantissa.size ≤ M :=
        (Nat.size_le.mpr (fpDiv_isPrec ℓ _ _)).trans hℓM
      have hdiv_e : (fpDiv ℓ (matGet A u w) den).exp.natAbs ≤ 2 * E + (n + 1) * (4 * M + 1) := by
        have h := fpDiv_exp_natAbs_le_gen hℓM (hget_m u w) hden_m
        have := hget_e u w
        nlinarith
      have hmul_m : (fpMul ℓ (matGet A v u) (fpDiv ℓ (matGet A u w) den)).mantissa.size ≤ M :=
        (Nat.size_le.mpr (fpMul_isPrec ℓ _ _)).trans hℓM
      have hmul_e : (fpMul ℓ (matGet A v u) (fpDiv ℓ (matGet A u w) den)).exp.natAbs ≤
          3 * E + (n + 2) * (4 * M + 1) := by
        have h := fpMul_exp_natAbs_le_gen (ℓ := ℓ) (hget_m v u) hdiv_m
        have := hget_e v u
        nlinarith
      have hadd_m : (fpAdd ℓ (matGet A v w)
          (fpMul ℓ (matGet A v u) (fpDiv ℓ (matGet A u w) den))).mantissa.size ≤ M :=
        (Nat.size_le.mpr (fpAdd_isPrec ℓ _ _)).trans hℓM
      have hadd_e : (fpAdd ℓ (matGet A v w)
          (fpMul ℓ (matGet A v u) (fpDiv ℓ (matGet A u w) den))).exp.natAbs ≤
          3 * E + (n + 4) * (4 * M + 1) := by
        have h := fpAdd_exp_natAbs_le_gen ℓ (matGet A v w)
          (fpMul ℓ (matGet A v u) (fpDiv ℓ (matGet A u w) den))
        have hmax : max (matGet A v w).exp.natAbs
            (fpMul ℓ (matGet A v u) (fpDiv ℓ (matGet A u w) den)).exp.natAbs ≤
            3 * E + (n + 2) * (4 * M + 1) :=
          max_le ((hget_e v w).trans (by omega)) hmul_e
        have := hget_m v w
        nlinarith
      exact ⟨hadd_m, hadd_e⟩

@[fun_prop]
theorem computableInPolyTime_approxReachProbList {α : Type} {enc : α ↪ List Bool}
    {ℓ n v : α → ℕ} {W : α → FloatMat} {isT : α → List Bool}
    (hℓ : ComputableInPolyTime ℓ enc encUnary)
    (hn : ComputableInPolyTime n enc encUnary)
    (hW : ComputableInPolyTime W enc encFloatMat)
    (hisT : ComputableInPolyTime isT enc (encList encBool))
    (hv : ComputableInPolyTime v enc encUnary) :
    ComputableInPolyTime (fun a => approxReachProbList (ℓ a) (n a) (W a) (isT a) (v a))
      enc encFloatNum := by
  unfold approxReachProbList
  have hisR : ComputableInPolyTime (fun a => fpReachMaskList (n a) (W a) (isT a))
      enc (encList encBool) := computableInPolyTime_fpReachMaskList hn hW hisT
  have hA0 : ComputableInPolyTime
      (fun a => fpInitElimList (n a) (W a) (isT a) (fpReachMaskList (n a) (W a) (isT a)))
      enc encFloatMat := computableInPolyTime_fpInitElimList hn hW hisT hisR
  -- Prove polynomial-time computability of the `n`-step elimination loop via `iterateWith_spec`
  let parEnc := encPair (encPair (encPair (encPair encUnary encUnary) encUnary)
    (encList encBool)) (encList encBool)
  let parFn : α → ((((ℕ × ℕ) × ℕ) × List Bool) × List Bool) :=
    fun a => ((((ℓ a, n a), v a), isT a), fpReachMaskList (n a) (W a) (isT a))
  have hpar : ComputableInPolyTime parFn enc parEnc :=
    (((hℓ.prod hn).prod hv).prod hisT).prod hisR
  have hstep : ComputableInPolyTime
      (fun q : (((((ℕ × ℕ) × ℕ) × List Bool) × List Bool) × (ℕ × FloatMat)) =>
        fpElimLoopStep q.1.1.1.1.1 q.1.1.1.1.2 q.1.1.1.2 q.1.1.2 q.1.2 q.2)
      (encPair parEnc (encPair encUnary encFloatMat)) (encPair encUnary encFloatMat) := by
    unfold fpElimLoopStep
    have hidx : ComputableInPolyTime
        (fun q : (((((ℕ × ℕ) × ℕ) × List Bool) × List Bool) × (ℕ × FloatMat)) => q.2.1)
        (encPair parEnc (encPair encUnary encFloatMat)) encUnary :=
      (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _)
    have hidx1 : ComputableInPolyTime
        (fun q : (((((ℕ × ℕ) × ℕ) × List Bool) × List Bool) × (ℕ × FloatMat)) => q.2.1 + 1)
        (encPair parEnc (encPair encUnary encFloatMat)) encUnary := by fun_prop
    have hA : ComputableInPolyTime
        (fun q : (((((ℕ × ℕ) × ℕ) × List Bool) × List Bool) × (ℕ × FloatMat)) => q.2.2)
        (encPair parEnc (encPair encUnary encFloatMat)) encFloatMat :=
      (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _)
    have hℓ' : ComputableInPolyTime
        (fun q : (((((ℕ × ℕ) × ℕ) × List Bool) × List Bool) × (ℕ × FloatMat)) => q.1.1.1.1.1)
        (encPair parEnc (encPair encUnary encFloatMat)) encUnary := by fun_prop
    have hn' : ComputableInPolyTime
        (fun q : (((((ℕ × ℕ) × ℕ) × List Bool) × List Bool) × (ℕ × FloatMat)) => q.1.1.1.1.2)
        (encPair parEnc (encPair encUnary encFloatMat)) encUnary := by fun_prop
    have hv' : ComputableInPolyTime
        (fun q : (((((ℕ × ℕ) × ℕ) × List Bool) × List Bool) × (ℕ × FloatMat)) => q.1.1.1.2)
        (encPair parEnc (encPair encUnary encFloatMat)) encUnary := by fun_prop
    have hisT' : ComputableInPolyTime
        (fun q : (((((ℕ × ℕ) × ℕ) × List Bool) × List Bool) × (ℕ × FloatMat)) => q.1.1.2)
        (encPair parEnc (encPair encUnary encFloatMat)) (encList encBool) := by fun_prop
    have hisR' : ComputableInPolyTime
        (fun q : (((((ℕ × ℕ) × ℕ) × List Bool) × List Bool) × (ℕ × FloatMat)) => q.1.2)
        (encPair parEnc (encPair encUnary encFloatMat)) (encList encBool) := by fun_prop
    have hcond : ComputableInPolyTime
        (fun q : (((((ℕ × ℕ) × ℕ) × List Bool) × List Bool) × (ℕ × FloatMat)) =>
          q.1.2.getD q.2.1 false && !(q.1.1.2.getD q.2.1 false) && decide (q.2.1 ≠ q.1.1.1.2))
        (encPair parEnc (encPair encUnary encFloatMat)) encBool := by
      have hR := ComputableInPolyTime.listGetDWithInput hisR' hidx false
      have hT := ComputableInPolyTime.listGetDWithInput hisT' hidx false
      have heq : ComputableInPolyTime
          (fun q : (((((ℕ × ℕ) × ℕ) × List Bool) × List Bool) × (ℕ × FloatMat)) =>
            decide (q.2.1 = q.1.1.1.2))
          (encPair parEnc (encPair encUnary encFloatMat)) encBool := by fun_prop
      have hne : ComputableInPolyTime
          (fun q : (((((ℕ × ℕ) × ℕ) × List Bool) × List Bool) × (ℕ × FloatMat)) =>
            !decide (q.2.1 = q.1.1.1.2))
          (encPair parEnc (encPair encUnary encFloatMat)) encBool := by fun_prop
      have hne' : ComputableInPolyTime
          (fun q : (((((ℕ × ℕ) × ℕ) × List Bool) × List Bool) × (ℕ × FloatMat)) =>
            decide (q.2.1 ≠ q.1.1.1.2))
          (encPair parEnc (encPair encUnary encFloatMat)) encBool := by
        convert hne using 1
      fun_prop
    have hmat := hcond.ite (computableInPolyTime_fpElimStepList hℓ' hn' hA hidx) hA
    exact hidx1.prod hmat
  let M : α → ℕ := fun a => max (ℓ a) (encFloatMat (W a)).length + 1
  let C : α → ℕ := fun a => (n a + 4) * (4 * M a + 1)
  let inv : α → ℕ → ℕ × FloatMat → Prop := fun a i s =>
    s.1 = i ∧ s.2.length = n a ∧ (∀ r ∈ s.2, r.length = n a) ∧
    (∀ r ∈ s.2, ∀ x ∈ r,
      x.mantissa.size ≤ M a ∧ x.exp.natAbs ≤ 4 ^ i * (2 ^ M a + C a))
  have hM_poly : PolyBounded (fun a => (enc a).length) M :=
    ((hℓ.polyBounded.add hW.polyBounded_length).mono (fun a => by omega)).add (.const 1)
  have hC_poly : PolyBounded (fun a => (enc a).length) C :=
    (hn.polyBounded.add (.const 4)).mul (((PolyBounded.const 4).mul hM_poly).add (.const 1))
  let B : α → ℕ := fun a => 3 * M a + 2 * n a + C a + 4
  have hB_poly : PolyBounded (fun a => (enc a).length) B :=
    ((((PolyBounded.const 3).mul hM_poly).add ((PolyBounded.const 2).mul hn.polyBounded)).add
      hC_poly).add (.const 4)
  let sz : α → ℕ := fun a =>
    2 * n a + 1 + n a * (2 * (n a * (2 * B a + 1)) + 1)
  have hsz_poly : PolyBounded (fun a => (enc a).length) sz :=
    (((PolyBounded.const 2).mul hn.polyBounded).add (.const 1)).add
      (hn.polyBounded.mul (((PolyBounded.const 2).mul (hn.polyBounded.mul
        (((PolyBounded.const 2).mul hB_poly).add (.const 1)))).add (.const 1)))
  have hloop : ComputableInPolyTime
      (fun a => (fpElimLoopStep (ℓ a) (n a) (v a) (isT a)
        (fpReachMaskList (n a) (W a) (isT a)))^[n a]
        (0, fpInitElimList (n a) (W a) (isT a) (fpReachMaskList (n a) (W a) (isT a))))
      enc (encPair encUnary encFloatMat) := by
    refine (ComputableInPolyTime.iterateWith_spec (encPar := parEnc)
      (encState := encPair encUnary encFloatMat)
      (par := parFn) (count := n)
      (init := fun a => (0, fpInitElimList (n a) (W a) (isT a)
        (fpReachMaskList (n a) (W a) (isT a))))
      (step := fun p s => fpElimLoopStep p.1.1.1.1 p.1.1.1.2 p.1.1.2 p.1.2 p.2 s)
      hpar hn ((ComputableInPolyTime.const 0).prod hA0) hstep inv ?_ ?_ hsz_poly ?_).1
    · intro a
      refine ⟨rfl, by simp [fpInitElimList], fun r hr => ?_, fun r hr x hx => ?_⟩
      · unfold fpInitElimList at hr; obtain ⟨i, -, rfl⟩ := List.mem_map.mp hr; simp
      · unfold fpInitElimList at hr
        obtain ⟨i, -, rfl⟩ := List.mem_map.mp hr
        obtain ⟨j, -, rfl⟩ := List.mem_map.mp hx
        split_ifs
        · rcases matGet_mem_or_zero (A := W a) (i := i) (j := j) with ⟨row, hrow, hmem⟩ | h0
          · have hlen : (encFloatNum (matGet (W a) i j)).length ≤ (encFloatMat (W a)).length :=
              (length_enc_le_encList_of_mem encFloatNum hmem).trans
                (length_enc_le_encList_of_mem (encList encFloatNum) hrow)
            have hfl := length_encFloatNum (matGet (W a) i j)
            have hm_le : (matGet (W a) i j).mantissa.size ≤ M a := by dsimp only [M]; omega
            have he_sz : (matGet (W a) i j).exp.natAbs.size ≤ M a := by dsimp only [M]; omega
            have he_le : (matGet (W a) i j).exp.natAbs ≤ 2 ^ M a :=
              (Nat.lt_size_self _).le.trans (Nat.pow_le_pow_right (by omega) he_sz)
            exact ⟨hm_le, by simp; omega⟩
          · rw [h0]; exact ⟨by simp, by simp⟩
        · exact ⟨by dsimp only [M]; simp, by simp⟩
        · exact ⟨by simp, by simp⟩
    · intro a i s _ ⟨hs1, hs2, hs3, hs4⟩
      dsimp only [parFn, fpElimLoopStep]
      split_ifs
      · have hbd := fpElimStepList_bounds (ℓ := ℓ a) (n := n a) (M := M a)
          (E := 4 ^ i * (2 ^ M a + C a)) (by dsimp only [M]; omega) (by dsimp only [M]; omega)
          (fun r hr x hx => (hs4 r hr x hx).1) (fun r hr x hx => (hs4 r hr x hx).2) s.1
        refine ⟨by omega, hbd.1, hbd.2.1, fun r hr x hx => ?_⟩
        obtain ⟨hxm, hxe⟩ := hbd.2.2 r hr x hx
        have h4i : 1 ≤ 4 ^ i := Nat.one_le_pow i 4 (by omega)
        have hC_le : C a ≤ 4 ^ i * (2 ^ M a + C a) :=
          (Nat.le_add_left _ _).trans (Nat.le_mul_of_pos_left _ h4i)
        have hstep_le : 3 * (4 ^ i * (2 ^ M a + C a)) + C a ≤ 4 ^ (i + 1) * (2 ^ M a + C a) := by
          calc 3 * (4 ^ i * (2 ^ M a + C a)) + C a
              ≤ 3 * (4 ^ i * (2 ^ M a + C a)) + 4 ^ i * (2 ^ M a + C a) :=
                Nat.add_le_add_left hC_le _
            _ = 4 ^ (i + 1) * (2 ^ M a + C a) := by rw [pow_succ']; ring
        exact ⟨hxm, hxe.trans hstep_le⟩
      · refine ⟨by omega, hs2, hs3, fun r hr x hx => ?_⟩
        obtain ⟨hxm, hxe⟩ := hs4 r hr x hx
        have hgrow : 4 ^ i * (2 ^ M a + C a) ≤ 4 ^ (i + 1) * (2 ^ M a + C a) :=
          Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (Nat.le_succ i))
        exact ⟨hxm, hxe.trans hgrow⟩
    · intro a i s hi ⟨hs1, hs2, hs3, hs4⟩
      rw [length_encPair, encUnary_apply, List.length_replicate]
      have hmat_len : (encFloatMat s.2).length ≤ n a * (2 * (n a * (2 * B a + 1)) + 1) := by
        refine (length_encList_le_of_forall (encList encFloatNum) (l := s.2)
          (B := n a * (2 * B a + 1)) (fun r hr => ?_)).trans (by rw [hs2])
        refine (length_encList_le_of_forall encFloatNum (l := r) (B := B a) (fun x hx => ?_)).trans
          (by rw [hs3 r hr])
        obtain ⟨hxm, hxe⟩ := hs4 r hr x hx
        rw [length_encFloatNum]
        have h4i : 4 ^ i ≤ 2 ^ (2 * n a) := by
          calc 4 ^ i = (2 ^ 2) ^ i := rfl
            _ = 2 ^ (2 * i) := (pow_mul 2 2 i).symm
            _ ≤ 2 ^ (2 * n a) := Nat.pow_le_pow_right (by omega) (by omega)
        have hC_lt : C a < 2 ^ C a := Nat.lt_two_pow_self
        have hsum_lt : 2 ^ M a + C a < 2 ^ (M a + C a + 1) := by
          have h1 : 2 ^ M a ≤ 2 ^ (M a + C a) := Nat.pow_le_pow_right (by omega) (by omega)
          have h2 : 2 ^ C a ≤ 2 ^ (M a + C a) := Nat.pow_le_pow_right (by omega) (by omega)
          calc 2 ^ M a + C a < 2 ^ M a + 2 ^ C a := Nat.add_lt_add_left hC_lt _
            _ ≤ 2 ^ (M a + C a) + 2 ^ (M a + C a) := Nat.add_le_add h1 h2
            _ = 2 ^ (M a + C a + 1) := by rw [pow_succ]; ring
        have hxe_lt : x.exp.natAbs < 2 ^ (2 * n a + M a + C a + 1) := by
          calc x.exp.natAbs ≤ 4 ^ i * (2 ^ M a + C a) := hxe
            _ ≤ 2 ^ (2 * n a) * (2 ^ M a + C a) := Nat.mul_le_mul_right _ h4i
            _ < 2 ^ (2 * n a) * 2 ^ (M a + C a + 1) :=
                Nat.mul_lt_mul_of_pos_left hsum_lt (Nat.two_pow_pos _)
            _ = 2 ^ (2 * n a + M a + C a + 1) := by rw [← pow_add]; congr 1; omega
        have hxe_sz : x.exp.natAbs.size ≤ 2 * n a + M a + C a + 1 := Nat.size_le.mpr hxe_lt
        dsimp only [B]; omega
      dsimp only [sz]; omega
  have hAf : ComputableInPolyTime
      (fun a => ((fpElimLoopStep (ℓ a) (n a) (v a) (isT a)
        (fpReachMaskList (n a) (W a) (isT a)))^[n a]
        (0, fpInitElimList (n a) (W a) (isT a) (fpReachMaskList (n a) (W a) (isT a)))).2)
      enc encFloatMat :=
    (ComputableInPolyTime.snd encUnary encFloatMat).comp hloop
  have hnum : ComputableInPolyTime
      (fun a =>
        let Af := ((fpElimLoopStep (ℓ a) (n a) (v a) (isT a)
          (fpReachMaskList (n a) (W a) (isT a)))^[n a]
          (0, fpInitElimList (n a) (W a) (isT a) (fpReachMaskList (n a) (W a) (isT a)))).2
        fpSumList (ℓ a) (((List.range (n a)).filter fun t => (isT a).getD t false).map fun t =>
          matGet Af (v a) t)) enc encFloatNum := by
    refine computableInPolyTime_fpSumList hℓ ?_
    refine ComputableInPolyTime.mapWithInput (encA := encUnary) (encB := encFloatNum)
      (ComputableInPolyTime.filterWithInput (encA := encUnary)
        (ComputableInPolyTime.range.comp hn)
        (ComputableInPolyTime.listGetDWithInput
          (hisT.comp (ComputableInPolyTime.fst enc encUnary))
          (ComputableInPolyTime.snd enc encUnary) false)) ?_
    exact computableInPolyTime_matGet
      (hAf.comp (ComputableInPolyTime.fst enc encUnary))
      (hv.comp (ComputableInPolyTime.fst enc encUnary))
      (ComputableInPolyTime.snd enc encUnary)
  have hden : ComputableInPolyTime
      (fun a =>
        let Af := ((fpElimLoopStep (ℓ a) (n a) (v a) (isT a)
          (fpReachMaskList (n a) (W a) (isT a)))^[n a]
          (0, fpInitElimList (n a) (W a) (isT a) (fpReachMaskList (n a) (W a) (isT a)))).2
        fpSumList (ℓ a) (((List.range (n a)).filter fun w => decide (w ≠ v a)).map fun w =>
          matGet Af (v a) w)) enc encFloatNum := by
    refine computableInPolyTime_fpSumList hℓ ?_
    refine ComputableInPolyTime.mapWithInput (encA := encUnary) (encB := encFloatNum)
      (ComputableInPolyTime.filterWithInput (encA := encUnary)
        (ComputableInPolyTime.range.comp hn) ?_) ?_
    · have heq : ComputableInPolyTime (fun p : α × ℕ => decide (p.2 = v p.1))
          (encPair enc encUnary) encBool := by fun_prop
      have hne : ComputableInPolyTime (fun p : α × ℕ => !decide (p.2 = v p.1))
          (encPair enc encUnary) encBool := by fun_prop
      convert hne using 1
    · exact computableInPolyTime_matGet
        (hAf.comp (ComputableInPolyTime.fst enc encUnary))
        (hv.comp (ComputableInPolyTime.fst enc encUnary))
        (ComputableInPolyTime.snd enc encUnary)
  have hdiv := computableInPolyTime_fpDiv hℓ hnum hden
  have hc1 := ComputableInPolyTime.listGetDWithInput hisT hv false
  have hc2 : ComputableInPolyTime (fun a => !((fpReachMaskList (n a) (W a) (isT a)).getD (v a)
      false)) enc encBool := by
    have hR := ComputableInPolyTime.listGetDWithInput hisR hv false
    fun_prop
  exact hc1.ite (ComputableInPolyTime.const (⟨1, 0⟩ : FloatNum))
    (hc2.ite (ComputableInPolyTime.const (⟨0, 0⟩ : FloatNum)) hdiv)

/-- **Frederiksen–Miltersen [FM13] Theorem 4 (`Result: Approximate reachability value`,
`main.tex:800-809`)**: `approxReachProbList` is polynomial-time computable and for every `n`-state
floating-point Markov chain with `ℓ ≥ 1000 n^2`, outputs `r ∈ ℱ(ℓ)` within `80 n^4 2^{-ℓ}` of the
exact reachability probability. -/
theorem fm13_thm4_polyTime :
    ComputableInPolyTime
      (fun t : ((((ℕ × ℕ) × FloatMat) × List Bool) × ℕ) =>
        approxReachProbList t.1.1.1.1 t.1.1.1.2 t.1.1.2 t.1.2 t.2)
      (encPair (encPair (encPair (encPair encUnary encUnary) encFloatMat) (encList encBool))
        encUnary) encFloatNum ∧
    ∀ {n ℓ : ℕ}, 1000 * n ^ 2 ≤ ℓ →
      ∀ (W : FloatMat) (T : Finset (Fin n)) (isT : List Bool),
        (∀ i j : Fin n, (matToFin W i j).IsPrec ℓ) →
        (∀ i : Fin n, 0 < ∑ j : Fin n, (matToFin W i j).val) →
        (∀ t ∈ T, matOfFloat (matToFin W) t t = 1) →
        (∀ x : Fin n, isT.getD x.1 false = decide (x ∈ T)) →
        ∀ v : Fin n,
          let r := approxReachProbList ℓ n W isT v.1
          r.IsPrec ℓ ∧
          |r.val - reachSetProb (matOfFloat (matToFin W)) T v| ≤
            80 * (n : ℝ) ^ 4 * (2 : ℝ) ^ (-(ℓ : ℤ)) := by
  refine ⟨by fun_prop, fun {n ℓ} hℓ W T isT hprec hrowpos hTabs hisT v => ?_⟩
  dsimp only
  rw [approxReachProbList_eq ℓ W T isT hisT v]
  exact approxReachProb_spec hℓ (matToFin W) hprec hrowpos T hTabs v

end Papers.arxiv_2508_15356

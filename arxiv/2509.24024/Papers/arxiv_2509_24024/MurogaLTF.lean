module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anthony W. Lin, Pablo Barcelo, "The Role of
   Logic and Automata in Understanding Transformers", arXiv:2509.24024,
   https://arxiv.org/abs/2509.24024. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Boolean.Threshold
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Fin

import CslibFrontier.Computability.Circuit.Boolean.AC0
import CslibFrontier.Computability.Circuit.CompositionDepth
import CslibFrontier.Computability.Circuit.Pi
import CslibFrontier.Foundations.Data.BitString.Weight
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Papers.arxiv_2509_24024.MurogaWeights

/-!
# Constant-Depth Threshold Circuits for Real Linear Threshold Functions

Using Muroga's integer-weight theorem (`MurogaWeights.exists_int_weights_of_real_ltf`), this
module proves `exists_threshold_circuit_of_real_ltf`: every real linear threshold function
`θ < ∑ i : Fin m, α i * x_i` on `{0, 1}^m` is computed by a `Threshold` circuit of constant depth
(`≤ 15`) and polynomial size (`≤ 64 * (m + 2)^5 + m + 1`). Expressing the shifted nonnegative
weights in radix `B = m + 2` (at most `K = m + 2` digits), column sums lie in `[0, B^2)`,
reducing `m`-operand addition to 2-operand base-`B` addition with parallel carry lookahead and
lexicographic comparison.
-/

public section

namespace Papers.arxiv_2509_24024

open Cslib Cslib.Circuits Cslib.Circuits.Boolean

/-! ### Constant-depth `Threshold` circuits for real LTFs via radix `B = m + 2` -/

private def thConst (n : ℕ) (b : Bool) : Circuit Threshold.signature n 1 :=
  Unbounded.constCircuit Threshold.ofUnbounded b

private def thNot {n : ℕ} (C : Circuit Threshold.signature n 1) : Circuit Threshold.signature n 1 :=
  Unbounded.notCircuit Threshold.ofUnbounded C

private def thAnd {n k : ℕ} (cs : Fin k → Circuit Threshold.signature n 1) :
    Circuit Threshold.signature n 1 :=
  (Circuit.oneGate (σ := Threshold.signature) (.threshold k k) id).comp (Circuit.pi cs)

private def thOr {n k : ℕ} (cs : Fin k → Circuit Threshold.signature n 1) :
    Circuit Threshold.signature n 1 :=
  (Circuit.oneGate (σ := Threshold.signature) (.threshold k 1) id).comp (Circuit.pi cs)

private theorem eval_thConst (n : ℕ) (b : Bool) (x : BitString n) :
    (thConst n b).eval Threshold.interpretation x 0 = b :=
  Unbounded.eval_constCircuit b x 0

private theorem eval_thNot {n : ℕ} (C : Circuit Threshold.signature n 1) (x : BitString n) :
    (thNot C).eval Threshold.interpretation x 0 = !C.eval Threshold.interpretation x 0 :=
  Unbounded.eval_notCircuit C x 0

private theorem eval_thAnd {n k : ℕ} (cs : Fin k → Circuit Threshold.signature n 1)
    (x : BitString n) :
    (thAnd cs).eval Threshold.interpretation x 0 =
      decide (∀ i : Fin k, (cs i).eval Threshold.interpretation x 0 = true) := by
  simp only [thAnd, Circuit.eval_comp, Circuit.eval_oneGate, Threshold.interpretation_threshold,
    id_eq, Circuit.eval_pi, threshold, BitString.weight_eq_sum_toNat]
  apply decide_eq_decide.mpr
  constructor
  · intro h i
    by_contra hne
    have hfalse : (cs i).eval Threshold.interpretation x 0 = false :=
      Bool.eq_false_iff.mpr hne
    have hlt : (∑ j : Fin k, ((cs j).eval Threshold.interpretation x 0).toNat) < k := by
      calc ∑ j : Fin k, ((cs j).eval Threshold.interpretation x 0).toNat
          < ∑ _j : Fin k, 1 := by
            refine Finset.sum_lt_sum
              (fun j _ => by cases (cs j).eval Threshold.interpretation x 0 <;> simp)
              ⟨i, Finset.mem_univ i, by simp [hfalse]⟩
        _ = k := by simp
    omega
  · intro hall
    have hsum : (∑ j : Fin k, ((cs j).eval Threshold.interpretation x 0).toNat) = k := by
      simp_rw [hall]; simp
    omega

private theorem eval_thOr {n k : ℕ} (cs : Fin k → Circuit Threshold.signature n 1)
    (x : BitString n) :
    (thOr cs).eval Threshold.interpretation x 0 =
      decide (∃ i : Fin k, (cs i).eval Threshold.interpretation x 0 = true) := by
  simp only [thOr, Circuit.eval_comp, Circuit.eval_oneGate, Threshold.interpretation_threshold,
    id_eq, Circuit.eval_pi, threshold, BitString.weight_eq_sum_toNat]
  apply decide_eq_decide.mpr
  constructor
  · intro h
    by_contra hall
    push Not at hall
    have hsum : (∑ j : Fin k, ((cs j).eval Threshold.interpretation x 0).toNat) = 0 :=
      Finset.sum_eq_zero fun j _ => by
        have hf : (cs j).eval Threshold.interpretation x 0 = false :=
          Bool.eq_false_iff.mpr (hall j)
        simp [hf]
    omega
  · rintro ⟨i, hi⟩
    have hle : ((cs i).eval Threshold.interpretation x 0).toNat ≤
        ∑ j : Fin k, ((cs j).eval Threshold.interpretation x 0).toNat :=
      Finset.single_le_sum (f := fun j : Fin k => ((cs j).eval Threshold.interpretation x 0).toNat)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    simp only [hi, Bool.toNat_true] at hle
    exact hle

private theorem size_thConst (n : ℕ) (b : Bool) : (thConst n b).size = 1 :=
  Unbounded.size_constCircuit (φ := Threshold.ofUnbounded) b

private theorem depth_thConst_le (n : ℕ) (b : Bool) : (thConst n b).depth ≤ 1 :=
  Unbounded.depth_constCircuit_le (φ := Threshold.ofUnbounded) b

private theorem size_thNot {n : ℕ} (C : Circuit Threshold.signature n 1) :
    (thNot C).size = C.size + 1 :=
  Unbounded.size_notCircuit (φ := Threshold.ofUnbounded) C

private theorem depth_thNot_le {n : ℕ} (C : Circuit Threshold.signature n 1) :
    (thNot C).depth ≤ C.depth + 1 :=
  Unbounded.depth_notCircuit_le (φ := Threshold.ofUnbounded) C

private theorem size_thAnd {n k : ℕ} (cs : Fin k → Circuit Threshold.signature n 1) :
    (thAnd cs).size = (∑ i, (cs i).size) + 1 := by
  simp [thAnd, Circuit.size_comp, Circuit.size_pi, Circuit.size_oneGate]

private theorem depth_thAnd_le {n k : ℕ} (cs : Fin k → Circuit Threshold.signature n 1) {D : ℕ}
    (h : ∀ i, (cs i).depth ≤ D) : (thAnd cs).depth ≤ D + 1 := by
  dsimp only [thAnd]
  have h1 := Circuit.depthWith_comp_le (cost := 1)
    (Circuit.oneGate (σ := Threshold.signature) (.threshold k k) id) (Circuit.pi cs)
  simp only [Circuit.depthWith_one, Circuit.depth_oneGate] at h1
  have h2 := Circuit.depth_pi_le cs h
  omega

private theorem size_thOr {n k : ℕ} (cs : Fin k → Circuit Threshold.signature n 1) :
    (thOr cs).size = (∑ i, (cs i).size) + 1 := by
  simp [thOr, Circuit.size_comp, Circuit.size_pi, Circuit.size_oneGate]

private theorem depth_thOr_le {n k : ℕ} (cs : Fin k → Circuit Threshold.signature n 1) {D : ℕ}
    (h : ∀ i, (cs i).depth ≤ D) : (thOr cs).depth ≤ D + 1 := by
  dsimp only [thOr]
  have h1 := Circuit.depthWith_comp_le (cost := 1)
    (Circuit.oneGate (σ := Threshold.signature) (.threshold k 1) id) (Circuit.pi cs)
  simp only [Circuit.depthWith_one, Circuit.depth_oneGate] at h1
  have h2 := Circuit.depth_pi_le cs h
  omega

/-- Small-weight linear threshold gate `∑ i : Fin m, w i * (y i).toNat ≥ thresh` built directly
as ONE `Threshold` gate by duplicating wire `i` `w i` times. -/
private noncomputable def smallWeightGe {m : ℕ} (w : Fin m → ℕ) (thresh : ℕ) :
    Circuit Threshold.signature m 1 :=
  let total := ∑ i : Fin m, w i
  let e : (Σ i : Fin m, Fin (w i)) ≃ Fin total :=
    Fintype.equivFinOfCardEq (by simp [total] : Fintype.card (Σ i : Fin m, Fin (w i)) = total)
  let idxOf : Fin total → Fin m := fun k => (e.symm k).1
  Circuit.oneGate (σ := Threshold.signature) (.threshold total thresh) idxOf

private theorem eval_smallWeightGe {m : ℕ} (w : Fin m → ℕ) (thresh : ℕ) (y : BitString m) :
    (smallWeightGe w thresh).eval Threshold.interpretation y 0 =
      decide (thresh ≤ ∑ i : Fin m, w i * (y i).toNat) := by
  dsimp only [smallWeightGe]
  rw [Circuit.eval_oneGate, Threshold.interpretation_threshold]
  simp only [threshold]
  apply decide_eq_decide.mpr
  let total := ∑ i : Fin m, w i
  let e : (Σ i : Fin m, Fin (w i)) ≃ Fin total :=
    Fintype.equivFinOfCardEq (by simp [total])
  have hwt : BitString.weight (fun k : Fin total => y (e.symm k).1) =
      ∑ i : Fin m, w i * (y i).toNat := by
    have h1 : BitString.weight ((fun p : (Σ i : Fin m, Fin (w i)) => y p.1) ∘ e.symm) =
        BitString.weight (fun p : (Σ i : Fin m, Fin (w i)) => y p.1) :=
      BitString.weight_comp_equiv (fun p : (Σ i : Fin m, Fin (w i)) => y p.1) e.symm
    change BitString.weight ((fun p : (Σ i : Fin m, Fin (w i)) => y p.1) ∘ e.symm) = _
    rw [h1, BitString.weight_eq_sum_toNat, Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun i _ => by simp
  rw [hwt]

private theorem size_smallWeightGe {m : ℕ} (w : Fin m → ℕ) (thresh : ℕ) :
    (smallWeightGe w thresh).size = 1 :=
  Circuit.size_oneGate _ _

private theorem depth_smallWeightGe {m : ℕ} (w : Fin m → ℕ) (thresh : ℕ) :
    (smallWeightGe w thresh).depth = 1 :=
  Circuit.depth_oneGate _ _

/-- Base-`B` digit `j` of a natural number `a`. -/
private def digit (B a j : ℕ) : ℕ := (a / B ^ j) % B

private theorem digit_lt {B : ℕ} (hB : 0 < B) (a j : ℕ) : digit B a j < B :=
  Nat.mod_lt _ hB

private theorem sum_digits_eq {B : ℕ} (hB : 1 < B) (a K : ℕ) (ha : a < B ^ K) :
    ∑ j : Fin K, digit B a j.val * B ^ j.val = a := by
  induction K generalizing a with
  | zero =>
    have ha0 : a = 0 := by simpa using ha
    subst ha0; simp
  | succ K ih =>
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, digit, Nat.div_one]
    have hdiv : a / B < B ^ K := by
      rw [Nat.div_lt_iff_lt_mul (by omega)]
      simpa [pow_succ] using ha
    have hrest : (∑ j : Fin K, (a / B ^ (j.val + 1)) % B * B ^ (j.val + 1)) =
        B * ∑ j : Fin K, digit B (a / B) j.val * B ^ j.val := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [digit, pow_succ', Nat.div_div_eq_div_mul]
      ring
    rw [hrest, ih (a / B) hdiv]
    have := Nat.div_add_mod a B
    omega

/-- Bound `(m + 1) * (m + 1)! < (m + 2)^(m + 2)`. -/
private theorem muroga_bound_lt_pow (m : ℕ) :
    (m + 1) * (m + 1).factorial < (m + 2) ^ (m + 2) := by
  have hfac : ∀ k : ℕ, k.factorial ≤ k ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.factorial_succ, pow_succ']
      exact Nat.mul_le_mul_left (k + 1)
        (ih.trans (Nat.pow_le_pow_left (Nat.le_succ k) k))
  have h1 : (m + 1).factorial ≤ (m + 1) ^ (m + 1) := hfac (m + 1)
  have h2 : (m + 1) * (m + 1) ^ (m + 1) = (m + 1) ^ (m + 2) := (pow_succ' (m + 1) (m + 1)).symm
  have h3 : (m + 1) ^ (m + 2) < (m + 2) ^ (m + 2) :=
    Nat.pow_lt_pow_left (Nat.lt_succ_self (m + 1)) (Nat.succ_ne_zero _)
  calc (m + 1) * (m + 1).factorial
      ≤ (m + 1) * (m + 1) ^ (m + 1) := Nat.mul_le_mul_left _ h1
    _ = (m + 1) ^ (m + 2) := h2
    _ < (m + 2) ^ (m + 2) := h3

/-- Carry into digit `j` when adding two `L`-digit base-`B` numbers `X` and `Y`. -/
private def baseBCarry (B : ℕ) {L : ℕ} (X Y : Fin L → ℕ) (j : ℕ) : ℕ :=
  if ∃ r : Fin L, r.val < j ∧ B ≤ X r + Y r ∧
      ∀ s : Fin L, r.val < s.val → s.val < j → X s + Y s = B - 1 then 1 else 0

/-- Addition of two base-`B` numbers `X, Y` (with digits `< B` for `j < L`): the carry into digit
`j` equals `baseBCarry B X Y j`, and the `j`-th digit of `X + Y` is
`(X j + Y j + baseBCarry B X Y j) % B`. -/
private theorem baseB_add_carry_spec {B L : ℕ} (hB : 2 ≤ B) (X Y : Fin L → ℕ)
    (hX : ∀ j, X j < B) (hY : ∀ j, Y j < B) :
    ∀ k : ℕ, k ≤ L →
      (∑ j : Fin L, if j.val < k then (X j + Y j) * B ^ j.val else 0) =
        (∑ j : Fin L, if j.val < k then
          ((X j + Y j + baseBCarry B X Y j.val) % B) * B ^ j.val else 0) +
          baseBCarry B X Y k * B ^ k := by
  intro k hk
  induction k with
  | zero =>
    have hc0 : baseBCarry B X Y 0 = 0 := by
      dsimp only [baseBCarry]
      rw [ite_eq_right_iff]
      rintro ⟨r, hr, _⟩; omega
    simp [hc0]
  | succ k ih =>
    let fk : Fin L := ⟨k, hk⟩
    have hsplit : ∀ f : Fin L → ℕ,
        (∑ j : Fin L, if j.val < k + 1 then f j else 0) =
          (∑ j : Fin L, if j.val < k then f j else 0) + f fk := by
      intro f
      have h1 : ∀ j : Fin L, (if j.val < k + 1 then f j else 0) =
          (if j.val < k then f j else 0) + (if j = fk then f j else 0) := by
        intro j
        by_cases hj : j = fk
        · subst hj; simp [fk]
        · have hne : j.val ≠ k := fun h => hj (Fin.ext h)
          by_cases hlt : j.val < k
          · have hlt' : j.val < k + 1 := by omega
            simp [hj, hlt, hlt']
          · have hlt' : ¬ j.val < k + 1 := by omega
            simp [hj, hlt, hlt']
      simp only [h1, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [hsplit, hsplit, ih (by omega)]
    have hcarry_step : baseBCarry B X Y (k + 1) = (X fk + Y fk + baseBCarry B X Y k) / B := by
      have hXk := hX fk
      have hYk := hY fk
      have hck_le : baseBCarry B X Y k ≤ 1 := by dsimp only [baseBCarry]; split_ifs <;> omega
      have hiff : (∃ r : Fin L, r.val < k + 1 ∧ B ≤ X r + Y r ∧
            ∀ s : Fin L, r.val < s.val → s.val < k + 1 → X s + Y s = B - 1) ↔
          B ≤ X fk + Y fk + baseBCarry B X Y k := by
        constructor
        · rintro ⟨r, hr, hgen, hprop⟩
          by_cases hrk : r = fk
          · subst hrk; omega
          · have hrlt : r.val < k := by
              have : r.val ≠ k := fun h => hrk (Fin.ext h); omega
            have hfk_prop : X fk + Y fk = B - 1 := hprop fk hrlt (by dsimp [fk]; omega)
            have hck1 : baseBCarry B X Y k = 1 := by
              dsimp only [baseBCarry]
              rw [ite_eq_left_iff]
              intro hnot; exact (hnot ⟨r, hrlt, hgen, fun s h1 h2 => hprop s h1 (by omega)⟩).elim
            omega
        · intro hge
          by_cases hgenk : B ≤ X fk + Y fk
          · refine ⟨fk, by dsimp [fk]; omega, hgenk, fun s h1 h2 => by dsimp [fk] at h1; omega⟩
          · have hck1 : baseBCarry B X Y k = 1 := by omega
            have hpropk : X fk + Y fk = B - 1 := by omega
            have hex : ∃ r : Fin L, r.val < k ∧ B ≤ X r + Y r ∧
                ∀ s : Fin L, r.val < s.val → s.val < k → X s + Y s = B - 1 := by
              by_contra hnot
              have : baseBCarry B X Y k = 0 := by
                dsimp only [baseBCarry]; simp only [hnot, ↓reduceIte]
              omega
            obtain ⟨r, hr, hgen, hprop⟩ := hex
            refine ⟨r, by omega, hgen, fun s h1 h2 => ?_⟩
            by_cases hsk : s = fk
            · subst hsk; exact hpropk
            · have : s.val < k := by
                have : s.val ≠ k := fun h => hsk (Fin.ext h); omega
              exact hprop s h1 this
      dsimp only [baseBCarry]
      by_cases hcond : B ≤ X fk + Y fk + baseBCarry B X Y k
      · rw [ite_eq_left_iff.mpr fun hn => (hn (hiff.mpr hcond)).elim]
        have hlt2B : X fk + Y fk + baseBCarry B X Y k < 2 * B := by omega
        have hdiv : (X fk + Y fk + baseBCarry B X Y k) / B = 1 := by
          apply le_antisymm
          · exact Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul (by linarith))
          · exact Nat.div_pos hcond (by omega)
        exact hdiv.symm
      · rw [ite_eq_right_iff.mpr fun h => (hcond (hiff.mp h)).elim]
        exact (Nat.div_eq_of_lt (not_le.mp hcond)).symm
    have hdivmod := Nat.div_add_mod (X fk + Y fk + baseBCarry B X Y k) B
    have hpow : B ^ (k + 1) = B * B ^ k := pow_succ' B k
    have hfk_val : fk.val = k := rfl
    rw [hfk_val, hcarry_step, hpow]
    have : ((X fk + Y fk + baseBCarry B X Y k) / B) * (B * B ^ k) +
        ((X fk + Y fk + baseBCarry B X Y k) % B) * B ^ k =
        (X fk + Y fk + baseBCarry B X Y k) * B ^ k := by
      calc ((X fk + Y fk + baseBCarry B X Y k) / B) * (B * B ^ k) +
            ((X fk + Y fk + baseBCarry B X Y k) % B) * B ^ k
          = (B * ((X fk + Y fk + baseBCarry B X Y k) / B) +
              (X fk + Y fk + baseBCarry B X Y k) % B) * B ^ k := by ring
        _ = (X fk + Y fk + baseBCarry B X Y k) * B ^ k := by rw [hdivmod]
    linarith

/-- Lexicographic comparison of two `(L + 1)`-digit base-`B` numbers. -/
private theorem baseB_ge_iff_lex {B L : ℕ} (hB : 2 ≤ B) (S T : Fin L → ℕ)
    (hS : ∀ j, S j < B) (hT : ∀ j, T j < B) :
    (∑ j : Fin L, T j * B ^ j.val) ≤ (∑ j : Fin L, S j * B ^ j.val) ↔
      (∀ j : Fin L, S j = T j) ∨
        ∃ j : Fin L, T j < S j ∧ ∀ r : Fin L, j < r → S r = T r := by
  have htail_lt : ∀ (k : ℕ) (A : Fin L → ℕ), (∀ j, A j < B) →
      (∑ j : Fin L, if j.val < k then A j * B ^ j.val else 0) < B ^ k := by
    intro k A hA
    induction k with
    | zero => simp
    | succ k ih =>
      by_cases hkL : k < L
      · let fk : Fin L := ⟨k, hkL⟩
        have hsplit : (∑ j : Fin L, if j.val < k + 1 then A j * B ^ j.val else 0) =
            (∑ j : Fin L, if j.val < k then A j * B ^ j.val else 0) + A fk * B ^ k := by
          have h1 : ∀ j : Fin L, (if j.val < k + 1 then A j * B ^ j.val else 0) =
              (if j.val < k then A j * B ^ j.val else 0) +
                (if j = fk then A j * B ^ j.val else 0) := by
            intro j
            by_cases hj : j = fk
            · subst hj; simp [fk]
            · have hne : j.val ≠ k := fun h => hj (Fin.ext h)
              by_cases hlt : j.val < k
              · simp [hj, hlt, Nat.lt_succ_of_lt hlt]
              · have hlt' : ¬ j.val < k + 1 := by omega
                simp [hj, hlt, hlt']
          simp only [h1, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
          rfl
        rw [hsplit, pow_succ']
        have hAfk : A fk + 1 ≤ B := hA fk
        have hmul : (A fk + 1) * B ^ k ≤ B * B ^ k := Nat.mul_le_mul_right _ hAfk
        linarith
      · have heq : (∑ j : Fin L, if j.val < k + 1 then A j * B ^ j.val else 0) =
            (∑ j : Fin L, if j.val < k then A j * B ^ j.val else 0) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          have hlt : j.val < k := by omega
          simp [hlt, Nat.lt_succ_of_lt hlt]
        rw [heq]
        exact lt_of_lt_of_le ih (Nat.pow_le_pow_right (by omega) (Nat.le_succ k))
  have hgt_of_lex : ∀ (A C : Fin L → ℕ), (∀ j, A j < B) → (∀ j, C j < B) →
      (∃ j : Fin L, C j < A j ∧ ∀ r : Fin L, j < r → A r = C r) →
      (∑ j : Fin L, C j * B ^ j.val) < (∑ j : Fin L, A j * B ^ j.val) := by
    rintro A C hA hC ⟨j0, hj0, hhi⟩
    have hsplit : ∀ F : Fin L → ℕ, (∑ j : Fin L, F j * B ^ j.val) =
        (∑ j : Fin L, if j.val < j0.val then F j * B ^ j.val else 0) +
        F j0 * B ^ j0.val +
        (∑ j : Fin L, if j0 < j then F j * B ^ j.val else 0) := by
      intro F
      have h1 : (∑ j : Fin L, F j * B ^ j.val) =
          (∑ j : Fin L, ((if j.val < j0.val then F j * B ^ j.val else 0) +
            (if j = j0 then F j * B ^ j.val else 0) +
            (if j0 < j then F j * B ^ j.val else 0))) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rcases lt_trichotomy j j0 with hlt | rfl | hgt
        · have h1' : j.val < j0.val := Fin.lt_def.mp hlt
          have hne : j ≠ j0 := ne_of_lt hlt
          have hng : ¬ j0 < j := not_lt.mpr (le_of_lt hlt)
          simp [h1', hne, hng]
        · simp
        · have hnl : ¬ j.val < j0.val := not_lt.mpr (le_of_lt (Fin.lt_def.mp hgt))
          have hne : j ≠ j0 := ne_of_gt hgt
          simp [hnl, hne, hgt]
      rw [h1]
      simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [hsplit C, hsplit A]
    have hhi_sum : (∑ j : Fin L, if j0 < j then C j * B ^ j.val else 0) =
        (∑ j : Fin L, if j0 < j then A j * B ^ j.val else 0) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs with hgt
      · rw [hhi j hgt]
      · rfl
    have hClt := htail_lt j0.val C hC
    have hmul : (C j0 + 1) * B ^ j0.val ≤ A j0 * B ^ j0.val :=
      Nat.mul_le_mul_right _ hj0
    have hexp : (C j0 + 1) * B ^ j0.val = C j0 * B ^ j0.val + B ^ j0.val := by ring
    rw [hhi_sum]
    omega
  constructor
  · intro hle
    by_cases heq : ∀ j : Fin L, S j = T j
    · exact Or.inl heq
    · right
      let diff : Finset (Fin L) := Finset.univ.filter fun j => S j ≠ T j
      have hne : diff.Nonempty := by
        push Not at heq
        obtain ⟨j, hj⟩ := heq
        exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
      let jmax := diff.max' hne
      have hjmax_ne : S jmax ≠ T jmax := (Finset.mem_filter.mp (Finset.max'_mem diff hne)).2
      have hhi : ∀ r : Fin L, jmax < r → S r = T r := by
        intro r hr
        by_contra hne_r
        have hle_r : r ≤ jmax :=
          Finset.le_max' diff r (Finset.mem_filter.mpr ⟨Finset.mem_univ r, hne_r⟩)
        exact not_lt.mpr hle_r hr
      rcases lt_or_gt_of_ne hjmax_ne with hlt | hgt
      · exfalso
        have hlt_sum := hgt_of_lex T S hT hS ⟨jmax, hlt, fun r hr => (hhi r hr).symm⟩
        omega
      · exact ⟨jmax, hgt, hhi⟩
  · rintro (heq | hlex)
    · have : (∑ j : Fin L, T j * B ^ j.val) = ∑ j : Fin L, S j * B ^ j.val :=
        Finset.sum_congr rfl fun j _ => by rw [heq j]
      omega
    · exact le_of_lt (hgt_of_lex S T hS hT hlex)

private noncomputable def pairPredCirc (B L1 : ℕ) (j : Fin L1) (P : Fin B → Fin B → Bool) :
    Circuit Threshold.signature (2 * L1 * B) 1 :=
  let pairs : List (Fin B × Fin B) :=
    (Finset.univ.filter fun p : Fin B × Fin B => P p.1 p.2 = true).toList
  thOr fun idx : Fin pairs.length =>
    let u := pairs[idx].1
    let v := pairs[idx].2
    let xW : Fin (2 * L1 * B) := ⟨j.val * B + u.val, by
      have h1 : (j.val + 1) * B ≤ L1 * B := Nat.mul_le_mul_right B j.isLt
      nlinarith [u.isLt]⟩
    let yW : Fin (2 * L1 * B) := ⟨L1 * B + j.val * B + v.val, by
      have h1 : (j.val + 1) * B ≤ L1 * B := Nat.mul_le_mul_right B j.isLt
      nlinarith [v.isLt]⟩
    thAnd ![Circuit.wiring Threshold.signature (fun _ => xW),
      Circuit.wiring Threshold.signature (fun _ => yW)]

private theorem eval_pairPredCirc {B L1 : ℕ} (z : BitString (2 * L1 * B)) (X Y : Fin L1 → ℕ)
    (hX : ∀ j, X j < B) (hY : ∀ j, Y j < B)
    (hzX : ∀ (j : Fin L1) (u : Fin B),
      z ⟨j.val * B + u.val, by
        have h1 : (j.val + 1) * B ≤ L1 * B := Nat.mul_le_mul_right B j.isLt
        nlinarith [u.isLt]⟩ = decide (X j = u.val))
    (hzY : ∀ (j : Fin L1) (u : Fin B),
      z ⟨L1 * B + j.val * B + u.val, by
        have h1 : (j.val + 1) * B ≤ L1 * B := Nat.mul_le_mul_right B j.isLt
        nlinarith [u.isLt]⟩ = decide (Y j = u.val))
    (j : Fin L1) (P : Fin B → Fin B → Bool) :
    (pairPredCirc B L1 j P).eval Threshold.interpretation z 0 = P ⟨X j, hX j⟩ ⟨Y j, hY j⟩ := by
  dsimp only [pairPredCirc]
  rw [eval_thOr]
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq, eval_thAnd, Fin.forall_fin_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, Circuit.eval_wiring, Function.comp_apply, hzX, hzY]
  constructor
  · rintro ⟨idx, h1, h2⟩
    have hmem := Finset.mem_toList.mp (List.getElem_mem idx.isLt)
    have hP := (Finset.mem_filter.mp hmem).2
    have hu : ⟨X j, hX j⟩ =
        (Finset.univ.filter fun p : Fin B × Fin B => P p.1 p.2 = true).toList[idx].1 :=
      Fin.ext h1
    have hv : ⟨Y j, hY j⟩ =
        (Finset.univ.filter fun p : Fin B × Fin B => P p.1 p.2 = true).toList[idx].2 :=
      Fin.ext h2
    rw [hu, hv]; exact hP
  · intro hP
    let p0 : Fin B × Fin B := (⟨X j, hX j⟩, ⟨Y j, hY j⟩)
    have hp0 : p0 ∈ (Finset.univ.filter fun p : Fin B × Fin B => P p.1 p.2 = true).toList :=
      Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ p0, hP⟩)
    obtain ⟨k, hk, hget⟩ := List.getElem_of_mem hp0
    refine ⟨⟨k, hk⟩, ?_, ?_⟩ <;> simp [hget, p0]

private theorem depth_pairPredCirc_le (B L1 : ℕ) (j : Fin L1) (P : Fin B → Fin B → Bool) :
    (pairPredCirc B L1 j P).depth ≤ 2 :=
  depth_thOr_le _ fun _ => depth_thAnd_le _ fun r => by fin_cases r <;> simp

private theorem size_pairPredCirc_le (B L1 : ℕ) (j : Fin L1) (P : Fin B → Fin B → Bool) :
    (pairPredCirc B L1 j P).size ≤ B * B + 1 := by
  dsimp only [pairPredCirc]
  rw [size_thOr]
  let pairs := (Finset.univ.filter fun p : Fin B × Fin B => P p.1 p.2 = true).toList
  have hlen : pairs.length ≤ B * B := by
    dsimp only [pairs]; rw [Finset.length_toList]
    exact (Finset.card_filter_le _ _).trans (by simp)
  have h1 : ∀ idx : Fin pairs.length,
      (thAnd ![Circuit.wiring Threshold.signature (fun _ =>
          (⟨j.val * B + pairs[idx.val].1.val, by
            have h1 : (j.val + 1) * B ≤ L1 * B := Nat.mul_le_mul_right B j.isLt
            nlinarith [pairs[idx.val].1.isLt]⟩ : Fin (2 * L1 * B))),
        Circuit.wiring Threshold.signature (fun _ =>
          (⟨L1 * B + j.val * B + pairs[idx.val].2.val, by
            have h1 : (j.val + 1) * B ≤ L1 * B := Nat.mul_le_mul_right B j.isLt
            nlinarith [pairs[idx.val].2.isLt]⟩ : Fin (2 * L1 * B)))]).size = 1 :=
    fun _ => by simp [size_thAnd, Fin.sum_univ_two]
  calc (∑ idx : Fin pairs.length,
        (thAnd ![Circuit.wiring Threshold.signature (fun _ =>
            (⟨j.val * B + pairs[idx.val].1.val, by
              have h1 : (j.val + 1) * B ≤ L1 * B := Nat.mul_le_mul_right B j.isLt
              nlinarith [pairs[idx.val].1.isLt]⟩ : Fin (2 * L1 * B))),
          Circuit.wiring Threshold.signature (fun _ =>
            (⟨L1 * B + j.val * B + pairs[idx.val].2.val, by
              have h1 : (j.val + 1) * B ≤ L1 * B := Nat.mul_le_mul_right B j.isLt
              nlinarith [pairs[idx.val].2.isLt]⟩ : Fin (2 * L1 * B)))]).size) + 1
      = (∑ _idx : Fin pairs.length, 1) + 1 := by
        rw [Finset.sum_congr rfl fun idx _ => h1 idx]
    _ = pairs.length + 1 := by simp
    _ ≤ B * B + 1 := by omega

/-- Stage A of base-`B` addition: from `2 * L1 * B` one-hot digit wires of `(X, Y)`, compute
`gen j` (`X j + Y j ≥ B`), `prop j` (`X j + Y j = B - 1`), and `sumMod j u` (`(X j + Y j) % B = u`)
on `(2 + B) * L1` wires in depth `≤ 2`. -/
private theorem exists_baseB_midCirc {B L1 : ℕ} (hB2 : 2 ≤ B) :
    let baseCount := 2 * L1 * B
    let midCount := (2 + B) * L1
    ∃ C : Circuit Threshold.signature baseCount midCount,
      (∀ (z : BitString baseCount) (X Y : Fin L1 → ℕ),
        (∀ j, X j < B) → (∀ j, Y j < B) →
        (∀ (j : Fin L1) (u : Fin B),
          z ⟨j.val * B + u.val, by
            have h1 : (j.val + 1) * B ≤ L1 * B := Nat.mul_le_mul_right B j.isLt
            dsimp only [baseCount]; nlinarith [u.isLt]⟩ = decide (X j = u.val)) →
        (∀ (j : Fin L1) (u : Fin B),
          z ⟨L1 * B + j.val * B + u.val, by
            have h1 : (j.val + 1) * B ≤ L1 * B := Nat.mul_le_mul_right B j.isLt
            dsimp only [baseCount]; nlinarith [u.isLt]⟩ = decide (Y j = u.val)) →
        let out := C.eval Threshold.interpretation z
        (∀ j : Fin L1, out ⟨j.val, by dsimp [midCount]; nlinarith [j.isLt]⟩ =
          decide (B ≤ X j + Y j)) ∧
        (∀ j : Fin L1, out ⟨L1 + j.val, by dsimp [midCount]; nlinarith [j.isLt]⟩ =
          decide (X j + Y j = B - 1)) ∧
        (∀ (j : Fin L1) (u : Fin B),
          out ⟨2 * L1 + j.val * B + u.val, by
            have h1 : (j.val + 1) * B ≤ L1 * B := Nat.mul_le_mul_right B j.isLt
            dsimp [midCount]; nlinarith [u.isLt]⟩ = decide ((X j + Y j) % B = u.val))) ∧
      C.depth ≤ 2 ∧
      C.size ≤ midCount * (B * B + 1) := by
  intro baseCount midCount
  have hB0 : 0 < B := by omega
  have hmc_eq : midCount = 2 * L1 + L1 * B := by dsimp only [midCount]; ring
  let midArr : Fin midCount → Circuit Threshold.signature baseCount 1 := fun idx =>
    if h1 : idx.val < L1 then
      pairPredCirc B L1 ⟨idx.val, h1⟩ fun u v => decide (B ≤ u.val + v.val)
    else if h2 : idx.val < 2 * L1 then
      pairPredCirc B L1 ⟨idx.val - L1, by omega⟩ fun u v => decide (u.val + v.val = B - 1)
    else
      let off := idx.val - 2 * L1
      let j : Fin L1 := ⟨off / B, Nat.div_lt_of_lt_mul (by
        have hlt := idx.isLt
        have hoff : off < L1 * B := by dsimp only [off]; omega
        rwa [Nat.mul_comm B L1])⟩
      let s : Fin B := ⟨off % B, Nat.mod_lt _ hB0⟩
      pairPredCirc B L1 j fun u v => decide ((u.val + v.val) % B = s.val)
  refine ⟨Circuit.pi midArr, ?_, ?_, ?_⟩
  · intro z X Y hX hY hzX hzY
    refine ⟨fun j => ?_, fun j => ?_, fun j u => ?_⟩
    · rw [Circuit.eval_pi]
      simp only [midArr, j.isLt, ↓reduceDIte]
      exact eval_pairPredCirc z X Y hX hY hzX hzY j _
    · rw [Circuit.eval_pi]
      have h1 : ¬ L1 + j.val < L1 := by omega
      have h2 : L1 + j.val < 2 * L1 := by omega
      simp only [midArr, h1, h2, ↓reduceDIte]
      have hsub : (⟨L1 + j.val - L1, by omega⟩ : Fin L1) = j :=
        Fin.ext (Nat.add_sub_cancel_left L1 j.val)
      rw [hsub]
      exact eval_pairPredCirc z X Y hX hY hzX hzY j _
    · rw [Circuit.eval_pi]
      have h1 : ¬ 2 * L1 + j.val * B + u.val < L1 := by omega
      have h2 : ¬ 2 * L1 + j.val * B + u.val < 2 * L1 := by omega
      simp only [midArr, h1, h2, ↓reduceDIte]
      have hoff : 2 * L1 + j.val * B + u.val - 2 * L1 = j.val * B + u.val := by omega
      have hdiv : (2 * L1 + j.val * B + u.val - 2 * L1) / B = j.val := by
        rw [hoff, mul_comm, Nat.mul_add_div hB0, Nat.div_eq_of_lt u.isLt, add_zero]
      have hmod : (2 * L1 + j.val * B + u.val - 2 * L1) % B = u.val := by
        rw [hoff, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt u.isLt]
      have hj_eq : ∀ h, (⟨(2 * L1 + j.val * B + u.val - 2 * L1) / B, h⟩ : Fin L1) = j :=
        fun _ => Fin.ext hdiv
      rw [hj_eq, eval_pairPredCirc z X Y hX hY hzX hzY j _]
      simp [hmod]
  · exact Circuit.depth_pi_le midArr fun idx => by
      dsimp only [midArr]; split_ifs <;> exact depth_pairPredCirc_le B L1 _ _
  · rw [Circuit.size_pi]
    calc ∑ idx : Fin midCount, (midArr idx).size
        ≤ ∑ _idx : Fin midCount, (B * B + 1) := Finset.sum_le_sum fun idx _ => by
          dsimp only [midArr]; split_ifs <;> exact size_pairPredCirc_le B L1 _ _
      _ = midCount * (B * B + 1) := by simp

/-- Stage B of base-`B` addition: pass through the `midCount` wires and append the `L1 + 1` parallel
carry-lookahead wires `baseBCarry B X Y k = 1` in depth `≤ 2`. -/
private theorem exists_baseB_carryCirc {B L1 : ℕ} (_hB2 : 2 ≤ B) :
    let midCount := (2 + B) * L1
    let L := L1 + 1
    ∃ C : Circuit Threshold.signature midCount (midCount + L),
      (∀ (mOut : BitString midCount) (X Y : Fin L1 → ℕ),
        (∀ j : Fin L1, mOut ⟨j.val, by dsimp [midCount]; nlinarith [j.isLt]⟩ =
          decide (B ≤ X j + Y j)) →
        (∀ j : Fin L1, mOut ⟨L1 + j.val, by dsimp [midCount]; nlinarith [j.isLt]⟩ =
          decide (X j + Y j = B - 1)) →
        let out := C.eval Threshold.interpretation mOut
        (∀ i : Fin midCount, out (Fin.castAdd L i) = mOut i) ∧
        (∀ k : Fin L, out (Fin.natAdd midCount k) = decide (baseBCarry B X Y k.val = 1))) ∧
      C.depth ≤ 2 ∧
      C.size ≤ L * (L1 + 1) := by
  intro midCount L
  let gIdx (j : Fin L1) : Fin midCount := ⟨j.val, by dsimp [midCount]; nlinarith [j.isLt]⟩
  let pIdx (j : Fin L1) : Fin midCount := ⟨L1 + j.val, by dsimp [midCount]; nlinarith [j.isLt]⟩
  let mWire (i : Fin midCount) : Circuit Threshold.signature midCount 1 :=
    Circuit.wiring Threshold.signature (fun _ => i)
  let carryC (k : Fin L) : Circuit Threshold.signature midCount 1 :=
    let rs : List (Fin L1) := (Finset.univ.filter fun r : Fin L1 => r.val < k.val).toList
    thOr fun idx : Fin rs.length =>
      let r := rs[idx]
      let ss : List (Fin L1) :=
        (Finset.univ.filter fun s : Fin L1 => r.val < s.val ∧ s.val < k.val).toList
      thAnd (Fin.cons (mWire (gIdx r)) fun idx2 : Fin ss.length => mWire (pIdx ss[idx2]))
  have hdepth_carryC : ∀ k, (carryC k).depth ≤ 2 := fun k =>
    depth_thOr_le _ fun _ => depth_thAnd_le _ fun idx2 =>
      Fin.cases (by simp [mWire]) (fun _ => by simp [mWire]) idx2
  have hsize_carryC : ∀ k, (carryC k).size ≤ L1 + 1 := fun k => by
    dsimp only [carryC]
    rw [size_thOr]
    let rs := (Finset.univ.filter fun r : Fin L1 => r.val < k.val).toList
    have hlen : rs.length ≤ L1 := by
      dsimp only [rs]; rw [Finset.length_toList]
      exact (Finset.card_filter_le _ _).trans (by simp)
    have h1 : ∀ idx : Fin rs.length,
        (thAnd (Fin.cons (mWire (gIdx rs[idx]))
          fun idx2 : Fin (Finset.univ.filter fun s : Fin L1 =>
            rs[idx].val < s.val ∧ s.val < k.val).toList.length =>
          mWire (pIdx (Finset.univ.filter fun s : Fin L1 =>
            rs[idx].val < s.val ∧ s.val < k.val).toList[idx2]))).size = 1 :=
      fun _ => by rw [size_thAnd, Fin.sum_univ_succ]; simp [mWire]
    calc (∑ idx : Fin rs.length,
          (thAnd (Fin.cons (mWire (gIdx rs[idx]))
            fun idx2 : Fin (Finset.univ.filter fun s : Fin L1 =>
              rs[idx].val < s.val ∧ s.val < k.val).toList.length =>
            mWire (pIdx (Finset.univ.filter fun s : Fin L1 =>
              rs[idx].val < s.val ∧ s.val < k.val).toList[idx2]))).size) + 1
        = (∑ _idx : Fin rs.length, 1) + 1 := by
          congr 1; exact Finset.sum_congr rfl fun idx _ => h1 idx
      _ = rs.length + 1 := by simp
      _ ≤ L1 + 1 := by omega
  let st5Arr : Fin (midCount + L) → Circuit Threshold.signature midCount 1 :=
    Fin.addCases mWire carryC
  refine ⟨Circuit.pi st5Arr, ?_, ?_, ?_⟩
  · intro mOut X Y hmG hmP
    refine ⟨fun i => by simp [Circuit.eval_pi, st5Arr, mWire], fun k => ?_⟩
    simp only [Circuit.eval_pi, st5Arr, Fin.addCases_right]
    dsimp only [carryC]
    rw [eval_thOr]
    apply decide_eq_decide.mpr
    have hcv : baseBCarry B X Y k.val = 1 ↔
        ∃ r : Fin L1, r.val < k.val ∧ B ≤ X r + Y r ∧
          ∀ s : Fin L1, r.val < s.val → s.val < k.val → X s + Y s = B - 1 := by
      dsimp only [baseBCarry]; split_ifs with h
      · exact iff_of_true rfl h
      · exact iff_of_false (by decide) h
    rw [hcv]
    constructor
    · rintro ⟨idx, hterm⟩
      rw [eval_thAnd, decide_eq_true_eq] at hterm
      let rs := (Finset.univ.filter fun r : Fin L1 => r.val < k.val).toList
      let r := rs[idx]
      have hr_lt : r.val < k.val :=
        (Finset.mem_filter.mp (Finset.mem_toList.mp (List.getElem_mem idx.isLt))).2
      have h0 := hterm 0
      simp only [Fin.cons_zero, mWire, Circuit.eval_wiring, Function.comp_apply, gIdx, hmG,
        decide_eq_true_eq] at h0
      refine ⟨r, hr_lt, h0, fun s h1 h2 => ?_⟩
      let ss := (Finset.univ.filter fun s : Fin L1 => r.val < s.val ∧ s.val < k.val).toList
      have hs_mem : s ∈ ss :=
        Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ s, h1, h2⟩)
      obtain ⟨j2, hj2, hget2⟩ := List.getElem_of_mem hs_mem
      have hsucc := hterm (Fin.succ ⟨j2, hj2⟩)
      simp only [Fin.cons_succ, mWire, Circuit.eval_wiring, Function.comp_apply, pIdx, hmP,
        decide_eq_true_eq] at hsucc
      have hget2' : (Finset.univ.filter fun s : Fin L1 =>
          (Finset.univ.filter fun r : Fin L1 => r.val < k.val).toList[idx].val < s.val ∧
            s.val < k.val).toList[(⟨j2, hj2⟩ : Fin ss.length)] = s := hget2
      rwa [hget2'] at hsucc
    · rintro ⟨r, hr_lt, hgen, hprop⟩
      let rs := (Finset.univ.filter fun r : Fin L1 => r.val < k.val).toList
      have hr_mem : r ∈ rs :=
        Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ r, hr_lt⟩)
      obtain ⟨i1, hi1, hget1⟩ := List.getElem_of_mem hr_mem
      refine ⟨⟨i1, hi1⟩, ?_⟩
      rw [eval_thAnd, decide_eq_true_eq]
      intro idx2
      refine Fin.cases ?_ (fun j2 => ?_) idx2
      · simp only [Fin.cons_zero, mWire, Circuit.eval_wiring, Function.comp_apply, gIdx, hmG,
          decide_eq_true_eq]
        simpa [rs, hget1] using hgen
      · simp only [Fin.cons_succ, mWire, Circuit.eval_wiring, Function.comp_apply, pIdx, hmP,
          decide_eq_true_eq]
        have hmem2 := Finset.mem_toList.mp (List.getElem_mem j2.isLt)
        have hcond2 := (Finset.mem_filter.mp hmem2).2
        have hr_eq : (Finset.univ.filter fun r : Fin L1 =>
            r.val < k.val).toList[(⟨i1, hi1⟩ : Fin rs.length)] = r := hget1
        have hlt1 : r.val < ((Finset.univ.filter fun s : Fin L1 =>
            ((Finset.univ.filter fun r : Fin L1 =>
              r.val < k.val).toList[(⟨i1, hi1⟩ : Fin rs.length)]).val < s.val ∧
            s.val < k.val).toList[j2]).val := by
          have := hcond2.1
          simpa [hr_eq] using this
        exact hprop _ hlt1 hcond2.2
  · exact Circuit.depth_pi_le st5Arr fun idx =>
      Fin.addCases (fun _ => by simp [st5Arr, mWire])
        (fun k => by simpa [st5Arr] using hdepth_carryC k) idx
  · rw [Circuit.size_pi, Fin.sum_univ_add]
    have h1 : (∑ i : Fin midCount, (st5Arr (Fin.castAdd L i)).size) = 0 := by
      simp [st5Arr, mWire]
    have h2 : (∑ k : Fin L, (st5Arr (Fin.natAdd midCount k)).size) ≤ L * (L1 + 1) := by
      calc ∑ k : Fin L, (st5Arr (Fin.natAdd midCount k)).size
          ≤ ∑ _k : Fin L, (L1 + 1) := Finset.sum_le_sum fun k _ => by
            simpa [st5Arr] using hsize_carryC k
        _ = L * (L1 + 1) := by simp
    omega

/-- Stage C of base-`B` addition: from `sumMod` and `carry` wires (`(2 + B) * L1 + (L1 + 1)` wires),
compute the lexicographic comparison `T ≤ X + Y` in depth `≤ 6`. -/
private theorem exists_baseB_cmpCirc {B L1 : ℕ} (hB2 : 2 ≤ B) (T : ℕ)
    (hTbig : T < B ^ (L1 + 1)) :
    let midCount := (2 + B) * L1
    let L := L1 + 1
    let st5Count := midCount + L
    ∃ C : Circuit Threshold.signature st5Count 1,
      (∀ (st5Out : BitString st5Count) (X Y : Fin L1 → ℕ),
        (∀ j, X j < B) → (∀ j, Y j < B) →
        (∀ (j : Fin L1) (u : Fin B),
          st5Out (Fin.castAdd L ⟨2 * L1 + j.val * B + u.val, by
            have h1 : (j.val + 1) * B ≤ L1 * B := Nat.mul_le_mul_right B j.isLt
            dsimp [midCount]; nlinarith [u.isLt]⟩) = decide ((X j + Y j) % B = u.val)) →
        (∀ k : Fin L, st5Out (Fin.natAdd midCount k) = decide (baseBCarry B X Y k.val = 1)) →
        C.eval Threshold.interpretation st5Out 0 =
          decide (T ≤ ∑ j : Fin L1, (X j + Y j) * B ^ j.val)) ∧
      C.depth ≤ 6 ∧
      C.size ≤ 2 * L * (4 * B + 1) + (L + 2) := by
  intro midCount L st5Count
  have hB0 : 0 < B := by omega
  let sIdx (j : Fin L1) (u : Fin B) : Fin midCount :=
    ⟨2 * L1 + j.val * B + u.val, by
      have h1 : (j.val + 1) * B ≤ L1 * B := Nat.mul_le_mul_right B j.isLt
      dsimp [midCount]; nlinarith [u.isLt]⟩
  let sWire (i : Fin st5Count) : Circuit Threshold.signature st5Count 1 :=
    Circuit.wiring Threshold.signature (fun _ => i)
  let digEq (k : Fin L) : Circuit Threshold.signature st5Count 1 :=
    let tk := digit B T k.val
    if hk : k.val < L1 then
      let j : Fin L1 := ⟨k.val, hk⟩
      let u0 : Fin B := ⟨tk, digit_lt hB0 T k.val⟩
      let u1 : Fin B := ⟨(tk + B - 1) % B, Nat.mod_lt _ hB0⟩
      thOr ![
        thAnd ![sWire (Fin.castAdd L (sIdx j u0)), thNot (sWire (Fin.natAdd midCount k))],
        thAnd ![sWire (Fin.castAdd L (sIdx j u1)), sWire (Fin.natAdd midCount k)]]
    else
      if tk = 0 then thNot (sWire (Fin.natAdd midCount k))
      else if tk = 1 then sWire (Fin.natAdd midCount k)
      else thConst st5Count false
  let digGt (k : Fin L) : Circuit Threshold.signature st5Count 1 :=
    let tk := digit B T k.val
    if hk : k.val < L1 then
      let j : Fin L1 := ⟨k.val, hk⟩
      let gtList : List (Fin B) := (Finset.univ.filter fun u : Fin B => tk < u.val).toList
      thOr fun idx : Fin gtList.length =>
        let u0 := gtList[idx]
        let u1 : Fin B := ⟨(u0.val + B - 1) % B, Nat.mod_lt _ hB0⟩
        thOr ![
          thAnd ![sWire (Fin.castAdd L (sIdx j u0)), thNot (sWire (Fin.natAdd midCount k))],
          thAnd ![sWire (Fin.castAdd L (sIdx j u1)), sWire (Fin.natAdd midCount k)]]
    else
      if tk = 0 then sWire (Fin.natAdd midCount k) else thConst st5Count false
  have hdepth_digEq : ∀ k, (digEq k).depth ≤ 3 := fun k => by
    dsimp only [digEq]; split_ifs
    · exact depth_thOr_le _ fun r => by
        fin_cases r
        · exact depth_thAnd_le _ fun c => by
            fin_cases c
            · simp [sWire]
            · exact (depth_thNot_le _).trans (by simp [sWire])
        · exact depth_thAnd_le _ fun c => by fin_cases c <;> simp [sWire]
    · exact (depth_thNot_le _).trans (by simp [sWire])
    · simp [sWire]
    · exact (depth_thConst_le _ _).trans (by omega)
  have hdepth_digGt : ∀ k, (digGt k).depth ≤ 4 := fun k => by
    dsimp only [digGt]; split_ifs
    · exact depth_thOr_le _ fun _ => depth_thOr_le _ fun r => by
        fin_cases r
        · exact depth_thAnd_le _ fun c => by
            fin_cases c
            · simp [sWire]
            · exact (depth_thNot_le _).trans (by simp [sWire])
        · exact depth_thAnd_le _ fun c => by fin_cases c <;> simp [sWire]
    · simp [sWire]
    · exact (depth_thConst_le _ _).trans (by omega)
  have hsize_digEq : ∀ k, (digEq k).size ≤ 4 := fun k => by
    dsimp only [digEq]; split_ifs
    · simp [size_thOr, size_thAnd, Fin.sum_univ_two, size_thNot, sWire]
    · simp [size_thNot, sWire]
    · simp [sWire]
    · simp [size_thConst]
  have hsize_digGt : ∀ k, (digGt k).size ≤ 4 * B + 1 := fun k => by
    dsimp only [digGt]; split_ifs with hk h0
    · rw [size_thOr]
      let gtList := (Finset.univ.filter fun u : Fin B => digit B T k.val < u.val).toList
      have hlen : gtList.length ≤ B := by
        dsimp only [gtList]; rw [Finset.length_toList]
        exact (Finset.card_filter_le _ _).trans (by simp)
      have h1 : ∀ idx : Fin gtList.length,
          (thOr ![
            thAnd ![sWire (Fin.castAdd L (sIdx ⟨k.val, hk⟩ gtList[idx.val])),
              thNot (sWire (Fin.natAdd midCount k))],
            thAnd ![sWire (Fin.castAdd L (sIdx ⟨k.val, hk⟩
                ⟨(gtList[idx.val].val + B - 1) % B, Nat.mod_lt _ hB0⟩)),
              sWire (Fin.natAdd midCount k)]]).size = 4 :=
        fun _ => by simp [size_thOr, size_thAnd, Fin.sum_univ_two, size_thNot, sWire]
      calc (∑ idx : Fin gtList.length,
            (thOr ![
              thAnd ![sWire (Fin.castAdd L (sIdx ⟨k.val, hk⟩ gtList[idx.val])),
                thNot (sWire (Fin.natAdd midCount k))],
              thAnd ![sWire (Fin.castAdd L (sIdx ⟨k.val, hk⟩
                  ⟨(gtList[idx.val].val + B - 1) % B, Nat.mod_lt _ hB0⟩)),
                sWire (Fin.natAdd midCount k)]]).size) + 1
          = (∑ _idx : Fin gtList.length, 4) + 1 := by
            rw [Finset.sum_congr rfl fun idx _ => h1 idx]
        _ = gtList.length * 4 + 1 := by simp
        _ ≤ 4 * B + 1 := by omega
    · simp [sWire, Circuit.size_wiring]
    · simp [size_thConst]
  let st6Count := 2 * L
  let st6Arr : Fin st6Count → Circuit Threshold.signature st5Count 1 := fun idx =>
    if h : idx.val < L then digEq ⟨idx.val, h⟩ else digGt ⟨idx.val - L, by omega⟩
  let st6Circ : Circuit Threshold.signature st5Count st6Count := Circuit.pi st6Arr
  let cWire (i : Fin st6Count) : Circuit Threshold.signature st6Count 1 :=
    Circuit.wiring Threshold.signature (fun _ => i)
  let cmpCirc : Circuit Threshold.signature st6Count 1 :=
    thOr (Fin.cons
      (thAnd fun k : Fin L => cWire ⟨k.val, by omega⟩)
      fun j : Fin L =>
        let hi : List (Fin L) := (Finset.univ.filter fun r : Fin L => j < r).toList
        thAnd (Fin.cons (cWire ⟨L + j.val, by omega⟩) fun idx : Fin hi.length =>
          cWire ⟨hi[idx].val, by omega⟩))
  refine ⟨cmpCirc.comp st6Circ, ?_, ?_, ?_⟩
  · intro st5Out X Y hX hY hst5_s hst5_c
    let Sval (k : Fin L) : ℕ :=
      if hk : k.val < L1 then
        (X ⟨k.val, hk⟩ + Y ⟨k.val, hk⟩ + baseBCarry B X Y k.val) % B
      else baseBCarry B X Y L1
    have hSval_lt : ∀ k, Sval k < B := fun k => by
      dsimp only [Sval]; split_ifs
      · exact Nat.mod_lt _ hB0
      · dsimp only [baseBCarry]; split_ifs <;> omega
    have hSval_sum : (∑ k : Fin L, Sval k * B ^ k.val) = ∑ j : Fin L1, (X j + Y j) * B ^ j.val := by
      have hadd := baseB_add_carry_spec hB2 X Y hX hY L1 le_rfl
      have h1 : (∑ j : Fin L1, if j.val < L1 then (X j + Y j) * B ^ j.val else 0) =
          ∑ j : Fin L1, (X j + Y j) * B ^ j.val :=
        Finset.sum_congr rfl fun j _ => by simp [j.isLt]
      have h2 : (∑ j : Fin L1, if j.val < L1 then
            ((X j + Y j + baseBCarry B X Y j.val) % B) * B ^ j.val else 0) =
          ∑ j : Fin L1, ((X j + Y j + baseBCarry B X Y j.val) % B) * B ^ j.val :=
        Finset.sum_congr rfl fun j _ => by simp [j.isLt]
      rw [h1, h2] at hadd
      rw [hadd, Fin.sum_univ_castSucc]
      simp [Sval, L]
    have hmod_add1 : ∀ (c u : ℕ), u < B → ((c + 1) % B = u ↔ c % B = (u + B - 1) % B) := by
      intro c u hu
      constructor
      · intro h
        have h1 : (c + 1 + (B - 1)) % B = (u + (B - 1)) % B := by
          rw [Nat.add_mod (c + 1), h, Nat.add_mod_mod]
        have h2 : c + 1 + (B - 1) = c + B := by omega
        have h3 : u + (B - 1) = u + B - 1 := by omega
        rw [h2, h3, Nat.add_mod_right] at h1
        exact h1
      · intro h
        have h1 : (c + 1) % B = ((u + B - 1) + 1) % B := by
          rw [← Nat.mod_add_mod c B 1, h, Nat.mod_add_mod]
        have h2 : u + B - 1 + 1 = u + B := by omega
        rw [h1, h2, Nat.add_mod_right, Nat.mod_eq_of_lt hu]
    have hdig_match : ∀ (k : Fin L) (hk : k.val < L1) (u0 : Fin B),
        (thOr ![
          thAnd ![sWire (Fin.castAdd L (sIdx ⟨k.val, hk⟩ u0)),
            thNot (sWire (Fin.natAdd midCount k))],
          thAnd ![sWire (Fin.castAdd L (sIdx ⟨k.val, hk⟩
              ⟨(u0.val + B - 1) % B, Nat.mod_lt _ hB0⟩)),
            sWire (Fin.natAdd midCount k)]]).eval Threshold.interpretation st5Out 0 =
        decide (Sval k = u0.val) := by
      intro k hk u0
      rw [eval_thOr]
      apply decide_eq_decide.mpr
      simp only [Fin.exists_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one, eval_thAnd,
        Fin.forall_fin_two, eval_thNot, sWire, Circuit.eval_wiring, Function.comp_apply,
        sIdx, hst5_c, Sval, hk, ↓reduceDIte]
      rw [hst5_s ⟨k.val, hk⟩ u0, hst5_s ⟨k.val, hk⟩ ⟨(u0.val + B - 1) % B, Nat.mod_lt _ hB0⟩]
      have hcv : baseBCarry B X Y k.val = 0 ∨ baseBCarry B X Y k.val = 1 := by
        dsimp only [baseBCarry]; split_ifs <;> simp
      rcases hcv with hc0 | hc1
      · simp [hc0]
      · simp [hc1, hmod_add1 _ _ u0.isLt]
    have heval_digEq : ∀ k : Fin L,
        (digEq k).eval Threshold.interpretation st5Out 0 = decide (Sval k = digit B T k.val) := by
      intro k
      dsimp only [digEq]
      split_ifs with hk h0 h1
      · exact hdig_match k hk ⟨digit B T k.val, digit_lt hB0 T k.val⟩
      · simp only [eval_thNot, sWire, Circuit.eval_wiring, Function.comp_apply, hst5_c, Sval,
          hk, ↓reduceDIte, h0]
        have hkeq : k.val = L1 := by omega
        have hcv : baseBCarry B X Y L1 = 0 ∨ baseBCarry B X Y L1 = 1 := by
          dsimp only [baseBCarry]; split_ifs <;> simp
        rw [hkeq]; rcases hcv with hc | hc <;> simp [hc]
      · simp only [sWire, Circuit.eval_wiring, Function.comp_apply, hst5_c, Sval, hk, ↓reduceDIte,
          h1]
        have hkeq : k.val = L1 := by omega
        rw [hkeq]
      · rw [eval_thConst]
        have hcv : baseBCarry B X Y L1 = 0 ∨ baseBCarry B X Y L1 = 1 := by
          dsimp only [baseBCarry]; split_ifs <;> simp
        simp only [Sval, hk, ↓reduceDIte]
        have hne : baseBCarry B X Y L1 ≠ digit B T k.val := by rcases hcv with hc | hc <;> omega
        simp [hne]
    have heval_digGt : ∀ k : Fin L,
        (digGt k).eval Threshold.interpretation st5Out 0 = decide (digit B T k.val < Sval k) := by
      intro k
      dsimp only [digGt]
      split_ifs with hk h0
      · rw [eval_thOr]
        apply decide_eq_decide.mpr
        simp_rw [hdig_match k hk]
        constructor
        · rintro ⟨idx, heq⟩
          have hmem := Finset.mem_toList.mp (List.getElem_mem idx.isLt)
          have hlt := (Finset.mem_filter.mp hmem).2
          have hS := of_decide_eq_true heq
          rw [hS]
          exact hlt
        · intro hlt
          let u : Fin B := ⟨Sval k, hSval_lt k⟩
          have hu_mem : u ∈ (Finset.univ.filter fun u : Fin B => digit B T k.val < u.val).toList :=
            Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ u, hlt⟩)
          obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem hu_mem
          refine ⟨⟨idx, hidx⟩, ?_⟩
          simp [hget, u]
      · simp only [sWire, Circuit.eval_wiring, Function.comp_apply, hst5_c, Sval, hk, ↓reduceDIte,
          h0]
        have hkeq : k.val = L1 := by omega
        have hcv : baseBCarry B X Y L1 = 0 ∨ baseBCarry B X Y L1 = 1 := by
          dsimp only [baseBCarry]; split_ifs <;> simp
        rw [hkeq]; rcases hcv with hc | hc <;> simp [hc]
      · rw [eval_thConst]
        have hcv : baseBCarry B X Y L1 = 0 ∨ baseBCarry B X Y L1 = 1 := by
          dsimp only [baseBCarry]; split_ifs <;> simp
        simp only [Sval, hk, ↓reduceDIte]
        have hnot : ¬ digit B T k.val < baseBCarry B X Y L1 := by rcases hcv with hc | hc <;> omega
        simp [hnot]
    have hst6_eq : ∀ k : Fin L,
        (st6Circ.eval Threshold.interpretation st5Out) ⟨k.val, by omega⟩ =
          decide (Sval k = digit B T k.val) := fun k => by
      simp only [st6Circ, Circuit.eval_pi, st6Arr, k.isLt, ↓reduceDIte, heval_digEq]
    have hst6_gt : ∀ k : Fin L,
        (st6Circ.eval Threshold.interpretation st5Out) ⟨L + k.val, by omega⟩ =
          decide (digit B T k.val < Sval k) := fun k => by
      have hge : ¬ L + k.val < L := by omega
      simp only [st6Circ, Circuit.eval_pi, st6Arr, hge, ↓reduceDIte]
      have hsub : (⟨L + k.val - L, by omega⟩ : Fin L) = k :=
        Fin.ext (Nat.add_sub_cancel_left L k.val)
      rw [hsub, heval_digGt]
    rw [Circuit.eval_comp, ← hSval_sum, ← sum_digits_eq (by omega) T L hTbig]
    dsimp only [cmpCirc]
    rw [eval_thOr]
    apply decide_eq_decide.mpr
    rw [baseB_ge_iff_lex hB2 Sval (fun k => digit B T k.val) hSval_lt
      (fun k => digit_lt hB0 T k.val)]
    rw [Fin.exists_fin_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, eval_thAnd, cWire, Circuit.eval_wiring,
      Function.comp_apply, hst6_eq, decide_eq_true_eq]
    refine or_congr Iff.rfl ?_
    refine exists_congr fun j => ?_
    rw [Fin.forall_fin_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, Circuit.eval_wiring, Function.comp_apply,
      hst6_gt, hst6_eq, decide_eq_true_eq]
    refine and_congr Iff.rfl ?_
    constructor
    · intro hall r hr
      have hmem : r ∈ (Finset.univ.filter fun r : Fin L => j < r).toList :=
        Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ r, hr⟩)
      obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem hmem
      simpa [hget] using hall ⟨idx, hidx⟩
    · intro hall idx
      have hmem := Finset.mem_toList.mp (List.getElem_mem idx.isLt)
      exact hall _ (Finset.mem_filter.mp hmem).2
  · have hcmp_d : cmpCirc.depth ≤ 2 := depth_thOr_le _ fun r =>
      Fin.cases (depth_thAnd_le _ fun _ => by simp [cWire])
        (fun _ => depth_thAnd_le _ fun c =>
          Fin.cases (by simp [cWire]) (fun _ => by simp [cWire]) c) r
    have hst6_d : st6Circ.depth ≤ 4 := Circuit.depth_pi_le st6Arr fun idx => by
      dsimp only [st6Arr]; split_ifs
      · exact (hdepth_digEq _).trans (by omega)
      · exact hdepth_digGt _
    have hd1 := Circuit.depthWith_comp_le (cost := 1) cmpCirc st6Circ
    simp only [Circuit.depthWith_one] at hd1
    omega
  · have hcmp_s : cmpCirc.size = L + 2 := by
      dsimp only [cmpCirc]
      rw [size_thOr, Fin.sum_univ_succ]
      have h0 : (thAnd fun k : Fin L => cWire ⟨k.val, by omega⟩).size = 1 := by
        simp [size_thAnd, cWire]
      have h1 : ∀ j : Fin L,
          (thAnd (Fin.cons (cWire ⟨L + j.val, by omega⟩)
            fun idx : Fin (Finset.univ.filter fun r : Fin L => j < r).toList.length =>
            cWire ⟨(Finset.univ.filter fun r : Fin L => j < r).toList[idx].val, by omega⟩)).size =
            1 :=
        fun _ => by rw [size_thAnd, Fin.sum_univ_succ]; simp [cWire]
      simp_rw [Fin.cons_zero, Fin.cons_succ, h0, h1]
      simp; omega
    have hst6_s : st6Circ.size ≤ 2 * L * (4 * B + 1) := by
      rw [Circuit.size_pi]
      calc ∑ idx : Fin st6Count, (st6Arr idx).size
          ≤ ∑ _idx : Fin st6Count, (4 * B + 1) := Finset.sum_le_sum fun idx _ => by
            dsimp only [st6Arr]; split_ifs
            · exact (hsize_digEq _).trans (by omega)
            · exact hsize_digGt _
        _ = 2 * L * (4 * B + 1) := by simp [st6Count]
    rw [Circuit.size_comp]
    omega

/-- Constant-depth `Threshold` circuit taking `2 * L1 * B` one-hot digit wires for two `L1`-digit
base-`B` numbers `X, Y` and deciding `T ≤ ∑ j : Fin L1, (X j + Y j) * B ^ j.val` in depth `≤ 10`. -/
private theorem exists_threshold_circuit_of_baseB_add_ge {B L1 : ℕ} (hB2 : 2 ≤ B) (T : ℕ)
    (hTbig : T < B ^ (L1 + 1)) :
    let L := L1 + 1
    let baseCount := 2 * L1 * B
    ∃ C : Circuit Threshold.signature baseCount 1,
      (∀ (z : BitString baseCount) (X Y : Fin L1 → ℕ),
        (∀ j, X j < B) → (∀ j, Y j < B) →
        (∀ (j : Fin L1) (u : Fin B),
          z ⟨j.val * B + u.val, by
            have h1 : (j.val + 1) * B ≤ L1 * B := Nat.mul_le_mul_right B j.isLt
            dsimp only [baseCount]; nlinarith [u.isLt]⟩ = decide (X j = u.val)) →
        (∀ (j : Fin L1) (u : Fin B),
          z ⟨L1 * B + j.val * B + u.val, by
            have h1 : (j.val + 1) * B ≤ L1 * B := Nat.mul_le_mul_right B j.isLt
            dsimp only [baseCount]; nlinarith [u.isLt]⟩ = decide (Y j = u.val)) →
        C.eval Threshold.interpretation z 0 =
          decide (T ≤ ∑ j : Fin L1, (X j + Y j) * B ^ j.val)) ∧
      C.depth ≤ 10 ∧
      C.size ≤ (2 + B) * L1 * (B * B + 1) + L * (L1 + 1) + 2 * L * (4 * B + 1) + (L + 2) := by
  obtain ⟨midC, hmid_e, hmid_d, hmid_s⟩ := exists_baseB_midCirc (L1 := L1) hB2
  obtain ⟨carC, hcar_e, hcar_d, hcar_s⟩ := exists_baseB_carryCirc (L1 := L1) hB2
  obtain ⟨cmpC, hcmp_e, hcmp_d, hcmp_s⟩ := exists_baseB_cmpCirc (L1 := L1) hB2 T hTbig
  refine ⟨cmpC.comp (carC.comp midC), ?_, ?_, ?_⟩
  · intro z X Y hX hY hzX hzY
    obtain ⟨hmG, hmP, hmS⟩ := hmid_e z X Y hX hY hzX hzY
    obtain ⟨hcPass, hcCar⟩ := hcar_e (midC.eval Threshold.interpretation z) X Y hmG hmP
    rw [Circuit.eval_comp, Circuit.eval_comp]
    exact hcmp_e _ X Y hX hY (fun j u => by rw [hcPass]; exact hmS j u) hcCar
  · have hd1 := Circuit.depthWith_comp_le (cost := 1) cmpC (carC.comp midC)
    have hd2 := Circuit.depthWith_comp_le (cost := 1) carC midC
    simp only [Circuit.depthWith_one] at hd1 hd2
    omega
  · simp only [Circuit.size_comp]
    omega

/-- Constant-depth polynomial-size `Threshold` circuit for an unsigned integer linear threshold
function `T ≤ ∑ i : Fin m, a i * (y i).toNat` where `a i < (m + 2)^(m + 2)`. -/
private theorem exists_threshold_circuit_of_nat_ltf {m : ℕ} (a : Fin m → ℕ) (T : ℕ)
    (ha : ∀ i, a i < (m + 2) ^ (m + 2)) :
    ∃ C : Circuit Threshold.signature m 1,
      (∀ y : BitString m,
        C.eval Threshold.interpretation y 0 =
          decide (T ≤ ∑ i : Fin m, a i * (y i).toNat)) ∧
      C.depth ≤ 14 ∧
      C.size ≤ 64 * (m + 2) ^ 5 := by
  let B := m + 2
  have hB2 : 2 ≤ B := by omega
  have hB0 : 0 < B := by omega
  let K := m + 2
  let L := K + 2
  by_cases hTbig : B ^ L ≤ T
  · refine ⟨thConst m false, fun y => ?_, (depth_thConst_le m false).trans (by omega),
      by rw [size_thConst]; have : 1 ≤ (m + 2) ^ 5 := Nat.one_le_pow _ _ (by omega); omega⟩
    rw [eval_thConst]
    have hsum_lt : (∑ i : Fin m, a i * (y i).toNat) < B ^ L := by
      have h1 : (∑ i : Fin m, a i * (y i).toNat) ≤ m * B ^ K := by
        calc ∑ i : Fin m, a i * (y i).toNat
            ≤ ∑ _i : Fin m, B ^ K := Finset.sum_le_sum fun i _ => by
              have hi := le_of_lt (ha i)
              cases y i <;> simp [B, K]; omega
          _ = m * B ^ K := by simp
      have h2 : m * B ^ K < B ^ (K + 2) := by
        have hmB : m < B * B := by dsimp [B]; nlinarith
        calc m * B ^ K < (B * B) * B ^ K := Nat.mul_lt_mul_of_pos_right hmB (by positivity)
          _ = B ^ (K + 2) := by ring
      exact lt_of_le_of_lt h1 h2
    have hnot : ¬ T ≤ ∑ i : Fin m, a i * (y i).toNat := by omega
    simp [hnot]
  · push Not at hTbig
    let wCol (j : Fin K) : Fin m → ℕ := fun i => digit B (a i) j.val
    let colGe (j : Fin K) (v : ℕ) : Circuit Threshold.signature m 1 := smallWeightGe (wCol j) v
    let colEq (j : Fin K) (v : ℕ) : Circuit Threshold.signature m 1 :=
      thAnd ![colGe j v, thNot (colGe j (v + 1))]
    have heval_colEq : ∀ (j : Fin K) (v : ℕ) (y : BitString m),
        (colEq j v).eval Threshold.interpretation y 0 =
          decide ((∑ i : Fin m, digit B (a i) j.val * (y i).toNat) = v) := by
      intro j v y
      simp only [colEq, eval_thAnd, Fin.forall_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        eval_thNot, colGe, eval_smallWeightGe, wCol]
      apply decide_eq_decide.mpr
      simp only [Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_true_eq, decide_eq_false_iff_not]
      omega
    have hdepth_colEq : ∀ j v, (colEq j v).depth ≤ 3 := fun j v =>
      depth_thAnd_le _ (fun r => by
        fin_cases r
        · simp [colGe, depth_smallWeightGe]
        · exact (depth_thNot_le _).trans (by simp [colGe, depth_smallWeightGe]))
    have hsize_colEq : ∀ j v, (colEq j v).size = 4 := fun j v => by
      simp [colEq, size_thAnd, Fin.sum_univ_two, colGe, size_smallWeightGe, size_thNot]
    have hcol_lt : ∀ (j : Fin K) (y : BitString m),
        (∑ i : Fin m, digit B (a i) j.val * (y i).toNat) < B * B := by
      intro j y
      calc ∑ i : Fin m, digit B (a i) j.val * (y i).toNat
          ≤ ∑ _i : Fin m, (B - 1) := Finset.sum_le_sum fun i _ => by
            have hd := digit_lt hB0 (a i) j.val
            cases y i <;> simp; omega
        _ = m * (B - 1) := by simp
        _ < B * B := by dsimp [B]; nlinarith
    let L1 := K + 1
    let Xval (y : BitString m) (j : Fin L1) : ℕ :=
      if hj : j.val < K then (∑ i : Fin m, digit B (a i) j.val * (y i).toNat) % B else 0
    let Yval (y : BitString m) (j : Fin L1) : ℕ :=
      if hj : 0 < j.val then (∑ i : Fin m, digit B (a i) (j.val - 1) * (y i).toNat) / B else 0
    have hX_lt : ∀ y j, Xval y j < B := by
      intro y j; dsimp only [Xval]; split_ifs
      · exact Nat.mod_lt _ hB0
      · exact hB0
    have hY_lt : ∀ y j, Yval y j < B := by
      intro y j; dsimp only [Yval]; split_ifs with hj
      · exact Nat.div_lt_of_lt_mul (hcol_lt ⟨j.val - 1, by omega⟩ y)
      · exact hB0
    have hXY_sum : ∀ y : BitString m,
        (∑ j : Fin L1, (Xval y j + Yval y j) * B ^ j.val) =
          ∑ i : Fin m, a i * (y i).toNat := by
      intro y
      have hX_sum : (∑ j : Fin L1, Xval y j * B ^ j.val) =
          ∑ j : Fin K, ((∑ i : Fin m, digit B (a i) j.val * (y i).toNat) % B) * B ^ j.val := by
        rw [Fin.sum_univ_castSucc]
        simp [Xval]
      have hY_sum : (∑ j : Fin L1, Yval y j * B ^ j.val) =
          ∑ j : Fin K,
            ((∑ i : Fin m, digit B (a i) j.val * (y i).toNat) / B) * B ^ (j.val + 1) := by
        rw [Fin.sum_univ_succ]
        simp [Yval]
      simp_rw [add_mul, Finset.sum_add_distrib, hX_sum, hY_sum, ← Finset.sum_add_distrib]
      have hcol : ∀ j : Fin K,
          ((∑ i : Fin m, digit B (a i) j.val * (y i).toNat) % B) * B ^ j.val +
          ((∑ i : Fin m, digit B (a i) j.val * (y i).toNat) / B) * B ^ (j.val + 1) =
          (∑ i : Fin m, digit B (a i) j.val * (y i).toNat) * B ^ j.val := by
        intro j
        set c := ∑ i : Fin m, digit B (a i) j.val * (y i).toNat
        have hdm := Nat.div_add_mod c B
        rw [pow_succ']
        calc c % B * B ^ j.val + c / B * (B * B ^ j.val)
            = (B * (c / B) + c % B) * B ^ j.val := by ring
          _ = c * B ^ j.val := by rw [hdm]
      simp_rw [hcol, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hi : (∑ j : Fin K, digit B (a i) j.val * (y i).toNat * B ^ j.val) =
          (∑ j : Fin K, digit B (a i) j.val * B ^ j.val) * (y i).toNat := by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ => by ring
      rw [hi, sum_digits_eq (by omega) (a i) K (ha i)]
    let Xeq (j : Fin L1) (u : Fin B) : Circuit Threshold.signature m 1 :=
      if hj : j.val < K then
        thOr fun q : Fin B => colEq ⟨j.val, hj⟩ (q.val * B + u.val)
      else thConst m (decide (u.val = 0))
    let Yeq (j : Fin L1) (u : Fin B) : Circuit Threshold.signature m 1 :=
      if hj : 0 < j.val then
        thOr fun r : Fin B => colEq ⟨j.val - 1, by omega⟩ (u.val * B + r.val)
      else thConst m (decide (u.val = 0))
    have heval_Xeq : ∀ j u y, (Xeq j u).eval Threshold.interpretation y 0 =
        decide (Xval y j = u.val) := by
      intro j u y
      dsimp only [Xeq, Xval]
      split_ifs with hj
      · rw [eval_thOr]
        simp_rw [heval_colEq]
        apply decide_eq_decide.mpr
        set c := ∑ i : Fin m, digit B (a i) j.val * (y i).toNat
        have hclt : c < B * B := hcol_lt ⟨j.val, hj⟩ y
        constructor
        · rintro ⟨q, hq⟩
          have hc : c = q.val * B + u.val := by simpa using hq
          rw [hc, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt u.isLt]
        · intro hmod
          refine ⟨⟨c / B, Nat.div_lt_of_lt_mul hclt⟩, ?_⟩
          have hdm := Nat.div_add_mod c B
          simp only [decide_eq_true_eq]
          nlinarith
      · rw [eval_thConst]; apply decide_eq_decide.mpr; exact eq_comm
    have heval_Yeq : ∀ j u y, (Yeq j u).eval Threshold.interpretation y 0 =
        decide (Yval y j = u.val) := by
      intro j u y
      dsimp only [Yeq, Yval]
      split_ifs with hj
      · rw [eval_thOr]
        simp_rw [heval_colEq]
        apply decide_eq_decide.mpr
        set c := ∑ i : Fin m, digit B (a i) (j.val - 1) * (y i).toNat
        have hclt : c < B * B := hcol_lt ⟨j.val - 1, by omega⟩ y
        constructor
        · rintro ⟨r, hr⟩
          have hc : c = u.val * B + r.val := by simpa using hr
          rw [hc, mul_comm u.val B, Nat.mul_add_div hB0, Nat.div_eq_of_lt r.isLt, add_zero]
        · intro hdiv
          refine ⟨⟨c % B, Nat.mod_lt _ hB0⟩, ?_⟩
          have hdm := Nat.div_add_mod c B
          simp only [decide_eq_true_eq]
          nlinarith
      · rw [eval_thConst]; apply decide_eq_decide.mpr; exact eq_comm
    have hdepth_Xeq : ∀ j u, (Xeq j u).depth ≤ 4 := fun j u => by
      dsimp only [Xeq]; split_ifs
      · exact depth_thOr_le _ fun _ => hdepth_colEq _ _
      · exact (depth_thConst_le _ _).trans (by omega)
    have hdepth_Yeq : ∀ j u, (Yeq j u).depth ≤ 4 := fun j u => by
      dsimp only [Yeq]; split_ifs
      · exact depth_thOr_le _ fun _ => hdepth_colEq _ _
      · exact (depth_thConst_le _ _).trans (by omega)
    have hsize_Xeq : ∀ j u, (Xeq j u).size ≤ 4 * B + 1 := fun j u => by
      dsimp only [Xeq]; split_ifs
      · rw [size_thOr]; simp [hsize_colEq]; omega
      · rw [size_thConst]; omega
    have hsize_Yeq : ∀ j u, (Yeq j u).size ≤ 4 * B + 1 := fun j u => by
      dsimp only [Yeq]; split_ifs
      · rw [size_thOr]; simp [hsize_colEq]; omega
      · rw [size_thConst]; omega
    let baseCount := 2 * L1 * B
    have hbc_eq : baseCount = L1 * B + L1 * B := by dsimp only [baseCount]; ring
    let baseArr : Fin baseCount → Circuit Threshold.signature m 1 := fun idx =>
      if h : idx.val < L1 * B then
        Xeq ⟨idx.val / B, Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm B L1])⟩
          ⟨idx.val % B, Nat.mod_lt _ hB0⟩
      else
        let off := idx.val - L1 * B
        Yeq ⟨off / B, Nat.div_lt_of_lt_mul (by
          have hlt := idx.isLt
          have hoff : off < L1 * B := by dsimp only [off]; omega
          rwa [Nat.mul_comm B L1])⟩
          ⟨off % B, Nat.mod_lt _ hB0⟩
    let baseCirc : Circuit Threshold.signature m baseCount := Circuit.pi baseArr
    have hbase_X : ∀ (y : BitString m) (j : Fin L1) (u : Fin B),
        baseCirc.eval Threshold.interpretation y ⟨j.val * B + u.val, by
          have h1 : (j.val + 1) * B ≤ L1 * B := Nat.mul_le_mul_right B j.isLt
          dsimp only [baseCount]; nlinarith [u.isLt]⟩ = decide (Xval y j = u.val) := by
      intro y j u
      rw [Circuit.eval_pi]
      dsimp only [baseArr]
      have hlt : j.val * B + u.val < L1 * B := by
        have h1 : (j.val + 1) * B ≤ L1 * B := Nat.mul_le_mul_right B j.isLt
        nlinarith [u.isLt]
      simp only [hlt, ↓reduceDIte]
      have hdiv : (j.val * B + u.val) / B = j.val := by
        rw [mul_comm, Nat.mul_add_div hB0, Nat.div_eq_of_lt u.isLt, add_zero]
      have hmod : (j.val * B + u.val) % B = u.val := by
        rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt u.isLt]
      have hj_eq : (⟨(j.val * B + u.val) / B,
          Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm B L1])⟩ : Fin L1) = j := Fin.ext hdiv
      have hu_eq : (⟨(j.val * B + u.val) % B, Nat.mod_lt _ hB0⟩ : Fin B) = u := Fin.ext hmod
      rw [hj_eq, hu_eq, heval_Xeq]
    have hbase_Y : ∀ (y : BitString m) (j : Fin L1) (u : Fin B),
        baseCirc.eval Threshold.interpretation y ⟨L1 * B + j.val * B + u.val, by
          have h1 : (j.val + 1) * B ≤ L1 * B := Nat.mul_le_mul_right B j.isLt
          dsimp only [baseCount]; nlinarith [u.isLt]⟩ = decide (Yval y j = u.val) := by
      intro y j u
      rw [Circuit.eval_pi]
      dsimp only [baseArr]
      have hge : ¬ L1 * B + j.val * B + u.val < L1 * B := by omega
      simp only [hge, ↓reduceDIte]
      have hoff : L1 * B + j.val * B + u.val - L1 * B = j.val * B + u.val := by omega
      have hdiv : (L1 * B + j.val * B + u.val - L1 * B) / B = j.val := by
        rw [hoff, mul_comm, Nat.mul_add_div hB0, Nat.div_eq_of_lt u.isLt, add_zero]
      have hmod : (L1 * B + j.val * B + u.val - L1 * B) % B = u.val := by
        rw [hoff, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt u.isLt]
      have hj_eq : ∀ h, (⟨(L1 * B + j.val * B + u.val - L1 * B) / B, h⟩ : Fin L1) = j :=
        fun _ => Fin.ext hdiv
      have hu_eq : ∀ h, (⟨(L1 * B + j.val * B + u.val - L1 * B) % B, h⟩ : Fin B) = u :=
        fun _ => Fin.ext hmod
      rw [hj_eq, hu_eq, heval_Yeq]
    have hbase_depth : baseCirc.depth ≤ 4 := Circuit.depth_pi_le baseArr fun idx => by
      dsimp only [baseArr]; split_ifs
      · exact hdepth_Xeq _ _
      · exact hdepth_Yeq _ _
    have hbase_size : baseCirc.size ≤ baseCount * (4 * B + 1) := by
      rw [Circuit.size_pi]
      calc ∑ idx : Fin baseCount, (baseArr idx).size
          ≤ ∑ _idx : Fin baseCount, (4 * B + 1) := Finset.sum_le_sum fun idx _ => by
            dsimp only [baseArr]; split_ifs
            · exact hsize_Xeq _ _
            · exact hsize_Yeq _ _
        _ = baseCount * (4 * B + 1) := by simp
    obtain ⟨topCirc, htop_eval, htop_depth, htop_size⟩ :=
      exists_threshold_circuit_of_baseB_add_ge hB2 T (by simpa [L1, L] using hTbig)
    refine ⟨topCirc.comp baseCirc, ?_, ?_, ?_⟩
    · intro y
      rw [Circuit.eval_comp, htop_eval _ (Xval y) (Yval y) (hX_lt y) (hY_lt y)
        (hbase_X y) (hbase_Y y), hXY_sum y]
    · have hd := Circuit.depthWith_comp_le (cost := 1) topCirc baseCirc
      simp only [Circuit.depthWith_one] at hd
      omega
    · rw [Circuit.size_comp]
      have hK : K = B := rfl
      have hL1 : L1 = B + 1 := rfl
      have hB5 : (m + 2) ^ 5 = B ^ 5 := rfl
      have h1 : baseCount * (4 * B + 1) = 2 * (B + 1) * B * (4 * B + 1) := by
        simp only [baseCount, hL1]
      have h2 : 2 * (B + 1) * B * (4 * B + 1) +
          ((2 + B) * (B + 1) * (B * B + 1) + (B + 1 + 1) * (B + 1 + 1) +
            2 * (B + 1 + 1) * (4 * B + 1) + (B + 1 + 1 + 2)) ≤ 64 * B ^ 5 := by
        have hB2_le : 2 ≤ B := hB2
        have hsq : 4 ≤ B ^ 2 := by nlinarith
        have hcu : 8 ≤ B ^ 3 := by
          have : B ^ 3 = B * B ^ 2 := by ring
          nlinarith
        have h4 : 16 ≤ B ^ 4 := by
          have : B ^ 4 = B * B ^ 3 := by ring
          nlinarith
        have h5 : B ^ 5 = B * B ^ 4 := by ring
        have h4eq : B ^ 4 = B * B ^ 3 := by ring
        have h3eq : B ^ 3 = B * B ^ 2 := by ring
        have h2eq : B ^ 2 = B * B := by ring
        nlinarith
      rw [hB5]
      have hbase' : baseCirc.size ≤ 2 * (B + 1) * B * (4 * B + 1) := by
        simpa [h1] using hbase_size
      have htop' : topCirc.size ≤
          (2 + B) * (B + 1) * (B * B + 1) + (B + 1 + 1) * (B + 1 + 1) +
            2 * (B + 1 + 1) * (4 * B + 1) + (B + 1 + 1 + 2) := by
        simpa [hK] using htop_size
      omega

/-- Every real linear threshold function `θ < ∑ i : Fin m, α i * (if x i then 1 else 0)` is
computed by a `Threshold` circuit of constant depth (`≤ 15`) and polynomial size
(`≤ 64 * (m + 2) ^ 5 + m + 1`). -/
theorem exists_threshold_circuit_of_real_ltf {m : ℕ} (α : Fin m → ℝ) (θ : ℝ) :
    ∃ C : Circuit Threshold.signature m 1,
      (∀ x : BitString m,
        C.eval Threshold.interpretation x 0 =
          decide (θ < ∑ i : Fin m, α i * (if x i then (1 : ℝ) else 0))) ∧
      C.depth ≤ 15 ∧
      C.size ≤ 64 * (m + 2) ^ 5 + m + 1 := by
  obtain ⟨W, T, hW_bd, hT_bd, hiff⟩ := exists_int_weights_of_real_ltf α θ
  let a : Fin m → ℕ := fun i => (W i).natAbs
  let negSum : ℤ := ∑ i : Fin m, if W i < 0 then -W i else 0
  let T' : ℤ := T + negSum
  have ha_lt : ∀ i, a i < (m + 2) ^ (m + 2) := fun i => by
    have h1 : (a i : ℤ) = |W i| := Int.natCast_natAbs (W i)
    have h2 : (a i : ℤ) ≤ ((m + 1) * (m + 1).factorial : ℤ) := h1 ▸ hW_bd i
    have h3 : a i ≤ (m + 1) * (m + 1).factorial := by exact_mod_cast h2
    exact lt_of_le_of_lt h3 (muroga_bound_lt_pow m)
  have hshift : ∀ x : BitString m,
      (T ≤ ∑ i : Fin m, W i * (if x i then (1 : ℤ) else 0)) ↔
        (T' ≤ ∑ i : Fin m, (a i : ℤ) *
          (if (if 0 ≤ W i then x i else !x i) then (1 : ℤ) else 0)) := by
    intro x
    have hsum_eq :
        (∑ i : Fin m, (a i : ℤ) * (if (if 0 ≤ W i then x i else !x i) then (1 : ℤ) else 0)) =
        (∑ i : Fin m, W i * (if x i then (1 : ℤ) else 0)) + negSum := by
      dsimp only [negSum]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      have habs : (a i : ℤ) = |W i| := Int.natCast_natAbs (W i)
      rw [habs]
      by_cases hw : 0 ≤ W i
      · have hnot : ¬ W i < 0 := not_lt.mpr hw
        simp only [hw, hnot, ↓reduceIte, abs_of_nonneg hw, add_zero]
      · have hlt : W i < 0 := not_le.mp hw
        simp only [hw, hlt, ↓reduceIte, abs_of_neg hlt]
        cases x i <;> simp
    dsimp only [T']
    rw [hsum_eq]
    omega
  by_cases hT'0 : T' ≤ 0
  · refine ⟨thConst m true, fun x => ?_, (depth_thConst_le m true).trans (by omega),
      by rw [size_thConst]; have : 1 ≤ (m + 2) ^ 5 := Nat.one_le_pow _ _ (by omega); omega⟩
    rw [eval_thConst]
    have hge : T' ≤ ∑ i : Fin m, (a i : ℤ) *
        (if (if 0 ≤ W i then x i else !x i) then (1 : ℤ) else 0) :=
      le_trans hT'0 (Finset.sum_nonneg fun i _ => by split_ifs <;> positivity)
    have htrue := (hiff x).mpr ((hshift x).mpr hge)
    exact (decide_eq_true htrue).symm
  · push Not at hT'0
    let Tnat : ℕ := T'.toNat
    have hTnat : (Tnat : ℤ) = T' := Int.toNat_of_nonneg (le_of_lt hT'0)
    obtain ⟨C0, hC0_eval, hC0_depth, hC0_size⟩ := exists_threshold_circuit_of_nat_ltf a Tnat ha_lt
    let flipArr : Fin m → Circuit Threshold.signature m 1 := fun i =>
      if 0 ≤ W i then Circuit.wiring Threshold.signature (fun _ => i)
      else thNot (Circuit.wiring Threshold.signature (fun _ => i))
    let flipCirc : Circuit Threshold.signature m m := Circuit.pi flipArr
    refine ⟨C0.comp flipCirc, ?_, ?_, ?_⟩
    · intro x
      rw [Circuit.eval_comp, hC0_eval]
      have hflip : flipCirc.eval Threshold.interpretation x =
          fun i => if 0 ≤ W i then x i else !x i := by
        funext i
        rw [Circuit.eval_pi]
        dsimp only [flipArr]
        split_ifs with hw
        · simp [Circuit.eval_wiring]
        · simp [eval_thNot, Circuit.eval_wiring]
      rw [hflip]
      apply decide_eq_decide.mpr
      rw [hiff x, hshift x, ← hTnat]
      have hcast : ((∑ i : Fin m, a i * (if 0 ≤ W i then x i else !x i).toNat : ℕ) : ℤ) =
          ∑ i : Fin m, (a i : ℤ) * (if (if 0 ≤ W i then x i else !x i) then (1 : ℤ) else 0) := by
        push_cast
        refine Finset.sum_congr rfl fun i _ => ?_
        cases (if 0 ≤ W i then x i else !x i) <;> simp
      rw [← hcast]
      exact Int.ofNat_le.symm
    · have hfd : flipCirc.depth ≤ 1 := Circuit.depth_pi_le flipArr fun i => by
        dsimp only [flipArr]; split_ifs
        · simp [Circuit.depth_wiring]
        · exact (depth_thNot_le _).trans (by simp [Circuit.depth_wiring])
      have hd := Circuit.depthWith_comp_le (cost := 1) C0 flipCirc
      simp only [Circuit.depthWith_one] at hd
      omega
    · rw [Circuit.size_comp]
      have hfs : flipCirc.size ≤ m := by
        rw [Circuit.size_pi]
        calc ∑ i : Fin m, (flipArr i).size
            ≤ ∑ _i : Fin m, 1 := Finset.sum_le_sum fun i _ => by
              dsimp only [flipArr]; split_ifs
              · simp [Circuit.size_wiring]
              · simp [size_thNot, Circuit.size_wiring]
          _ = m := by simp
      omega

end Papers.arxiv_2509_24024

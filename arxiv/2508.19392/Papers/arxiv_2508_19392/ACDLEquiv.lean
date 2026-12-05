module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Melissa Antonelli, Arnaud Durand, Juha
   Kontinen, "Towards New Characterizations of Small Circuit Classes via Discrete Ordinary
   Differential Equations", arXiv:2508.19392, https://arxiv.org/abs/2508.19392, DOI:
   https://doi.org/10.1016/j.tcs.2025.115655. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_19392.Algebras
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Equivalence of `ACDL` Variants with Clote's `𝒜₀` and `TCDL = 𝒯𝒞₀`

Proves unconditionally under standard Lean axioms:
- `ACDL = ACDLSmash = ACDLWk = ACDL4 = CloteA0` (complete reverse simulation of
  `{0, 1, ℓ, sg, +, -, ÷ 2}` and `ℓ-ODE₁, ℓ-ODE₂, wk-ODE₂, ℓ-ODE₃, ℓ-ODE₄` inside `CloteA0`);
- `TCDL = CloteTC0` (extending the same reverse simulation with multiplication).
-/

public section

namespace Papers.arxiv_2508_19392

open Finset

/-! ### Part 1: Reverse simulation of `ACDL` variants inside `CloteA0` and `CloteTC0` -/

/-- Minimal requirements for an algebra extending Clote's `𝒜₀` (`0, s₀, s₁, ℓ, BIT, #` + `CRN`). -/
structure HasCloteA0Core (base : FuncClass) (S : SchemaFlags) : Prop where
  /-- Contains Clote's `𝒜₀` basic functions. -/
  hasBase : FuncClassSub cloteA0Base base
  /-- Closed under `CRN`. -/
  hasCRN : S.hasCRN = true

theorem hasCloteA0Core_CloteA0 : HasCloteA0Core cloteA0Base { hasCRN := true } :=
  ⟨fun _ => Set.Subset.rfl, rfl⟩

theorem hasCloteA0Core_CloteTC0 : HasCloteA0Core cloteTC0Base { hasCRN := true } :=
  ⟨fun p => match p with
    | 2 => Set.subset_union_left
    | 0 | 1 | _ + 3 => Set.Subset.rfl, rfl⟩

private theorem crnRevSum_pow2 {p : ℕ} (P : ℕ → (Fin p → ℕ) → ℕ)
    (L : ℕ) (y : Fin p → ℕ) :
    crnOp (fun _ => 0) (fun t y => P (ell t) y) (fun _ y => P 0 y) (2 ^ L) y =
      ∑ k ∈ range (L + 1), P k y * 2 ^ (L - k) := by
  induction L with
  | zero =>
    have h1 : (2 ^ 0 : ℕ) = binSucc1 0 := rfl
    rw [h1, crnOp_binSucc1, crnOp_zero]
    simp
  | succ L ih =>
    have h2 : 2 ^ (L + 1) = binSucc0 (2 ^ L) := by simp [binSucc0, pow_succ']
    rw [h2, crnOp_binSucc0 _ _ _ (Nat.two_pow_pos L).ne', ih, ell_two_pow, Finset.mul_sum]
    conv_rhs => rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one]
    congr 1
    refine Finset.sum_congr rfl fun k hk => ?_
    have hle : k ≤ L := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [show L + 1 - k = (L - k) + 1 by omega, pow_succ']
    ring

private theorem div2_eq_crnOp (x : ℕ) :
    crnOp (p := 0) (fun _ => 0) (fun t _ => bitFun t 0) (fun t _ => bitFun t 0) x Fin.elim0 =
      x / 2 := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
    rcases Nat.eq_zero_or_pos x with rfl | hpos
    · simp [crnOp_zero]
    · rcases Nat.even_or_odd x with ⟨m, hm⟩ | ⟨m, hm⟩
      · have hm0 : m ≠ 0 := by omega
        have hx : x = binSucc0 m := by unfold binSucc0; omega
        rw [hx, crnOp_binSucc0 _ _ _ hm0, ih m (by omega)]
        simp only [binSucc0, bitFun, pow_zero, Nat.div_one]
        omega
      · have hx : x = binSucc1 m := by unfold binSucc1; omega
        rw [hx, crnOp_binSucc1, ih m (by omega)]
        simp only [binSucc1, bitFun, pow_zero, Nat.div_one]
        omega

/-- Carry bit into position `j` when adding `a` and `b` in binary. -/
noncomputable def carryBit (a b j : ℕ) : ℕ := by
  classical
  exact if (∃ k < j, bitFun a k = 1 ∧ bitFun b k = 1 ∧
      ∀ i, k < i → i < j → bitFun a i = 1 ∨ bitFun b i = 1) then 1 else 0

private theorem carryBit_zero (a b : ℕ) : carryBit a b 0 = 0 := by
  classical
  simp [carryBit]

private theorem carryBit_succ (a b j : ℕ) :
    carryBit a b (j + 1) =
      if 2 ≤ bitFun a j + bitFun b j + carryBit a b j then 1 else 0 := by
  classical
  have ha := bitFun_le_one a j
  have hb := bitFun_le_one b j
  unfold carryBit
  by_cases hc : ∃ k < j, bitFun a k = 1 ∧ bitFun b k = 1 ∧
      ∀ i, k < i → i < j → bitFun a i = 1 ∨ bitFun b i = 1
  · rw [ite_eq_left hc]
    interval_cases hba : bitFun a j <;> interval_cases hbb : bitFun b j
    · simp only [zero_add, show ¬(2 : ℕ) ≤ 1 by decide, ↓reduceIte]
      refine ite_eq_right ?_
      rintro ⟨k, hkj, hak, hbk, hall⟩
      by_cases hk : k = j
      · subst hk; omega
      · have := hall j (by omega) (by omega); omega
    · simp only [show (2 : ℕ) ≤ 0 + 1 + 1 by decide, ↓reduceIte]
      refine ite_eq_left ?_
      rcases hc with ⟨k, hkj, hak, hbk, hall⟩
      refine ⟨k, by omega, hak, hbk, fun i hki hij => ?_⟩
      by_cases hi : i = j
      · subst hi; exact Or.inr hbb
      · exact hall i hki (by omega)
    · simp only [show (2 : ℕ) ≤ 1 + 0 + 1 by decide, ↓reduceIte]
      refine ite_eq_left ?_
      rcases hc with ⟨k, hkj, hak, hbk, hall⟩
      refine ⟨k, by omega, hak, hbk, fun i hki hij => ?_⟩
      by_cases hi : i = j
      · subst hi; exact Or.inl hba
      · exact hall i hki (by omega)
    · simp only [show (2 : ℕ) ≤ 1 + 1 + 1 by decide, ↓reduceIte]
      exact ite_eq_left ⟨j, by omega, hba, hbb, fun i h1 h2 => by omega⟩
  · rw [ite_eq_right hc]
    interval_cases hba : bitFun a j <;> interval_cases hbb : bitFun b j
    · simp only [show ¬(2 : ℕ) ≤ 0 + 0 + 0 by decide, ↓reduceIte]
      refine ite_eq_right ?_
      rintro ⟨k, hkj, hak, hbk, hall⟩
      by_cases hk : k = j
      · subst hk; omega
      · have := hall j (by omega) (by omega); omega
    · simp only [show ¬(2 : ℕ) ≤ 0 + 1 + 0 by decide, ↓reduceIte]
      refine ite_eq_right ?_
      rintro ⟨k, hkj, hak, hbk, hall⟩
      by_cases hk : k = j
      · subst hk; omega
      · exact hc ⟨k, by omega, hak, hbk, fun i h1 h2 => hall i h1 (by omega)⟩
    · simp only [show ¬(2 : ℕ) ≤ 1 + 0 + 0 by decide, ↓reduceIte]
      refine ite_eq_right ?_
      rintro ⟨k, hkj, hak, hbk, hall⟩
      by_cases hk : k = j
      · subst hk; omega
      · exact hc ⟨k, by omega, hak, hbk, fun i h1 h2 => hall i h1 (by omega)⟩
    · simp only [show (2 : ℕ) ≤ 1 + 1 + 0 by decide, ↓reduceIte]
      exact ite_eq_left ⟨j, by omega, hba, hbb, fun i h1 h2 => by omega⟩

private theorem mod_two_pow_succ (a j : ℕ) :
    a % 2 ^ (j + 1) = a % 2 ^ j + bitFun a j * 2 ^ j := by
  have h1 := Nat.div_add_mod a (2 ^ j)
  have h2 := Nat.div_add_mod (a / 2 ^ j) 2
  have hlt1 : a % 2 ^ j < 2 ^ j := Nat.mod_lt _ (Nat.two_pow_pos j)
  have hlt2 : a / 2 ^ j % 2 ≤ 1 := by have := Nat.mod_lt (a / 2 ^ j) (by decide : 0 < 2); omega
  have hpow : 2 ^ (j + 1) = 2 * 2 ^ j := by rw [pow_succ']
  have ha : a = 2 ^ (j + 1) * (a / 2 ^ j / 2) + (a % 2 ^ j + a / 2 ^ j % 2 * 2 ^ j) := by
    calc a = 2 ^ j * (a / 2 ^ j) + a % 2 ^ j := h1.symm
      _ = 2 ^ j * (2 * (a / 2 ^ j / 2) + a / 2 ^ j % 2) + a % 2 ^ j := by rw [h2]
      _ = 2 ^ (j + 1) * (a / 2 ^ j / 2) + (a % 2 ^ j + a / 2 ^ j % 2 * 2 ^ j) := by
          rw [hpow]; ring
  have hmul : a / 2 ^ j % 2 * 2 ^ j ≤ 2 ^ j := by
    calc a / 2 ^ j % 2 * 2 ^ j ≤ 1 * 2 ^ j := Nat.mul_le_mul_right _ hlt2
      _ = 2 ^ j := one_mul _
  have hlt : a % 2 ^ j + a / 2 ^ j % 2 * 2 ^ j < 2 ^ (j + 1) := by rw [hpow]; omega
  conv_lhs => rw [ha]
  rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hlt, bitFun]

private theorem add_mod_two_pow_eq_sum_carryBit (a b j : ℕ) :
    a % 2 ^ j + b % 2 ^ j =
      (∑ u ∈ range j, ((bitFun a u + bitFun b u + carryBit a b u) % 2) * 2 ^ u) +
        carryBit a b j * 2 ^ j := by
  induction j with
  | zero => simp [carryBit_zero, Nat.mod_one]
  | succ j ih =>
    rw [mod_two_pow_succ a j, mod_two_pow_succ b j, Finset.sum_range_succ, carryBit_succ]
    have ha := bitFun_le_one a j
    have hb := bitFun_le_one b j
    have hc : carryBit a b j ≤ 1 := by unfold carryBit; split_ifs <;> omega
    have hstep : bitFun a j + bitFun b j + carryBit a b j =
        (bitFun a j + bitFun b j + carryBit a b j) % 2 +
          2 * (if 2 ≤ bitFun a j + bitFun b j + carryBit a b j then 1 else 0) := by
      interval_cases bitFun a j <;> interval_cases bitFun b j <;>
        interval_cases carryBit a b j <;> decide
    have hmul := congrArg (· * 2 ^ j) hstep
    have hpow : 2 ^ (j + 1) = 2 * 2 ^ j := by rw [pow_succ']
    rw [hpow]
    calc a % 2 ^ j + bitFun a j * 2 ^ j + (b % 2 ^ j + bitFun b j * 2 ^ j)
        = (a % 2 ^ j + b % 2 ^ j) + (bitFun a j + bitFun b j) * 2 ^ j := by ring
      _ = (∑ u ∈ range j, (bitFun a u + bitFun b u + carryBit a b u) % 2 * 2 ^ u) +
            (bitFun a j + bitFun b j + carryBit a b j) * 2 ^ j := by rw [ih]; ring
      _ = (∑ u ∈ range j, (bitFun a u + bitFun b u + carryBit a b u) % 2 * 2 ^ u) +
            ((bitFun a j + bitFun b j + carryBit a b j) % 2 +
              2 * (if 2 ≤ bitFun a j + bitFun b j + carryBit a b j then 1 else 0)) * 2 ^ j := by
          rw [hmul]
      _ = _ := by ring

/-- Borrow bit into position `j` when subtracting `b` from `a` in binary. -/
noncomputable def borrowBit (a b j : ℕ) : ℕ := by
  classical
  exact if (∃ k < j, bitFun a k = 0 ∧ bitFun b k = 1 ∧
      ∀ i, k < i → i < j → bitFun a i = bitFun b i) then 1 else 0

private theorem borrowBit_zero (a b : ℕ) : borrowBit a b 0 = 0 := by
  classical
  simp [borrowBit]

private theorem borrowBit_succ (a b j : ℕ) :
    borrowBit a b (j + 1) =
      if bitFun a j < bitFun b j + borrowBit a b j then 1 else 0 := by
  classical
  have ha := bitFun_le_one a j
  have hb := bitFun_le_one b j
  unfold borrowBit
  by_cases hc : ∃ k < j, bitFun a k = 0 ∧ bitFun b k = 1 ∧
      ∀ i, k < i → i < j → bitFun a i = bitFun b i
  · rw [ite_eq_left hc]
    interval_cases hba : bitFun a j <;> interval_cases hbb : bitFun b j
    · simp only [show (0 : ℕ) < 0 + 1 by decide, ↓reduceIte]
      refine ite_eq_left ?_
      rcases hc with ⟨k, hkj, hak, hbk, hall⟩
      refine ⟨k, by omega, hak, hbk, fun i hki hij => ?_⟩
      by_cases hi : i = j
      · subst hi; omega
      · exact hall i hki (by omega)
    · simp only [show (0 : ℕ) < 1 + 1 by decide, ↓reduceIte]
      exact ite_eq_left ⟨j, by omega, hba, hbb, fun i h1 h2 => by omega⟩
    · simp only [show ¬(1 : ℕ) < 0 + 1 by decide, ↓reduceIte]
      refine ite_eq_right ?_
      rintro ⟨k, hkj, hak, hbk, hall⟩
      by_cases hk : k = j
      · subst hk; omega
      · have := hall j (by omega) (by omega); omega
    · simp only [show (1 : ℕ) < 1 + 1 by decide, ↓reduceIte]
      refine ite_eq_left ?_
      rcases hc with ⟨k, hkj, hak, hbk, hall⟩
      refine ⟨k, by omega, hak, hbk, fun i hki hij => ?_⟩
      by_cases hi : i = j
      · subst hi; omega
      · exact hall i hki (by omega)
  · rw [ite_eq_right hc]
    interval_cases hba : bitFun a j <;> interval_cases hbb : bitFun b j
    · simp only [show ¬(0 : ℕ) < 0 + 0 by decide, ↓reduceIte]
      refine ite_eq_right ?_
      rintro ⟨k, hkj, hak, hbk, hall⟩
      by_cases hk : k = j
      · subst hk; omega
      · exact hc ⟨k, by omega, hak, hbk, fun i h1 h2 => hall i h1 (by omega)⟩
    · simp only [show (0 : ℕ) < 1 + 0 by decide, ↓reduceIte]
      exact ite_eq_left ⟨j, by omega, hba, hbb, fun i h1 h2 => by omega⟩
    · simp only [show ¬(1 : ℕ) < 0 + 0 by decide, ↓reduceIte]
      refine ite_eq_right ?_
      rintro ⟨k, hkj, hak, hbk, hall⟩
      by_cases hk : k = j
      · subst hk; omega
      · have := hall j (by omega) (by omega); omega
    · simp only [show ¬(1 : ℕ) < 1 + 0 by decide, ↓reduceIte]
      refine ite_eq_right ?_
      rintro ⟨k, hkj, hak, hbk, hall⟩
      by_cases hk : k = j
      · subst hk; omega
      · exact hc ⟨k, by omega, hak, hbk, fun i h1 h2 => hall i h1 (by omega)⟩

private theorem sub_mod_two_pow_eq_sum_borrowBit (a b j : ℕ) :
    a % 2 ^ j + borrowBit a b j * 2 ^ j =
      (∑ u ∈ range j, ((bitFun a u + bitFun b u + borrowBit a b u) % 2) * 2 ^ u) +
        b % 2 ^ j := by
  induction j with
  | zero => simp [borrowBit_zero, Nat.mod_one]
  | succ j ih =>
    rw [mod_two_pow_succ a j, mod_two_pow_succ b j, Finset.sum_range_succ, borrowBit_succ]
    have ha := bitFun_le_one a j
    have hb := bitFun_le_one b j
    have hc : borrowBit a b j ≤ 1 := by unfold borrowBit; split_ifs <;> omega
    have hstep : bitFun a j + 2 * (if bitFun a j < bitFun b j + borrowBit a b j then 1 else 0) =
        (bitFun a j + bitFun b j + borrowBit a b j) % 2 + bitFun b j + borrowBit a b j := by
      interval_cases bitFun a j <;> interval_cases bitFun b j <;>
        interval_cases borrowBit a b j <;> decide
    have hmul := congrArg (· * 2 ^ j) hstep
    have hpow : 2 ^ (j + 1) = 2 * 2 ^ j := by rw [pow_succ']
    rw [hpow]
    have h1 : a % 2 ^ j + bitFun a j * 2 ^ j +
        (if bitFun a j < bitFun b j + borrowBit a b j then 1 else 0) * (2 * 2 ^ j) =
        a % 2 ^ j + (bitFun a j +
          2 * (if bitFun a j < bitFun b j + borrowBit a b j then 1 else 0)) * 2 ^ j := by
      ring
    rw [h1, hmul]
    linarith [ih]

theorem sum_bit_lt_two_pow (L : ℕ) (b : ℕ → ℕ) (hb : ∀ u < L, b u ≤ 1) :
    ∑ u ∈ range L, b u * 2 ^ u < 2 ^ L := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [Finset.sum_range_succ, pow_succ']
    have h1 := ih (fun u hu => hb u (by omega))
    have h2 : b L ≤ 1 := hb L (by omega)
    have hmul : b L * 2 ^ L ≤ 2 ^ L := by
      calc b L * 2 ^ L ≤ 1 * 2 ^ L := Nat.mul_le_mul_right _ h2
        _ = 2 ^ L := one_mul _
    omega

private theorem lt_iff_exists_msb_diff (a b L : ℕ) (ha : ell a ≤ L) (hb : ell b ≤ L) :
    a < b ↔ ∃ j ≤ L, bitFun a j = 0 ∧ bitFun b j = 1 ∧
      ∀ i ≤ L, j < i → bitFun a i = bitFun b i := by
  have hltA : a < 2 ^ L := (lt_two_pow_ell a).trans_le (Nat.pow_le_pow_right (by decide) ha)
  have hltB : b < 2 ^ L := (lt_two_pow_ell b).trans_le (Nat.pow_le_pow_right (by decide) hb)
  have hbr := sub_mod_two_pow_eq_sum_borrowBit a b (L + 1)
  have hltA1 : a < 2 ^ (L + 1) := hltA.trans (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self L))
  have hltB1 : b < 2 ^ (L + 1) := hltB.trans (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self L))
  rw [Nat.mod_eq_of_lt hltA1, Nat.mod_eq_of_lt hltB1] at hbr
  have hsumlt : (∑ u ∈ range (L + 1),
      ((bitFun a u + bitFun b u + borrowBit a b u) % 2) * 2 ^ u) < 2 ^ (L + 1) :=
    sum_bit_lt_two_pow (L + 1) _ (fun _ _ => by omega)
  have hbr_iff : borrowBit a b (L + 1) = 1 ↔ a < b := by
    have hle1 : borrowBit a b (L + 1) ≤ 1 := by unfold borrowBit; split_ifs <;> omega
    interval_cases h : borrowBit a b (L + 1)
    · simp only [zero_mul, add_zero] at hbr; omega
    · simp only [one_mul] at hbr; omega
  rw [← hbr_iff]
  unfold borrowBit
  classical
  constructor
  · intro h
    by_cases hex : ∃ k < L + 1, bitFun a k = 0 ∧ bitFun b k = 1 ∧
        ∀ i, k < i → i < L + 1 → bitFun a i = bitFun b i
    · rcases hex with ⟨k, hk, h1, h2, hall⟩
      exact ⟨k, by omega, h1, h2, fun i hi hki => hall i hki (by omega)⟩
    · rw [ite_eq_right hex] at h; exact absurd h Nat.zero_ne_one
  · rintro ⟨j, hj, h1, h2, hall⟩
    rw [ite_eq_left]
    exact ⟨j, by omega, h1, h2, fun i hji hi => hall i (by omega) hji⟩

namespace HasCloteA0Core

variable {base : FuncClass} {S : SchemaFlags} (H : HasCloteA0Core base S)
include H

theorem zero (p : ℕ) : Generated base S (fun _ : Fin p → ℕ => 0) :=
  Generated.comp0 (.basic (f := fun _ => 0) (H.hasBase 0 (by simp [cloteA0Base_zero_eq])))

theorem binSucc0 {p : ℕ} {f : (Fin p → ℕ) → ℕ} (hf : Generated base S f) :
    Generated base S (fun x => Papers.arxiv_2508_19392.binSucc0 (f x)) :=
  (Generated.comp1 (.basic (f := fun v => Papers.arxiv_2508_19392.binSucc0 (v 0))
    (H.hasBase 1 (by simp [cloteA0Base_one_eq]))) hf).of_eq fun _ => rfl

theorem binSucc1 {p : ℕ} {f : (Fin p → ℕ) → ℕ} (hf : Generated base S f) :
    Generated base S (fun x => Papers.arxiv_2508_19392.binSucc1 (f x)) :=
  (Generated.comp1 (.basic (f := fun v => Papers.arxiv_2508_19392.binSucc1 (v 0))
    (H.hasBase 1 (by simp [cloteA0Base_one_eq]))) hf).of_eq fun _ => rfl

theorem ell {p : ℕ} {f : (Fin p → ℕ) → ℕ} (hf : Generated base S f) :
    Generated base S (fun x => Papers.arxiv_2508_19392.ell (f x)) :=
  (Generated.comp1 (.basic (f := fun v => Papers.arxiv_2508_19392.ell (v 0))
    (H.hasBase 1 (by simp [cloteA0Base_one_eq]))) hf).of_eq fun _ => rfl

theorem bitFun {p : ℕ} {f g : (Fin p → ℕ) → ℕ} (hf : Generated base S f)
    (hg : Generated base S g) :
    Generated base S (fun x => Papers.arxiv_2508_19392.bitFun (f x) (g x)) :=
  (Generated.comp2 (.basic (f := fun v => Papers.arxiv_2508_19392.bitFun (v 0) (v 1))
    (H.hasBase 2 (by simp [cloteA0Base_two_eq]))) hf hg).of_eq fun _ => rfl

theorem smash {p : ℕ} {f g : (Fin p → ℕ) → ℕ} (hf : Generated base S f)
    (hg : Generated base S g) :
    Generated base S (fun x => Papers.arxiv_2508_19392.smash (f x) (g x)) :=
  (Generated.comp2 (.basic (f := fun v => Papers.arxiv_2508_19392.smash (v 0) (v 1))
    (H.hasBase 2 (by simp [cloteA0Base_two_eq]))) hf hg).of_eq fun _ => rfl

theorem one (p : ℕ) : Generated base S (fun _ : Fin p → ℕ => 1) :=
  (H.binSucc1 (H.zero p)).of_eq fun _ => rfl

theorem twoPowEll {p : ℕ} {f : (Fin p → ℕ) → ℕ} (hf : Generated base S f) :
    Generated base S (fun x => 2 ^ Papers.arxiv_2508_19392.ell (f x)) :=
  (H.smash hf (H.one p)).of_eq fun x => by simp [smash_eq_pow]

/-- `cosg(x) = BIT(x # 1, 0)` in `CloteA0`. -/
theorem cosg {p : ℕ} {f : (Fin p → ℕ) → ℕ} (hf : Generated base S f) :
    Generated base S (fun x => cosgNat (f x)) :=
  (H.bitFun (H.twoPowEll hf) (H.zero p)).of_eq fun x => by
    rcases Nat.eq_zero_or_pos (f x) with h0 | hpos
    · simp [h0, bitFun_eq_div_mod, cosgNat_eq_sub]
    · have hl : 0 < Papers.arxiv_2508_19392.ell (f x) := ell_pos_iff.mpr hpos
      have heven : 2 ^ Papers.arxiv_2508_19392.ell (f x) % 2 = 0 := by
        rw [← Nat.sub_add_cancel hl, pow_succ']; omega
      simp [bitFun_eq_div_mod, heven, cosgNat_pos hpos]

/-- `sg(x) = cosg(cosg(x))` in `CloteA0`. -/
theorem sg {p : ℕ} {f : (Fin p → ℕ) → ℕ} (hf : Generated base S f) :
    Generated base S (fun x => sgNat (f x)) :=
  (H.cosg (H.cosg hf)).of_eq fun x => by
    rcases Nat.eq_zero_or_pos (f x) with h0 | hpos
    · simp [h0, cosgNat_eq_sub, sgNat_eq_ite]
    · simp [cosgNat_pos hpos, sgNat_pos hpos]

/-- Boolean conjunction on indicators via `cosg(BIT(a # b, 0))`. -/
theorem and01 {p : ℕ} {a b : (Fin p → ℕ) → ℕ} (ha : Generated base S a)
    (hb : Generated base S b) :
    Generated base S (fun x => if 0 < a x ∧ 0 < b x then 1 else 0) :=
  (H.cosg (H.bitFun (H.smash ha hb) (H.zero p))).of_eq fun x => by
    simp only [smash_eq_pow, bitFun_eq_div_mod]
    simp only [pow_zero, Nat.div_one]
    by_cases h : 0 < a x ∧ 0 < b x
    · have hp : 0 < Papers.arxiv_2508_19392.ell (a x) * Papers.arxiv_2508_19392.ell (b x) :=
        Nat.mul_pos (ell_pos_iff.mpr h.1) (ell_pos_iff.mpr h.2)
      have heven : 2 ^ (Papers.arxiv_2508_19392.ell (a x) *
          Papers.arxiv_2508_19392.ell (b x)) % 2 = 0 := by
        rw [← Nat.sub_add_cancel hp, pow_succ']; omega
      rw [heven, cosgNat_zero, ite_eq_left h]
    · have h0 : Papers.arxiv_2508_19392.ell (a x) * Papers.arxiv_2508_19392.ell (b x) = 0 := by
        by_cases ha0 : a x = 0
        · simp [ha0]
        · have hb0 : b x = 0 := by omega
          simp [hb0]
      rw [h0, pow_zero, Nat.one_mod, cosgNat_pos Nat.one_pos, ite_eq_right h]

theorem or01 {p : ℕ} {a b : (Fin p → ℕ) → ℕ} (ha : Generated base S a)
    (hb : Generated base S b) :
    Generated base S (fun x => if 0 < a x ∨ 0 < b x then 1 else 0) :=
  (H.cosg (H.and01 (H.cosg ha) (H.cosg hb))).of_eq fun x => by
    by_cases ha0 : 0 < a x <;> by_cases hb0 : 0 < b x
    · simp [ha0, hb0, cosgNat_pos ha0, cosgNat_pos hb0]
    · have hbeq : b x = 0 := by omega
      simp [ha0, hbeq, cosgNat_pos ha0]
    · have haeq : a x = 0 := by omega
      simp [hb0, haeq, cosgNat_pos hb0]
    · have haeq : a x = 0 := by omega
      have hbeq : b x = 0 := by omega
      simp [haeq, hbeq, cosgNat_pos Nat.one_pos]

theorem xor01 {p : ℕ} {a b : (Fin p → ℕ) → ℕ} (ha : Generated base S a)
    (hb : Generated base S b) (ha01 : ∀ x, a x ≤ 1) (hb01 : ∀ x, b x ≤ 1) :
    Generated base S (fun x => (a x + b x) % 2) :=
  (H.or01 (H.and01 ha (H.cosg hb)) (H.and01 (H.cosg ha) hb)).of_eq fun x => by
    have h1 := ha01 x; have h2 := hb01 x
    interval_cases a x <;> interval_cases b x <;> simp [cosgNat_eq_sub, sgNat_eq_ite]

theorem eq01 {p : ℕ} {a b : (Fin p → ℕ) → ℕ} (ha : Generated base S a)
    (hb : Generated base S b) (ha01 : ∀ x, a x ≤ 1) (hb01 : ∀ x, b x ≤ 1) :
    Generated base S (fun x => if a x = b x then 1 else 0) :=
  (H.cosg (H.xor01 ha hb ha01 hb01)).of_eq fun x => by
    have h1 := ha01 x; have h2 := hb01 x
    interval_cases a x <;> interval_cases b x <;> simp [cosgNat_eq_sub, sgNat_eq_ite]

theorem cond01 {p : ℕ} {c t e : (Fin p → ℕ) → ℕ} (hc : Generated base S c)
    (ht : Generated base S t) (he : Generated base S e)
    (ht01 : ∀ x, t x ≤ 1) (he01 : ∀ x, e x ≤ 1) :
    Generated base S (fun x => if c x = 0 then t x else e x) :=
  (H.or01 (H.and01 (H.cosg hc) ht) (H.and01 hc he)).of_eq fun x => by
    have ht' := ht01 x; have he' := he01 x
    by_cases h0 : c x = 0
    · rw [ite_eq_left h0]
      interval_cases t x <;> simp [h0, cosgNat_eq_sub]
    · have hpos : 0 < c x := Nat.pos_of_ne_zero h0
      rw [ite_eq_right h0]
      interval_cases e x <;> simp [hpos, cosgNat_pos hpos]

/-- `div2(x) = x / 2` in `CloteA0` via a single `CRN`. -/
theorem div2 {p : ℕ} {f : (Fin p → ℕ) → ℕ} (hf : Generated base S f) :
    Generated base S (fun x => f x / 2) := by
  have hbase : Generated base S (fun v : Fin 1 → ℕ => v 0 / 2) := by
    have hh : Generated base S (fun v : Fin 1 → ℕ =>
        Papers.arxiv_2508_19392.bitFun (v 0) 0) :=
      H.bitFun (.proj 0) (H.zero 1)
    have hcrn := Generated.crn (p := 0) H.hasCRN (H.zero 0) hh hh
      (isCRN_crnOp (g := fun _ => 0)
        (h₀ := fun x _ => Papers.arxiv_2508_19392.bitFun x 0)
        (h₁ := fun x _ => Papers.arxiv_2508_19392.bitFun x 0)
        (fun x _ => bitFun_le_one x 0) (fun x _ => bitFun_le_one x 0))
    exact hcrn.of_eq fun v => by
      have htail : Fin.tail v = Fin.elim0 := Subsingleton.elim _ _
      rw [htail, div2_eq_crnOp]
  exact (Generated.comp1 hbase hf).of_eq fun _ => rfl

/-- Reverse bit sum `∑_{k=0}^{ℓ(M(x))} P(k, x) * 2^(ℓ(M(x)) - k)` via `CRN` on `2^(ℓ(M(x)))`. -/
theorem crnRevSum {p : ℕ} {M : (Fin p → ℕ) → ℕ} {P : (Fin (p + 1) → ℕ) → ℕ}
    (hM : Generated base S M) (hP : Generated base S P)
    (h01 : ∀ k x, P (Fin.cons k x) ≤ 1) :
    Generated base S (fun x =>
      ∑ k ∈ range (Papers.arxiv_2508_19392.ell (M x) + 1),
        P (Fin.cons k x) * 2 ^ (Papers.arxiv_2508_19392.ell (M x) - k)) := by
  have hh0 : Generated base S (fun v : Fin (p + 1) → ℕ =>
      P (Fin.cons (Papers.arxiv_2508_19392.ell (v 0)) (Fin.tail v))) :=
    Generated.apply_cons hP (H.ell (.proj 0)) (fun j => .proj j.succ)
  have hh1 : Generated base S (fun v : Fin (p + 1) → ℕ => P (Fin.cons 0 (Fin.tail v))) :=
    Generated.apply_cons hP (H.zero (p + 1)) (fun j => .proj j.succ)
  have hcrn := Generated.crn H.hasCRN (H.zero p) hh0 hh1
    (isCRN_crnOp (g := fun _ => 0)
      (h₀ := fun t y => P (Fin.cons (Papers.arxiv_2508_19392.ell t) y))
      (h₁ := fun _ y => P (Fin.cons 0 y))
      (fun t y => h01 _ y) (fun _ y => h01 0 y))
  exact (Generated.apply_cons hcrn (H.twoPowEll hM) (fun j => .proj j)).of_eq fun x => by
    simpa [Fin.tail_cons] using crnRevSum_pow2 (fun k y => P (Fin.cons k y))
      (Papers.arxiv_2508_19392.ell (M x)) x

theorem boundedExists {p : ℕ} {M : (Fin p → ℕ) → ℕ} {P : (Fin (p + 1) → ℕ) → ℕ}
    (hM : Generated base S M) (hP : Generated base S P)
    (h01 : ∀ k x, P (Fin.cons k x) ≤ 1) :
    Generated base S (fun x => by
      classical
      exact if (∃ k ≤ Papers.arxiv_2508_19392.ell (M x), P (Fin.cons k x) = 1)
        then 1 else 0) := by
  refine (H.sg (H.crnRevSum hM hP h01)).of_eq fun x => ?_
  classical
  set Sx := ∑ k ∈ range (Papers.arxiv_2508_19392.ell (M x) + 1),
    P (Fin.cons k x) * 2 ^ (Papers.arxiv_2508_19392.ell (M x) - k)
  by_cases hex : ∃ k ≤ Papers.arxiv_2508_19392.ell (M x), P (Fin.cons k x) = 1
  · rw [ite_eq_left hex]
    rcases hex with ⟨k, hk, hpk⟩
    have hmem : k ∈ range (Papers.arxiv_2508_19392.ell (M x) + 1) :=
      Finset.mem_range.mpr (by omega)
    have hle := Finset.single_le_sum (f := fun k =>
      P (Fin.cons k x) * 2 ^ (Papers.arxiv_2508_19392.ell (M x) - k))
      (fun _ _ => Nat.zero_le _) hmem
    have hpos : 0 < Sx := by
      rw [hpk, one_mul] at hle
      exact lt_of_lt_of_le (Nat.two_pow_pos _) hle
    exact sgNat_pos hpos
  · rw [ite_eq_right hex]
    have hzero : Sx = 0 := Finset.sum_eq_zero fun k hk => by
      have hkle : k ≤ Papers.arxiv_2508_19392.ell (M x) :=
        Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hne : P (Fin.cons k x) ≠ 1 := fun h => hex ⟨k, hkle, h⟩
      have h0 : P (Fin.cons k x) = 0 := by have := h01 k x; omega
      simp [h0]
    simp [hzero]

theorem boundedForall {p : ℕ} {M : (Fin p → ℕ) → ℕ} {P : (Fin (p + 1) → ℕ) → ℕ}
    (hM : Generated base S M) (hP : Generated base S P)
    (h01 : ∀ k x, P (Fin.cons k x) ≤ 1) :
    Generated base S (fun x => by
      classical
      exact if (∀ k ≤ Papers.arxiv_2508_19392.ell (M x), P (Fin.cons k x) = 1)
        then 1 else 0) := by
  have hnot := H.boundedExists hM (H.cosg hP) (fun k x => cosgNat_le_one _)
  refine (H.cosg hnot).of_eq fun x => ?_
  classical
  have hiff : (∃ k ≤ Papers.arxiv_2508_19392.ell (M x), cosgNat (P (Fin.cons k x)) = 1) ↔
      ¬∀ k ≤ Papers.arxiv_2508_19392.ell (M x), P (Fin.cons k x) = 1 := by
    push Not
    refine exists_congr fun k => and_congr_right fun _ => ?_
    have hle := h01 k x
    interval_cases P (Fin.cons k x) <;> simp [cosgNat_eq_sub, sgNat_eq_ite]
  by_cases hall : ∀ k ≤ Papers.arxiv_2508_19392.ell (M x), P (Fin.cons k x) = 1
  · have hne : ¬∃ k ≤ Papers.arxiv_2508_19392.ell (M x), cosgNat (P (Fin.cons k x)) = 1 :=
      fun h => (hiff.mp h) hall
    rw [ite_eq_right hne, ite_eq_left hall, cosgNat_zero]
  · have hex : ∃ k ≤ Papers.arxiv_2508_19392.ell (M x), cosgNat (P (Fin.cons k x)) = 1 :=
      hiff.mpr hall
    rw [ite_eq_left hex, ite_eq_right hall, cosgNat_pos Nat.one_pos]

/-- Indicator combinators for clean propositional reasoning inside `CloteA0`. -/
theorem ind_and {p : ℕ} {P Q : (Fin p → ℕ) → Prop}
    [∀ x, Decidable (P x)] [∀ x, Decidable (Q x)]
    (hP : Generated base S (fun x => if P x then 1 else 0))
    (hQ : Generated base S (fun x => if Q x then 1 else 0)) :
    Generated base S (fun x => if P x ∧ Q x then 1 else 0) :=
  (H.and01 hP hQ).of_eq fun x => by by_cases hp : P x <;> by_cases hq : Q x <;> simp [hp, hq]

theorem ind_or {p : ℕ} {P Q : (Fin p → ℕ) → Prop}
    [∀ x, Decidable (P x)] [∀ x, Decidable (Q x)]
    (hP : Generated base S (fun x => if P x then 1 else 0))
    (hQ : Generated base S (fun x => if Q x then 1 else 0)) :
    Generated base S (fun x => if P x ∨ Q x then 1 else 0) :=
  (H.or01 hP hQ).of_eq fun x => by by_cases hp : P x <;> by_cases hq : Q x <;> simp [hp, hq]

theorem ind_imp {p : ℕ} {P Q : (Fin p → ℕ) → Prop}
    [∀ x, Decidable (P x)] [∀ x, Decidable (Q x)]
    (hP : Generated base S (fun x => if P x then 1 else 0))
    (hQ : Generated base S (fun x => if Q x then 1 else 0)) :
    Generated base S (fun x => if (P x → Q x) then 1 else 0) :=
  (H.or01 (H.cosg hP) hQ).of_eq fun x => by
    by_cases hp : P x <;> by_cases hq : Q x <;> simp [hp, hq, cosgNat_eq_sub, sgNat_eq_ite]

theorem ind_exists {p : ℕ} {M : (Fin p → ℕ) → ℕ} {P : (Fin (p + 1) → ℕ) → Prop}
    [∀ v, Decidable (P v)] (hM : Generated base S M)
    (hP : Generated base S (fun v => if P v then 1 else 0)) :
    Generated base S (fun x => by
      classical
      exact if (∃ k ≤ Papers.arxiv_2508_19392.ell (M x), P (Fin.cons k x)) then 1 else 0) :=
  (H.boundedExists hM hP (fun _ _ => by split_ifs <;> omega)).of_eq fun x => by
    classical
    refine if_congr (exists_congr fun k => and_congr_right fun _ => ?_) rfl rfl
    by_cases h : P (Fin.cons k x)
    · rw [ite_eq_left h]; exact ⟨fun _ => h, fun _ => rfl⟩
    · rw [ite_eq_right h]; exact ⟨fun h0 => absurd h0 Nat.zero_ne_one, fun hp => absurd hp h⟩

theorem ind_forall {p : ℕ} {M : (Fin p → ℕ) → ℕ} {P : (Fin (p + 1) → ℕ) → Prop}
    [∀ v, Decidable (P v)] (hM : Generated base S M)
    (hP : Generated base S (fun v => if P v then 1 else 0)) :
    Generated base S (fun x => by
      classical
      exact if (∀ k ≤ Papers.arxiv_2508_19392.ell (M x), P (Fin.cons k x)) then 1 else 0) :=
  (H.boundedForall hM hP (fun _ _ => by split_ifs <;> omega)).of_eq fun x => by
    classical
    refine if_congr (forall₂_congr fun k _ => ?_) rfl rfl
    by_cases h : P (Fin.cons k x)
    · rw [ite_eq_left h]; exact ⟨fun _ => h, fun _ => rfl⟩
    · rw [ite_eq_right h]; exact ⟨fun h0 => absurd h0 Nat.zero_ne_one, fun hp => absurd hp h⟩

/-- Equality indicator `a = b` in `CloteA0`. -/
theorem eqInd {p : ℕ} {a b : (Fin p → ℕ) → ℕ} (ha : Generated base S a)
    (hb : Generated base S b) :
    Generated base S (fun x => if a x = b x then 1 else 0) := by
  have hM := H.smash (H.twoPowEll ha) (H.twoPowEll hb)
  have hbitEq : Generated base S (fun v : Fin (p + 1) → ℕ =>
      if Papers.arxiv_2508_19392.bitFun (a (Fin.tail v)) (v 0) =
         Papers.arxiv_2508_19392.bitFun (b (Fin.tail v)) (v 0) then 1 else 0) :=
    H.eq01 (H.bitFun (Generated.reindex ha Fin.succ) (.proj 0))
      (H.bitFun (Generated.reindex hb Fin.succ) (.proj 0))
      (fun _ => bitFun_le_one _ _) (fun _ => bitFun_le_one _ _)
  refine (H.boundedForall hM hbitEq (fun _ _ => by split_ifs <;> omega)).of_eq fun x => ?_
  classical
  have hbound : Papers.arxiv_2508_19392.ell (a x) ≤
      Papers.arxiv_2508_19392.ell (Papers.arxiv_2508_19392.smash
        (2 ^ Papers.arxiv_2508_19392.ell (a x)) (2 ^ Papers.arxiv_2508_19392.ell (b x))) ∧
      Papers.arxiv_2508_19392.ell (b x) ≤
      Papers.arxiv_2508_19392.ell (Papers.arxiv_2508_19392.smash
        (2 ^ Papers.arxiv_2508_19392.ell (a x)) (2 ^ Papers.arxiv_2508_19392.ell (b x))) := by
    simp only [smash_eq_pow, ell_two_pow]
    constructor <;> nlinarith
  have hiff : (∀ k ≤ Papers.arxiv_2508_19392.ell (Papers.arxiv_2508_19392.smash
      (2 ^ Papers.arxiv_2508_19392.ell (a x)) (2 ^ Papers.arxiv_2508_19392.ell (b x))),
      (if Papers.arxiv_2508_19392.bitFun (a x) k =
          Papers.arxiv_2508_19392.bitFun (b x) k then 1 else 0) = 1) ↔ a x = b x := by
    constructor
    · intro hall
      apply Nat.eq_of_testBit_eq
      intro k
      by_cases hle : k ≤ Papers.arxiv_2508_19392.ell (Papers.arxiv_2508_19392.smash
          (2 ^ Papers.arxiv_2508_19392.ell (a x)) (2 ^ Papers.arxiv_2508_19392.ell (b x)))
      · have hk := hall k hle
        have hbeq : Papers.arxiv_2508_19392.bitFun (a x) k =
            Papers.arxiv_2508_19392.bitFun (b x) k := by
          by_cases h : Papers.arxiv_2508_19392.bitFun (a x) k =
              Papers.arxiv_2508_19392.bitFun (b x) k
          · exact h
          · rw [ite_eq_right h] at hk; exact absurd hk Nat.zero_ne_one
        rw [bitFun_eq_testBit, bitFun_eq_testBit] at hbeq
        cases ha' : (a x).testBit k <;> cases hb' : (b x).testBit k <;> simp_all
      · have ha0 := bitFun_eq_zero_of_ell_le (x := a x) (y := k) (by omega)
        have hb0 := bitFun_eq_zero_of_ell_le (x := b x) (y := k) (by omega)
        rw [bitFun_eq_testBit] at ha0 hb0
        cases ha' : (a x).testBit k <;> cases hb' : (b x).testBit k <;> simp_all
    · intro heq k _
      simp [heq]
  simp only [Fin.tail_cons, Fin.cons_zero]
  by_cases h : a x = b x
  · rw [ite_eq_left h, ite_eq_left (hiff.mpr h)]
  · rw [ite_eq_right h, ite_eq_right (fun h' => h (hiff.mp h'))]

/-- Reversed power of two `if k ≤ ℓ(M(x)) then 2^(ℓ(M(x)) - k) else 0` in `CloteA0`. -/
theorem pow2Rev {p : ℕ} {M k : (Fin p → ℕ) → ℕ}
    (hM : Generated base S M) (hk : Generated base S k) :
    Generated base S (fun x =>
      if k x ≤ Papers.arxiv_2508_19392.ell (M x) then
        2 ^ (Papers.arxiv_2508_19392.ell (M x) - k x)
      else 0) := by
  have hP : Generated base S (fun v : Fin (p + 1) → ℕ =>
      if v 0 = k (Fin.tail v) then 1 else 0) :=
    H.eqInd (.proj 0) (Generated.reindex hk Fin.succ)
  refine (H.crnRevSum hM hP (fun _ _ => by split_ifs <;> omega)).of_eq fun x => ?_
  by_cases hle : k x ≤ Papers.arxiv_2508_19392.ell (M x)
  · rw [ite_eq_left hle]
    have hmem : k x ∈ range (Papers.arxiv_2508_19392.ell (M x) + 1) :=
      Finset.mem_range.mpr (by omega)
    rw [Finset.sum_eq_single (k x)]
    · simp
    · intro u _ hne; simp [hne]
    · intro hnot; exact absurd hmem hnot
  · rw [ite_eq_right hle]
    refine Finset.sum_eq_zero fun u hu => ?_
    have hne : u ≠ k x := by have := Finset.mem_range.mp hu; omega
    simp [hne]

/-- Exact subtraction from `ℓ(M(x))`: `ℓ(M(x)) - k(x)` in `CloteA0`. -/
theorem subEll {p : ℕ} {M k : (Fin p → ℕ) → ℕ}
    (hM : Generated base S M) (hk : Generated base S k) :
    Generated base S (fun x => Papers.arxiv_2508_19392.ell (M x) - k x) :=
  (H.ell (H.div2 (H.pow2Rev hM hk))).of_eq fun x => by
    by_cases hlt : k x < Papers.arxiv_2508_19392.ell (M x)
    · rw [ite_eq_left hlt.le]
      have hdiv : 2 ^ (Papers.arxiv_2508_19392.ell (M x) - k x) / 2 =
          2 ^ (Papers.arxiv_2508_19392.ell (M x) - k x - 1) := by
        have hpos : 0 < Papers.arxiv_2508_19392.ell (M x) - k x := by omega
        conv_lhs => rw [← Nat.sub_add_cancel hpos, pow_succ']
        exact Nat.mul_div_right _ (by decide)
      rw [hdiv, ell_two_pow]; omega
    · by_cases heq : k x = Papers.arxiv_2508_19392.ell (M x)
      · rw [heq, ite_eq_left le_rfl]; simp
      · have hgt : ¬k x ≤ Papers.arxiv_2508_19392.ell (M x) := by omega
        rw [ite_eq_right hgt]; simp; omega

/-- Clamping `k(x)` to `min (k x) (ℓ(M x)) = ℓ(M x) - (ℓ(M x) - k x)` in `CloteA0`. -/
theorem minEll {p : ℕ} {M k : (Fin p → ℕ) → ℕ}
    (hM : Generated base S M) (hk : Generated base S k) :
    Generated base S (fun x => min (k x) (Papers.arxiv_2508_19392.ell (M x))) :=
  (H.subEll hM (H.subEll hM hk)).of_eq fun x => by omega

/-- Bounded power of two `2^(min (k x) (ℓ(M x)))` in `CloteA0`. -/
theorem pow2Clamped {p : ℕ} {M k : (Fin p → ℕ) → ℕ}
    (hM : Generated base S M) (hk : Generated base S k) :
    Generated base S (fun x => 2 ^ min (k x) (Papers.arxiv_2508_19392.ell (M x))) :=
  (H.pow2Rev hM (H.subEll hM (H.minEll hM hk))).of_eq fun x => by
    have h1 : Papers.arxiv_2508_19392.ell (M x) -
        min (k x) (Papers.arxiv_2508_19392.ell (M x)) ≤
        Papers.arxiv_2508_19392.ell (M x) := Nat.sub_le _ _
    rw [ite_eq_left h1]
    congr 1; omega

/-- Standard-order bit reconstruction `∑_{j < ℓ(M(x))} b(j, x) * 2^j` in `CloteA0`. -/
theorem bitReconstruct {p : ℕ} {M : (Fin p → ℕ) → ℕ} {b : (Fin (p + 1) → ℕ) → ℕ}
    (hM : Generated base S M) (hb : Generated base S b)
    (h01 : ∀ j x, b (Fin.cons j x) ≤ 1) :
    Generated base S (fun x =>
      ∑ j ∈ range (Papers.arxiv_2508_19392.ell (M x)), b (Fin.cons j x) * 2 ^ j) := by
  have hP : Generated base S (fun v : Fin (p + 1) → ℕ =>
      if v 0 = 0 then 0 else
        b (Fin.cons (Papers.arxiv_2508_19392.ell (M (Fin.tail v)) - v 0) (Fin.tail v))) := by
    have hsub := H.subEll (Generated.reindex hM Fin.succ) (.proj 0)
    have hval := Generated.apply_cons hb hsub (fun j => .proj j.succ)
    exact H.cond01 (.proj 0) (H.zero (p + 1)) hval (fun _ => Nat.zero_le 1) (fun _ => h01 _ _)
  refine (H.crnRevSum hM hP (fun j x => by
    by_cases hj : j = 0
    · simp [hj]
    · simp [hj, h01])).of_eq fun x => ?_
  rw [Finset.sum_range_succ']
  simp only [Fin.cons_zero, ↓reduceIte, zero_mul, add_zero, Nat.succ_ne_zero, Fin.tail_cons]
  have hrew : ∀ k ∈ range (Papers.arxiv_2508_19392.ell (M x)),
      b (Fin.cons (Papers.arxiv_2508_19392.ell (M x) - (k + 1)) x) *
        2 ^ (Papers.arxiv_2508_19392.ell (M x) - (k + 1)) =
      b (Fin.cons (Papers.arxiv_2508_19392.ell (M x) - 1 - k) x) *
        2 ^ (Papers.arxiv_2508_19392.ell (M x) - 1 - k) := by
    intro k _; rw [show Papers.arxiv_2508_19392.ell (M x) - (k + 1) =
      Papers.arxiv_2508_19392.ell (M x) - 1 - k by omega]
  rw [Finset.sum_congr rfl hrew]
  exact Finset.sum_range_reflect (fun j => b (Fin.cons j x) * 2 ^ j) _

/-- Clamped weak-order indicator `a ≤ min (b, ℓ(M))` in `CloteA0`. -/
theorem leIndClamped {p : ℕ} {M a b : (Fin p → ℕ) → ℕ}
    (hM : Generated base S M) (ha : Generated base S a) (hb : Generated base S b) :
    Generated base S (fun x =>
      if a x ≤ min (b x) (Papers.arxiv_2508_19392.ell (M x)) then 1 else 0) := by
  have hpowB := H.pow2Clamped hM hb
  refine (H.sg (H.pow2Rev (H.div2 hpowB) ha)).of_eq fun x => ?_
  set c := min (b x) (Papers.arxiv_2508_19392.ell (M x))
  have hell : Papers.arxiv_2508_19392.ell (2 ^ c / 2) = c := by
    cases hc : c with
    | zero => simp
    | succ k =>
      have hdiv : 2 ^ (k + 1) / 2 = 2 ^ k := by
        rw [pow_succ']; exact Nat.mul_div_right _ (by decide)
      rw [hdiv, ell_two_pow]
  rw [hell]
  by_cases h : a x ≤ c
  · rw [ite_eq_left h, ite_eq_left h]
    exact sgNat_pos (Nat.two_pow_pos _)
  · rw [ite_eq_right h, ite_eq_right h, sgNat_zero]

/-- Clamped strict-order indicator `a < min (b, ℓ(M))` in `CloteA0`. -/
theorem ltIndClamped {p : ℕ} {M a b : (Fin p → ℕ) → ℕ}
    (hM : Generated base S M) (ha : Generated base S a) (hb : Generated base S b) :
    Generated base S (fun x =>
      if a x < min (b x) (Papers.arxiv_2508_19392.ell (M x)) then 1 else 0) :=
  (H.and01 (H.leIndClamped hM ha hb) (H.cosg (H.eqInd ha (H.minEll hM hb)))).of_eq fun x => by
    set c := min (b x) (Papers.arxiv_2508_19392.ell (M x))
    by_cases hlt : a x < c
    · have hle : a x ≤ c := hlt.le
      have hne : a x ≠ c := hlt.ne
      simp [hlt, hle, hne]
    · by_cases heq : a x = c
      · simp [heq, cosgNat_pos Nat.one_pos]
      · have hnotle : ¬a x ≤ c := by omega
        simp [hlt, hnotle]

/-- General strict-order indicator `a < b` for arbitrary `a, b : ℕ` in `CloteA0`. -/
theorem ltInd {p : ℕ} {a b : (Fin p → ℕ) → ℕ}
    (ha : Generated base S a) (hb : Generated base S b) :
    Generated base S (fun x => if a x < b x then 1 else 0) := by
  classical
  let M : (Fin p → ℕ) → ℕ := fun x =>
    Papers.arxiv_2508_19392.smash (2 ^ Papers.arxiv_2508_19392.ell (a x))
      (2 ^ Papers.arxiv_2508_19392.ell (b x))
  have hM : Generated base S M := H.smash (H.twoPowEll ha) (H.twoPowEll hb)
  have hM2 : Generated base S (fun w : Fin (p + 2) → ℕ => M (fun r => w r.succ.succ)) :=
    Generated.reindex hM (fun r => r.succ.succ)
  have hEqAbove := H.ind_imp (H.ltIndClamped hM2 (.proj 1) (.proj 0))
    (H.eq01 (H.bitFun (Generated.reindex ha (fun r => r.succ.succ)) (.proj 0))
      (H.bitFun (Generated.reindex hb (fun r => r.succ.succ)) (.proj 0))
      (fun _ => bitFun_le_one _ _) (fun _ => bitFun_le_one _ _))
  have hAllAbove : Generated base S (fun v : Fin (p + 1) → ℕ =>
      if (∀ i ≤ Papers.arxiv_2508_19392.ell (M (Fin.tail v)),
          v 0 < i → Papers.arxiv_2508_19392.bitFun (a (Fin.tail v)) i =
            Papers.arxiv_2508_19392.bitFun (b (Fin.tail v)) i) then 1 else 0) :=
    (H.ind_forall (Generated.reindex hM Fin.succ) hEqAbove).of_eq fun v => by
      have hiff : (∀ i ≤ Papers.arxiv_2508_19392.ell (M (Fin.tail v)),
          v 0 < min i (Papers.arxiv_2508_19392.ell (M (Fin.tail v))) →
            Papers.arxiv_2508_19392.bitFun (a (Fin.tail v)) i =
              Papers.arxiv_2508_19392.bitFun (b (Fin.tail v)) i) ↔
          ∀ i ≤ Papers.arxiv_2508_19392.ell (M (Fin.tail v)),
            v 0 < i → Papers.arxiv_2508_19392.bitFun (a (Fin.tail v)) i =
              Papers.arxiv_2508_19392.bitFun (b (Fin.tail v)) i :=
        forall₂_congr fun i hi => by rw [min_eq_left hi]
      change (if (∀ i ≤ Papers.arxiv_2508_19392.ell (M (Fin.tail v)),
          v 0 < min i (Papers.arxiv_2508_19392.ell (M (Fin.tail v))) →
            Papers.arxiv_2508_19392.bitFun (a (Fin.tail v)) i =
              Papers.arxiv_2508_19392.bitFun (b (Fin.tail v)) i) then 1 else 0) = _
      exact if_congr hiff rfl rfl
  have ha0 : Generated base S (fun v : Fin (p + 1) → ℕ =>
      if Papers.arxiv_2508_19392.bitFun (a (Fin.tail v)) (v 0) = 0 then 1 else 0) :=
    (H.cosg (H.bitFun (Generated.reindex ha Fin.succ) (.proj 0))).of_eq fun v => by
      have := bitFun_le_one (a (Fin.tail v)) (v 0)
      change cosgNat (Papers.arxiv_2508_19392.bitFun (a (Fin.tail v)) (v 0)) = _
      interval_cases Papers.arxiv_2508_19392.bitFun (a (Fin.tail v)) (v 0) <;>
        simp [cosgNat_eq_sub, sgNat_eq_ite]
  have hb1 : Generated base S (fun v : Fin (p + 1) → ℕ =>
      if Papers.arxiv_2508_19392.bitFun (b (Fin.tail v)) (v 0) = 1 then 1 else 0) :=
    (H.bitFun (Generated.reindex hb Fin.succ) (.proj 0)).of_eq fun v => by
      have := bitFun_le_one (b (Fin.tail v)) (v 0)
      change Papers.arxiv_2508_19392.bitFun (b (Fin.tail v)) (v 0) = _
      interval_cases Papers.arxiv_2508_19392.bitFun (b (Fin.tail v)) (v 0) <;> simp
  have hWit := H.ind_and ha0 (H.ind_and hb1 hAllAbove)
  refine (H.ind_exists hM hWit).of_eq fun x => ?_
  have hbound : Papers.arxiv_2508_19392.ell (a x) ≤ Papers.arxiv_2508_19392.ell (M x) ∧
      Papers.arxiv_2508_19392.ell (b x) ≤ Papers.arxiv_2508_19392.ell (M x) := by
    simp only [M, smash_eq_pow, ell_two_pow]
    constructor <;> nlinarith
  exact if_congr (lt_iff_exists_msb_diff (a x) (b x) (Papers.arxiv_2508_19392.ell (M x))
    hbound.1 hbound.2).symm rfl rfl

/-- Conditional `ifNat c t e` in `CloteA0` via bit-by-bit `bitReconstruct`. -/
theorem ifNat {p : ℕ} {c t e : (Fin p → ℕ) → ℕ}
    (hc : Generated base S c) (ht : Generated base S t) (he : Generated base S e) :
    Generated base S (fun x => Papers.arxiv_2508_19392.ifNat (c x) (t x) (e x)) := by
  let M : (Fin p → ℕ) → ℕ := fun x =>
    Papers.arxiv_2508_19392.smash (2 ^ Papers.arxiv_2508_19392.ell (t x))
      (2 ^ Papers.arxiv_2508_19392.ell (e x))
  have hM : Generated base S M := H.smash (H.twoPowEll ht) (H.twoPowEll he)
  have hb : Generated base S (fun v : Fin (p + 1) → ℕ =>
      if c (Fin.tail v) = 0 then
        Papers.arxiv_2508_19392.bitFun (t (Fin.tail v)) (v 0)
      else Papers.arxiv_2508_19392.bitFun (e (Fin.tail v)) (v 0)) :=
    H.cond01 (Generated.reindex hc Fin.succ)
      (H.bitFun (Generated.reindex ht Fin.succ) (.proj 0))
      (H.bitFun (Generated.reindex he Fin.succ) (.proj 0))
      (fun _ => bitFun_le_one _ _) (fun _ => bitFun_le_one _ _)
  refine (H.bitReconstruct hM hb (fun j x => by
    split_ifs <;> exact bitFun_le_one _ _)).of_eq fun x => ?_
  have hbound : Papers.arxiv_2508_19392.ell (t x) ≤ Papers.arxiv_2508_19392.ell (M x) ∧
      Papers.arxiv_2508_19392.ell (e x) ≤ Papers.arxiv_2508_19392.ell (M x) := by
    simp only [M, smash_eq_pow, ell_two_pow]
    constructor <;> nlinarith
  simp only [Fin.cons_zero, Fin.tail_cons]
  rw [ifNat_eq_ite]
  by_cases hc0 : c x = 0
  · simp only [hc0, ↓reduceIte]
    conv_rhs => rw [← sum_bitFun_mul_two_pow (t x)]
    exact (Finset.sum_subset (Finset.range_mono hbound.1) fun j _ hj => by
      have hge : Papers.arxiv_2508_19392.ell (t x) ≤ j := by
        simp only [Finset.mem_range] at hj; omega
      simp [bitFun_eq_zero_of_ell_le hge]).symm
  · simp only [hc0, ↓reduceIte]
    conv_rhs => rw [← sum_bitFun_mul_two_pow (e x)]
    exact (Finset.sum_subset (Finset.range_mono hbound.2) fun j _ hj => by
      have hge : Papers.arxiv_2508_19392.ell (e x) ≤ j := by
        simp only [Finset.mem_range] at hj; omega
      simp [bitFun_eq_zero_of_ell_le hge]).symm

/-- Carry-lookahead addition `a + b` in `CloteA0`. -/
theorem add {p : ℕ} {a b : (Fin p → ℕ) → ℕ}
    (ha : Generated base S a) (hb : Generated base S b) :
    Generated base S (fun x => a x + b x) := by
  classical
  let M : (Fin p → ℕ) → ℕ := fun x =>
    Papers.arxiv_2508_19392.smash (2 ^ Papers.arxiv_2508_19392.ell (a x))
      (2 ^ Papers.arxiv_2508_19392.ell (b x))
  have hM : Generated base S M := H.smash (H.twoPowEll ha) (H.twoPowEll hb)
  have hM3 : Generated base S (fun w : Fin (p + 3) → ℕ => M (fun r => w r.succ.succ.succ)) :=
    Generated.reindex hM (fun r => r.succ.succ.succ)
  have ha3 : Generated base S (fun w : Fin (p + 3) → ℕ =>
      if Papers.arxiv_2508_19392.bitFun (a (fun r => w r.succ.succ.succ)) (w 0) = 1
        then 1 else 0) :=
    (H.bitFun (Generated.reindex ha (fun r => r.succ.succ.succ)) (.proj 0)).of_eq fun w => by
      have := bitFun_le_one (a (fun r => w r.succ.succ.succ)) (w 0)
      interval_cases Papers.arxiv_2508_19392.bitFun (a (fun r => w r.succ.succ.succ)) (w 0) <;>
        simp
  have hb3 : Generated base S (fun w : Fin (p + 3) → ℕ =>
      if Papers.arxiv_2508_19392.bitFun (b (fun r => w r.succ.succ.succ)) (w 0) = 1
        then 1 else 0) :=
    (H.bitFun (Generated.reindex hb (fun r => r.succ.succ.succ)) (.proj 0)).of_eq fun w => by
      have := bitFun_le_one (b (fun r => w r.succ.succ.succ)) (w 0)
      interval_cases Papers.arxiv_2508_19392.bitFun (b (fun r => w r.succ.succ.succ)) (w 0) <;>
        simp
  have hPropBit := H.ind_imp
    (H.ind_and (H.ltIndClamped hM3 (.proj 1) (.proj 0)) (H.ltIndClamped hM3 (.proj 0) (.proj 2)))
    (H.ind_or ha3 hb3)
  have hAllProp := H.ind_forall (Generated.reindex hM (fun r => r.succ.succ)) hPropBit
  have hM2 : Generated base S (fun w : Fin (p + 2) → ℕ => M (fun r => w r.succ.succ)) :=
    Generated.reindex hM (fun r => r.succ.succ)
  have ha2 : Generated base S (fun w : Fin (p + 2) → ℕ =>
      if Papers.arxiv_2508_19392.bitFun (a (fun r => w r.succ.succ)) (w 0) = 1 then 1 else 0) :=
    (H.bitFun (Generated.reindex ha (fun r => r.succ.succ)) (.proj 0)).of_eq fun w => by
      have := bitFun_le_one (a (fun r => w r.succ.succ)) (w 0)
      interval_cases Papers.arxiv_2508_19392.bitFun (a (fun r => w r.succ.succ)) (w 0) <;> simp
  have hb2 : Generated base S (fun w : Fin (p + 2) → ℕ =>
      if Papers.arxiv_2508_19392.bitFun (b (fun r => w r.succ.succ)) (w 0) = 1 then 1 else 0) :=
    (H.bitFun (Generated.reindex hb (fun r => r.succ.succ)) (.proj 0)).of_eq fun w => by
      have := bitFun_le_one (b (fun r => w r.succ.succ)) (w 0)
      interval_cases Papers.arxiv_2508_19392.bitFun (b (fun r => w r.succ.succ)) (w 0) <;> simp
  have hCarryWit := H.ind_and (H.ltIndClamped hM2 (.proj 0) (.proj 1))
    (H.ind_and ha2 (H.ind_and hb2 hAllProp))
  have hCarry : Generated base S (fun v : Fin (p + 1) → ℕ =>
      carryBit (a (Fin.tail v)) (b (Fin.tail v))
        (min (v 0) (Papers.arxiv_2508_19392.ell (M (Fin.tail v))))) :=
    (H.ind_exists (Generated.reindex hM Fin.succ) hCarryWit).of_eq fun v => by
      set x := Fin.tail v
      set j := min (v 0) (Papers.arxiv_2508_19392.ell (M x))
      have hjM : j ≤ Papers.arxiv_2508_19392.ell (M x) := min_le_right _ _
      have hiff : (∃ k ≤ Papers.arxiv_2508_19392.ell (M x),
          k < j ∧ Papers.arxiv_2508_19392.bitFun (a x) k = 1 ∧
            Papers.arxiv_2508_19392.bitFun (b x) k = 1 ∧
            ∀ i ≤ Papers.arxiv_2508_19392.ell (M x),
              k < min i (Papers.arxiv_2508_19392.ell (M x)) ∧ i < j →
                Papers.arxiv_2508_19392.bitFun (a x) i = 1 ∨
                Papers.arxiv_2508_19392.bitFun (b x) i = 1) ↔
          ∃ k < j, Papers.arxiv_2508_19392.bitFun (a x) k = 1 ∧
            Papers.arxiv_2508_19392.bitFun (b x) k = 1 ∧
            ∀ i, k < i → i < j →
              Papers.arxiv_2508_19392.bitFun (a x) i = 1 ∨
              Papers.arxiv_2508_19392.bitFun (b x) i = 1 := by
        constructor
        · rintro ⟨k, _, hkj, h1, h2, hall⟩
          refine ⟨k, hkj, h1, h2, fun i hki hij => hall i (by omega) ⟨?_, hij⟩⟩
          rwa [min_eq_left (by omega)]
        · rintro ⟨k, hkj, h1, h2, hall⟩
          refine ⟨k, by omega, hkj, h1, h2, fun i hiM hcond => ?_⟩
          rw [min_eq_left hiM] at hcond
          exact hall i hcond.1 hcond.2
      unfold carryBit
      exact if_congr hiff rfl rfl
  have hba := H.bitFun (Generated.reindex ha Fin.succ) (.proj 0)
  have hbb := H.bitFun (Generated.reindex hb Fin.succ) (.proj 0)
  have hSumBit := H.xor01 (H.xor01 hba hbb (fun _ => bitFun_le_one _ _)
    (fun _ => bitFun_le_one _ _)) hCarry
    (fun _ => by omega) (fun _ => by unfold carryBit; split_ifs <;> omega)
  refine (H.bitReconstruct hM hSumBit (fun _ _ => by omega)).of_eq fun x => ?_
  have hL : Papers.arxiv_2508_19392.ell (a x) + 1 ≤ Papers.arxiv_2508_19392.ell (M x) ∧
      Papers.arxiv_2508_19392.ell (b x) + 1 ≤ Papers.arxiv_2508_19392.ell (M x) := by
    simp only [M, smash_eq_pow, ell_two_pow]
    constructor <;> nlinarith
  have hsum_eq : ∑ j ∈ range (Papers.arxiv_2508_19392.ell (M x)),
      ((Papers.arxiv_2508_19392.bitFun (a x) j +
          Papers.arxiv_2508_19392.bitFun (b x) j) % 2 +
        carryBit (a x) (b x) (min j (Papers.arxiv_2508_19392.ell (M x)))) % 2 * 2 ^ j =
      ∑ j ∈ range (Papers.arxiv_2508_19392.ell (M x)),
        ((Papers.arxiv_2508_19392.bitFun (a x) j +
          Papers.arxiv_2508_19392.bitFun (b x) j + carryBit (a x) (b x) j) % 2) * 2 ^ j := by
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [min_eq_left (Finset.mem_range.mp hj).le]
    congr 1; omega
  simp only [Fin.cons_zero, Fin.tail_cons, Fin.cons_succ]
  rw [hsum_eq]
  have hmod := add_mod_two_pow_eq_sum_carryBit (a x) (b x) (Papers.arxiv_2508_19392.ell (M x))
  have ha_lt : a x < 2 ^ (Papers.arxiv_2508_19392.ell (M x) - 1) :=
    (lt_two_pow_ell (a x)).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  have hb_lt : b x < 2 ^ (Papers.arxiv_2508_19392.ell (M x) - 1) :=
    (lt_two_pow_ell (b x)).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  have hpow : 2 ^ Papers.arxiv_2508_19392.ell (M x) =
      2 * 2 ^ (Papers.arxiv_2508_19392.ell (M x) - 1) := by
    have hpos : 0 < Papers.arxiv_2508_19392.ell (M x) := by omega
    conv_lhs => rw [← Nat.sub_add_cancel hpos, pow_succ']
  have hab_lt : a x + b x < 2 ^ Papers.arxiv_2508_19392.ell (M x) := by omega
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hmod
  have hc0 : carryBit (a x) (b x) (Papers.arxiv_2508_19392.ell (M x)) = 0 := by
    have hle1 : carryBit (a x) (b x) (Papers.arxiv_2508_19392.ell (M x)) ≤ 1 := by
      unfold carryBit; split_ifs <;> omega
    interval_cases carryBit (a x) (b x) (Papers.arxiv_2508_19392.ell (M x))
    · rfl
    · rw [one_mul] at hmod; omega
  rw [hc0, zero_mul, add_zero] at hmod
  exact hmod.symm

/-- Borrow-lookahead truncated subtraction `a - b` in `CloteA0`. -/
theorem sub {p : ℕ} {a b : (Fin p → ℕ) → ℕ}
    (ha : Generated base S a) (hb : Generated base S b) :
    Generated base S (fun x => a x - b x) := by
  classical
  let M : (Fin p → ℕ) → ℕ := fun x =>
    Papers.arxiv_2508_19392.smash (2 ^ Papers.arxiv_2508_19392.ell (a x))
      (2 ^ Papers.arxiv_2508_19392.ell (b x))
  have hM : Generated base S M := H.smash (H.twoPowEll ha) (H.twoPowEll hb)
  have hM3 : Generated base S (fun w : Fin (p + 3) → ℕ => M (fun r => w r.succ.succ.succ)) :=
    Generated.reindex hM (fun r => r.succ.succ.succ)
  have hPropBit := H.ind_imp
    (H.ind_and (H.ltIndClamped hM3 (.proj 1) (.proj 0)) (H.ltIndClamped hM3 (.proj 0) (.proj 2)))
    (H.eq01 (H.bitFun (Generated.reindex ha (fun r => r.succ.succ.succ)) (.proj 0))
      (H.bitFun (Generated.reindex hb (fun r => r.succ.succ.succ)) (.proj 0))
      (fun _ => bitFun_le_one _ _) (fun _ => bitFun_le_one _ _))
  have hAllProp := H.ind_forall (Generated.reindex hM (fun r => r.succ.succ)) hPropBit
  have hM2 : Generated base S (fun w : Fin (p + 2) → ℕ => M (fun r => w r.succ.succ)) :=
    Generated.reindex hM (fun r => r.succ.succ)
  have ha2 : Generated base S (fun w : Fin (p + 2) → ℕ =>
      if Papers.arxiv_2508_19392.bitFun (a (fun r => w r.succ.succ)) (w 0) = 0 then 1 else 0) :=
    (H.cosg (H.bitFun (Generated.reindex ha (fun r => r.succ.succ)) (.proj 0))).of_eq fun w => by
      have := bitFun_le_one (a (fun r => w r.succ.succ)) (w 0)
      interval_cases Papers.arxiv_2508_19392.bitFun (a (fun r => w r.succ.succ)) (w 0) <;>
        simp [cosgNat_eq_sub, sgNat_eq_ite]
  have hb2 : Generated base S (fun w : Fin (p + 2) → ℕ =>
      if Papers.arxiv_2508_19392.bitFun (b (fun r => w r.succ.succ)) (w 0) = 1 then 1 else 0) :=
    (H.bitFun (Generated.reindex hb (fun r => r.succ.succ)) (.proj 0)).of_eq fun w => by
      have := bitFun_le_one (b (fun r => w r.succ.succ)) (w 0)
      interval_cases Papers.arxiv_2508_19392.bitFun (b (fun r => w r.succ.succ)) (w 0) <;> simp
  have hBorrowWit := H.ind_and (H.ltIndClamped hM2 (.proj 0) (.proj 1))
    (H.ind_and ha2 (H.ind_and hb2 hAllProp))
  have hBorrow : Generated base S (fun v : Fin (p + 1) → ℕ =>
      borrowBit (a (Fin.tail v)) (b (Fin.tail v))
        (min (v 0) (Papers.arxiv_2508_19392.ell (M (Fin.tail v))))) :=
    (H.ind_exists (Generated.reindex hM Fin.succ) hBorrowWit).of_eq fun v => by
      set x := Fin.tail v
      set j := min (v 0) (Papers.arxiv_2508_19392.ell (M x))
      have hjM : j ≤ Papers.arxiv_2508_19392.ell (M x) := min_le_right _ _
      have hiff : (∃ k ≤ Papers.arxiv_2508_19392.ell (M x),
          k < j ∧ Papers.arxiv_2508_19392.bitFun (a x) k = 0 ∧
            Papers.arxiv_2508_19392.bitFun (b x) k = 1 ∧
            ∀ i ≤ Papers.arxiv_2508_19392.ell (M x),
              k < min i (Papers.arxiv_2508_19392.ell (M x)) ∧ i < j →
                Papers.arxiv_2508_19392.bitFun (a x) i =
                Papers.arxiv_2508_19392.bitFun (b x) i) ↔
          ∃ k < j, Papers.arxiv_2508_19392.bitFun (a x) k = 0 ∧
            Papers.arxiv_2508_19392.bitFun (b x) k = 1 ∧
            ∀ i, k < i → i < j →
              Papers.arxiv_2508_19392.bitFun (a x) i =
              Papers.arxiv_2508_19392.bitFun (b x) i := by
        constructor
        · rintro ⟨k, _, hkj, h1, h2, hall⟩
          refine ⟨k, hkj, h1, h2, fun i hki hij => hall i (by omega) ⟨?_, hij⟩⟩
          rwa [min_eq_left (by omega)]
        · rintro ⟨k, hkj, h1, h2, hall⟩
          refine ⟨k, by omega, hkj, h1, h2, fun i hiM hcond => ?_⟩
          rw [min_eq_left hiM] at hcond
          exact hall i hcond.1 hcond.2
      unfold borrowBit
      exact if_congr hiff rfl rfl
  have hba := H.bitFun (Generated.reindex ha Fin.succ) (.proj 0)
  have hbb := H.bitFun (Generated.reindex hb Fin.succ) (.proj 0)
  have hDiffBit := H.xor01 (H.xor01 hba hbb (fun _ => bitFun_le_one _ _)
    (fun _ => bitFun_le_one _ _)) hBorrow
    (fun _ => by omega) (fun _ => by unfold borrowBit; split_ifs <;> omega)
  have hRawSub := H.bitReconstruct hM hDiffBit (fun _ _ => by omega)
  refine (H.ifNat (H.ltInd ha hb) hRawSub (H.zero p)).of_eq fun x => ?_
  rw [ifNat_eq_ite]
  by_cases hlt : a x < b x
  · rw [ite_eq_left hlt, ite_eq_right (by omega)]; omega
  · rw [ite_eq_right hlt, ite_eq_left rfl]
    have hL : Papers.arxiv_2508_19392.ell (a x) ≤ Papers.arxiv_2508_19392.ell (M x) ∧
        Papers.arxiv_2508_19392.ell (b x) ≤ Papers.arxiv_2508_19392.ell (M x) := by
      simp only [M, smash_eq_pow, ell_two_pow]
      constructor <;> nlinarith
    have hsum_eq : ∑ j ∈ range (Papers.arxiv_2508_19392.ell (M x)),
        ((Papers.arxiv_2508_19392.bitFun (a x) j +
            Papers.arxiv_2508_19392.bitFun (b x) j) % 2 +
          borrowBit (a x) (b x) (min j (Papers.arxiv_2508_19392.ell (M x)))) % 2 * 2 ^ j =
        ∑ j ∈ range (Papers.arxiv_2508_19392.ell (M x)),
          ((Papers.arxiv_2508_19392.bitFun (a x) j +
            Papers.arxiv_2508_19392.bitFun (b x) j + borrowBit (a x) (b x) j) % 2) * 2 ^ j := by
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [min_eq_left (Finset.mem_range.mp hj).le]
      congr 1; omega
    simp only [Fin.cons_zero, Fin.tail_cons, Fin.cons_succ]
    rw [hsum_eq]
    have hmod := sub_mod_two_pow_eq_sum_borrowBit (a x) (b x) (Papers.arxiv_2508_19392.ell (M x))
    have ha_lt : a x < 2 ^ Papers.arxiv_2508_19392.ell (M x) :=
      (lt_two_pow_ell (a x)).trans_le (Nat.pow_le_pow_right (by decide) hL.1)
    have hb_lt : b x < 2 ^ Papers.arxiv_2508_19392.ell (M x) :=
      (lt_two_pow_ell (b x)).trans_le (Nat.pow_le_pow_right (by decide) hL.2)
    rw [Nat.mod_eq_of_lt ha_lt, Nat.mod_eq_of_lt hb_lt] at hmod
    have hsum_lt : (∑ u ∈ range (Papers.arxiv_2508_19392.ell (M x)),
        ((Papers.arxiv_2508_19392.bitFun (a x) u + Papers.arxiv_2508_19392.bitFun (b x) u +
          borrowBit (a x) (b x) u) % 2) * 2 ^ u) <
        2 ^ Papers.arxiv_2508_19392.ell (M x) :=
      sum_bit_lt_two_pow _ _ (fun _ _ => by omega)
    have hbr0 : borrowBit (a x) (b x) (Papers.arxiv_2508_19392.ell (M x)) = 0 := by
      have hle1 : borrowBit (a x) (b x) (Papers.arxiv_2508_19392.ell (M x)) ≤ 1 := by
        unfold borrowBit; split_ifs <;> omega
      interval_cases borrowBit (a x) (b x) (Papers.arxiv_2508_19392.ell (M x))
      · rfl
      · rw [one_mul] at hmod; omega
    rw [hbr0, zero_mul, add_zero] at hmod
    omega

/-- Small-number multiplication `a * b` for `a, b ≤ ℓ(M)` in `CloteA0`. -/
theorem smallMul {p : ℕ} {M a b : (Fin p → ℕ) → ℕ}
    (hM : Generated base S M) (ha : Generated base S a) (hb : Generated base S b)
    (hleA : ∀ x, a x ≤ Papers.arxiv_2508_19392.ell (M x))
    (hleB : ∀ x, b x ≤ Papers.arxiv_2508_19392.ell (M x)) :
    Generated base S (fun x => a x * b x) := by
  have h1 := H.sub (H.pow2Clamped hM ha) (H.one p)
  have h2 := H.sub (H.pow2Clamped hM hb) (H.one p)
  exact (H.sub (H.ell (H.smash h1 h2)) (H.one p)).of_eq fun x => by
    rw [min_eq_left (hleA x), min_eq_left (hleB x), smash_eq_pow]
    have ha' : Papers.arxiv_2508_19392.ell (2 ^ a x - 1) = a x := ell_alpha _
    have hb' : Papers.arxiv_2508_19392.ell (2 ^ b x - 1) = b x := ell_alpha _
    rw [ha', hb', ell_two_pow]; omega

/-- Left shift `2^s * g` for `s ≤ ℓ(M)` in `CloteA0`. -/
theorem shiftLeft {p : ℕ} {M s g : (Fin p → ℕ) → ℕ}
    (hM : Generated base S M) (hs : Generated base S s) (hg : Generated base S g)
    (hsM : ∀ x, s x ≤ Papers.arxiv_2508_19392.ell (M x)) :
    Generated base S (fun x => 2 ^ s x * g x) := by
  let N : (Fin p → ℕ) → ℕ := fun x =>
    Papers.arxiv_2508_19392.smash (2 ^ Papers.arxiv_2508_19392.ell (M x))
      (2 ^ Papers.arxiv_2508_19392.ell (g x))
  have hN : Generated base S N := H.smash (H.twoPowEll hM) (H.twoPowEll hg)
  have hb : Generated base S (fun v : Fin (p + 1) → ℕ =>
      if v 0 < s (Fin.tail v) then 0 else
        Papers.arxiv_2508_19392.bitFun (g (Fin.tail v)) (v 0 - s (Fin.tail v))) :=
    H.cond01 (H.ltInd (.proj 0) (Generated.reindex hs Fin.succ))
      (H.bitFun (Generated.reindex hg Fin.succ) (H.sub (.proj 0) (Generated.reindex hs Fin.succ)))
      (H.zero (p + 1)) (fun _ => bitFun_le_one _ _) (fun _ => Nat.zero_le 1) |>.of_eq fun v => by
        have htail : (fun j : Fin p => v j.succ) = Fin.tail v := rfl
        rw [htail]
        by_cases h : v 0 < s (Fin.tail v) <;> simp [h]
  refine (H.bitReconstruct hN hb (fun j x => by
    split_ifs <;> [exact Nat.zero_le 1; exact bitFun_le_one _ _])).of_eq fun x => ?_
  simp only [Fin.cons_zero, Fin.tail_cons]
  have hN_ge : s x + Papers.arxiv_2508_19392.ell (g x) ≤ Papers.arxiv_2508_19392.ell (N x) := by
    have := hsM x
    simp only [N, smash_eq_pow, ell_two_pow]
    nlinarith
  have hsplit : ∑ j ∈ range (Papers.arxiv_2508_19392.ell (N x)),
      (if j < s x then 0 else Papers.arxiv_2508_19392.bitFun (g x) (j - s x)) * 2 ^ j =
      ∑ j ∈ range (s x + Papers.arxiv_2508_19392.ell (g x)),
        (if j < s x then 0 else Papers.arxiv_2508_19392.bitFun (g x) (j - s x)) * 2 ^ j := by
    refine (Finset.sum_subset (Finset.range_mono hN_ge) fun j _ hj => ?_).symm
    have hjge : s x + Papers.arxiv_2508_19392.ell (g x) ≤ j := by
      simp only [Finset.mem_range] at hj; omega
    rw [ite_eq_right (by omega), bitFun_eq_zero_of_ell_le (by omega), zero_mul]
  rw [hsplit, Finset.sum_range_add]
  have hlow : ∑ j ∈ range (s x),
      (if j < s x then 0 else Papers.arxiv_2508_19392.bitFun (g x) (j - s x)) * 2 ^ j = 0 :=
    Finset.sum_eq_zero fun j hj => by rw [ite_eq_left (Finset.mem_range.mp hj), zero_mul]
  rw [hlow, zero_add]
  have hhi : ∑ j ∈ range (Papers.arxiv_2508_19392.ell (g x)),
      (if s x + j < s x then 0 else Papers.arxiv_2508_19392.bitFun (g x) (s x + j - s x)) *
        2 ^ (s x + j) =
      2 ^ s x * ∑ j ∈ range (Papers.arxiv_2508_19392.ell (g x)),
        Papers.arxiv_2508_19392.bitFun (g x) j * 2 ^ j := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [ite_eq_right (by omega), Nat.add_sub_cancel_left, pow_add]; ring
  rw [hhi, sum_bitFun_mul_two_pow]

/-- Right shift `g / 2^s` in `CloteA0`. -/
theorem shiftRight {p : ℕ} {s g : (Fin p → ℕ) → ℕ}
    (hs : Generated base S s) (hg : Generated base S g) :
    Generated base S (fun x => g x / 2 ^ s x) := by
  have hb : Generated base S (fun v : Fin (p + 1) → ℕ =>
      Papers.arxiv_2508_19392.bitFun (g (Fin.tail v)) (v 0 + s (Fin.tail v))) :=
    H.bitFun (Generated.reindex hg Fin.succ) (H.add (.proj 0) (Generated.reindex hs Fin.succ))
  refine (H.bitReconstruct hg hb (fun _ _ => bitFun_le_one _ _)).of_eq fun x => ?_
  simp only [Fin.cons_zero, Fin.tail_cons]
  have hbit : ∀ j, Papers.arxiv_2508_19392.bitFun (g x) (j + s x) =
      Papers.arxiv_2508_19392.bitFun (g x / 2 ^ s x) j := fun j => by
    simp only [bitFun_eq_div_mod, Nat.div_div_eq_div_mul, pow_add, mul_comm]
  simp_rw [hbit]
  have hle : Papers.arxiv_2508_19392.ell (g x / 2 ^ s x) ≤ Papers.arxiv_2508_19392.ell (g x) :=
    ell_mono (Nat.div_le_self _ _)
  conv_rhs => rw [← sum_bitFun_mul_two_pow (g x / 2 ^ s x)]
  exact (Finset.sum_subset (Finset.range_mono hle) fun j _ hj => by
    have hjge : Papers.arxiv_2508_19392.ell (g x / 2 ^ s x) ≤ j := by
      simp only [Finset.mem_range] at hj; omega
    simp [bitFun_eq_zero_of_ell_le hjge]).symm

/-- Closure of `CloteA0` under `ℓ-ODE₃`. -/
theorem of_lenODE3 {p : ℕ} {g : (Fin p → ℕ) → ℕ} {f : ℕ → (Fin p → ℕ) → ℕ}
    (hg : Generated base S g) (hf : IsLenODE3 g f) :
    Generated base S (fun v : Fin (p + 1) → ℕ => f (v 0) (Fin.tail v)) :=
  (H.shiftRight (H.ell (.proj 0)) (Generated.reindex hg Fin.succ)).of_eq fun v => by
    rw [hf.eq_lenODE3, lenODE3_eq_div_pow]; rfl

/-- Closure of `CloteA0` under `wk-ODE₂`. -/
theorem of_wkODE2 {p : ℕ} {g : (Fin (p + 1) → ℕ) → ℕ} {f : ℕ → (Fin (p + 1) → ℕ) → ℕ}
    (hg : Generated base S g) (hf : IsWkODE2 g f) :
    Generated base S (fun v : Fin (p + 2) → ℕ => f (v 0) (Fin.tail v)) := by
  have hs : Generated base S (fun v : Fin (p + 2) → ℕ =>
      Papers.arxiv_2508_19392.ell (v 1) * Papers.arxiv_2508_19392.ell (v 0)) :=
    (H.sub (H.ell (H.smash (.proj 1) (.proj 0))) (H.one (p + 2))).of_eq fun v => by
      simp [smash_eq_pow]
  have hM : Generated base S (fun v : Fin (p + 2) → ℕ =>
      Papers.arxiv_2508_19392.smash (v 1) (v 0)) := H.smash (.proj 1) (.proj 0)
  exact (H.shiftLeft hM hs (Generated.reindex hg Fin.succ) (fun v => by
    simp [smash_eq_pow])).of_eq fun v => by
      rw [hf.eq_wkODE2, wkODE2_eq_mul_pow]; rfl

/-- Closure of `CloteA0` under `ℓ-ODE₄`. -/
theorem of_lenODE4 {p : ℕ} {dir : Bool} {g k : (Fin p → ℕ) → ℕ} {f : ℕ → (Fin p → ℕ) → ℕ}
    (hg : Generated base S g) (hk : Generated base S k) (hf : IsLenODE4 dir g k f) :
    Generated base S (fun v : Fin (p + 1) → ℕ => f (v 0) (Fin.tail v)) := by
  have hk' : Generated base S (fun v : Fin (p + 1) → ℕ => k (Fin.tail v)) :=
    Generated.reindex hk Fin.succ
  have hs : Generated base S (fun v : Fin (p + 1) → ℕ =>
      Papers.arxiv_2508_19392.ell (k (Fin.tail v)) * Papers.arxiv_2508_19392.ell (v 0)) :=
    (H.sub (H.ell (H.smash hk' (.proj 0))) (H.one (p + 1))).of_eq fun v => by
      simp [smash_eq_pow]
  cases dir
  · exact (H.shiftRight hs (Generated.reindex hg Fin.succ)).of_eq fun v => by
      rw [hf.eq_lenODE4, lenODE4_eq_ite]; rfl
  · exact (H.shiftLeft (H.smash hk' (.proj 0)) hs (Generated.reindex hg Fin.succ) (fun v => by
      simp [smash_eq_pow])).of_eq fun v => by
        rw [hf.eq_lenODE4, lenODE4_eq_ite]; rfl

/-- Closure of `CloteA0` under `ℓ-ODE₁`. -/
theorem of_lenODE1 {p : ℕ} {g : (Fin p → ℕ) → ℕ} {h : (Fin (p + 1) → ℕ) → ℕ}
    {f : ℕ → (Fin p → ℕ) → ℕ}
    (hg : Generated base S g) (hh : Generated base S h)
    (hf : IsLenODE1 g (fun x y => h (Fin.cons x y)) f) :
    Generated base S (fun v : Fin (p + 1) → ℕ => f (v 0) (Fin.tail v)) := by
  have hhi := H.shiftLeft (.proj 0) (H.ell (.proj 0)) (Generated.reindex hg Fin.succ)
    (fun _ => le_rfl)
  -- Low sum `∑_{u < ℓ(x)} 2^(ℓ(x) - u - 1) * h(α(u), y)` reindexed by `j = ℓ(x) - 1 - u`.
  have hb : Generated base S (fun w : Fin (p + 2) → ℕ =>
      let j := w 0
      let x := w 1
      let y : Fin p → ℕ := fun r => w r.succ.succ
      h (Fin.cons (alpha (Papers.arxiv_2508_19392.ell x - 1 - j)) y)) := by
    have hidx := H.sub (H.sub (H.ell (.proj 1)) (H.one (p + 2))) (.proj 0)
    have hα : Generated base S (fun w : Fin (p + 2) → ℕ =>
        alpha (Papers.arxiv_2508_19392.ell (w 1) - 1 - w 0)) :=
      (H.sub (H.pow2Clamped (.proj 1) hidx) (H.one (p + 2))).of_eq fun w => by
        have hle : Papers.arxiv_2508_19392.ell (w 1) - 1 - w 0 ≤
            Papers.arxiv_2508_19392.ell (w 1) := by omega
        rw [min_eq_left hle]; rfl
    exact Generated.apply_cons hh hα (fun r => .proj r.succ.succ)
  have hlo := H.bitReconstruct (.proj 0) hb (fun _ _ => hf.1 _ _)
  refine (H.add hhi hlo).of_eq fun v => ?_
  rw [hf.eq_lenODE1, lenODE1_eq_sum]
  congr 1
  have hrev := Finset.sum_range_reflect
    (fun u => h (Fin.cons (alpha u) (Fin.tail v)) *
      2 ^ (Papers.arxiv_2508_19392.ell (v 0) - 1 - u))
    (Papers.arxiv_2508_19392.ell (v 0))
  refine (Finset.sum_congr rfl fun j hj => ?_).trans
    (hrev.trans (Finset.sum_congr rfl fun u hu => ?_))
  · have hlt : j < Papers.arxiv_2508_19392.ell (v 0) := Finset.mem_range.mp hj
    have hexp : Papers.arxiv_2508_19392.ell (v 0) - 1 -
        (Papers.arxiv_2508_19392.ell (v 0) - 1 - j) = j := by omega
    rw [hexp]; rfl
  · have hlt : u < Papers.arxiv_2508_19392.ell (v 0) := Finset.mem_range.mp hu
    rw [show Papers.arxiv_2508_19392.ell (v 0) - u - 1 =
      Papers.arxiv_2508_19392.ell (v 0) - 1 - u by omega, mul_comm]

/-- Closure of `CloteA0` under `ℓ-ODE₂`. -/
theorem of_lenODE2 {p : ℕ} {g k : (Fin p → ℕ) → ℕ} {h : (Fin (p + 1) → ℕ) → ℕ}
    {f : ℕ → (Fin p → ℕ) → ℕ}
    (hg : Generated base S g) (hk : Generated base S k) (hh : Generated base S h)
    (hf : IsLenODE2 g k (fun x y => h (Fin.cons x y)) f) :
    Generated base S (fun v : Fin (p + 1) → ℕ => f (v 0) (Fin.tail v)) := by
  classical
  have hk' : Generated base S (fun v : Fin (p + 1) → ℕ => k (Fin.tail v)) :=
    Generated.reindex hk Fin.succ
  have hM : Generated base S (fun v : Fin (p + 1) → ℕ =>
      Papers.arxiv_2508_19392.smash (k (Fin.tail v)) (v 0)) :=
    H.smash hk' (.proj 0)
  have hs : Generated base S (fun v : Fin (p + 1) → ℕ =>
      Papers.arxiv_2508_19392.ell (k (Fin.tail v)) * Papers.arxiv_2508_19392.ell (v 0)) :=
    (H.sub (H.ell hM) (H.one (p + 1))).of_eq fun v => by simp [smash_eq_pow]
  have hhi := H.shiftLeft hM hs (Generated.reindex hg Fin.succ)
    (fun v => by simp [smash_eq_pow])
  have hM3 : Generated base S (fun w : Fin (p + 3) → ℕ =>
      Papers.arxiv_2508_19392.smash
        (2 ^ Papers.arxiv_2508_19392.ell (k (fun r => w r.succ.succ.succ)))
        (2 ^ Papers.arxiv_2508_19392.ell (w 2))) :=
    H.smash (H.twoPowEll (Generated.reindex hk (fun r => r.succ.succ.succ)))
      (H.twoPowEll (.proj 2))
  have hmul_u : Generated base S (fun w : Fin (p + 3) → ℕ =>
      Papers.arxiv_2508_19392.ell (k (fun r => w r.succ.succ.succ)) *
        (Papers.arxiv_2508_19392.ell (w 2) - 1 - w 0)) :=
    H.smallMul hM3 (H.ell (Generated.reindex hk (fun r => r.succ.succ.succ)))
      (H.sub (H.sub (H.ell (.proj 2)) (H.one (p + 3))) (.proj 0))
      (fun w => by simp [smash_eq_pow]; nlinarith)
      (fun w => by simp [smash_eq_pow]; nlinarith)
  have hαu : Generated base S (fun w : Fin (p + 3) → ℕ => alpha (min (w 0)
      (Papers.arxiv_2508_19392.ell (w 2)))) :=
    (H.sub (H.pow2Clamped (.proj 2) (.proj 0)) (H.one (p + 3))).of_eq fun _ => rfl
  have hhu : Generated base S (fun w : Fin (p + 3) → ℕ =>
      if h (Fin.cons (alpha (min (w 0) (Papers.arxiv_2508_19392.ell (w 2))))
        (fun r => w r.succ.succ.succ)) = 1 then 1 else 0) :=
    (Generated.apply_cons hh hαu (fun r => .proj r.succ.succ.succ)).of_eq fun w => by
      have hle : h (Fin.cons (alpha (min (w 0) (Papers.arxiv_2508_19392.ell (w 2))))
          (fun r => w r.succ.succ.succ)) ≤ 1 :=
        hf.1.1 (alpha (min (w 0) (Papers.arxiv_2508_19392.ell (w 2))))
          (fun r => w r.succ.succ.succ)
      interval_cases h (Fin.cons (alpha (min (w 0) (Papers.arxiv_2508_19392.ell (w 2))))
        (fun r => w r.succ.succ.succ)) <;> simp
  have hMatch := H.ind_and (H.ltInd (.proj 0) (H.ell (.proj 2)))
    (H.ind_and (H.eqInd (.proj 1) hmul_u) hhu)
  have hBitLow : Generated base S (fun w : Fin (p + 2) → ℕ =>
      if (∃ u ≤ Papers.arxiv_2508_19392.ell (w 1),
          u < Papers.arxiv_2508_19392.ell (w 1) ∧
          w 0 = Papers.arxiv_2508_19392.ell (k (fun r => w r.succ.succ)) *
            (Papers.arxiv_2508_19392.ell (w 1) - 1 - u) ∧
          h (Fin.cons (alpha (min u (Papers.arxiv_2508_19392.ell (w 1))))
            (fun r => w r.succ.succ)) = 1) then 1 else 0) :=
    (H.ind_exists (.proj 1) hMatch).of_eq fun _ => rfl
  have hLo := H.bitReconstruct hM hBitLow (fun _ _ => by split_ifs <;> omega)
  have hPosCase := H.add hhi hLo
  refine (H.ifNat hk' (Generated.reindex hg Fin.succ) hPosCase).of_eq fun v => ?_
  rw [ifNat_eq_ite]
  by_cases hk0 : k (Fin.tail v) = 0
  · rw [ite_eq_left hk0, lenODE2_eq_g_of_k_zero_of_isLenODE2 hf _ hk0]; rfl
  · rw [ite_eq_right hk0, hf.eq_lenODE2, lenODE2_eq_sum]
    congr 1
    set c := Papers.arxiv_2508_19392.ell (k (Fin.tail v))
    set L := Papers.arxiv_2508_19392.ell (v 0)
    have hc_pos : 0 < c := ell_pos_iff.mpr (Nat.pos_of_ne_zero hk0)
    have hbit_val : ∀ j ∈ range (c * L + 1),
        (if (∃ u ≤ L, u < L ∧ j = c * (L - 1 - u) ∧
            h (Fin.cons (alpha (min u L)) (Fin.tail v)) = 1) then 1 else 0) * 2 ^ j =
        ∑ u ∈ range L, if j = c * (L - u - 1) then
          2 ^ (c * (L - u - 1)) * h (Fin.cons (alpha u) (Fin.tail v)) else 0 := by
      intro j _
      by_cases hex : ∃ u < L, j = c * (L - u - 1)
      · rcases hex with ⟨u₀, hu₀, hju₀⟩
        have huniq : ∀ u ∈ range L, j = c * (L - u - 1) ↔ u = u₀ := fun u hu => by
          have hult : u < L := Finset.mem_range.mp hu
          constructor
          · intro hEq
            have : L - u - 1 = L - u₀ - 1 :=
              Nat.eq_of_mul_eq_mul_left hc_pos (hEq.symm.trans hju₀)
            omega
          · rintro rfl; exact hju₀
        rw [Finset.sum_eq_single u₀]
        · rw [ite_eq_left hju₀]
          have hh01 : h (Fin.cons (alpha u₀) (Fin.tail v)) ≤ 1 := hf.1.1 (alpha u₀) (Fin.tail v)
          interval_cases hval : h (Fin.cons (alpha u₀) (Fin.tail v))
          · rw [mul_zero, ite_eq_right]
            · simp
            · rintro ⟨u, _, hult, hju, hhu1⟩
              have hu' : u = u₀ := (huniq u (Finset.mem_range.mpr hult)).mp
                (by rw [hju]; congr 1; omega)
              subst hu'; rw [min_eq_left hu₀.le, hval] at hhu1; omega
          · rw [mul_one, ite_eq_left]
            · rw [one_mul, hju₀]
            · exact ⟨u₀, hu₀.le, hu₀, by rw [hju₀]; congr 1; omega,
                by rw [min_eq_left hu₀.le]; exact hval⟩
        · intro u hu hne; exact ite_eq_right fun hEq => hne ((huniq u hu).mp hEq)
        · intro hnot; exact absurd (Finset.mem_range.mpr hu₀) hnot
      · have hsum0 : ∑ u ∈ range L,
            (if j = c * (L - u - 1) then
              2 ^ (c * (L - u - 1)) * h (Fin.cons (alpha u) (Fin.tail v)) else 0) = 0 :=
          Finset.sum_eq_zero fun u hu =>
            ite_eq_right fun hEq => hex ⟨u, Finset.mem_range.mp hu, hEq⟩
        rw [hsum0, ite_eq_right]
        · simp
        · rintro ⟨u, _, hult, hju, _⟩
          exact hex ⟨u, hult, by rw [hju]; congr 1; omega⟩
    have hlenM : Papers.arxiv_2508_19392.ell (Papers.arxiv_2508_19392.smash
        (k (Fin.tail v)) (v 0)) = c * L + 1 := by
      simp [smash_eq_pow, c, L]
    rw [hlenM]
    simp only [Fin.cons_zero, Fin.cons_succ]
    have hrew : ∑ j ∈ range (c * L + 1),
        (if (∃ u ≤ L, u < L ∧ j = c * (L - 1 - u) ∧
            h (Fin.cons (alpha (min u L)) (Fin.tail v)) = 1) then 1 else 0) * 2 ^ j =
        ∑ j ∈ range (c * L + 1),
          ∑ u ∈ range L, if j = c * (L - u - 1) then
            2 ^ (c * (L - u - 1)) * h (Fin.cons (alpha u) (Fin.tail v)) else 0 :=
      Finset.sum_congr rfl fun j hj => hbit_val j hj
    change (∑ j ∈ range (c * L + 1),
        (if (∃ u ≤ L, u < L ∧ j = c * (L - 1 - u) ∧
            h (Fin.cons (alpha (min u L)) (Fin.tail v)) = 1) then 1 else 0) * 2 ^ j) = _
    rw [hrew, Finset.sum_comm]
    refine Finset.sum_congr rfl fun u hu => ?_
    have hult : u < L := Finset.mem_range.mp hu
    have hmem : c * (L - u - 1) ∈ range (c * L + 1) := by
      rw [Finset.mem_range]
      have : c * (L - u - 1) ≤ c * L := Nat.mul_le_mul_left c (by omega)
      omega
    rw [Finset.sum_eq_single (c * (L - u - 1))]
    · simp
    · intro j _ hne; exact ite_eq_right hne
    · intro hnot; exact absurd hmem hnot

/-- Every function generated from `acdlBase` (or `acdlSmashBase`) by `ℓ-ODE₁, ℓ-ODE₂, wk-ODE₂,
ℓ-ODE₃, ℓ-ODE₄` belongs to any `HasCloteA0Core` algebra. -/
theorem acdlFamily_subset {base' : FuncClass} {S' : SchemaFlags}
    (hBase : FuncClassSub base' acdlSmashBase)
    (hNoCRN : S'.hasCRN = false) (hNo2S : S'.hasODE2Star = false)
    (hNo1S : S'.hasODE1Star = false) :
    FuncClassSub (genClass base' S') (genClass base S) := by
  intro p f hf
  induction hf with
  | @basic p f h =>
    have h' := hBase p h
    match p with
    | 0 =>
      simp only [acdlSmashBase_zero_eq, acdlBase_zero_eq, Set.mem_insert_iff,
        Set.mem_singleton_iff] at h'
      rcases h' with rfl | rfl
      · exact H.zero 0
      · exact H.one 0
    | 1 =>
      simp only [acdlSmashBase_one_eq, acdlBase_one_eq, Set.mem_insert_iff,
        Set.mem_singleton_iff] at h'
      rcases h' with rfl | rfl | rfl
      · exact H.ell (.proj 0)
      · exact H.sg (.proj 0)
      · exact H.div2 (.proj 0)
    | 2 =>
      simp only [acdlSmashBase_two_eq, acdlBase_two_eq, Set.mem_union, Set.mem_insert_iff,
        Set.mem_singleton_iff] at h'
      rcases h' with (rfl | rfl) | rfl
      · exact H.add (.proj 0) (.proj 1)
      · exact H.sub (.proj 0) (.proj 1)
      · exact H.smash (.proj 0) (.proj 1)
    | _ + 3 => simp [acdlSmashBase_ge_three, acdlBase_ge_three] at h'
  | proj i => exact .proj i
  | comp _ _ ihf ihg => exact .comp ihf ihg
  | crn h => simp [hNoCRN] at h
  | ode1 _ _ _ his ihg ihh => exact H.of_lenODE1 ihg ihh his
  | ode2 _ _ _ _ his ihg ihk ihh => exact H.of_lenODE2 ihg ihk ihh his
  | wkOde2 _ _ his ihg => exact H.of_wkODE2 ihg his
  | ode3 _ _ his ihg => exact H.of_lenODE3 ihg his
  | ode4 _ _ _ his ihg ihk => exact H.of_lenODE4 ihg ihk his
  | ode2Star h => simp [hNo2S] at h
  | ode1Star h => simp [hNo1S] at h

end HasCloteA0Core

/-! ### Part 2: Exact equalities for all `ACDL` variants and `TCDL = CloteTC0` -/

theorem acdl_eq_cloteA0 : ACDL = CloteA0 :=
  funcClass_ext
    (hasCloteA0Core_CloteA0.acdlFamily_subset
      (fun p => match p with | 2 => Set.subset_union_left | 0 | 1 | _ + 3 => Set.Subset.rfl)
      rfl rfl rfl)
    cloteA0_subset_ACDL

theorem acdlSmash_eq_cloteA0 : ACDLSmash = CloteA0 :=
  funcClass_ext
    (hasCloteA0Core_CloteA0.acdlFamily_subset (fun _ => Set.Subset.rfl) rfl rfl rfl)
    cloteA0_subset_ACDLSmash

theorem acdlWk_eq_cloteA0 : ACDLWk = CloteA0 :=
  funcClass_ext
    (hasCloteA0Core_CloteA0.acdlFamily_subset
      (fun p => match p with | 2 => Set.subset_union_left | 0 | 1 | _ + 3 => Set.Subset.rfl)
      rfl rfl rfl)
    cloteA0_subset_ACDLWk

theorem acdl4_eq_cloteA0 : ACDL4 = CloteA0 :=
  funcClass_ext
    (hasCloteA0Core_CloteA0.acdlFamily_subset
      (fun p => match p with | 2 => Set.subset_union_left | 0 | 1 | _ + 3 => Set.Subset.rfl)
      rfl rfl rfl)
    cloteA0_subset_ACDL4

theorem tcdl_eq_cloteTC0 : TCDL = CloteTC0 := by
  refine funcClass_ext ?_ cloteTC0_subset_TCDL
  have hsub := hasCloteA0Core_CloteTC0.acdlFamily_subset
    (S' := { hasODE2 := true, hasODE3 := true })
    (fun p => match p with | 2 => Set.subset_union_left | 0 | 1 | _ + 3 => Set.Subset.rfl)
    rfl rfl rfl
  intro p f hf
  induction hf with
  | @basic p f h =>
    match p with
    | 0 | 1 => exact hsub _ (.basic h)
    | 2 =>
      rcases h with h0 | rfl
      · exact hsub 2 (.basic h0)
      · exact .basic (Or.inr rfl)
    | _ + 3 => simp [tcdlBase_ge_three, acdlBase_ge_three] at h
  | proj i => exact .proj i
  | comp _ _ ihf ihg => exact .comp ihf ihg
  | crn h => simp at h
  | ode1 h => simp at h
  | ode2 _ _ _ _ his ihg ihk ihh => exact hasCloteA0Core_CloteTC0.of_lenODE2 ihg ihk ihh his
  | wkOde2 h => simp at h
  | ode3 _ _ his ihg => exact hasCloteA0Core_CloteTC0.of_lenODE3 ihg his
  | ode4 h => simp at h
  | ode2Star h => simp at h
  | ode1Star h => simp at h

end Papers.arxiv_2508_19392

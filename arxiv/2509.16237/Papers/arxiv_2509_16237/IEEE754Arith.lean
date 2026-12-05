module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Markus Krahl, Matthias Güdemann, Stefan
   Wallentowitz, "parSAT: Parallel Solving of Floating-Point Satisfiability", arXiv:2509.16237,
   https://arxiv.org/abs/2509.16237, DOI: https://doi.org/10.4204/EPTCS.427.8. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_16237.IEEE754

import Mathlib.Data.Nat.Log
import Mathlib.Data.Rat.Floor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# IEEE-754 Round-to-Nearest-Ties-to-Even (RNE) Arithmetic

Computable, kernel-verified formalization of IEEE-754 round-to-nearest-ties-to-even (`RNE`)
rounding and floating-point arithmetic (`fpNeg`, `fpAdd`, `fpSub`, `fpMul`, `fpDiv`) on
`IEEE754 eb sb`, matching the SMT-LIB2 `QF_FP` `RNE` semantics of Section 3 and Section 4.1–4.3
(`main.tex:270-275`, `main.tex:425-426`, `main.tex:529-548`) of Krahl–Güdemann–Wallentowitz
(`arXiv:2509.16237`).

## Main definitions

* `IEEE754.floorLog2Rat`, `IEEE754.roundToEven`, `IEEE754.roundRNE`: exact IEEE-754 RNE rounding.
* `IEEE754.fpNeg`, `IEEE754.fpAdd`, `IEEE754.fpSub`, `IEEE754.fpMul`, `IEEE754.fpDiv`:
  IEEE-754 RNE arithmetic operations.
* `IEEE754.IsGeOne`, `IEEE754.IsNonnegTerm`: non-underflow invariants for FP-valued objectives.

## Main results

* `IEEE754.roundRNE_not_isNaN`, `IEEE754.roundRNE_ge_two_pow`, `IEEE754.roundRNE_finite_of_lt`:
  exact bounds and finiteness of RNE rounding.
* `IEEE754.roundRNE_toRat_of_finite`: exact round-trip of finite non-zero floats.
* `IEEE754.fpMul_isGeOne`, `IEEE754.fpAdd_isGeOne_left`, `IEEE754.fpMul_ge_two_pow`:
  closure of `≥ 1` values and power-of-two overflow lower bounds under IEEE-754 arithmetic.
-/

public section

namespace Papers.arxiv_2509_16237

namespace IEEE754

variable {eb sb : ℕ}

private theorem two_zpow_pos' (z : ℤ) : (0 : ℚ) < (2 : ℚ) ^ z :=
  zpow_pos (by norm_num) z

private theorem two_zpow_nonneg' (z : ℤ) : (0 : ℚ) ≤ (2 : ℚ) ^ z :=
  le_of_lt (two_zpow_pos' z)

private theorem two_pow_eq_two_mul_pred' {n : ℕ} (hn : 1 ≤ n) :
    2 ^ n = 2 * 2 ^ (n - 1) := by
  conv_lhs => rw [show n = (n - 1) + 1 by omega]
  rw [pow_succ, mul_comm]

/-! ### Exact binary exponent and ties-to-even rounding -/

/-- Exact integer `⌊log₂ r⌋` for a positive rational `r : ℚ`. -/
def floorLog2Rat (r : ℚ) : ℤ :=
  let k0 : ℤ := (Nat.log 2 r.num.natAbs : ℤ) - (Nat.log 2 r.den : ℤ)
  if (2 : ℚ) ^ k0 ≤ r then k0 else k0 - 1

/-- For `0 < r`, `2 ^ (floorLog2Rat r) ≤ r < 2 ^ (floorLog2Rat r + 1)`. -/
theorem floorLog2Rat_spec {r : ℚ} (hr : 0 < r) :
    (2 : ℚ) ^ (floorLog2Rat r) ≤ r ∧ r < (2 : ℚ) ^ (floorLog2Rat r + 1) := by
  have hNumPos : 0 < r.num := Rat.num_pos.mpr hr
  have hNumNatPos : r.num.natAbs ≠ 0 := by omega
  have hDenPos : r.den ≠ 0 := r.den_nz
  have hNumEq : (r.num.natAbs : ℚ) = (r.num : ℚ) := by
    have hInt : (r.num.natAbs : ℤ) = r.num := Int.natAbs_of_nonneg (le_of_lt hNumPos)
    rw [← hInt]
    exact (Int.cast_natCast r.num.natAbs).symm
  have hrEq : r = (r.num.natAbs : ℚ) / (r.den : ℚ) := by
    rw [hNumEq, Rat.num_div_den]
  set ln := Nat.log 2 r.num.natAbs
  set ld := Nat.log 2 r.den
  have hNLo : (2 : ℚ) ^ ln ≤ (r.num.natAbs : ℚ) := by
    exact_mod_cast Nat.pow_log_le_self 2 hNumNatPos
  have hNHi : (r.num.natAbs : ℚ) < (2 : ℚ) ^ (ln + 1) := by
    exact_mod_cast Nat.lt_pow_succ_log_self (by norm_num) r.num.natAbs
  have hDLo : (2 : ℚ) ^ ld ≤ (r.den : ℚ) := by
    exact_mod_cast Nat.pow_log_le_self 2 hDenPos
  have hDHi : (r.den : ℚ) < (2 : ℚ) ^ (ld + 1) := by
    exact_mod_cast Nat.lt_pow_succ_log_self (by norm_num) r.den
  have hDenQPos : (0 : ℚ) < (r.den : ℚ) := by exact_mod_cast Nat.pos_of_ne_zero hDenPos
  have hLower : (2 : ℚ) ^ ((ln : ℤ) - (ld : ℤ) - 1) < r := by
    rw [hrEq, lt_div_iff₀ hDenQPos]
    have hMul : (2 : ℚ) ^ ((ln : ℤ) - (ld : ℤ) - 1) * (2 : ℚ) ^ (ld + 1) = (2 : ℚ) ^ ln := by
      rw [← zpow_natCast (2 : ℚ) (ld + 1), ← zpow_add₀ (by norm_num), ← zpow_natCast (2 : ℚ) ln]
      congr 1; omega
    calc
      (2 : ℚ) ^ ((ln : ℤ) - (ld : ℤ) - 1) * (r.den : ℚ)
        < (2 : ℚ) ^ ((ln : ℤ) - (ld : ℤ) - 1) * (2 : ℚ) ^ (ld + 1) :=
          mul_lt_mul_of_pos_left hDHi (two_zpow_pos' _)
      _ = (2 : ℚ) ^ ln := hMul
      _ ≤ (r.num.natAbs : ℚ) := hNLo
  have hUpper : r < (2 : ℚ) ^ ((ln : ℤ) - (ld : ℤ) + 1) := by
    rw [hrEq, div_lt_iff₀ hDenQPos]
    have hMul : (2 : ℚ) ^ ((ln : ℤ) - (ld : ℤ) + 1) * (2 : ℚ) ^ ld = (2 : ℚ) ^ (ln + 1) := by
      rw [← zpow_natCast (2 : ℚ) ld, ← zpow_add₀ (by norm_num), ← zpow_natCast (2 : ℚ) (ln + 1)]
      congr 1; omega
    calc
      (r.num.natAbs : ℚ)
        < (2 : ℚ) ^ (ln + 1) := hNHi
      _ = (2 : ℚ) ^ ((ln : ℤ) - (ld : ℤ) + 1) * (2 : ℚ) ^ ld := hMul.symm
      _ ≤ (2 : ℚ) ^ ((ln : ℤ) - (ld : ℤ) + 1) * (r.den : ℚ) :=
          mul_le_mul_of_nonneg_left hDLo (two_zpow_nonneg' _)
  unfold floorLog2Rat
  dsimp only
  split_ifs with hGe
  · exact ⟨hGe, hUpper⟩
  · push Not at hGe
    refine ⟨le_of_lt hLower, ?_⟩
    simpa [sub_add_cancel] using hGe

/-- Uniqueness of `floorLog2Rat`: if `2^k ≤ r < 2^(k+1)`, then `floorLog2Rat r = k`. -/
theorem floorLog2Rat_eq_of_bounds {r : ℚ} {k : ℤ}
    (hLo : (2 : ℚ) ^ k ≤ r) (hHi : r < (2 : ℚ) ^ (k + 1)) :
    floorLog2Rat r = k := by
  have hr : 0 < r := lt_of_lt_of_le (two_zpow_pos' k) hLo
  obtain ⟨h1, h2⟩ := floorLog2Rat_spec hr
  have hLt1 : (2 : ℚ) ^ (floorLog2Rat r) < (2 : ℚ) ^ (k + 1) := lt_of_le_of_lt h1 hHi
  have hLt2 : (2 : ℚ) ^ k < (2 : ℚ) ^ (floorLog2Rat r + 1) := lt_of_le_of_lt hLo h2
  have hA : floorLog2Rat r < k + 1 := (zpow_lt_zpow_iff_right₀ (by norm_num)).mp hLt1
  have hB : k < floorLog2Rat r + 1 := (zpow_lt_zpow_iff_right₀ (by norm_num)).mp hLt2
  omega

/-- Round a non-negative rational `u` to the nearest natural number with ties to even. -/
def roundToEven (u : ℚ) : ℕ :=
  let m := ⌊u⌋.toNat
  let frac := u - (m : ℚ)
  if frac < 1 / 2 then m
  else if 1 / 2 < frac then m + 1
  else if m % 2 = 0 then m else m + 1

/-- `roundToEven` is the identity on natural numbers. -/
@[simp]
theorem roundToEven_natCast (n : ℕ) : roundToEven (n : ℚ) = n := by
  unfold roundToEven
  simp [Int.floor_natCast]

/-- If `n ≤ u` for a natural number `n`, then `n ≤ roundToEven u`. -/
theorem le_roundToEven_of_nat_le {n : ℕ} {u : ℚ} (h : (n : ℚ) ≤ u) :
    n ≤ roundToEven u := by
  have hFlLe : (n : ℤ) ≤ ⌊u⌋ := Int.le_floor.mpr (by exact_mod_cast h)
  have hToNat : n ≤ ⌊u⌋.toNat := by omega
  unfold roundToEven
  dsimp only
  split_ifs <;> omega

/-- If `0 ≤ u < n` for a natural number `n`, then `roundToEven u ≤ n`. -/
theorem roundToEven_le_of_lt_nat {n : ℕ} {u : ℚ} (h0 : 0 ≤ u) (h : u < (n : ℚ)) :
    roundToEven u ≤ n := by
  have hFlNonneg : 0 ≤ ⌊u⌋ := Int.floor_nonneg.mpr h0
  have hFlLt : ⌊u⌋ < (n : ℤ) := Int.floor_lt.mpr (by exact_mod_cast h)
  have hToNat : ⌊u⌋.toNat < n := by omega
  unfold roundToEven
  dsimp only
  split_ifs <;> omega

/-! ### IEEE-754 RNE rounding -/

/-- Exact IEEE-754 round-to-nearest-ties-to-even (`RNE`) conversion from `ℚ` to `IEEE754 eb sb`.
When `q = 0`, the sign bit is `signOnZero`. -/
def roundRNE (eb sb : ℕ) (signOnZero : Bool) (q : ℚ) : IEEE754 eb sb :=
  if q = 0 then
    zero signOnZero
  else
    let sign := decide (q < 0)
    let r := |q|
    let k := floorLog2Rat r
    let e := max k (emin eb)
    let qExp := e - ((sb - 1 : ℕ) : ℤ)
    let u := r * (2 : ℚ) ^ (-qExp)
    let M := roundToEven u
    if M = 0 then
      zero sign
    else if M < 2 ^ (sb - 1) then
      ⟨sign, 0, BitVec.ofNat (sb - 1) M⟩
    else if M = 2 ^ sb then
      if emax eb < e + 1 then inf sign
      else ⟨sign, BitVec.ofNat eb (e + 1 + (bias eb : ℤ)).toNat, 0⟩
    else
      if emax eb < e then inf sign
      else ⟨sign, BitVec.ofNat eb (e + (bias eb : ℤ)).toNat,
        BitVec.ofNat (sb - 1) (M - 2 ^ (sb - 1))⟩

/-- `roundRNE` maps `0` to `zero signOnZero`. -/
@[simp]
theorem roundRNE_zero (signOnZero : Bool) :
    roundRNE eb sb signOnZero 0 = zero signOnZero := by
  simp [roundRNE]

/-- `roundRNE` never produces NaN when `2 ≤ eb`. -/
theorem roundRNE_not_isNaN (heb : 2 ≤ eb) (sz : Bool) (q : ℚ) :
    (roundRNE eb sb sz q).isNaN = false := by
  unfold roundRNE
  dsimp only
  split_ifs with h0 hM0 hMLt hMEq hOv1 hOv2
  · exact isNaN_zero sz
  · exact isNaN_zero _
  · rw [Bool.eq_false_iff, ne_eq, isNaN_iff_toNat]
    intro ⟨hExp, _⟩
    have h2 : 2 ≤ 2 ^ eb := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ eb := Nat.pow_le_pow_right (by omega) (by omega)
    change (0 : BitVec eb).toNat = 2 ^ eb - 1 at hExp
    have hZ : (0 : BitVec eb).toNat = 0 := rfl
    omega
  · exact isNaN_inf _
  · rw [Bool.eq_false_iff, ne_eq, isNaN_iff_toNat]
    intro ⟨_, hSig⟩
    exact hSig rfl
  · exact isNaN_inf _
  · rw [Bool.eq_false_iff, ne_eq, isNaN_iff_toNat]
    intro ⟨hExp, _⟩
    have ⟨_, hBiasLt⟩ := bias_pos_and_lt heb
    have hTwoEb : 2 ^ eb = 2 * 2 ^ (eb - 1) := two_pow_eq_two_mul_pred' (by omega)
    have hLe : max (floorLog2Rat |q|) (emin eb) ≤ emax eb := not_lt.mp hOv2
    have hGe : emin eb ≤ max (floorLog2Rat |q|) (emin eb) := le_max_right _ _
    rw [emin_eq] at hGe
    rw [emax_eq] at hLe
    have hBiasEq := bias_eq eb
    have hPos : 2 ≤ 2 ^ (eb - 1) := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (eb - 1) := Nat.pow_le_pow_right (by omega) (by omega)
    have hEBound : (max (floorLog2Rat |q|) (emin eb) + (bias eb : ℤ)).toNat < 2 ^ eb - 1 := by
      omega
    change (BitVec.ofNat eb (max (floorLog2Rat |q|) (emin eb) + (bias eb : ℤ)).toNat).toNat =
      2 ^ eb - 1 at hExp
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hExp
    omega

/-- Rounding a rational `q ≥ 2 ^ n` (for `n : ℕ`) yields either `+∞` or a finite float with
`2 ^ n ≤ toRat`. -/
theorem roundRNE_ge_two_pow (heb : 2 ≤ eb) (hsb : 2 ≤ sb) (sz : Bool)
    {n : ℕ} {q : ℚ} (hq : (2 : ℚ) ^ n ≤ q) :
    roundRNE eb sb sz q = posInf ∨
      ((roundRNE eb sb sz q).isFinite = true ∧ (2 : ℚ) ^ n ≤ (roundRNE eb sb sz q).toRat) := by
  have hqPos : 0 < q := lt_of_lt_of_le (by positivity) hq
  have hqNe : q ≠ 0 := hqPos.ne'
  have hSignF : decide (q < 0) = false := decide_eq_false (not_lt.mpr (le_of_lt hqPos))
  have hAbs : |q| = q := abs_of_pos hqPos
  set k := floorLog2Rat q
  obtain ⟨hkLo, hkHi⟩ := floorLog2Rat_spec hqPos
  have hnLeK : (n : ℤ) ≤ k := by
    have hLt : (2 : ℚ) ^ (n : ℤ) < (2 : ℚ) ^ (k + 1) := by
      rw [zpow_natCast]; exact lt_of_le_of_lt hq hkHi
    have := (zpow_lt_zpow_iff_right₀ (by norm_num)).mp hLt
    omega
  have hMaxEq : max k (emin eb) = k := max_eq_left (le_trans (emin_le_zero heb) (by omega))
  set qExp : ℤ := k - ((sb - 1 : ℕ) : ℤ)
  set u : ℚ := q * (2 : ℚ) ^ (-qExp)
  have huLo : ((2 ^ (sb - 1) : ℕ) : ℚ) ≤ u := by
    change ((2 ^ (sb - 1) : ℕ) : ℚ) ≤ q * (2 : ℚ) ^ (-qExp)
    have h1 : ((2 ^ (sb - 1) : ℕ) : ℚ) = (2 : ℚ) ^ k * (2 : ℚ) ^ (-qExp) := by
      rw [← zpow_add₀ (by norm_num), Nat.cast_pow, Nat.cast_ofNat, ← zpow_natCast]
      congr 1; simp [qExp]
    rw [h1]
    exact mul_le_mul_of_nonneg_right hkLo (two_zpow_nonneg' _)
  have huHi : u < ((2 ^ sb : ℕ) : ℚ) := by
    change q * (2 : ℚ) ^ (-qExp) < ((2 ^ sb : ℕ) : ℚ)
    have h1 : ((2 ^ sb : ℕ) : ℚ) = (2 : ℚ) ^ (k + 1) * (2 : ℚ) ^ (-qExp) := by
      rw [← zpow_add₀ (by norm_num), Nat.cast_pow, Nat.cast_ofNat, ← zpow_natCast]
      congr 1; simp [qExp]; omega
    rw [h1]
    exact mul_lt_mul_of_pos_right hkHi (two_zpow_pos' _)
  set M := roundToEven u
  have hMGe : 2 ^ (sb - 1) ≤ M := le_roundToEven_of_nat_le huLo
  have hMLe : M ≤ 2 ^ sb := roundToEven_le_of_lt_nat (le_trans (Nat.cast_nonneg _) huLo) huHi
  have hMPos : M ≠ 0 := by have := Nat.two_pow_pos (sb - 1); omega
  have hNotMLt : ¬(M < 2 ^ (sb - 1)) := by omega
  have hTwoEb : 2 ^ eb = 2 * 2 ^ (eb - 1) := two_pow_eq_two_mul_pred' (by omega)
  have ⟨hBiasPos, hBiasLt⟩ := bias_pos_and_lt heb
  have hBiasEq := bias_eq eb
  have hEmaxEq := emax_eq eb
  have hPos2 : 2 ≤ 2 ^ (eb - 1) := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (eb - 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have hRoundEq : roundRNE eb sb sz q =
      if M = 2 ^ sb then
        if emax eb < k + 1 then inf false
        else ⟨false, BitVec.ofNat eb (k + 1 + (bias eb : ℤ)).toNat, 0⟩
      else
        if emax eb < k then inf false
        else ⟨false, BitVec.ofNat eb (k + (bias eb : ℤ)).toNat,
          BitVec.ofNat (sb - 1) (M - 2 ^ (sb - 1))⟩ := by
    unfold roundRNE
    dsimp only
    simp only [hqNe, ↓reduceIte, hAbs, hSignF]
    rw [show max (floorLog2Rat q) (emin eb) = k from hMaxEq]
    change (if M = 0 then zero false else if M < 2 ^ (sb - 1) then
      ⟨false, 0, BitVec.ofNat (sb - 1) M⟩ else _) = _
    simp only [hMPos, hNotMLt, ↓reduceIte]
    rfl
  rw [hRoundEq]
  by_cases hMEq : M = 2 ^ sb
  · simp only [hMEq, ↓reduceIte]
    by_cases hOv : emax eb < k + 1
    · left; simp only [hOv, ↓reduceIte]; exact inf_false_eq_posInf
    · right
      simp only [hOv, ↓reduceIte]
      have hLe : k + 1 ≤ emax eb := not_lt.mp hOv
      have hExpBound : (k + 1 + (bias eb : ℤ)).toNat < 2 ^ eb - 1 := by omega
      have hExpPos : 0 < (k + 1 + (bias eb : ℤ)).toNat := by omega
      have hExpVal : (BitVec.ofNat eb (k + 1 + (bias eb : ℤ)).toNat).toNat =
          (k + 1 + (bias eb : ℤ)).toNat := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      refine ⟨?_, ?_⟩
      · rw [isFinite_iff_toNat]
        change (BitVec.ofNat eb (k + 1 + (bias eb : ℤ)).toNat).toNat ≠ 2 ^ eb - 1
        rw [hExpVal]; omega
      · rw [toRat_eq_if]
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [magRat_of_exp_ne_zero (by
          change (BitVec.ofNat eb (k + 1 + (bias eb : ℤ)).toNat).toNat ≠ 0
          rw [hExpVal]; omega)]
        change (2 : ℚ) ^ n ≤ ((2 ^ (sb - 1) + (0 : BitVec (sb - 1)).toNat : ℕ) : ℚ) *
          (2 : ℚ) ^ (((BitVec.ofNat eb (k + 1 + (bias eb : ℤ)).toNat).toNat : ℤ) -
            (bias eb : ℤ) - ((sb - 1 : ℕ) : ℤ))
        have hSigZ : (0 : BitVec (sb - 1)).toNat = 0 := rfl
        rw [hSigZ, hExpVal, add_zero, Nat.cast_pow, Nat.cast_ofNat,
          ← zpow_natCast (2 : ℚ) (sb - 1), ← zpow_add₀ (by norm_num)]
        have hExpId : ((sb - 1 : ℕ) : ℤ) +
            (((k + 1 + (bias eb : ℤ)).toNat : ℤ) - (bias eb : ℤ) - ((sb - 1 : ℕ) : ℤ)) = k + 1 := by
          omega
        rw [hExpId, ← zpow_natCast (2 : ℚ) n]
        exact zpow_le_zpow_right₀ (by norm_num) (by omega)
  · simp only [hMEq, ↓reduceIte]
    by_cases hOv : emax eb < k
    · left; simp only [hOv, ↓reduceIte]; exact inf_false_eq_posInf
    · right
      simp only [hOv, ↓reduceIte]
      have hLe : k ≤ emax eb := not_lt.mp hOv
      have hExpBound : (k + (bias eb : ℤ)).toNat < 2 ^ eb - 1 := by omega
      have hExpPos : 0 < (k + (bias eb : ℤ)).toNat := by omega
      have hExpVal : (BitVec.ofNat eb (k + (bias eb : ℤ)).toNat).toNat =
          (k + (bias eb : ℤ)).toNat := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      have hTwoSb : 2 ^ sb = 2 * 2 ^ (sb - 1) := two_pow_eq_two_mul_pred' (by omega)
      have hSigLt : M - 2 ^ (sb - 1) < 2 ^ (sb - 1) := by omega
      have hSigVal : (BitVec.ofNat (sb - 1) (M - 2 ^ (sb - 1))).toNat = M - 2 ^ (sb - 1) := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hSigLt]
      refine ⟨?_, ?_⟩
      · rw [isFinite_iff_toNat]
        change (BitVec.ofNat eb (k + (bias eb : ℤ)).toNat).toNat ≠ 2 ^ eb - 1
        rw [hExpVal]; omega
      · rw [toRat_eq_if]
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [magRat_of_exp_ne_zero (by
          change (BitVec.ofNat eb (k + (bias eb : ℤ)).toNat).toNat ≠ 0
          rw [hExpVal]; omega)]
        change (2 : ℚ) ^ n ≤
          ((2 ^ (sb - 1) + (BitVec.ofNat (sb - 1) (M - 2 ^ (sb - 1))).toNat : ℕ) : ℚ) *
          (2 : ℚ) ^ (((BitVec.ofNat eb (k + (bias eb : ℤ)).toNat).toNat : ℤ) -
            (bias eb : ℤ) - ((sb - 1 : ℕ) : ℤ))
        rw [hExpVal, hSigVal, Nat.add_sub_of_le hMGe]
        have hExpId : (((k + (bias eb : ℤ)).toNat : ℤ) - (bias eb : ℤ) - ((sb - 1 : ℕ) : ℤ)) =
            k - ((sb - 1 : ℕ) : ℤ) := by omega
        rw [hExpId]
        have hMGeQ : ((2 ^ (sb - 1) : ℕ) : ℚ) ≤ (M : ℚ) := by exact_mod_cast hMGe
        calc
          (2 : ℚ) ^ n = (2 : ℚ) ^ (n : ℤ) := (zpow_natCast _ _).symm
          _ ≤ (2 : ℚ) ^ k := zpow_le_zpow_right₀ (by norm_num) hnLeK
          _ = ((2 ^ (sb - 1) : ℕ) : ℚ) * (2 : ℚ) ^ (k - ((sb - 1 : ℕ) : ℤ)) := by
              rw [Nat.cast_pow, Nat.cast_ofNat, ← zpow_natCast (2 : ℚ) (sb - 1),
                ← zpow_add₀ (by norm_num)]
              congr 1; ring
          _ ≤ (M : ℚ) * (2 : ℚ) ^ (k - ((sb - 1 : ℕ) : ℤ)) :=
              mul_le_mul_of_nonneg_right hMGeQ (two_zpow_nonneg' _)

/-- Rounding a non-negative rational strictly below `2 ^ (emax eb)` always yields a finite float. -/
theorem roundRNE_finite_of_lt (heb : 2 ≤ eb) (sz : Bool)
    {q : ℚ} (h0 : 0 ≤ q) (hLt : q < (2 : ℚ) ^ (emax eb)) :
    (roundRNE eb sb sz q).isFinite = true := by
  by_cases hq : q = 0
  · subst hq
    rw [roundRNE_zero]
    exact isFinite_zero (by omega) sz
  · have hPos : 0 < q := lt_of_le_of_ne h0 (Ne.symm hq)
    have hAbs : |q| = q := abs_of_pos hPos
    obtain ⟨hkLo, _⟩ := floorLog2Rat_spec hPos
    have hkLt : floorLog2Rat q < emax eb :=
      (zpow_lt_zpow_iff_right₀ (by norm_num)).mp (lt_of_le_of_lt hkLo hLt)
    have heLt : max (floorLog2Rat q) (emin eb) < emax eb := max_lt hkLt (emin_lt_emax heb)
    have he1Le : max (floorLog2Rat q) (emin eb) + 1 ≤ emax eb := by omega
    have hTwoEb : 2 ^ eb = 2 * 2 ^ (eb - 1) := two_pow_eq_two_mul_pred' (by omega)
    have hBiasEq := bias_eq eb
    have hEmaxEq := emax_eq eb
    have hPos2 : 2 ≤ 2 ^ (eb - 1) := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (eb - 1) := Nat.pow_le_pow_right (by omega) (by omega)
    unfold roundRNE
    dsimp only
    simp only [hq, ↓reduceIte, hAbs]
    split_ifs with hM0 hMLt hMEq hOv1 hOv2
    · exact isFinite_zero (by omega) _
    · rw [isFinite_iff_toNat]
      change (0 : BitVec eb).toNat ≠ 2 ^ eb - 1
      have hZ : (0 : BitVec eb).toNat = 0 := rfl
      omega
    · omega
    · rw [isFinite_iff_toNat]
      have hBound : (max (floorLog2Rat q) (emin eb) + 1 + (bias eb : ℤ)).toNat < 2 ^ eb - 1 := by
        omega
      change (BitVec.ofNat eb
        (max (floorLog2Rat q) (emin eb) + 1 + (bias eb : ℤ)).toNat).toNat ≠ 2 ^ eb - 1
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      omega
    · omega
    · rw [isFinite_iff_toNat]
      have hBound : (max (floorLog2Rat q) (emin eb) + (bias eb : ℤ)).toNat < 2 ^ eb - 1 := by
        omega
      change (BitVec.ofNat eb
        (max (floorLog2Rat q) (emin eb) + (bias eb : ℤ)).toNat).toNat ≠ 2 ^ eb - 1
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      omega

/-- Exact round-trip: `roundRNE` maps the rational value of any finite non-zero float back to
the exact same float. -/
theorem roundRNE_toRat_of_finite (heb : 2 ≤ eb) (hsb : 2 ≤ sb) (sz : Bool)
    {f : IEEE754 eb sb} (hf : f.isFinite = true) (hnz : f.isZero = false) :
    roundRNE eb sb sz f.toRat = f := by
  have hMagPos : 0 < f.magRat := (magRat_pos_iff f).mpr hnz
  have hRatNe : f.toRat ≠ 0 := by
    intro h0; exact Bool.false_ne_true (hnz.symm.trans ((toRat_eq_zero_iff f).mp h0))
  have hSignEq : decide (f.toRat < 0) = f.sign := by
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq, toRat_lt_zero_iff hnz]
  have hAbsEq : |f.toRat| = f.magRat := abs_toRat f
  have hExpNe := (isFinite_iff_toNat f).mp hf
  have hExpLt : f.exp.toNat < 2 ^ eb - 1 := by have := f.exp.isLt; omega
  have hSigLt : f.sig.toNat < 2 ^ (sb - 1) := f.sig.isLt
  have hTwoEb : 2 ^ eb = 2 * 2 ^ (eb - 1) := two_pow_eq_two_mul_pred' (by omega)
  have hTwoSb : 2 ^ sb = 2 * 2 ^ (sb - 1) := two_pow_eq_two_mul_pred' (by omega)
  unfold roundRNE
  dsimp only
  simp only [hRatNe, ↓reduceIte, hAbsEq, hSignEq]
  by_cases hExp0 : f.exp.toNat = 0
  · have hSigPos : f.sig.toNat ≠ 0 := by
      intro h0
      have hz := (isZero_iff_toNat f).mpr ⟨hExp0, h0⟩
      simp [hz] at hnz
    have hMagLt : f.magRat < (2 : ℚ) ^ (emin eb) := by
      rw [magRat_of_exp_zero hExp0]
      have h1 : (f.sig.toNat : ℚ) < (2 : ℚ) ^ ((sb - 1 : ℕ) : ℤ) := by
        rw [zpow_natCast]; exact_mod_cast hSigLt
      calc
        (f.sig.toNat : ℚ) * (2 : ℚ) ^ (emin eb - ((sb - 1 : ℕ) : ℤ))
          < (2 : ℚ) ^ ((sb - 1 : ℕ) : ℤ) * (2 : ℚ) ^ (emin eb - ((sb - 1 : ℕ) : ℤ)) :=
            mul_lt_mul_of_pos_right h1 (two_zpow_pos' _)
        _ = (2 : ℚ) ^ (emin eb) := by rw [← zpow_add₀ (by norm_num)]; congr 1; ring
    obtain ⟨hkLo, _⟩ := floorLog2Rat_spec hMagPos
    have hkLt : floorLog2Rat f.magRat < emin eb :=
      (zpow_lt_zpow_iff_right₀ (by norm_num)).mp (lt_of_le_of_lt hkLo hMagLt)
    have hMaxEq : max (floorLog2Rat f.magRat) (emin eb) = emin eb :=
      max_eq_right (le_of_lt hkLt)
    have huEq : f.magRat * (2 : ℚ) ^ (-(emin eb - ((sb - 1 : ℕ) : ℤ))) = (f.sig.toNat : ℚ) := by
      rw [magRat_of_exp_zero hExp0, mul_assoc, ← zpow_add₀ (by norm_num), add_neg_cancel,
        zpow_zero, mul_one]
    simp only [hMaxEq, huEq, roundToEven_natCast, hSigPos, hSigLt, ↓reduceIte]
    exact IEEE754.ext rfl (BitVec.eq_of_toNat_eq (by simpa using hExp0.symm))
      (BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hSigLt]))
  · set e : ℤ := (f.exp.toNat : ℤ) - (bias eb : ℤ)
    have hELo : (2 : ℚ) ^ e ≤ f.magRat := by
      rw [magRat_of_exp_ne_zero hExp0]
      have h1 : ((2 ^ (sb - 1) : ℕ) : ℚ) ≤ ((2 ^ (sb - 1) + f.sig.toNat : ℕ) : ℚ) := by
        exact_mod_cast Nat.le_add_right (2 ^ (sb - 1)) f.sig.toNat
      calc
        (2 : ℚ) ^ e = ((2 ^ (sb - 1) : ℕ) : ℚ) * (2 : ℚ) ^ (e - ((sb - 1 : ℕ) : ℤ)) := by
            rw [Nat.cast_pow, Nat.cast_ofNat, ← zpow_natCast (2 : ℚ) (sb - 1),
              ← zpow_add₀ (by norm_num)]
            congr 1; ring
        _ ≤ ((2 ^ (sb - 1) + f.sig.toNat : ℕ) : ℚ) * (2 : ℚ) ^ (e - ((sb - 1 : ℕ) : ℤ)) :=
            mul_le_mul_of_nonneg_right h1 (two_zpow_nonneg' _)
    have hEHi : f.magRat < (2 : ℚ) ^ (e + 1) := by
      rw [magRat_of_exp_ne_zero hExp0]
      have h1 : ((2 ^ (sb - 1) + f.sig.toNat : ℕ) : ℚ) < (2 : ℚ) ^ (((sb - 1 : ℕ) : ℤ) + 1) := by
        rw [show (((sb - 1 : ℕ) : ℤ) + 1) = ((sb - 1 + 1 : ℕ) : ℤ) by omega, zpow_natCast]
        have : 2 ^ (sb - 1) + f.sig.toNat < 2 ^ (sb - 1 + 1) := by rw [pow_succ]; omega
        exact_mod_cast this
      calc
        ((2 ^ (sb - 1) + f.sig.toNat : ℕ) : ℚ) * (2 : ℚ) ^ (e - ((sb - 1 : ℕ) : ℤ))
          < (2 : ℚ) ^ (((sb - 1 : ℕ) : ℤ) + 1) * (2 : ℚ) ^ (e - ((sb - 1 : ℕ) : ℤ)) :=
            mul_lt_mul_of_pos_right h1 (two_zpow_pos' _)
        _ = (2 : ℚ) ^ (e + 1) := by rw [← zpow_add₀ (by norm_num)]; congr 1; ring
    have hkEq : floorLog2Rat f.magRat = e := floorLog2Rat_eq_of_bounds hELo hEHi
    have hEGeMin : emin eb ≤ e := by rw [emin_eq]; omega
    have hMaxEq : max (floorLog2Rat f.magRat) (emin eb) = e := by
      rw [hkEq]
      exact max_eq_left hEGeMin
    have huEq : f.magRat * (2 : ℚ) ^ (-(e - ((sb - 1 : ℕ) : ℤ))) =
        ((2 ^ (sb - 1) + f.sig.toNat : ℕ) : ℚ) := by
      rw [magRat_of_exp_ne_zero hExp0, mul_assoc, ← zpow_add₀ (by norm_num), add_neg_cancel,
        zpow_zero, mul_one]
    have hELeMax : ¬(emax eb < e) := by
      have hBiasEq := bias_eq eb
      have hEmaxEq := emax_eq eb
      have hPos : 1 ≤ 2 ^ (eb - 1) := Nat.one_le_two_pow
      omega
    have hMPos : 2 ^ (sb - 1) + f.sig.toNat ≠ 0 := by have := Nat.two_pow_pos (sb - 1); omega
    have hMLt : ¬(2 ^ (sb - 1) + f.sig.toNat < 2 ^ (sb - 1)) := by omega
    have hMNe : 2 ^ (sb - 1) + f.sig.toNat ≠ 2 ^ sb := by omega
    simp only [hMaxEq, huEq, roundToEven_natCast, hMPos, hMLt, hMNe, hELeMax, ↓reduceIte]
    have hExpBack : (e + (bias eb : ℤ)).toNat = f.exp.toNat := by omega
    have hSigBack : 2 ^ (sb - 1) + f.sig.toNat - 2 ^ (sb - 1) = f.sig.toNat := by omega
    rw [hExpBack, hSigBack]
    exact IEEE754.ext rfl
      (BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt f.exp.isLt]))
      (BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hSigLt]))

/-! ### IEEE-754 RNE Arithmetic Operations -/

/-- IEEE-754 sign negation (flips the sign bit). -/
def fpNeg (f : IEEE754 eb sb) : IEEE754 eb sb := ⟨!f.sign, f.exp, f.sig⟩

/-- IEEE-754 RNE floating-point addition. -/
def fpAdd (a b : IEEE754 eb sb) : IEEE754 eb sb :=
  if a.isNaN || b.isNaN then qNaN
  else if a.isInf && b.isInf then
    if a.sign == b.sign then inf a.sign else qNaN
  else if a.isInf then inf a.sign
  else if b.isInf then inf b.sign
  else
    let sz := if a.isZero && b.isZero then a.sign && b.sign else false
    roundRNE eb sb sz (a.toRat + b.toRat)

/-- IEEE-754 RNE floating-point subtraction `a - b = a + (-b)`. -/
def fpSub (a b : IEEE754 eb sb) : IEEE754 eb sb := fpAdd a (fpNeg b)

/-- IEEE-754 RNE floating-point multiplication. -/
def fpMul (a b : IEEE754 eb sb) : IEEE754 eb sb :=
  let s := xor a.sign b.sign
  if a.isNaN || b.isNaN then qNaN
  else if (a.isInf && b.isZero) || (a.isZero && b.isInf) then qNaN
  else if a.isInf || b.isInf then inf s
  else roundRNE eb sb s (a.toRat * b.toRat)

/-- IEEE-754 RNE floating-point division. -/
def fpDiv (a b : IEEE754 eb sb) : IEEE754 eb sb :=
  let s := xor a.sign b.sign
  if a.isNaN || b.isNaN then qNaN
  else if (a.isInf && b.isInf) || (a.isZero && b.isZero) then qNaN
  else if a.isInf || b.isZero then inf s
  else if b.isInf then zero s
  else roundRNE eb sb s (a.toRat / b.toRat)

/-- `(+∞) * (+0.0)` produces quiet NaN in IEEE-754 arithmetic. -/
theorem fpMul_posInf_posZero (heb : 1 ≤ eb) :
    fpMul (posInf : IEEE754 eb sb) posZero = qNaN := by
  unfold fpMul
  simp [isNaN_posInf, isNaN_posZero, isInf_posInf, isZero_posZero, isZero_posInf heb]

/-- `fpAdd` propagates NaN on the left when `2 ≤ sb`. -/
theorem fpAdd_isNaN_left (hsb : 2 ≤ sb) {a b : IEEE754 eb sb} (ha : a.isNaN = true) :
    (fpAdd a b).isNaN = true := by
  unfold fpAdd
  simp [ha, isNaN_qNaN hsb]

/-- `fpAdd` propagates NaN on the right when `2 ≤ sb`. -/
theorem fpAdd_isNaN_right (hsb : 2 ≤ sb) {a b : IEEE754 eb sb} (hb : b.isNaN = true) :
    (fpAdd a b).isNaN = true := by
  unfold fpAdd
  simp [hb, isNaN_qNaN hsb]

/-- Addition of two finite floats equals `roundRNE` of their rational sum. -/
theorem fpAdd_of_isFinite {a b : IEEE754 eb sb}
    (ha : a.isFinite = true) (hb : b.isFinite = true) :
    fpAdd a b = roundRNE eb sb (if a.isZero && b.isZero then a.sign && b.sign else false)
      (a.toRat + b.toRat) := by
  have ⟨haN, haI⟩ := (isFinite_iff a).mp ha
  have ⟨hbN, hbI⟩ := (isFinite_iff b).mp hb
  unfold fpAdd
  simp [haN, hbN, haI, hbI]

/-- Multiplication of two finite floats equals `roundRNE` of their rational product. -/
theorem fpMul_of_isFinite {a b : IEEE754 eb sb}
    (ha : a.isFinite = true) (hb : b.isFinite = true) :
    fpMul a b = roundRNE eb sb (xor a.sign b.sign) (a.toRat * b.toRat) := by
  have ⟨haN, haI⟩ := (isFinite_iff a).mp ha
  have ⟨hbN, hbI⟩ := (isFinite_iff b).mp hb
  unfold fpMul
  simp [haN, hbN, haI, hbI]

/-! ### Non-underflow and overflow invariants for FP-valued objectives -/

/-- A floating-point value lies in `[1, +∞]` (either `+∞` or finite with `toRat ≥ 1`). -/
def IsGeOne (f : IEEE754 eb sb) : Prop :=
  f = posInf ∨ (f.isFinite = true ∧ 1 ≤ f.toRat)

/-- A floating-point value lies in `{±0.0} ∪ [1, +∞]`. -/
def IsNonnegTerm (f : IEEE754 eb sb) : Prop :=
  f.isZero = true ∨ IsGeOne f

/-- A float satisfying `IsGeOne` is not NaN. -/
theorem not_isNaN_of_isGeOne {f : IEEE754 eb sb} (h : IsGeOne f) : f.isNaN = false := by
  rcases h with rfl | ⟨hf, _⟩
  · exact isNaN_posInf
  · exact ((isFinite_iff f).mp hf).1

/-- A float satisfying `IsGeOne` is not zero when `1 ≤ eb`. -/
theorem not_isZero_of_isGeOne (heb : 1 ≤ eb) {f : IEEE754 eb sb} (h : IsGeOne f) :
    f.isZero = false := by
  rcases h with rfl | ⟨_, h1⟩
  · exact isZero_posInf heb
  · rw [Bool.eq_false_iff, ne_eq, ← toRat_eq_zero_iff]
    linarith

/-- A float satisfying `IsGeOne` is not IEEE-754 equal to `+0.0`. -/
theorem not_fpEq_posZero_of_isGeOne (heb : 1 ≤ eb) {f : IEEE754 eb sb} (h : IsGeOne f) :
    fpEq f posZero = false := by
  rw [Bool.eq_false_iff, ne_eq, fpEq_iff_toEReal heb]
  intro ⟨_, _, hER⟩
  rw [toEReal_posZero heb] at hER
  rcases h with rfl | ⟨hf, h1⟩
  · rw [toEReal_posInf] at hER
    exact EReal.top_ne_zero hER
  · rw [toEReal_of_isFinite hf] at hER
    have hR : (f.toRat : ℝ) = 0 := EReal.coe_injective (by simpa using hER)
    have hQ : f.toRat = 0 := by exact_mod_cast hR
    linarith

/-- A float satisfying `IsNonnegTerm` is not NaN. -/
theorem not_isNaN_of_isNonnegTerm {f : IEEE754 eb sb} (h : IsNonnegTerm f) :
    f.isNaN = false := by
  rcases h with hz | h1
  · exact isNaN_eq_false_of_isZero hz
  · exact not_isNaN_of_isGeOne h1

/-- A float satisfying `IsNonnegTerm` satisfies `fpGe f posZero = true`. -/
theorem fpGe_posZero_of_isNonnegTerm (heb : 1 ≤ eb) {f : IEEE754 eb sb} (h : IsNonnegTerm f) :
    fpGe f posZero = true := by
  rw [fpGe_eq_fpLe, fpLe_iff_toEReal heb]
  refine ⟨isNaN_posZero, not_isNaN_of_isNonnegTerm h, ?_⟩
  rw [toEReal_posZero heb]
  rcases h with hz | (rfl | ⟨hf, h1⟩)
  · rw [toEReal_of_isFinite (isFinite_of_isZero heb hz), (toRat_eq_zero_iff f).mpr hz]
    simp
  · rw [toEReal_posInf]
    exact le_top
  · rw [toEReal_of_isFinite hf]
    have h0 : ((0 : ℝ) : EReal) = 0 := EReal.coe_zero
    rw [← h0, EReal.coe_le_coe_iff]
    exact_mod_cast (show (0 : ℚ) ≤ f.toRat by linarith)

/-- `IsGeOne` is closed under IEEE-754 multiplication `fpMul`. -/
theorem fpMul_isGeOne (heb : 2 ≤ eb) (hsb : 2 ≤ sb) {a b : IEEE754 eb sb}
    (ha : IsGeOne a) (hb : IsGeOne b) : IsGeOne (fpMul a b) := by
  have haNaN := not_isNaN_of_isGeOne ha
  have hbNaN := not_isNaN_of_isGeOne hb
  have haZ := not_isZero_of_isGeOne (by omega) ha
  have hbZ := not_isZero_of_isGeOne (by omega) hb
  unfold fpMul
  simp only [haNaN, hbNaN, haZ, hbZ, Bool.or_self, Bool.and_false, Bool.false_and,
    Bool.false_eq_true, ↓reduceIte]
  rcases ha with rfl | ⟨hfa, h1a⟩
  · rcases hb with rfl | ⟨_, h1b⟩
    · left; simp only [isInf_posInf, sign_posInf, Bool.xor_self, Bool.or_self, ↓reduceIte]
      exact inf_false_eq_posInf
    · have hbs : b.sign = false := sign_eq_false_of_toRat_pos (by linarith)
      left; simp only [isInf_posInf, sign_posInf, hbs, Bool.xor_self, Bool.true_or, ↓reduceIte]
      exact inf_false_eq_posInf
  · rcases hb with rfl | ⟨hfb, h1b⟩
    · have has : a.sign = false := sign_eq_false_of_toRat_pos (by linarith)
      left; simp only [isInf_posInf, sign_posInf, has, Bool.xor_self, Bool.or_true, ↓reduceIte]
      exact inf_false_eq_posInf
    · have haInf : a.isInf = false := ((isFinite_iff a).mp hfa).2
      have hbInf : b.isInf = false := ((isFinite_iff b).mp hfb).2
      simp only [haInf, hbInf, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
      have hProd : (2 : ℚ) ^ (0 : ℕ) ≤ a.toRat * b.toRat := by
        rw [pow_zero]; nlinarith
      simpa [IsGeOne, pow_zero] using roundRNE_ge_two_pow heb hsb (xor a.sign b.sign) hProd

/-- Adding `a` satisfying `IsGeOne` and `b` satisfying `IsNonnegTerm` yields `IsGeOne`. -/
theorem fpAdd_isGeOne_left (heb : 2 ≤ eb) (hsb : 2 ≤ sb) {a b : IEEE754 eb sb}
    (ha : IsGeOne a) (hb : IsNonnegTerm b) : IsGeOne (fpAdd a b) := by
  have haNaN := not_isNaN_of_isGeOne ha
  have hbNaN := not_isNaN_of_isNonnegTerm hb
  unfold fpAdd
  simp only [haNaN, hbNaN, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
  rcases ha with rfl | ⟨hfa, h1a⟩
  · rcases hb with hzb | (rfl | ⟨hfb, _⟩)
    · have hbInf : b.isInf = false := ((isFinite_iff b).mp (isFinite_of_isZero (by omega) hzb)).2
      left; simp only [isInf_posInf, hbInf, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
        sign_posInf]
      exact inf_false_eq_posInf
    · left; simp only [isInf_posInf, sign_posInf, Bool.and_self, beq_self_eq_true, ↓reduceIte]
      exact inf_false_eq_posInf
    · have hbInf : b.isInf = false := ((isFinite_iff b).mp hfb).2
      left; simp only [isInf_posInf, hbInf, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
        sign_posInf]
      exact inf_false_eq_posInf
  · have haInf : a.isInf = false := ((isFinite_iff a).mp hfa).2
    rcases hb with hzb | (rfl | ⟨hfb, h1b⟩)
    · have hbInf : b.isInf = false := ((isFinite_iff b).mp (isFinite_of_isZero (by omega) hzb)).2
      simp only [haInf, hbInf, Bool.and_self, Bool.false_eq_true, ↓reduceIte]
      have hSum : (2 : ℚ) ^ (0 : ℕ) ≤ a.toRat + b.toRat := by
        rw [pow_zero, (toRat_eq_zero_iff b).mpr hzb, add_zero]; exact h1a
      simpa [IsGeOne, pow_zero] using roundRNE_ge_two_pow heb hsb _ hSum
    · left; simp only [haInf, isInf_posInf, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
        sign_posInf]
      exact inf_false_eq_posInf
    · have hbInf : b.isInf = false := ((isFinite_iff b).mp hfb).2
      simp only [haInf, hbInf, Bool.and_self, Bool.false_eq_true, ↓reduceIte]
      have hSum : (2 : ℚ) ^ (0 : ℕ) ≤ a.toRat + b.toRat := by
        rw [pow_zero]; linarith
      simpa [IsGeOne, pow_zero] using roundRNE_ge_two_pow heb hsb _ hSum

/-- Adding `a` satisfying `IsNonnegTerm` and `b` satisfying `IsGeOne` yields `IsGeOne`. -/
theorem fpAdd_isGeOne_right (heb : 2 ≤ eb) (hsb : 2 ≤ sb) {a b : IEEE754 eb sb}
    (ha : IsNonnegTerm a) (hb : IsGeOne b) : IsGeOne (fpAdd a b) := by
  have hComm : fpAdd a b = fpAdd b a := by
    unfold fpAdd
    have haN := not_isNaN_of_isNonnegTerm ha
    have hbN := not_isNaN_of_isGeOne hb
    simp only [haN, hbN, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
    rw [Bool.and_comm a.isInf b.isInf, Bool.and_comm a.isZero b.isZero,
        Bool.and_comm a.sign b.sign, add_comm a.toRat b.toRat]
    cases hia : a.isInf <;> cases hib : b.isInf <;> simp only [Bool.false_and, Bool.true_and,
      Bool.false_eq_true, ↓reduceIte]
    have hEqSign : (a.sign == b.sign) = (b.sign == a.sign) := by
      cases a.sign <;> cases b.sign <;> rfl
    rw [hEqSign]
    split_ifs with hs
    · have hS : b.sign = a.sign := by simpa using hs
      rw [hS]
    · rfl
  rw [hComm]
  exact fpAdd_isGeOne_left heb hsb hb ha

/-- Adding two zeros produces a zero. -/
theorem fpAdd_isZero_of_isZero (heb : 1 ≤ eb) {a b : IEEE754 eb sb}
    (ha : a.isZero = true) (hb : b.isZero = true) :
    (fpAdd a b).isZero = true := by
  have ⟨haN, haI⟩ := (isFinite_iff a).mp (isFinite_of_isZero heb ha)
  have ⟨hbN, hbI⟩ := (isFinite_iff b).mp (isFinite_of_isZero heb hb)
  unfold fpAdd
  simp [haN, hbN, haI, hbI, (toRat_eq_zero_iff a).mpr ha, (toRat_eq_zero_iff b).mpr hb]

/-- Power-of-two lower bound propagation under IEEE-754 `fpMul`. -/
theorem fpMul_ge_two_pow (heb : 2 ≤ eb) (hsb : 2 ≤ sb) {m n : ℕ} {a b : IEEE754 eb sb}
    (ha : a = posInf ∨ (a.isFinite = true ∧ (2 : ℚ) ^ m ≤ a.toRat))
    (hb : b = posInf ∨ (b.isFinite = true ∧ (2 : ℚ) ^ n ≤ b.toRat)) :
    fpMul a b = posInf ∨
      ((fpMul a b).isFinite = true ∧ (2 : ℚ) ^ (m + n) ≤ (fpMul a b).toRat) := by
  have ha1 : IsGeOne a := by
    rcases ha with rfl | ⟨hf, h⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨hf, le_trans (one_le_pow₀ (by norm_num)) h⟩
  have hb1 : IsGeOne b := by
    rcases hb with rfl | ⟨hf, h⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨hf, le_trans (one_le_pow₀ (by norm_num)) h⟩
  have haNaN := not_isNaN_of_isGeOne ha1
  have hbNaN := not_isNaN_of_isGeOne hb1
  have haZ := not_isZero_of_isGeOne (by omega) ha1
  have hbZ := not_isZero_of_isGeOne (by omega) hb1
  unfold fpMul
  simp only [haNaN, hbNaN, haZ, hbZ, Bool.or_self, Bool.and_false, Bool.false_and,
    Bool.false_eq_true, ↓reduceIte]
  rcases ha with rfl | ⟨hfa, hma⟩
  · rcases hb with rfl | ⟨_, hnb⟩
    · left; simp only [isInf_posInf, sign_posInf, Bool.xor_self, Bool.or_self, ↓reduceIte]
      exact inf_false_eq_posInf
    · have hbs : b.sign = false := sign_eq_false_of_toRat_pos (lt_of_lt_of_le (by positivity) hnb)
      left; simp only [isInf_posInf, sign_posInf, hbs, Bool.xor_self, Bool.true_or, ↓reduceIte]
      exact inf_false_eq_posInf
  · rcases hb with rfl | ⟨hfb, hnb⟩
    · have has : a.sign = false := sign_eq_false_of_toRat_pos (lt_of_lt_of_le (by positivity) hma)
      left; simp only [isInf_posInf, sign_posInf, has, Bool.xor_self, Bool.or_true, ↓reduceIte]
      exact inf_false_eq_posInf
    · have haInf : a.isInf = false := ((isFinite_iff a).mp hfa).2
      have hbInf : b.isInf = false := ((isFinite_iff b).mp hfb).2
      simp only [haInf, hbInf, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
      have hProd : (2 : ℚ) ^ (m + n) ≤ a.toRat * b.toRat := by
        rw [pow_add]
        exact mul_le_mul hma hnb (by positivity) (le_trans (by positivity) hma)
      exact roundRNE_ge_two_pow heb hsb (xor a.sign b.sign) hProd

/-- Characterization of `IsGeOne`. -/
theorem isGeOne_iff (f : IEEE754 eb sb) :
    IsGeOne f ↔ f = posInf ∨ (f.isFinite = true ∧ 1 ≤ f.toRat) := by rfl

/-- Characterization of `IsNonnegTerm`. -/
theorem isNonnegTerm_iff (f : IEEE754 eb sb) :
    IsNonnegTerm f ↔ f.isZero = true ∨ IsGeOne f := by rfl

/-- `one` satisfies `IsGeOne` when `2 ≤ eb`. -/
theorem isGeOne_one (heb : 2 ≤ eb) : IsGeOne (one : IEEE754 eb sb) :=
  Or.inr ⟨isFinite_one heb, by rw [toRat_one heb]⟩

/-- `posZero` satisfies `IsNonnegTerm`. -/
theorem isNonnegTerm_posZero : IsNonnegTerm (posZero : IEEE754 eb sb) :=
  Or.inl isZero_posZero

/-- Rounding any rational `q ≥ 1` yields a float satisfying `IsGeOne`. -/
theorem roundRNE_isGeOne_of_one_le (heb : 2 ≤ eb) (hsb : 2 ≤ sb) (sz : Bool)
    {q : ℚ} (hq : 1 ≤ q) : IsGeOne (roundRNE eb sb sz q) := by
  have hq' : (2 : ℚ) ^ (0 : ℕ) ≤ q := by simpa using hq
  simpa [IsGeOne, pow_zero] using roundRNE_ge_two_pow (eb := eb) (sb := sb) heb hsb sz hq'

/-- `fpMul` propagates NaN on the left when `2 ≤ sb`. -/
theorem fpMul_isNaN_left (hsb : 2 ≤ sb) {a b : IEEE754 eb sb} (ha : a.isNaN = true) :
    (fpMul a b).isNaN = true := by
  unfold fpMul
  simp [ha, isNaN_qNaN hsb]

/-- Multiplying a zero by `+∞` produces NaN. -/
theorem fpMul_isNaN_of_isZero_posInf (hsb : 2 ≤ sb) {a : IEEE754 eb sb} (ha : a.isZero = true) :
    (fpMul a posInf).isNaN = true := by
  unfold fpMul
  simp [isNaN_eq_false_of_isZero ha, isNaN_posInf, ha, isInf_posInf, isNaN_qNaN hsb]

/-- Multiplying `+∞` by a zero produces NaN. -/
theorem fpMul_isNaN_of_posInf_isZero (hsb : 2 ≤ sb) {b : IEEE754 eb sb} (hb : b.isZero = true) :
    (fpMul posInf b).isNaN = true := by
  unfold fpMul
  simp [isNaN_posInf, isNaN_eq_false_of_isZero hb, isInf_posInf, hb, isNaN_qNaN hsb]

end IEEE754

end Papers.arxiv_2509_16237

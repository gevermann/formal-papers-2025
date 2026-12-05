module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gennady Bachman, "An Unimaginative Proof of
   Fermat's Two Squares Theorem", arXiv:2508.10234 (v1), https://arxiv.org/abs/2508.10234.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.Polynomial.ModularRoots.ThueLemma
public import Mathlib.Analysis.Real.Sqrt
public import Papers.arxiv_2508_10234.TwoSquaresBookkeeping

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Remark 2 (Least Nonnegative Residues and Thue's Inequality) and Proof-Step Counterexample

This module formalizes Remark 2 of `main.tex` (`arXiv:2508.10234v1`,
lines 69–75), together with a compiling counterexample and sharp repair for the telescoping-sum
pigeonhole step at `main.tex:57-59` and concrete intended-domain witnesses at `p = 5` and `p = 13`:

1. **Least nonnegative residue bridge**: `yVal p u x` coincides with `((u * x : ℤ) : ZMod p).val`,
   satisfying `0 ≤ val < p` and `val ≡ u * x [ZMOD p]`.
2. **Minimum inequality from the main proof**: on `{x : ℕ | 1 ≤ x < √p} = Finset.Icc 1 p.sqrt`,
   the minimum of `((u * x : ℤ) : ZMod p).val` equals `ySeq 0` and is strictly less than `√p`.
3. **Thue's inequality and NZM connection**: connects `ZMod.thue_min_val_intCast_lt_sqrt` from
   `PaperLib.NumberTheory.ModularRoots.ThueLemma` to Remark 2 and derives a two-squares
   representation directly from Thue's congruence modulo `p`.
4. **Pigeonhole counterexample and repair (`main.tex:57-59`)**: `p = 13`, `R = 3`, `y = ![4, 7, 10]`
   gives `4` positive differences `(4, 3, 3, 3)` summing to `13` with none `< 3`; replacing `< R`
   by `≤ R` holds universally from `p < (R + 1)^2`.

## Main declarations

- `Papers.arxiv_2508_10234.posSearchDomain`,
  `Papers.arxiv_2508_10234.mem_posSearchDomain_iff_lt_sqrt`,
  `Papers.arxiv_2508_10234.yVal_eq_val_intCast`: bridge between `yVal` and `ZMod.val`.
- `Papers.arxiv_2508_10234.min_mod_residue_eq_ySeq_zero`,
  `Papers.arxiv_2508_10234.min_mod_residue_lt_sqrt`:
  `min_{1 ≤ x < √p} ⟨u x⟩_p = y_0 < √p`.
- `Papers.arxiv_2508_10234.remark_thue_min_lt_sqrt`,
  `Papers.arxiv_2508_10234.two_squares_from_thue`: Remark 2's statement of Thue's inequality
  and its application to Fermat's two squares theorem.
- `Papers.arxiv_2508_10234.pigeonhole_strict_lt_sqrt_counterexample`,
  `Papers.arxiv_2508_10234.pigeonhole_le_sqrt_repaired`: counterexample to the generic `< R`
  pigeonhole inference at `main.tex:57-59` and its sharp `≤ R` repair.
- `Papers.arxiv_2508_10234.witness_five_two`, `Papers.arxiv_2508_10234.witness_thirteen_five`,
  `Papers.arxiv_2508_10234.witness_thirteen_eight`: non-degenerate prime witnesses.

## Source correspondence

- `main.tex`, lines 69–75 (`arXiv:2508.10234v1`):
  `posSearchDomain`, `yVal_eq_val_intCast`, `min_mod_residue_eq_ySeq_zero`,
  `min_mod_residue_lt_sqrt`, `remark_thue_min_lt_sqrt`, `two_squares_from_thue`.
- `main.tex`, lines 57–59 (`arXiv:2508.10234v1`):
  `pigeonhole_strict_lt_sqrt_counterexample`, `pigeonhole_le_sqrt_repaired`.

See `README.md#formalization-notes` regarding the strict-inequality pigeonhole step `< R`
at `main.tex:57-59`.
-/

public section

namespace Papers.arxiv_2508_10234

open PaperLib

/-! ### Remark 2: Least Nonnegative Residues and `min_{1 ≤ x < √p} ⟨u x⟩_p < √p` -/

/-- The positive integer search domain `{x : ℕ | 1 ≤ x ≤ p.sqrt}` (matching `1 ≤ x < √p` for
nonsquare `p`). -/
def posSearchDomain (p : ℕ) : Finset ℕ :=
  Finset.Icc 1 p.sqrt

/-- Definitional unfolding of `posSearchDomain`. -/
theorem posSearchDomain_def (p : ℕ) : posSearchDomain p = Finset.Icc 1 p.sqrt := by
  unfold posSearchDomain
  rfl

/-- For any prime `p`, membership in `posSearchDomain p` is equivalent to `1 ≤ x ∧ (x : ℝ) < √p`. -/
theorem mem_posSearchDomain_iff_lt_sqrt {p x : ℕ} (hp : p.Prime) :
    x ∈ posSearchDomain p ↔ 1 ≤ x ∧ (x : ℝ) < Real.sqrt p := by
  rw [posSearchDomain_def, Finset.mem_Icc]
  refine and_congr_right fun _ ↦ ?_
  constructor
  · intro h
    rw [Real.lt_sqrt (Nat.cast_nonneg _)]
    have hsq := sqrt_sq_lt_prime hp
    exact_mod_cast lt_of_le_of_lt (Nat.pow_le_pow_left h 2) hsq
  · intro h
    rw [Real.lt_sqrt (Nat.cast_nonneg _)] at h
    have hsq : x ^ 2 < p := by exact_mod_cast h
    exact Nat.le_sqrt'.mpr (le_of_lt hsq)

/-- For a prime `p ≡ 1 (mod 4)`, `posSearchDomain p` is nonempty. -/
theorem posSearchDomain_nonempty {p : ℕ} (hp : p.Prime) (hp4 : p % 4 = 1) :
    (posSearchDomain p).Nonempty := by
  refine ⟨1, ?_⟩
  rw [posSearchDomain_def, Finset.mem_Icc]
  have h2 := two_le_sqrt_of_prime_mod_four hp hp4
  exact ⟨le_rfl, by omega⟩

/-- The function `yVal p u x` coincides with the least nonnegative residue
`((u * (x : ℤ) : ℤ) : ZMod p).val`. -/
theorem yVal_eq_val_intCast {p u x : ℕ} (hp : p.Prime) :
    yVal p u x = (((u : ℤ) * (x : ℤ) : ℤ) : ZMod p).val := by
  have : NeZero p := ⟨hp.ne_zero⟩
  rw [yVal_def]
  have hlt : (u * x) % p < p := Nat.mod_lt _ hp.pos
  refine (ZMod.val_intCast_eq_of_lt hlt ?_).symm
  have hmod : (((u * x) % p : ℕ) : ℤ) = ((u : ℤ) * x) % (p : ℤ) := by
    exact_mod_cast rfl
  rw [hmod]
  exact Int.mod_modEq ((u : ℤ) * x) (p : ℤ)

/-- The minimum of `⟨u x⟩_p` over `1 ≤ x < √p` equals `y_0`. -/
theorem min_mod_residue_eq_ySeq_zero {p u : ℕ} (hp : p.Prime) (hp4 : p % 4 = 1)
    (hu : p ∣ u ^ 2 + 1) :
    (posSearchDomain p).inf' (posSearchDomain_nonempty hp hp4)
      (fun x ↦ (((u : ℤ) * (x : ℤ) : ℤ) : ZMod p).val) =
      ySeq hp hp4 hu ⟨0, lt_of_lt_of_le zero_lt_two (two_le_sqrt_of_prime_mod_four hp hp4)⟩ := by
  have h2R := two_le_sqrt_of_prime_mod_four hp hp4
  let i0 : Fin p.sqrt := ⟨0, lt_of_lt_of_le zero_lt_two h2R⟩
  have hb0 := ySeq_mem_bounds_and_xSeq hp hp4 hu i0
  refine le_antisymm ?_ ?_
  · have hx0_mem : xSeq hp hp4 hu i0 ∈ posSearchDomain p := by
      rw [posSearchDomain_def, Finset.mem_Icc]
      exact ⟨hb0.2.2.1, hb0.2.2.2.1⟩
    have hle := Finset.inf'_le
      (f := fun x : ℕ ↦ (((u : ℤ) * (x : ℤ) : ℤ) : ZMod p).val) hx0_mem
    rwa [← yVal_eq_val_intCast hp, hb0.2.2.2.2] at hle
  · rw [Finset.le_inf'_iff]
    intro x hx
    rw [posSearchDomain_def, Finset.mem_Icc] at hx
    obtain ⟨j, hj, _⟩ := exists_unique_xSeq_eq hp hp4 hu hx.1 hx.2
    have hbj := ySeq_mem_bounds_and_xSeq hp hp4 hu j
    have hval : (((u : ℤ) * (x : ℤ) : ℤ) : ZMod p).val = ySeq hp hp4 hu j := by
      rw [← yVal_eq_val_intCast hp, ← hj, hbj.2.2.2.2]
    rw [hval]
    exact (ySeq_strictMono hp hp4 hu).monotone (show i0 ≤ j from Nat.zero_le j.1)

/-- **Remark 2 inequality**: for any prime `p ≡ 1 (mod 4)` and `u` with `p ∣ u ^ 2 + 1`,
`min_{1 ≤ x < √p} ⟨u x⟩_p < √p`. -/
theorem min_mod_residue_lt_sqrt {p u : ℕ} (hp : p.Prime) (hp4 : p % 4 = 1)
    (hu : p ∣ u ^ 2 + 1) :
    (((posSearchDomain p).inf' (posSearchDomain_nonempty hp hp4)
      (fun x ↦ (((u : ℤ) * (x : ℤ) : ℤ) : ZMod p).val) : ℕ) : ℝ) < Real.sqrt p := by
  rw [min_mod_residue_eq_ySeq_zero hp hp4 hu]
  have hy0 := ySeq_zero_le_sqrt hp hp4 hu
  rw [Real.lt_sqrt (Nat.cast_nonneg _)]
  have hsq := sqrt_sq_lt_prime hp
  exact_mod_cast lt_of_le_of_lt (Nat.pow_le_pow_left hy0 2) hsq

/-- **Remark 2 (Thue's inequality)**: for all integers `m ≥ 2` and `a : ℤ` with `IsCoprime a m`,
the minimum over `1 ≤ |x| ≤ √m` satisfies `1 ≤ min ⟨a x⟩_m < √m`. -/
theorem remark_thue_min_lt_sqrt {m : ℕ} (hm : 2 ≤ m) {a : ℤ} (ha : IsCoprime a m) :
    1 ≤ (ZMod.thueSearchDomain m).inf' (ZMod.thueSearchDomain_nonempty (by omega))
        (fun x ↦ ((a * x : ℤ) : ZMod m).val) ∧
      (((ZMod.thueSearchDomain m).inf' (ZMod.thueSearchDomain_nonempty (by omega))
        (fun x ↦ ((a * x : ℤ) : ZMod m).val) : ℕ) : ℝ) < Real.sqrt m :=
  ⟨ZMod.thue_min_val_intCast_pos hm ha, ZMod.thue_min_val_intCast_lt_sqrt hm a⟩

/-- **Remark 2 (NZM two-squares deduction via Thue's lemma)**: applying
`Int.exists_thue_congruence` to a prime `p ≡ 1 (mod 4)` and `u` with `p ∣ u ^ 2 + 1` directly
produces `a, b > 0` with `a ^ 2 + b ^ 2 = p`. -/
theorem two_squares_from_thue {p u : ℕ} (hp : p.Prime) (hp4 : p % 4 = 1)
    (hu : p ∣ u ^ 2 + 1) :
    ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ a ^ 2 + b ^ 2 = p := by
  have h5 := five_le_of_prime_mod_four_eq_one hp hp4
  have hcop : IsCoprime (u : ℤ) (p : ℤ) := by
    obtain ⟨k, hk⟩ := hu
    refine ⟨-(u : ℤ), k, ?_⟩
    have hkz : (p : ℤ) * k = (u : ℤ) ^ 2 + 1 := by exact_mod_cast hk.symm
    linarith
  obtain ⟨x, y, hx1, hxR, hy1, hyR, hmod⟩ := Int.exists_thue_congruence (by omega) hcop
  have hle_R : (p - 1).sqrt ≤ p.sqrt := Nat.sqrt_le_sqrt (Nat.sub_le p 1)
  have hz : ((x.natAbs ^ 2 + y.natAbs ^ 2 : ℕ) : ZMod p) = 0 := by
    have hz_int : ((x ^ 2 + y ^ 2 : ℤ) : ZMod p) = 0 := by
      have hmodz : ((u : ℤ) : ZMod p) * (x : ZMod p) = (y : ZMod p) := by
        simpa only [Int.cast_mul] using (ZMod.intCast_eq_intCast_iff _ _ p).mpr hmod
      have hsq : ((u : ℤ) : ZMod p) ^ 2 = -1 := by
        have h0 := (ZMod.natCast_eq_zero_iff (u ^ 2 + 1) p).mpr hu
        rw [Nat.cast_add, Nat.cast_pow, Nat.cast_one] at h0
        simpa using eq_neg_of_add_eq_zero_left (by linear_combination h0)
      rw [Int.cast_add, Int.cast_pow, Int.cast_pow, ← hmodz]
      calc
        (x : ZMod p) ^ 2 + (((u : ℤ) : ZMod p) * (x : ZMod p)) ^ 2
            = (1 + ((u : ℤ) : ZMod p) ^ 2) * (x : ZMod p) ^ 2 := by ring
        _ = (1 + (-1)) * (x : ZMod p) ^ 2 := by rw [hsq]
        _ = 0 := by ring
    have hnat_int : ((x.natAbs ^ 2 + y.natAbs ^ 2 : ℕ) : ℤ) = x ^ 2 + y ^ 2 := by
      push_cast
      rw [sq_abs, sq_abs]
    have hcast_eq :
        ((x.natAbs ^ 2 + y.natAbs ^ 2 : ℕ) : ZMod p) = ((x ^ 2 + y ^ 2 : ℤ) : ZMod p) := by
      rw [← Int.cast_natCast (x.natAbs ^ 2 + y.natAbs ^ 2), hnat_int]
    rw [hcast_eq, hz_int]
  have hdvd : p ∣ x.natAbs ^ 2 + y.natAbs ^ 2 := (ZMod.natCast_eq_zero_iff _ p).mp hz
  obtain ⟨k, hk⟩ := hdvd
  have hpos : 0 < x.natAbs ^ 2 + y.natAbs ^ 2 := by nlinarith
  have hupper : x.natAbs ^ 2 + y.natAbs ^ 2 < 2 * p := by
    have hyR' : y.natAbs ≤ p.sqrt := le_trans hyR hle_R
    have hsq := sqrt_sq_lt_prime hp
    nlinarith
  have hk1 : k = 1 := by
    have hp0 := hp.pos
    nlinarith
  exact ⟨x.natAbs, y.natAbs, hx1, hy1, by rw [hk, hk1, mul_one]⟩

/-! ### Proof-Step Counterexample and Sharp Repair (`main.tex:57-59`) -/

/-- Counterexample to the generic telescoping-sum pigeonhole inference at `main.tex:57-59`:
for `p = 13` (`Nat.Prime 13`, `13 % 4 = 1`, `R = Nat.sqrt 13 = 3`), the strictly increasing
sequence `0 < 4 < 7 < 10 < 13` has `4` positive consecutive differences `(4, 3, 3, 3)` summing to
`13`, yet none of the differences is strictly less than `R = 3`. -/
theorem pigeonhole_strict_lt_sqrt_counterexample :
    let p : ℕ := 13
    let R : ℕ := p.sqrt
    let y : Fin 3 → ℕ := ![4, 7, 10]
    let d : Fin 4 → ℕ := ![y 0, y 1 - y 0, y 2 - y 1, p - y 2]
    p.Prime ∧ p % 4 = 1 ∧ R = 3 ∧
      StrictMono y ∧ 0 < y 0 ∧ y 2 < p ∧
      (∀ i : Fin 4, 0 < d i) ∧
      (∑ i : Fin 4, d i) = p ∧
      ¬ ∃ i : Fin 4, d i < R := by
  have h13 : Nat.Prime 13 := by decide
  have hR : Nat.sqrt 13 = 3 := (Nat.eq_sqrt.mpr (by norm_num)).symm
  refine ⟨h13, by decide, hR, ?_, by decide, by decide, ?_, ?_, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [Matrix.cons_val_zero, Matrix.cons_val_one]
  · intro i
    fin_cases i <;> decide
  · decide
  · rw [hR]
    rintro ⟨i, hi⟩
    fin_cases i <;> revert hi <;> decide

/-- Sharp repaired pigeonhole step: for any natural number `p` (`R = p.sqrt`), if `R + 1`
numbers sum to `p`, at least one of them is `≤ R` (from `p < (R + 1) ^ 2`). -/
theorem pigeonhole_le_sqrt_repaired {p : ℕ} (d : Fin (p.sqrt + 1) → ℕ)
    (hsum : ∑ i : Fin (p.sqrt + 1), d i = p) :
    ∃ i : Fin (p.sqrt + 1), d i ≤ p.sqrt := by
  by_contra hnone
  push Not at hnone
  have hge : ∀ i : Fin (p.sqrt + 1), p.sqrt + 1 ≤ d i := fun i ↦ hnone i
  have hsum_le : (p.sqrt + 1) ^ 2 ≤ ∑ i : Fin (p.sqrt + 1), d i := by
    calc
      (p.sqrt + 1) ^ 2 = ∑ _i : Fin (p.sqrt + 1), (p.sqrt + 1) := by simp [sq]
      _ ≤ ∑ i : Fin (p.sqrt + 1), d i := Finset.sum_le_sum fun i _ ↦ hge i
  rw [hsum] at hsum_le
  have hlt : p < (p.sqrt + 1) ^ 2 := by
    simpa only [Nat.succ_eq_add_one] using Nat.lt_succ_sqrt' p
  omega

/-! ### Concrete Intended-Domain Prime Witnesses (`p = 5` and `p = 13`) -/

/-- Non-degenerate intended-domain witness at `p = 5`, `u = 2`: `y_0 = 2 ≤ 2 < 4 = y_1` and
`1^2 + 2^2 = 5`. -/
theorem witness_five_two :
    Nat.Prime 5 ∧ 5 % 4 = 1 ∧ 5 ∣ 2 ^ 2 + 1 ∧
      yVal 5 2 1 = 2 ∧ yVal 5 2 2 = 4 ∧ 1 ^ 2 + 2 ^ 2 = 5 := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, by decide⟩ <;>
    simp [yVal_def]

/-- Non-degenerate intended-domain witness at `p = 13`, `u = 5`: `y_0 = 2 ≤ 3 < 5 = y_1` and
`3^2 + 2^2 = 13`. -/
theorem witness_thirteen_five :
    Nat.Prime 13 ∧ 13 % 4 = 1 ∧ 13 ∣ 5 ^ 2 + 1 ∧
      yVal 13 5 3 = 2 ∧ yVal 13 5 1 = 5 ∧ yVal 13 5 2 = 10 ∧ 3 ^ 2 + 2 ^ 2 = 13 := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, by decide⟩ <;>
    simp [yVal_def]

/-- Non-degenerate intended-domain witness at `p = 13`, `u = 8`: the minimum residue attains the
boundary `y_0 = 3 = R` (`2^2 + 3^2 = 13`), while `13 - y_2 = 2 < 3 = R`. -/
theorem witness_thirteen_eight :
    Nat.Prime 13 ∧ 13 % 4 = 1 ∧ 13 ∣ 8 ^ 2 + 1 ∧
      yVal 13 8 2 = 3 ∧ yVal 13 8 1 = 8 ∧ yVal 13 8 3 = 11 ∧ 2 ^ 2 + 3 ^ 2 = 13 := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, by decide⟩ <;>
    simp [yVal_def]

end Papers.arxiv_2508_10234

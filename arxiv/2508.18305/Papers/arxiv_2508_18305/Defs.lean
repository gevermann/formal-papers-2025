module

/-
Source paper attribution (adapted work):
- Title: Small composite numbers in orbits of linear maps
- Author: Jose Reyes
- Source: arXiv:2508.18305 (v1), https://arxiv.org/abs/2508.18305v1
- Copyright: Copyright © 2025 Jose Reyes (retained under CC BY 4.0)
- License: Creative Commons Attribution 4.0 International (CC BY 4.0),
  https://creativecommons.org/licenses/by/4.0/
  Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
- Disclaimer of warranties: Provided "as-is" without warranties or conditions of any kind
  (see Section 5 of CC BY 4.0).
- Adaptation notice: AI-generated Lean 4 formalization adapted from the source preprint.
- Non-endorsement notice: Nothing in this formalization constitutes or implies endorsement
  by the author or licensor.
-/

public import PaperLib.NumberTheory.Divisor.CompositeSequence.Basic
public import PaperLib.NumberTheory.Prime.SophieGermain
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Order.Lattice.Nat
public import Mathlib.RingTheory.Coprime.Basic

import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Nat.Prime.Int
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum.Prime

/-!
# Forward Orbits of Linear Maps and Rooted Cunningham Chains

This module formalizes the foundational definitions, closed-form iterate identities, orbit
monotonicity and coprimality properties, and concrete chain witnesses for `arXiv:2508.18305v1`
(*Small composite numbers in orbits of linear maps* by Jose Reyes). All declarations are isolated
inside `namespace Papers.arxiv_2508_18305`.

Specifically, we define strict forward orbits of integer polynomials (illustrated by the Fermat
number orbit of `X ^ 2 - 2 * X + 2` at `3`), affine linear maps `z ↦ a * z + b` on `ℕ` and `ℤ`
together with their geometric-sum and exact-quotient iterate formulas, Sophie Germain primes,
classical and complete generalized Cunningham chains, and rooted Cunningham chains with their
canonical `sInf`-based length function `rootedCunninghamLength`.

## Main declarations (inside `Papers.arxiv_2508_18305`)

- `Polynomial.forwardOrbit`, `Polynomial.forwardOrbit_def`, `Polynomial.mem_forwardOrbit_iff`,
  `Polynomial.iterate_eval_fermat`, `Polynomial.forwardOrbit_fermat`: strict forward polynomial
  orbits over `ℤ` and the Fermat orbit identity at `z = 3`.
- `Nat.affineLinearMap`, `Int.affineLinearMap`, `Int.affineLinearMap_natCast`,
  `Int.iterate_affineLinearMap_natCast`, `Nat.iterate_affineLinearMap`,
  `Int.iterate_affineLinearMap`, `Int.mul_sub_one_iterate_affineLinearMap`,
  `Nat.sum_pow_mul_eq_mul_div`, `Nat.iterate_affineLinearMap_eq_add_div`: affine linear maps and
  explicit iterate formulas.
- `Nat.lt_affineLinearMap`, `Nat.lt_iterate_affineLinearMap`,
  `Nat.strictMono_iterate_affineLinearMap`, `Nat.one_lt_iterate_affineLinearMap`,
  `Int.lt_affineLinearMap`, `Int.lt_iterate_affineLinearMap`,
  `Int.strictMono_iterate_affineLinearMap`, `Int.one_lt_iterate_affineLinearMap`,
  `Nat.coprime_affineLinearMap_left`, `Int.isCoprime_affineLinearMap_left`,
  `Nat.isComposite_iterate_affineLinearMap_of_not_coprime`: growth, strict monotonicity,
  coprimality with the leading coefficient, and common-factor compositeness along orbits.
- `Nat.IsSophieGermainPrime`, `Nat.IsCunninghamChain`, `Nat.iterate_affineLinearMap_two_one`,
  `Int.IsGeneralizedCunninghamChain`, `Int.IsGeneralizedCunninghamChain.pos`,
  `Int.IsCompleteGeneralizedCunninghamChain`, `Nat.isCunninghamChain_41_3`,
  `Int.isCompleteGeneralizedCunninghamChain_41_3`, `Int.isCompleteGeneralizedCunninghamChain_2_5`,
  `Int.not_isGeneralizedCunninghamChain_neg_two`,
  `Int.not_isCompleteGeneralizedCunninghamChain_neg_two`: Sophie Germain primes and
  classical/generalized Cunningham chains with positive and negative witnesses.
- `Nat.IsRootedCunninghamChain`, `Int.IsRootedCunninghamChain`,
  `Int.isRootedCunninghamChain_natCast_iff`, `Int.not_isRootedCunninghamChain_neg_nine`,
  `Nat.IsRootedCunninghamChain.lt_of_isComposite`,
  `Int.IsRootedCunninghamChain.lt_of_isComposite`, `Nat.IsRootedCunninghamChain.eq`,
  `Int.IsRootedCunninghamChain.eq`, `Int.isRootedCunninghamChain_sub_one_div_two_of_complete`,
  `Int.not_exists_affineLinearMap_two_one_eq_two`,
  `Int.IsRootedCunninghamChain.isGeneralizedCunninghamChain_succ`,
  `Nat.rootedCunninghamLength`, `Int.rootedCunninghamLength`,
  `Nat.isRootedCunninghamChain_and_lt_of_isComposite_iterate`,
  `Int.isRootedCunninghamChain_and_lt_of_isComposite_iterate`: rooted Cunningham chains, uniqueness,
  generalization of odd-prime complete Cunningham chains, and total length APIs.

## Source correspondence

- `arXiv:2508.18305v1`, Section 1 (`Intro`):
  - Forward orbits `\mathcal{O}_P(z)` and the Fermat polynomial `P(z) = z^2 - 2z + 2` at `z = 3`:
    `Polynomial.forwardOrbit`, `Polynomial.iterate_eval_fermat`, `Polynomial.forwardOrbit_fermat`.
  - Sophie Germain primes, Cunningham chains (`{41, 83, 167}`), generalized Cunningham chains, and
    complete generalized Cunningham chains (`{2, 5, 11, 23, 47}`): `Nat.IsSophieGermainPrime`,
    `Nat.IsCunninghamChain`, `Nat.iterate_affineLinearMap_two_one`,
    `Int.IsGeneralizedCunninghamChain`, `Int.IsCompleteGeneralizedCunninghamChain`,
    `Nat.isCunninghamChain_41_3`, `Int.isCompleteGeneralizedCunninghamChain_41_3`,
    `Int.isCompleteGeneralizedCunninghamChain_2_5`.
  - Rooted Cunningham chains (`RootDef`) and comparison with complete and prime-rooted chains:
    `Nat.IsRootedCunninghamChain`, `Int.IsRootedCunninghamChain`, `Nat.rootedCunninghamLength`,
    `Int.rootedCunninghamLength`, `Int.isRootedCunninghamChain_sub_one_div_two_of_complete`,
    `Int.not_exists_affineLinearMap_two_one_eq_two`,
    `Int.IsRootedCunninghamChain.isGeneralizedCunninghamChain_succ`.
- `arXiv:2508.18305v1`, Section 2 (`MehSection`):
  - Strict growth `f(z) = az + b > z + b > z`, explicit geometric-sum and quotient formulas for
    `f^n(z)`, coprimality of `f(z)` with `a`, compositeness when `\gcd(z, b) > 1`, and the root-`1`
    example `{5, 13, 29, 61}` for `f(z) = 2z + 3`: `Nat.lt_affineLinearMap`,
    `Nat.iterate_affineLinearMap`, `Nat.iterate_affineLinearMap_eq_add_div`,
    `Nat.coprime_affineLinearMap_left`, `Nat.isComposite_iterate_affineLinearMap_of_not_coprime`,
    `Nat.isRootedCunninghamChain_2_3_1_4`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2508_18305

open PaperLib

namespace Polynomial

/-! ### 1. Strict Forward Orbits of Integer Polynomials -/

/-- The strict forward orbit `{P(z), P(P(z)), ...}` of an integer `z : ℤ` under iteration of
polynomial evaluation `x ↦ P.eval x` for `P : _root_.Polynomial ℤ`. -/
def forwardOrbit (P : _root_.Polynomial ℤ) (z : ℤ) : Set ℤ :=
  Set.range fun i : ℕ ↦ (fun x ↦ P.eval x)^[i + 1] z

lemma forwardOrbit_def (P : _root_.Polynomial ℤ) (z : ℤ) :
    forwardOrbit P z = Set.range fun i : ℕ ↦ (fun x ↦ P.eval x)^[i + 1] z :=
  rfl

@[simp, grind =]
theorem mem_forwardOrbit_iff {P : _root_.Polynomial ℤ} {z w : ℤ} :
    w ∈ forwardOrbit P z ↔ ∃ i : ℕ, (fun x ↦ P.eval x)^[i + 1] z = w :=
  Set.mem_range

/-- Iterating `P(z) = z ^ 2 - 2 * z + 2` from `z = 3` produces the `n`-th Fermat number
`2 ^ (2 ^ n) + 1` for every `n : ℕ`. -/
theorem iterate_eval_fermat (n : ℕ) :
    (fun x : ℤ ↦
      (_root_.Polynomial.X ^ 2 - 2 * _root_.Polynomial.X + 2 : _root_.Polynomial ℤ).eval x)^[n] 3 =
      2 ^ (2 ^ n) + 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    simp only [_root_.Polynomial.eval_add, _root_.Polynomial.eval_sub, _root_.Polynomial.eval_pow,
      _root_.Polynomial.eval_X, _root_.Polynomial.eval_mul, _root_.Polynomial.eval_ofNat]
    calc (2 ^ (2 ^ n) + 1 : ℤ) ^ 2 - 2 * (2 ^ (2 ^ n) + 1) + 2
        = ((2 : ℤ) ^ (2 ^ n)) ^ 2 + 1 := by ring
      _ = 2 ^ (2 ^ (n + 1)) + 1 := by rw [← pow_mul, ← pow_succ]

/-- The strict forward orbit of `3` under `X ^ 2 - 2 * X + 2` is the set of Fermat numbers
`2 ^ (2 ^ (i + 1)) + 1` (`i ≥ 0`). -/
theorem forwardOrbit_fermat :
    forwardOrbit
        (_root_.Polynomial.X ^ 2 - 2 * _root_.Polynomial.X + 2 : _root_.Polynomial ℤ) 3 =
      Set.range fun i : ℕ ↦ (2 ^ (2 ^ (i + 1)) + 1 : ℤ) := by
  rw [forwardOrbit_def]
  congr 1
  ext i
  exact iterate_eval_fermat (i + 1)

end Polynomial

/-! ### 2. Affine Linear Maps and Explicit Iterate Formulas -/

namespace Nat

/-- The affine linear map `z ↦ a * z + b` on natural numbers. -/
def affineLinearMap (a b z : ℕ) : ℕ :=
  a * z + b

lemma affineLinearMap_def (a b z : ℕ) : affineLinearMap a b z = a * z + b :=
  rfl

@[simp, grind =]
theorem affineLinearMap_apply (a b z : ℕ) : affineLinearMap a b z = a * z + b :=
  rfl

/-- Explicit geometric-sum formula for the `n`-th iterate of `z ↦ a * z + b` on `ℕ`. -/
theorem iterate_affineLinearMap (a b z n : ℕ) :
    (affineLinearMap a b)^[n] z = a ^ n * z + ∑ j ∈ Finset.range n, a ^ j * b := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, affineLinearMap_apply, Finset.sum_range_succ']
    have hsum :
        ∑ k ∈ Finset.range n, a ^ (k + 1) * b = a * ∑ k ∈ Finset.range n, a ^ k * b := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [pow_succ', mul_assoc]
    rw [hsum, pow_zero, one_mul, pow_succ']
    ring

end Nat

namespace Int

/-- The affine linear map `z ↦ a * z + b` on integers. -/
def affineLinearMap (a b z : ℤ) : ℤ :=
  a * z + b

lemma affineLinearMap_def (a b z : ℤ) : affineLinearMap a b z = a * z + b :=
  rfl

@[simp, grind =]
theorem affineLinearMap_apply (a b z : ℤ) : affineLinearMap a b z = a * z + b :=
  rfl

/-- Casting `Nat.affineLinearMap a b z` to `ℤ` agrees with `Int.affineLinearMap`. -/
@[norm_cast]
theorem affineLinearMap_natCast (a b z : ℕ) :
    Int.affineLinearMap (a : ℤ) (b : ℤ) (z : ℤ) = (Nat.affineLinearMap a b z : ℤ) := by
  simp

/-- Iterating `Int.affineLinearMap` on cast natural numbers agrees with casting the `ℕ`-iterate. -/
@[simp, norm_cast]
theorem iterate_affineLinearMap_natCast (a b z n : ℕ) :
    (Int.affineLinearMap (a : ℤ) (b : ℤ))^[n] (z : ℤ) = ((Nat.affineLinearMap a b)^[n] z : ℤ) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, affineLinearMap_natCast]

/-- Explicit geometric-sum formula for the `n`-th iterate of `z ↦ a * z + b` on `ℤ`. -/
theorem iterate_affineLinearMap (a b z : ℤ) (n : ℕ) :
    (affineLinearMap a b)^[n] z = a ^ n * z + ∑ j ∈ Finset.range n, a ^ j * b := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, affineLinearMap_apply, Finset.sum_range_succ']
    have hsum :
        ∑ k ∈ Finset.range n, a ^ (k + 1) * b = a * ∑ k ∈ Finset.range n, a ^ k * b := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [pow_succ', mul_assoc]
    rw [hsum, pow_zero, one_mul, pow_succ']
    ring

/-- Division-free telescoping identity `(a - 1) * ∑_{j < n} a ^ j * b = b * (a ^ n - 1)` in `ℤ`. -/
theorem mul_sub_one_sum_pow_mul (a b : ℤ) (n : ℕ) :
    (a - 1) * ∑ j ∈ Finset.range n, a ^ j * b = b * (a ^ n - 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih, pow_succ]
    ring

/-- Division-free closed form for `(a - 1) * f^[n](z)` in `ℤ`. -/
theorem mul_sub_one_iterate_affineLinearMap (a b z : ℤ) (n : ℕ) :
    (a - 1) * (affineLinearMap a b)^[n] z = (a - 1) * (a ^ n * z) + b * (a ^ n - 1) := by
  rw [iterate_affineLinearMap, mul_add, mul_sub_one_sum_pow_mul]

end Int

namespace Nat

/-- For `1 < a`, the geometric sum `∑_{j < n} a ^ j * b` equals `b * ((a ^ n - 1) / (a - 1))`. -/
theorem sum_pow_mul_eq_mul_div {a : ℕ} (ha : 1 < a) (b n : ℕ) :
    ∑ j ∈ Finset.range n, a ^ j * b = b * ((a ^ n - 1) / (a - 1)) := by
  have hpos : 0 < a - 1 := by omega
  apply _root_.Nat.eq_of_mul_eq_mul_left hpos
  have hdvd : a - 1 ∣ a ^ n - 1 := _root_.Nat.sub_one_dvd_pow_sub_one a n
  have hmul_div : (a - 1) * (b * ((a ^ n - 1) / (a - 1))) = b * (a ^ n - 1) := by
    calc (a - 1) * (b * ((a ^ n - 1) / (a - 1)))
        = b * ((a - 1) * ((a ^ n - 1) / (a - 1))) := by ring
      _ = b * (a ^ n - 1) := by rw [Nat.mul_div_cancel' hdvd]
  rw [hmul_div]
  have ha1 : 1 ≤ a := by omega
  have han : 1 ≤ a ^ n := Nat.one_le_pow n a ha1
  zify [ha1, han]
  simpa using Int.mul_sub_one_sum_pow_mul (a : ℤ) (b : ℤ) n

/-- Closed-form quotient formula `f^[n](z) = a ^ n * z + b * ((a ^ n - 1) / (a - 1))` for `1 < a`
on `ℕ`. -/
theorem iterate_affineLinearMap_eq_add_div {a : ℕ} (ha : 1 < a) (b z n : ℕ) :
    (affineLinearMap a b)^[n] z = a ^ n * z + b * ((a ^ n - 1) / (a - 1)) := by
  rw [iterate_affineLinearMap, sum_pow_mul_eq_mul_div ha]

/-! ### 3. Orbit Growth, Monotonicity, Coprimality, and Common-Divisor Compositeness -/

/-- Positivity is preserved under any number of iterations of `Nat.affineLinearMap a b` when
`1 < a` and `0 < z`. -/
theorem iterate_affineLinearMap_pos {a : ℕ} (ha : 1 < a) (b : ℕ) {z : ℕ} (hz : 0 < z) (n : ℕ) :
    0 < (affineLinearMap a b)^[n] z := by
  rw [iterate_affineLinearMap]
  have hpow : 0 < a ^ n := Nat.pow_pos (by omega)
  exact Nat.add_pos_left (Nat.mul_pos hpow hz) _

/-- For `1 < a`, `0 < b`, and `0 < z`, `z < a * z + b`. -/
theorem lt_affineLinearMap {a b z : ℕ} (ha : 1 < a) (hb : 0 < b) (hz : 0 < z) :
    z < affineLinearMap a b z := by
  rw [affineLinearMap_apply]
  calc z < z + b := Nat.lt_add_of_pos_right hb
    _ < a * z + b := Nat.add_lt_add_right (lt_mul_of_one_lt_left hz ha) b

/-- For `1 < a`, `0 < b`, and `0 < z`, the orbit `n ↦ (affineLinearMap a b)^[n] z` is strictly
increasing. -/
theorem strictMono_iterate_affineLinearMap {a b z : ℕ} (ha : 1 < a) (hb : 0 < b) (hz : 0 < z) :
    StrictMono fun n ↦ (affineLinearMap a b)^[n] z := by
  refine strictMono_nat_of_lt_succ fun n ↦ ?_
  rw [Function.iterate_succ_apply']
  exact lt_affineLinearMap ha hb (iterate_affineLinearMap_pos ha b hz n)

/-- For `1 < a`, `0 < b`, `0 < z`, and `1 ≤ n`, the `n`-th iterate strictly exceeds `z`. -/
theorem lt_iterate_affineLinearMap {a b z n : ℕ} (ha : 1 < a) (hb : 0 < b) (hz : 0 < z)
    (hn : 1 ≤ n) : z < (affineLinearMap a b)^[n] z := by
  simpa using strictMono_iterate_affineLinearMap ha hb hz (by omega : 0 < n)

/-- For `1 < a`, `0 < b`, `0 < z`, and `1 ≤ n`, the `n`-th iterate strictly exceeds `1`. -/
theorem one_lt_iterate_affineLinearMap {a b z n : ℕ} (ha : 1 < a) (hb : 0 < b) (hz : 0 < z)
    (hn : 1 ≤ n) : 1 < (affineLinearMap a b)^[n] z :=
  lt_of_le_of_lt hz (lt_iterate_affineLinearMap ha hb hz hn)

/-- Whenever `a` and `b` are coprime, `a * z + b` is coprime with `a` for every `z : ℕ`. -/
theorem coprime_affineLinearMap_left {a b z : ℕ} (hab : Nat.Coprime a b) :
    Nat.Coprime (affineLinearMap a b z) a := by
  rw [Nat.coprime_iff_gcd_eq_one]
  set d := (affineLinearMap a b z).gcd a
  have hd1 : d ∣ a * z + b := by
    rw [← affineLinearMap_apply]
    exact Nat.gcd_dvd_left _ _
  have hd2 : d ∣ a := Nat.gcd_dvd_right _ _
  have hdb : d ∣ b := (Nat.dvd_add_right (dvd_mul_of_dvd_left hd2 z)).mp hd1
  exact Nat.eq_one_of_dvd_one (hab.gcd_eq_one ▸ Nat.dvd_gcd hd2 hdb)

/-- If `1 < a`, `0 < b`, `0 < z`, and `z` is not coprime with `b`, then every positive iterate
`(affineLinearMap a b)^[n] z` (`n ≥ 1`) is composite. -/
theorem isComposite_iterate_affineLinearMap_of_not_coprime {a b z n : ℕ} (ha : 1 < a) (hb : 0 < b)
    (hz : 0 < z) (hnotcop : ¬ Nat.Coprime z b) (hn : 1 ≤ n) :
    Nat.IsComposite ((affineLinearMap a b)^[n] z) := by
  set d := Nat.gcd z b
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_right z hb
  have hd_ne_one : d ≠ 1 := mt Nat.coprime_iff_gcd_eq_one.mpr hnotcop
  have hd_gt_one : 1 < d := by omega
  have hd_dvd_z : d ∣ z := Nat.gcd_dvd_left z b
  have hd_dvd_b : d ∣ b := Nat.gcd_dvd_right z b
  have hd_le_z : d ≤ z := Nat.le_of_dvd hz hd_dvd_z
  have hd_lt : d < (affineLinearMap a b)^[n] z :=
    lt_of_le_of_lt hd_le_z (lt_iterate_affineLinearMap ha hb hz hn)
  have hd_dvd_iter : d ∣ (affineLinearMap a b)^[n] z := by
    rw [iterate_affineLinearMap_eq_add_div ha]
    exact dvd_add (dvd_mul_of_dvd_right hd_dvd_z _) (dvd_mul_of_dvd_left hd_dvd_b _)
  exact Nat.isComposite_of_dvd_of_lt hd_gt_one hd_lt hd_dvd_iter

end Nat

namespace Int

/-- For `1 < a`, `0 < b`, and `0 < z` in `ℤ`, `z < a * z + b`. -/
theorem lt_affineLinearMap {a b z : ℤ} (ha : 1 < a) (hb : 0 < b) (hz : 0 < z) :
    z < affineLinearMap a b z := by
  lift a to ℕ using (by omega) with a₀
  lift b to ℕ using (by omega) with b₀
  lift z to ℕ using (by omega) with z₀
  rw [affineLinearMap_natCast]
  exact_mod_cast Nat.lt_affineLinearMap (by omega) (by omega) (by omega)

/-- For `1 < a`, `0 < b`, and `0 < z` in `ℤ`, `n ↦ (affineLinearMap a b)^[n] z` is strictly
increasing. -/
theorem strictMono_iterate_affineLinearMap {a b z : ℤ} (ha : 1 < a) (hb : 0 < b) (hz : 0 < z) :
    StrictMono fun n ↦ (affineLinearMap a b)^[n] z := by
  lift a to ℕ using (by omega) with a₀
  lift b to ℕ using (by omega) with b₀
  lift z to ℕ using (by omega) with z₀
  intro m n hmn
  dsimp only
  rw [iterate_affineLinearMap_natCast, iterate_affineLinearMap_natCast]
  exact_mod_cast Nat.strictMono_iterate_affineLinearMap (by omega) (by omega) (by omega) hmn

/-- For `1 < a`, `0 < b`, `0 < z` in `ℤ`, and `1 ≤ n`, the `n`-th iterate strictly exceeds `z`. -/
theorem lt_iterate_affineLinearMap {a b z : ℤ} {n : ℕ} (ha : 1 < a) (hb : 0 < b) (hz : 0 < z)
    (hn : 1 ≤ n) : z < (affineLinearMap a b)^[n] z := by
  simpa using strictMono_iterate_affineLinearMap ha hb hz (by omega : 0 < n)

/-- For `1 < a`, `0 < b`, `0 < z` in `ℤ`, and `1 ≤ n`, the `n`-th iterate strictly exceeds `1`. -/
theorem one_lt_iterate_affineLinearMap {a b z : ℤ} {n : ℕ} (ha : 1 < a) (hb : 0 < b) (hz : 0 < z)
    (hn : 1 ≤ n) : 1 < (affineLinearMap a b)^[n] z := by
  have hz1 : 1 ≤ z := by omega
  exact lt_of_le_of_lt hz1 (lt_iterate_affineLinearMap ha hb hz hn)

/-- Whenever `IsCoprime a b` holds in `ℤ`, `a * z + b` is coprime with `a` for every `z : ℤ`. -/
theorem isCoprime_affineLinearMap_left {a b z : ℤ} (hab : IsCoprime a b) :
    IsCoprime (affineLinearMap a b z) a := by
  rw [affineLinearMap_apply, add_comm]
  exact hab.symm.add_mul_left_left z

end Int

/-! ### 4. Sophie Germain Primes and Classical/Generalized Cunningham Chains -/

namespace Nat

/-- A prime `p : ℕ` is a *Sophie Germain prime* if `2 * p + 1` is also prime
(recalled from `PaperLib.NumberTheory.GoldbachTwin.SophieGermain`). -/
public abbrev IsSophieGermainPrime : ℕ → Prop :=
  PaperLib.Nat.IsSophieGermainPrime

theorem isSophieGermainPrime_def (p : ℕ) :
    IsSophieGermainPrime p = (p.Prime ∧ (2 * p + 1).Prime) :=
  PaperLib.Nat.isSophieGermainPrime_def p

theorem isSophieGermainPrime_iff {p : ℕ} :
    IsSophieGermainPrime p ↔ p.Prime ∧ (2 * p + 1).Prime := by
  rw [isSophieGermainPrime_def]

/-- Positive witness: `2` is a Sophie Germain prime (`2 * 2 + 1 = 5`). -/
theorem isSophieGermainPrime_two : IsSophieGermainPrime 2 :=
  PaperLib.Nat.isSophieGermainPrime_two

/-- Positive witness: `41` is a Sophie Germain prime (`2 * 41 + 1 = 83`). -/
theorem isSophieGermainPrime_41 : IsSophieGermainPrime 41 := by decide

/-- Negative witness: `7` is not a Sophie Germain prime (`2 * 7 + 1 = 15`). -/
theorem not_isSophieGermainPrime_seven : ¬ IsSophieGermainPrime 7 :=
  PaperLib.Nat.not_isSophieGermainPrime_seven

/-- A *Cunningham chain* starting at `p` of length `len ≥ 1` has every iterate
`(affineLinearMap 2 1)^[k] p` prime for `0 ≤ k < len`. -/
def IsCunninghamChain (p len : ℕ) : Prop :=
  1 ≤ len ∧ ∀ k < len, ((affineLinearMap 2 1)^[k] p).Prime

lemma isCunninghamChain_def (p len : ℕ) :
    IsCunninghamChain p len = (1 ≤ len ∧ ∀ k < len, ((affineLinearMap 2 1)^[k] p).Prime) :=
  rfl

@[simp, grind =]
theorem isCunninghamChain_iff {p len : ℕ} :
    IsCunninghamChain p len ↔ 1 ≤ len ∧ ∀ k < len, ((affineLinearMap 2 1)^[k] p).Prime :=
  Iff.rfl

/-- Every element of a classical Cunningham chain starting at `p` lies in the maximal Cunningham
chain `_root_.Nat.cunninghamChain p` from `PaperLib.NumberTheory.GoldbachTwin.SophieGermain`. -/
theorem IsCunninghamChain.mem_cunninghamChain {p len k : ℕ}
    (h : IsCunninghamChain p len) (hk : k < len) :
    (affineLinearMap 2 1)^[k] p ∈ PaperLib.Nat.cunninghamChain p := by
  induction k with
  | zero =>
    simpa using PaperLib.Nat.self_mem_cunninghamChain p
  | succ k ih =>
    have ih' := ih (by omega)
    rw [PaperLib.Nat.cunninghamChain_def, Set.mem_range] at ih' ⊢
    obtain ⟨m, hm⟩ := ih'
    have hprime : (2 * (affineLinearMap 2 1)^[k] p + 1).Prime := by
      simpa [Function.iterate_succ_apply'] using h.2 (k + 1) hk
    refine ⟨m + 1, ?_⟩
    rw [Function.iterate_succ_apply', hm, PaperLib.Nat.cunninghamStep_of_prime hprime,
      Function.iterate_succ_apply', affineLinearMap_apply]

/-- Closed-form formula `(z ↦ 2 * z + 1)^[n] p = 2 ^ n * (p + 1) - 1` for Cunningham iterates. -/
theorem iterate_affineLinearMap_two_one (p n : ℕ) :
    (affineLinearMap 2 1)^[n] p = 2 ^ n * (p + 1) - 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, affineLinearMap_apply, pow_succ', mul_assoc]
    have hpos : 1 ≤ 2 ^ n * (p + 1) :=
      Nat.mul_pos (Nat.pow_pos (by omega)) (by omega)
    omega

/-- A Cunningham chain of length `2` starting at `p` is equivalent to `p` being a Sophie Germain
prime. -/
theorem isCunninghamChain_two_iff_isSophieGermainPrime {p : ℕ} :
    IsCunninghamChain p 2 ↔ IsSophieGermainPrime p := by
  rw [isCunninghamChain_iff, isSophieGermainPrime_iff]
  constructor
  · intro ⟨_, h⟩
    exact ⟨by simpa using h 0 (by omega), by simpa using h 1 (by omega)⟩
  · intro ⟨hp0, hp1⟩
    refine ⟨by omega, fun k hk ↦ ?_⟩
    interval_cases k
    · simpa using hp0
    · simpa using hp1

/-- Concrete Cunningham chain `{41, 83, 167}` of length `3`. -/
theorem isCunninghamChain_41_3 : IsCunninghamChain 41 3 := by
  rw [isCunninghamChain_iff]
  refine ⟨by omega, fun k hk ↦ ?_⟩
  interval_cases k <;> norm_num [Function.iterate_succ_apply']

/-- Concrete Cunningham chain `{2, 5, 11, 23, 47}` of length `5`. -/
theorem isCunninghamChain_2_5 : IsCunninghamChain 2 5 := by
  rw [isCunninghamChain_iff]
  refine ⟨by omega, fun k hk ↦ ?_⟩
  interval_cases k <;> norm_num [Function.iterate_succ_apply']

end Nat

namespace Int

/-- A *generalized Cunningham chain* for `f(z) = a * z + b` starting at `p` of length `lam ≥ 1`
requires `IsCoprime a b` and positive primality of `f^[k](p)` for all `0 ≤ k < lam`. -/
def IsGeneralizedCunninghamChain (a b p : ℤ) (lam : ℕ) : Prop :=
  IsCoprime a b ∧ 1 ≤ lam ∧
    ∀ k < lam, 0 < (affineLinearMap a b)^[k] p ∧ Prime ((affineLinearMap a b)^[k] p)

lemma isGeneralizedCunninghamChain_def (a b p : ℤ) (lam : ℕ) :
    IsGeneralizedCunninghamChain a b p lam =
      (IsCoprime a b ∧ 1 ≤ lam ∧
        ∀ k < lam, 0 < (affineLinearMap a b)^[k] p ∧ Prime ((affineLinearMap a b)^[k] p)) :=
  rfl

@[simp, grind =]
theorem isGeneralizedCunninghamChain_iff {a b p : ℤ} {lam : ℕ} :
    IsGeneralizedCunninghamChain a b p lam ↔
      IsCoprime a b ∧ 1 ≤ lam ∧
        ∀ k < lam, 0 < (affineLinearMap a b)^[k] p ∧ Prime ((affineLinearMap a b)^[k] p) :=
  Iff.rfl

/-- Every generalized Cunningham chain starts at a strictly positive prime `0 < p`. -/
theorem IsGeneralizedCunninghamChain.pos {a b p : ℤ} {lam : ℕ}
    (h : IsGeneralizedCunninghamChain a b p lam) : 0 < p := by
  simpa using (h.2.2 0 h.2.1).1

/-- Negative witness: negative integers such as `-2` cannot start a generalized Cunningham
chain. -/
theorem not_isGeneralizedCunninghamChain_neg_two :
    ¬ IsGeneralizedCunninghamChain (-2) 5 (-2) 1 := by
  intro h
  have := h.pos
  omega

/-- Specializing `Int.IsGeneralizedCunninghamChain` to `a = 2`, `b = 1`, and `(p : ℤ)` recovers
`Nat.IsCunninghamChain p len`. -/
theorem isGeneralizedCunninghamChain_two_one_natCast_iff {p len : ℕ} :
    IsGeneralizedCunninghamChain 2 1 (p : ℤ) len ↔ Nat.IsCunninghamChain p len := by
  rw [isGeneralizedCunninghamChain_iff, Nat.isCunninghamChain_iff]
  refine ⟨fun ⟨_, hlen, h⟩ ↦ ⟨hlen, fun k hk ↦ ?_⟩,
    fun ⟨hlen, h⟩ ↦ ⟨isCoprime_one_right, hlen, ?_⟩⟩
  · have hk' : Prime (((Nat.affineLinearMap 2 1)^[k] p : ℕ) : ℤ) := by
      simpa [← iterate_affineLinearMap_natCast] using (h k hk).2
    exact Nat.prime_iff_prime_int.mpr hk'
  · intro k hk
    have hkp : ((Nat.affineLinearMap 2 1)^[k] p).Prime := h k hk
    refine ⟨by simpa [← iterate_affineLinearMap_natCast] using Nat.cast_pos (α := ℤ).mpr hkp.pos,
      by simpa [← iterate_affineLinearMap_natCast] using Nat.prime_iff_prime_int.mp hkp⟩

/-- A *complete generalized Cunningham chain* of length `lam` is a generalized Cunningham chain
whose forward continuation `f^[lam](p)` is composite and whose preimage `f⁻¹(p)` either does not
exist in `ℤ` or is composite. -/
def IsCompleteGeneralizedCunninghamChain (a b p : ℤ) (lam : ℕ) : Prop :=
  IsGeneralizedCunninghamChain a b p lam ∧
    Int.IsComposite ((affineLinearMap a b)^[lam] p) ∧
    ((¬ ∃ w : ℤ, affineLinearMap a b w = p) ∨
      ∃ w : ℤ, affineLinearMap a b w = p ∧ Int.IsComposite w)

lemma isCompleteGeneralizedCunninghamChain_def (a b p : ℤ) (lam : ℕ) :
    IsCompleteGeneralizedCunninghamChain a b p lam =
      (IsGeneralizedCunninghamChain a b p lam ∧
        Int.IsComposite ((affineLinearMap a b)^[lam] p) ∧
        ((¬ ∃ w : ℤ, affineLinearMap a b w = p) ∨
          ∃ w : ℤ, affineLinearMap a b w = p ∧ Int.IsComposite w)) :=
  rfl

@[simp, grind =]
theorem isCompleteGeneralizedCunninghamChain_iff {a b p : ℤ} {lam : ℕ} :
    IsCompleteGeneralizedCunninghamChain a b p lam ↔
      IsGeneralizedCunninghamChain a b p lam ∧
        Int.IsComposite ((affineLinearMap a b)^[lam] p) ∧
        ((¬ ∃ w : ℤ, affineLinearMap a b w = p) ∨
          ∃ w : ℤ, affineLinearMap a b w = p ∧ Int.IsComposite w) :=
  Iff.rfl

/-- Concrete complete Cunningham chain `{41, 83, 167}` (`lam = 3`): `f^[3](41) = 335 = 5 * 67`
is composite and the integer preimage `f⁻¹(41) = 20 = 4 * 5` is composite. -/
theorem isCompleteGeneralizedCunninghamChain_41_3 :
    IsCompleteGeneralizedCunninghamChain 2 1 41 3 := by
  rw [isCompleteGeneralizedCunninghamChain_iff]
  refine ⟨?_, ?_, Or.inr ⟨20, by simp, ?_⟩⟩
  · exact isGeneralizedCunninghamChain_two_one_natCast_iff.mpr Nat.isCunninghamChain_41_3
  · have h335 : (affineLinearMap 2 1)^[3] 41 = 5 * 67 := by
      simp [Function.iterate_succ_apply']
    rw [h335]
    exact Int.isComposite_of_mul (by omega) (by omega)
  · rw [show (20 : ℤ) = 4 * 5 by rfl]
    exact Int.isComposite_of_mul (by omega) (by omega)

/-- No integer `w` satisfies `2 * w + 1 = 2` (`f⁻¹(2) = 1 / 2 ∉ ℤ`). -/
theorem not_exists_affineLinearMap_two_one_eq_two :
    ¬ ∃ w : ℤ, affineLinearMap 2 1 w = 2 := by
  rintro ⟨w, hw⟩
  rw [affineLinearMap_apply] at hw
  omega

/-- Concrete complete Cunningham chain `{2, 5, 11, 23, 47}` (`lam = 5`): `f^[5](2) = 95 = 5 * 19`
is composite and `2` has no integer preimage under `z ↦ 2 * z + 1`. -/
theorem isCompleteGeneralizedCunninghamChain_2_5 :
    IsCompleteGeneralizedCunninghamChain 2 1 2 5 := by
  rw [isCompleteGeneralizedCunninghamChain_iff]
  refine ⟨?_, ?_, Or.inl not_exists_affineLinearMap_two_one_eq_two⟩
  · exact isGeneralizedCunninghamChain_two_one_natCast_iff.mpr Nat.isCunninghamChain_2_5
  · have h95 : (affineLinearMap 2 1)^[5] 2 = 5 * 19 := by
      simp [Function.iterate_succ_apply']
    rw [h95]
    exact Int.isComposite_of_mul (by omega) (by omega)

/-- Negative witness: a sequence starting at the negative ring-theoretic prime `-2` is not a
complete generalized Cunningham chain. -/
theorem not_isCompleteGeneralizedCunninghamChain_neg_two :
    ¬ IsCompleteGeneralizedCunninghamChain 2 7 (-2) 3 := by
  intro h
  have := h.1.pos
  omega

end Int

/-! ### 5. Rooted Cunningham Chains and Canonical Length -/

namespace Nat

/-- A *rooted Cunningham chain* on `ℕ` with affine map `f(z) = a * z + b`, root `z` (excluded from
the chain), and length `ℓ` has `f^[j](z)` prime for `1 ≤ j ≤ ℓ` and `f^[ℓ + 1](z)` composite. -/
def IsRootedCunninghamChain (a b z ℓ : ℕ) : Prop :=
  (∀ j, 1 ≤ j → j ≤ ℓ → ((affineLinearMap a b)^[j] z).Prime) ∧
    Nat.IsComposite ((affineLinearMap a b)^[ℓ + 1] z)

lemma isRootedCunninghamChain_def (a b z ℓ : ℕ) :
    IsRootedCunninghamChain a b z ℓ =
      ((∀ j, 1 ≤ j → j ≤ ℓ → ((affineLinearMap a b)^[j] z).Prime) ∧
        Nat.IsComposite ((affineLinearMap a b)^[ℓ + 1] z)) :=
  rfl

@[grind =]
theorem isRootedCunninghamChain_iff {a b z ℓ : ℕ} :
    IsRootedCunninghamChain a b z ℓ ↔
      (∀ j, 1 ≤ j → j ≤ ℓ → ((affineLinearMap a b)^[j] z).Prime) ∧
        Nat.IsComposite ((affineLinearMap a b)^[ℓ + 1] z) :=
  Iff.rfl

/-- Any positive iterate index `m ≥ 1` at which `f^[m](z)` is composite strictly bounds the rooted
Cunningham chain length `ℓ`. -/
theorem IsRootedCunninghamChain.lt_of_isComposite {a b z ℓ m : ℕ}
    (h : IsRootedCunninghamChain a b z ℓ) (hm : 1 ≤ m)
    (hcomp : Nat.IsComposite ((affineLinearMap a b)^[m] z)) : ℓ < m := by
  by_contra hge
  push Not at hge
  exact hcomp.not_prime (h.1 m hm hge)

/-- Uniqueness of the length `ℓ` of a rooted Cunningham chain on `ℕ`. -/
theorem IsRootedCunninghamChain.eq {a b z ℓ₁ ℓ₂ : ℕ}
    (h₁ : IsRootedCunninghamChain a b z ℓ₁) (h₂ : IsRootedCunninghamChain a b z ℓ₂) :
    ℓ₁ = ℓ₂ := by
  have h12 : ℓ₁ < ℓ₂ + 1 := h₁.lt_of_isComposite (by omega) h₂.2
  have h21 : ℓ₂ < ℓ₁ + 1 := h₂.lt_of_isComposite (by omega) h₁.2
  omega

/-- Including a prime root `z` in a rooted `(2, 1)`-Cunningham chain of length `ℓ` yields a
classical Cunningham chain of length `ℓ + 1`. -/
theorem IsRootedCunninghamChain.isCunninghamChain_succ {z ℓ : ℕ}
    (h : IsRootedCunninghamChain 2 1 z ℓ) (hz : z.Prime) :
    IsCunninghamChain z (ℓ + 1) := by
  rw [isCunninghamChain_iff]
  refine ⟨by omega, fun k hk ↦ ?_⟩
  rcases k with _ | k
  · simpa using hz
  · exact h.1 (k + 1) (by omega) (by omega)

/-- Canonical length `ℓ(z)` of the rooted Cunningham chain for `f(z) = a * z + b` on `ℕ`, defined
via `sInf` (defaulting to `0` when no composite forward iterate exists). -/
noncomputable def rootedCunninghamLength (a b z : ℕ) : ℕ :=
  sInf {ℓ : ℕ | IsRootedCunninghamChain a b z ℓ}

lemma rootedCunninghamLength_def (a b z : ℕ) :
    rootedCunninghamLength a b z = sInf {ℓ : ℕ | IsRootedCunninghamChain a b z ℓ} :=
  rfl

/-- Whenever `IsRootedCunninghamChain a b z ℓ` holds, `rootedCunninghamLength a b z = ℓ`. -/
theorem IsRootedCunninghamChain.rootedCunninghamLength_eq {a b z ℓ : ℕ}
    (h : IsRootedCunninghamChain a b z ℓ) :
    rootedCunninghamLength a b z = ℓ := by
  rw [rootedCunninghamLength_def]
  have hset : {ℓ' : ℕ | IsRootedCunninghamChain a b z ℓ'} = {ℓ} := by
    ext ℓ'
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    exact ⟨fun h' ↦ h'.eq h, fun h' ↦ h' ▸ h⟩
  rw [hset, csInf_singleton]

/-- Concrete witness: for `f(z) = 2 * z + 3` and root `z = 1`, the rooted Cunningham chain
`{5, 13, 29, 61}` has length `4` (`f^[5](1) = 125 = 5 * 25`). -/
theorem isRootedCunninghamChain_2_3_1_4 : IsRootedCunninghamChain 2 3 1 4 := by
  rw [isRootedCunninghamChain_iff]
  refine ⟨fun j hj1 hj4 ↦ ?_, ?_⟩
  · interval_cases j <;> norm_num [Function.iterate_succ_apply']
  · have h125 : (affineLinearMap 2 3)^[5] 1 = 5 * 25 := by
      simp [Function.iterate_succ_apply']
    rw [h125]
    exact Nat.isComposite_of_mul (by omega) (by omega)

/-- For `f(z) = 2 * z + 3` and root `z = 1`, `rootedCunninghamLength 2 3 1 = 4`. -/
theorem rootedCunninghamLength_2_3_1 : rootedCunninghamLength 2 3 1 = 4 :=
  isRootedCunninghamChain_2_3_1_4.rootedCunninghamLength_eq

/-- If `1 < a`, `0 < b`, `0 < z`, and some positive iterate `f^[m](z)` (`m ≥ 1`) is composite,
then there exists a unique `ℓ : ℕ` satisfying `IsRootedCunninghamChain a b z ℓ`. -/
theorem existsUnique_isRootedCunninghamChain_of_isComposite_iterate {a b z m : ℕ}
    (ha : 1 < a) (hb : 0 < b) (hz : 0 < z) (hm : 1 ≤ m)
    (hcomp : Nat.IsComposite ((affineLinearMap a b)^[m] z)) :
    ∃! ℓ : ℕ, IsRootedCunninghamChain a b z ℓ := by
  have hex : ∃ k : ℕ, 1 ≤ k ∧ Nat.IsComposite ((affineLinearMap a b)^[k] z) := ⟨m, hm, hcomp⟩
  set k₀ := Nat.find hex
  have hk₀_spec : 1 ≤ k₀ ∧ Nat.IsComposite ((affineLinearMap a b)^[k₀] z) := Nat.find_spec hex
  have hk₀_pos : 1 ≤ k₀ := hk₀_spec.1
  set ℓ := k₀ - 1
  have hk₀_eq : ℓ + 1 = k₀ := by omega
  have hchain : IsRootedCunninghamChain a b z ℓ := by
    rw [isRootedCunninghamChain_iff, hk₀_eq]
    refine ⟨fun j hj1 hjl ↦ ?_, hk₀_spec.2⟩
    have hj_lt : j < k₀ := by omega
    have hnot : ¬ (1 ≤ j ∧ Nat.IsComposite ((affineLinearMap a b)^[j] z)) :=
      Nat.find_min hex hj_lt
    have hnot_comp : ¬ Nat.IsComposite ((affineLinearMap a b)^[j] z) := fun hc ↦ hnot ⟨hj1, hc⟩
    have hgt1 : 1 < (affineLinearMap a b)^[j] z := one_lt_iterate_affineLinearMap ha hb hz hj1
    rw [Nat.isComposite_iff] at hnot_comp
    by_contra hnp
    exact hnot_comp ⟨hgt1, hnp⟩
  exact ⟨ℓ, hchain, fun ℓ' h' ↦ h'.eq hchain⟩

/-- If `1 < a`, `0 < b`, `0 < z`, and `f^[m](z)` is composite for some `m ≥ 1`, then
`rootedCunninghamLength a b z` is a valid rooted Cunningham chain length and is strictly less than
`m`. -/
theorem isRootedCunninghamChain_and_lt_of_isComposite_iterate {a b z m : ℕ}
    (ha : 1 < a) (hb : 0 < b) (hz : 0 < z) (hm : 1 ≤ m)
    (hcomp : Nat.IsComposite ((affineLinearMap a b)^[m] z)) :
    IsRootedCunninghamChain a b z (rootedCunninghamLength a b z) ∧
      rootedCunninghamLength a b z < m := by
  obtain ⟨ℓ, hℓ, -⟩ := existsUnique_isRootedCunninghamChain_of_isComposite_iterate ha hb hz hm hcomp
  rw [hℓ.rootedCunninghamLength_eq]
  exact ⟨hℓ, hℓ.lt_of_isComposite hm hcomp⟩

/-- Direct upper bound `rootedCunninghamLength a b z < m` from any composite iterate `f^[m](z)`
with `m ≥ 1` (for `1 < a`, `0 < b`, `0 < z`). -/
theorem rootedCunninghamLength_lt_of_isComposite_iterate {a b z m : ℕ}
    (ha : 1 < a) (hb : 0 < b) (hz : 0 < z) (hm : 1 ≤ m)
    (hcomp : Nat.IsComposite ((affineLinearMap a b)^[m] z)) :
    rootedCunninghamLength a b z < m :=
  (isRootedCunninghamChain_and_lt_of_isComposite_iterate ha hb hz hm hcomp).2

end Nat

namespace Int

/-- A *rooted Cunningham chain* on `ℤ` with affine map `f(z) = a * z + b`, root `z` (excluded from
the chain), and length `ℓ` has `f^[j](z)` a positive prime in `ℤ` for `1 ≤ j ≤ ℓ` and
`f^[ℓ + 1](z)` composite in `ℤ`. -/
def IsRootedCunninghamChain (a b z : ℤ) (ℓ : ℕ) : Prop :=
  (∀ j, 1 ≤ j → j ≤ ℓ → 0 < (affineLinearMap a b)^[j] z ∧ Prime ((affineLinearMap a b)^[j] z)) ∧
    Int.IsComposite ((affineLinearMap a b)^[ℓ + 1] z)

lemma isRootedCunninghamChain_def (a b z : ℤ) (ℓ : ℕ) :
    IsRootedCunninghamChain a b z ℓ =
      ((∀ j, 1 ≤ j → j ≤ ℓ →
          0 < (affineLinearMap a b)^[j] z ∧ Prime ((affineLinearMap a b)^[j] z)) ∧
        Int.IsComposite ((affineLinearMap a b)^[ℓ + 1] z)) :=
  rfl

@[grind =]
theorem isRootedCunninghamChain_iff {a b z : ℤ} {ℓ : ℕ} :
    IsRootedCunninghamChain a b z ℓ ↔
      (∀ j, 1 ≤ j → j ≤ ℓ →
          0 < (affineLinearMap a b)^[j] z ∧ Prime ((affineLinearMap a b)^[j] z)) ∧
        Int.IsComposite ((affineLinearMap a b)^[ℓ + 1] z) :=
  Iff.rfl

/-- Cast bridge between `Int.IsRootedCunninghamChain` and `Nat.IsRootedCunninghamChain`. -/
@[simp, norm_cast]
theorem isRootedCunninghamChain_natCast_iff (a b z ℓ : ℕ) :
    IsRootedCunninghamChain (a : ℤ) (b : ℤ) (z : ℤ) ℓ ↔ Nat.IsRootedCunninghamChain a b z ℓ := by
  simp only [isRootedCunninghamChain_iff, Nat.isRootedCunninghamChain_iff,
    iterate_affineLinearMap_natCast, PaperLib.Int.isComposite_natCast_iff, _root_.Nat.cast_pos,
    ← _root_.Nat.prime_iff_prime_int]
  exact and_congr_left' (forall_congr' fun _ ↦ imp_congr_right fun _ ↦
    imp_congr_right fun _ ↦ ⟨And.right, fun hp ↦ ⟨hp.pos, hp⟩⟩)

/-- Negative witness: an orbit passing through negative ring-theoretic primes (`-5` at `j = 1`) is
not a rooted Cunningham chain. -/
theorem not_isRootedCunninghamChain_neg_nine :
    ¬ IsRootedCunninghamChain 2 13 (-9) 3 := by
  intro h
  have h1 : 0 < (affineLinearMap 2 13)^[1] (-9) := (h.1 1 (by omega) (by omega)).1
  rw [Function.iterate_one, affineLinearMap_apply] at h1
  omega

/-- Any positive iterate index `m ≥ 1` at which `f^[m](z)` is composite in `ℤ` strictly bounds the
rooted Cunningham chain length `ℓ`. -/
theorem IsRootedCunninghamChain.lt_of_isComposite {a b z : ℤ} {ℓ m : ℕ}
    (h : IsRootedCunninghamChain a b z ℓ) (hm : 1 ≤ m)
    (hcomp : PaperLib.Int.IsComposite ((affineLinearMap a b)^[m] z)) : ℓ < m := by
  by_contra hge
  push Not at hge
  exact hcomp.not_prime (h.1 m hm hge).2

/-- Uniqueness of the length `ℓ` of a rooted Cunningham chain on `ℤ`. -/
theorem IsRootedCunninghamChain.eq {a b z : ℤ} {ℓ₁ ℓ₂ : ℕ}
    (h₁ : IsRootedCunninghamChain a b z ℓ₁) (h₂ : IsRootedCunninghamChain a b z ℓ₂) :
    ℓ₁ = ℓ₂ := by
  have h12 : ℓ₁ < ℓ₂ + 1 := h₁.lt_of_isComposite (by omega) h₂.2
  have h21 : ℓ₂ < ℓ₁ + 1 := h₂.lt_of_isComposite (by omega) h₁.2
  omega

/-- Every complete Cunningham chain for `f(z) = 2 * z + 1` starting at a prime `p ≠ 2` is a rooted
Cunningham chain of the same length `lam` with positive integer root `(p - 1) / 2`. -/
theorem isRootedCunninghamChain_sub_one_div_two_of_complete {p : ℤ} {lam : ℕ}
    (h : IsCompleteGeneralizedCunninghamChain 2 1 p lam) (hp_ne : p ≠ 2) :
    0 < (p - 1) / 2 ∧
      affineLinearMap 2 1 ((p - 1) / 2) = p ∧
      IsRootedCunninghamChain 2 1 ((p - 1) / 2) lam := by
  have hp_pos : 0 < p := h.1.pos
  have hp_prime_int : Prime p := by
    simpa using (h.1.2.2 0 h.1.2.1).2
  lift p to ℕ using hp_pos.le with q
  have hq_prime : q.Prime := _root_.Nat.prime_iff_prime_int.mpr hp_prime_int
  have hq_ne_two : q ≠ 2 := by omega
  have hq_odd : q % 2 = 1 := hq_prime.eq_two_or_odd.resolve_left hq_ne_two
  have hq_ge_three : 3 ≤ q := by
    have := hq_prime.two_le
    omega
  have hroot_pos : 0 < ((q : ℤ) - 1) / 2 := by omega
  have hroot_eval : affineLinearMap 2 1 (((q : ℤ) - 1) / 2) = (q : ℤ) := by
    rw [affineLinearMap_apply]
    omega
  have hiter : ∀ k : ℕ,
      (affineLinearMap 2 1)^[k + 1] (((q : ℤ) - 1) / 2) = (affineLinearMap 2 1)^[k] (q : ℤ) := by
    intro k
    rw [Function.iterate_succ_apply, hroot_eval]
  refine ⟨hroot_pos, hroot_eval, ?_⟩
  rw [isRootedCunninghamChain_iff]
  refine ⟨fun j hj1 hjlam ↦ ?_, ?_⟩
  · obtain ⟨k, rfl⟩ := _root_.Nat.exists_eq_add_of_le' hj1
    rw [hiter k]
    exact h.1.2.2 k (by omega)
  · rw [hiter lam]
    exact h.2.1

/-- Including a positive prime root `z` in a rooted Cunningham chain of length `ℓ` (with
`IsCoprime a b`) yields a generalized Cunningham chain of length `ℓ + 1`. -/
theorem IsRootedCunninghamChain.isGeneralizedCunninghamChain_succ {a b z : ℤ} {ℓ : ℕ}
    (h : IsRootedCunninghamChain a b z ℓ) (hab : IsCoprime a b) (hz_pos : 0 < z)
    (hz : Prime z) :
    IsGeneralizedCunninghamChain a b z (ℓ + 1) := by
  rw [isGeneralizedCunninghamChain_iff]
  refine ⟨hab, by omega, fun k hk ↦ ?_⟩
  rcases k with _ | k
  · simpa using ⟨hz_pos, hz⟩
  · exact h.1 (k + 1) (by omega) (by omega)

/-- Canonical length `ℓ(z)` of the rooted Cunningham chain for `f(z) = a * z + b` on `ℤ`, defined
via `sInf` (defaulting to `0` when no composite forward iterate exists). -/
noncomputable def rootedCunninghamLength (a b z : ℤ) : ℕ :=
  sInf {ℓ : ℕ | IsRootedCunninghamChain a b z ℓ}

lemma rootedCunninghamLength_def (a b z : ℤ) :
    rootedCunninghamLength a b z = sInf {ℓ : ℕ | IsRootedCunninghamChain a b z ℓ} :=
  rfl

/-- Cast bridge between `Int.rootedCunninghamLength` and `Nat.rootedCunninghamLength`. -/
@[simp, norm_cast]
theorem rootedCunninghamLength_natCast (a b z : ℕ) :
    rootedCunninghamLength (a : ℤ) (b : ℤ) (z : ℤ) = Nat.rootedCunninghamLength a b z := by
  simp only [rootedCunninghamLength_def, Nat.rootedCunninghamLength_def,
    isRootedCunninghamChain_natCast_iff]

/-- Whenever `IsRootedCunninghamChain a b z ℓ` holds in `ℤ`, `rootedCunninghamLength a b z = ℓ`. -/
theorem IsRootedCunninghamChain.rootedCunninghamLength_eq {a b z : ℤ} {ℓ : ℕ}
    (h : IsRootedCunninghamChain a b z ℓ) :
    rootedCunninghamLength a b z = ℓ := by
  rw [rootedCunninghamLength_def]
  have hset : {ℓ' : ℕ | IsRootedCunninghamChain a b z ℓ'} = {ℓ} := by
    ext ℓ'
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    exact ⟨fun h' ↦ h'.eq h, fun h' ↦ h' ▸ h⟩
  rw [hset, csInf_singleton]

/-- If `1 < a`, `0 < b`, `0 < z` in `ℤ`, and some positive iterate `f^[m](z)` (`m ≥ 1`) is
composite, then there exists a unique `ℓ : ℕ` satisfying `IsRootedCunninghamChain a b z ℓ`. -/
theorem existsUnique_isRootedCunninghamChain_of_isComposite_iterate {a b z : ℤ} {m : ℕ}
    (ha : 1 < a) (hb : 0 < b) (hz : 0 < z) (hm : 1 ≤ m)
    (hcomp : PaperLib.Int.IsComposite ((affineLinearMap a b)^[m] z)) :
    ∃! ℓ : ℕ, IsRootedCunninghamChain a b z ℓ := by
  lift a to ℕ using (by omega) with a₀
  lift b to ℕ using (by omega) with b₀
  lift z to ℕ using (by omega) with z₀
  rw [iterate_affineLinearMap_natCast, PaperLib.Int.isComposite_natCast_iff] at hcomp
  simpa only [isRootedCunninghamChain_natCast_iff] using
    Nat.existsUnique_isRootedCunninghamChain_of_isComposite_iterate
      (by omega) (by omega) (by omega) hm hcomp

/-- If `1 < a`, `0 < b`, `0 < z` in `ℤ`, and `f^[m](z)` is composite for some `m ≥ 1`, then
`rootedCunninghamLength a b z` is a valid rooted Cunningham chain length and is strictly less than
`m`. -/
theorem isRootedCunninghamChain_and_lt_of_isComposite_iterate {a b z : ℤ} {m : ℕ}
    (ha : 1 < a) (hb : 0 < b) (hz : 0 < z) (hm : 1 ≤ m)
    (hcomp : PaperLib.Int.IsComposite ((affineLinearMap a b)^[m] z)) :
    IsRootedCunninghamChain a b z (rootedCunninghamLength a b z) ∧
      rootedCunninghamLength a b z < m := by
  obtain ⟨ℓ, hℓ, -⟩ := existsUnique_isRootedCunninghamChain_of_isComposite_iterate ha hb hz hm hcomp
  rw [hℓ.rootedCunninghamLength_eq]
  exact ⟨hℓ, hℓ.lt_of_isComposite hm hcomp⟩

/-- Direct upper bound `rootedCunninghamLength a b z < m` in `ℤ` from any composite iterate
`f^[m](z)` with `m ≥ 1` (for `1 < a`, `0 < b`, `0 < z`). -/
theorem rootedCunninghamLength_lt_of_isComposite_iterate {a b z : ℤ} {m : ℕ}
    (ha : 1 < a) (hb : 0 < b) (hz : 0 < z) (hm : 1 ≤ m)
    (hcomp : PaperLib.Int.IsComposite ((affineLinearMap a b)^[m] z)) :
    rootedCunninghamLength a b z < m :=
  (isRootedCunninghamChain_and_lt_of_isComposite_iterate ha hb hz hm hcomp).2

end Int

end Papers.arxiv_2508_18305

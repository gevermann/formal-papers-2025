module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xavier Caruso, Florian Fürnsinn, Daniel
   Vargas-Montoya, Wadim Zudilin, "Galois Groups of Apéry-like Series Modulo Primes",
   arXiv:2510.23298, https://arxiv.org/abs/2510.23298, DOI:
   https://doi.org/10.1017/S0004972725100932. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.RingTheory.PowerSeries.Trunc

import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.PowerSeries.Expand

/-!
# Apéry-like Sequences, Generating Power Series, and `p`-Lucas Congruences

This module formalizes the combinatorial definitions, generating power series over `ℤ` and
`ZMod p`, truncated polynomials in `(ZMod p)[X]`, and direct `p`-Lucas congruences for the
Franel, Apéry, Domb, Almkvist–Zudilin (AZ), and generalized Apéry sequences
(`arXiv:2510.23298`).

## Main declarations

* **Integer sequences**: `franelCoeff`, `aperyCoeff`, `dombCoeff`, `azMidCoeff`, `azCoeff`,
  `genAperyCoeff`, small values, `franelCoeff (p - 1) ≡ 1 (mod p)` for odd primes, and
  `azCoeff_eq_sum_filter`.
* **Generating series & truncations**: `franelSeriesZ`, `aperySeriesZ`, `dombSeriesZ`,
  `azSeriesZ`, `azMidSeriesZ`, `genAperySeriesZ` over `ℤ⟦X⟧`; reductions `franelSeries`,
  `aperySeries`, `dombSeries`, `azSeries`, `azMidSeries`, `genAperySeries` over `(ZMod p)⟦X⟧`;
  and truncations `HPoly`, `aperyPoly`, `dombPoly`, `azPoly`, `azMidPoly`, `genAperyPoly` in
  `(ZMod p)[X]`, including `HPoly_monic` and `HPoly_three_eq : HPoly 3 = (Polynomial.X + 1) ^ 2`.
* **`p`-Lucas congruences**: `IsPLucasSeq`, `isPLucasSeq_iff_series_eq_trunc_mul_pow`,
  direct proofs for `genAperyCoeff` (`1 ≤ r`), `aperyCoeff`, `franelCoeff`, `dombCoeff`,
  `azMidCoeff`, and `azCoeff` (together with `azCoeff_zmod_three_of_pos` and `azPoly_three_eq`),
  plus `r = 0` disproofs (`not_genAperyCoeff_zero_zero_isPLucas`,
  `not_genAperyCoeff_zero_one_isPLucas_three`).

## Source correspondence

`apery.tex`:
* Introduction (L191–200, L241–267, L280–303): `aperyCoeff`, `franelCoeff`, `dombCoeff`,
  `azCoeff`, generating series, and `IsPLucasSeq` equivalence `f ≡ A_p * f^p (mod p)`.
* Section 2 (L330–349): `HPoly`, `HPoly_natDegree_eq`, `HPoly_monic`, `HPoly_three_eq`.
* Section 3 (L490): `genAperyCoeff`, `genAperyCoeff_isPLucas` (`1 ≤ r`), and `r = 0` disproofs.

## Formalization notes

* Section 3 (L490): the generalized Apéry numbers `a_n(r, s)` satisfy the `p`-Lucas property
  for `1 ≤ r` (`genAperyCoeff_isPLucas`), whereas at `r = 0` the subsequent sentence explicitly
  considers `(r, s) ∈ {(0, 0), (0, 1)}`, for which `a_n(0, 0) = n + 1` and `a_n(0, 1)` fail the
  `p`-Lucas congruence (`not_genAperyCoeff_zero_zero_isPLucas`,
  `not_genAperyCoeff_zero_one_isPLucas_three`).
-/

public section

namespace Papers.arxiv_2510_23298

open scoped Polynomial PowerSeries

section Sequences

/-- The `n`-th Franel number `b_n = ∑_{k=0}^n C(n, k)^3`. -/
def franelCoeff (n : ℕ) : ℤ := ∑ k ∈ Finset.range (n + 1), (n.choose k : ℤ) ^ 3
/-- Definitional unfolding of `franelCoeff`. -/
theorem franelCoeff_def (n : ℕ) :
    franelCoeff n = ∑ k ∈ Finset.range (n + 1), (n.choose k : ℤ) ^ 3 := by rfl
/-- The zeroth Franel number is `1`. -/
@[simp, grind =] theorem franelCoeff_zero : franelCoeff 0 = 1 := by simp [franelCoeff_def]
/-- The first Franel number is `2`. -/
theorem franelCoeff_one : franelCoeff 1 = 2 := by simp [franelCoeff_def, Finset.sum_range_succ]
/-- The second Franel number is `10`. -/
theorem franelCoeff_two : franelCoeff 2 = 10 := by simp [franelCoeff_def, Finset.sum_range_succ]

private theorem choose_p_sub_one_zmod {p : ℕ} [Fact p.Prime] (k : ℕ) (hk : k < p) :
    ((p - 1).choose k : ZMod p) = (-1 : ZMod p) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hp_pos : 0 < p := Nat.Prime.pos Fact.out
    have hpas : p.choose (k + 1) = (p - 1).choose k + (p - 1).choose (k + 1) := by
      conv_lhs => rw [show p = (p - 1) + 1 by omega, Nat.choose_succ_succ]
    have hzero : ((p.choose (k + 1) : ℕ) : ZMod p) = 0 :=
      (ZMod.natCast_eq_zero_iff _ p).mpr (Nat.Prime.dvd_choose_self Fact.out k.succ_ne_zero hk)
    rw [hpas, Nat.cast_add] at hzero
    rw [eq_neg_of_add_eq_zero_right hzero, ih (Nat.lt_of_succ_lt hk), pow_succ', neg_one_mul]

private theorem neg_one_pow_of_odd {R : Type*} [Ring R] {n : ℕ} (hn : n % 2 = 1) :
    (-1 : R) ^ n = -1 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = 2 * m + 1 := ⟨n / 2, by omega⟩
  rw [pow_add, pow_mul, neg_one_sq, one_pow, pow_one, one_mul]

private theorem sum_range_neg_one_pow_of_odd {R : Type*} [Ring R] {n : ℕ} (hn : n % 2 = 1) :
    ∑ k ∈ Finset.range n, (-1 : R) ^ k = 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = 2 * m + 1 := ⟨n / 2, by omega⟩
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) + 1 = (2 * m + 1) + 2 by omega, Finset.sum_range_succ,
      Finset.sum_range_succ, ih (by omega), neg_one_pow_of_odd (by omega : (2 * m + 1) % 2 = 1),
      show 2 * m + 1 + 1 = 2 * (m + 1) by omega, pow_mul, neg_one_sq, one_pow,
      add_neg_cancel, zero_add]

/-- For an odd prime `p`, `franelCoeff (p - 1) ≡ 1 (mod p)`. -/
theorem franelCoeff_p_sub_one_zmod {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    (franelCoeff (p - 1) : ZMod p) = 1 := by
  have hp_odd : p % 2 = 1 := (Nat.Prime.mod_two_eq_one_iff_ne_two Fact.out).mpr hp2
  rw [franelCoeff_def, Nat.sub_add_cancel (Nat.Prime.pos Fact.out), Int.cast_sum]
  refine (Finset.sum_congr rfl fun k hk ↦ ?_).trans (sum_range_neg_one_pow_of_odd hp_odd)
  push_cast
  rw [choose_p_sub_one_zmod k (Finset.mem_range.mp hk), ← pow_mul, mul_comm, pow_mul,
    show (-1 : ZMod p) ^ 3 = -1 by ring]

/-- At `p = 2`, `franelCoeff (2 - 1) ≡ 0 (mod 2)`. -/
theorem franelCoeff_one_zmod_two : (franelCoeff (2 - 1) : ZMod 2) = 0 := by
  rw [show 2 - 1 = 1 by rfl, franelCoeff_one]; decide

/-- The `n`-th Apéry number `α_n = ∑_{k=0}^n C(n, k)^2 C(n + k, n)^2`. -/
def aperyCoeff (n : ℕ) : ℤ :=
  ∑ k ∈ Finset.range (n + 1), (n.choose k : ℤ) ^ 2 * ((n + k).choose n : ℤ) ^ 2
/-- Definitional unfolding of `aperyCoeff`. -/
theorem aperyCoeff_def (n : ℕ) : aperyCoeff n =
    ∑ k ∈ Finset.range (n + 1), (n.choose k : ℤ) ^ 2 * ((n + k).choose n : ℤ) ^ 2 := by rfl
/-- The zeroth Apéry number is `1`. -/
@[simp, grind =] theorem aperyCoeff_zero : aperyCoeff 0 = 1 := by simp [aperyCoeff_def]
/-- The first Apéry number is `5`. -/
theorem aperyCoeff_one : aperyCoeff 1 = 5 := by simp [aperyCoeff_def, Finset.sum_range_succ]

/-- The `n`-th (alternating) Domb number
`δ_n = (-1)^n ∑_{k=0}^n C(2k, k) C(2(n - k), n - k) C(n, k)^2`. -/
def dombCoeff (n : ℕ) : ℤ :=
  (-1 : ℤ) ^ n * ∑ k ∈ Finset.range (n + 1),
    ((2 * k).choose k : ℤ) * ((2 * (n - k)).choose (n - k) : ℤ) * (n.choose k : ℤ) ^ 2
/-- Definitional unfolding of `dombCoeff`. -/
theorem dombCoeff_def (n : ℕ) :
    dombCoeff n = (-1 : ℤ) ^ n * ∑ k ∈ Finset.range (n + 1),
      ((2 * k).choose k : ℤ) * ((2 * (n - k)).choose (n - k) : ℤ) * (n.choose k : ℤ) ^ 2 := by rfl
/-- The zeroth Domb number is `1`. -/
@[simp, grind =] theorem dombCoeff_zero : dombCoeff 0 = 1 := by simp [dombCoeff_def]
/-- The first Domb number is `-4`. -/
theorem dombCoeff_one : dombCoeff 1 = -4 := by simp [dombCoeff_def, Finset.sum_range_succ]

/-- The multinomial middle factor `C(3k, k) C(2k, k) = (3k)! / k!^3` appearing in the
Almkvist–Zudilin numbers. -/
def azMidCoeff (k : ℕ) : ℕ := (3 * k).choose k * (2 * k).choose k
/-- Definitional unfolding of `azMidCoeff`. -/
theorem azMidCoeff_def (k : ℕ) : azMidCoeff k = (3 * k).choose k * (2 * k).choose k := by rfl
/-- The zeroth middle factor `azMidCoeff 0` equals `1`. -/
@[simp, grind =] theorem azMidCoeff_zero : azMidCoeff 0 = 1 := by simp [azMidCoeff_def]
/-- The first middle factor `azMidCoeff 1` equals `6`. -/
theorem azMidCoeff_one : azMidCoeff 1 = 6 := by decide
/-- Product identity `azMidCoeff k * k!^3 = (3k)!`. -/
theorem azMidCoeff_mul_factorial_cube (k : ℕ) :
    azMidCoeff k * k.factorial ^ 3 = (3 * k).factorial := by
  have h1 : (2 * k).choose k * k.factorial * k.factorial = (2 * k).factorial := by
    simpa [show 2 * k - k = k by omega] using
      Nat.choose_mul_factorial_mul_factorial (show k ≤ 2 * k by omega)
  have h2 : (3 * k).choose k * k.factorial * (2 * k).factorial = (3 * k).factorial := by
    simpa [show 3 * k - k = 2 * k by omega] using
      Nat.choose_mul_factorial_mul_factorial (show k ≤ 3 * k by omega)
  rw [azMidCoeff_def]
  calc (3 * k).choose k * (2 * k).choose k * k.factorial ^ 3
      = (3 * k).choose k * k.factorial * ((2 * k).choose k * k.factorial * k.factorial) := by ring
    _ = (3 * k).choose k * k.factorial * (2 * k).factorial := by rw [h1]
    _ = (3 * k).factorial := h2

/-- The `n`-th Almkvist–Zudilin number
`ξ_n = ∑_{k=0}^n (-1)^{n-k} 3^{n-3k} azMidCoeff(k) C(n, 3k) C(n + k, n)`. -/
def azCoeff (n : ℕ) : ℤ :=
  ∑ k ∈ Finset.range (n + 1), (-1 : ℤ) ^ (n - k) * (3 : ℤ) ^ (n - 3 * k) *
    (azMidCoeff k : ℤ) * (n.choose (3 * k) : ℤ) * ((n + k).choose n : ℤ)
/-- Definitional unfolding of `azCoeff`. -/
theorem azCoeff_def (n : ℕ) :
    azCoeff n = ∑ k ∈ Finset.range (n + 1), (-1 : ℤ) ^ (n - k) * (3 : ℤ) ^ (n - 3 * k) *
      (azMidCoeff k : ℤ) * (n.choose (3 * k) : ℤ) * ((n + k).choose n : ℤ) := by rfl
/-- The zeroth Almkvist–Zudilin number is `1`. -/
@[simp, grind =] theorem azCoeff_zero : azCoeff 0 = 1 := by simp [azCoeff_def]
/-- The first Almkvist–Zudilin number is `-3`. -/
theorem azCoeff_one : azCoeff 1 = -3 := by
  simp [azCoeff_def, Finset.sum_range_succ, Nat.choose_eq_zero_of_lt]
/-- The second Almkvist–Zudilin number is `9`. -/
theorem azCoeff_two : azCoeff 2 = 9 := by
  simp [azCoeff_def, Finset.sum_range_succ, Nat.choose_eq_zero_of_lt]
/-- Equivalence of `azCoeff n` with the guarded sum over `k ≤ n / 3` using the exact integer
quotient `(3k)! / k!^3`. -/
theorem azCoeff_eq_sum_filter (n : ℕ) :
    azCoeff n = ∑ k ∈ Finset.range (n / 3 + 1),
      (-1 : ℤ) ^ (n - k) * (3 : ℤ) ^ (n - 3 * k) *
        (((3 * k).factorial / k.factorial ^ 3 : ℕ) : ℤ) *
        (n.choose (3 * k) : ℤ) * ((n + k).choose n : ℤ) := by
  have hmid : ∀ k : ℕ, azMidCoeff k = (3 * k).factorial / k.factorial ^ 3 := fun k ↦
    Nat.eq_div_of_mul_eq_left (pow_pos (Nat.factorial_pos k) 3).ne'
      (azMidCoeff_mul_factorial_cube k)
  rw [azCoeff_def]; symm
  refine (Finset.sum_subset (Finset.range_mono (by omega)) fun k _ h ↦ ?_).trans
    (Finset.sum_congr rfl fun k _ ↦ by rw [hmid k])
  rw [Nat.choose_eq_zero_of_lt (by have := Finset.mem_range.not.mp h; omega)]; simp

/-- The generalized Apéry numbers `a_n(r, s) = ∑_{k=0}^n C(n, k)^r C(n + k, n)^s`. -/
def genAperyCoeff (r s n : ℕ) : ℕ :=
  ∑ k ∈ Finset.range (n + 1), n.choose k ^ r * (n + k).choose n ^ s
/-- Definitional unfolding of `genAperyCoeff`. -/
theorem genAperyCoeff_def (r s n : ℕ) : genAperyCoeff r s n =
    ∑ k ∈ Finset.range (n + 1), n.choose k ^ r * (n + k).choose n ^ s := by rfl
/-- The zeroth generalized Apéry number is `1`. -/
@[simp, grind =] theorem genAperyCoeff_zero (r s : ℕ) : genAperyCoeff r s 0 = 1 := by
  simp [genAperyCoeff_def]
/-- `aperyCoeff n` equals `(genAperyCoeff 2 2 n : ℤ)`. -/
theorem aperyCoeff_eq_genAperyCoeff (n : ℕ) : aperyCoeff n = (genAperyCoeff 2 2 n : ℤ) := by
  rw [aperyCoeff_def, genAperyCoeff_def, Nat.cast_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by push_cast; rfl

end Sequences

section GeneratingSeries

open PowerSeries (constantCoeff)

private theorem ps_nz {R : Type*} [Semiring R] {f : R⟦X⟧}
    (hf : constantCoeff f = 1) (h1 : (1 : R) ≠ 0) : f ≠ 0 := fun h ↦
  h1 <| by simpa [hf] using congrArg constantCoeff h

private theorem nd_trunc {R : Type*} [Semiring R] {p : ℕ} [NeZero p]
    (f : R⟦X⟧) : (f.trunc p).natDegree < p := by
  rw [← Nat.sub_add_cancel (NeZero.pos p)]; exact PowerSeries.natDegree_trunc_lt _ _

private theorem poly_nz {R : Type*} [Semiring R] {q : R[X]}
    (hq : q.coeff 0 = 1) (h1 : (1 : R) ≠ 0) : q ≠ 0 := fun h ↦
  h1 <| by simpa [hq] using congrArg (fun r : R[X] ↦ r.coeff 0) h

/-- Generating power series of the Franel numbers over `ℤ`. -/
noncomputable def franelSeriesZ : ℤ⟦X⟧ := PowerSeries.mk franelCoeff
/-- Definitional unfolding of `franelSeriesZ`. -/
theorem franelSeriesZ_def : franelSeriesZ = PowerSeries.mk franelCoeff := by rfl
/-- The `n`-th coefficient of `franelSeriesZ`. -/
@[simp, grind =] theorem coeff_franelSeriesZ (n : ℕ) :
    PowerSeries.coeff n franelSeriesZ = franelCoeff n := by simp [franelSeriesZ_def]
/-- Constant coefficient of `franelSeriesZ` is `1`. -/
@[simp, grind =] theorem constantCoeff_franelSeriesZ : constantCoeff franelSeriesZ = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]; simp
/-- `franelSeriesZ` is nonzero. -/
theorem franelSeriesZ_ne_zero : franelSeriesZ ≠ 0 := ps_nz constantCoeff_franelSeriesZ one_ne_zero

/-- Generating power series of the Apéry numbers over `ℤ`. -/
noncomputable def aperySeriesZ : ℤ⟦X⟧ := PowerSeries.mk aperyCoeff
/-- Definitional unfolding of `aperySeriesZ`. -/
theorem aperySeriesZ_def : aperySeriesZ = PowerSeries.mk aperyCoeff := by rfl
/-- The `n`-th coefficient of `aperySeriesZ`. -/
@[simp, grind =] theorem coeff_aperySeriesZ (n : ℕ) :
    PowerSeries.coeff n aperySeriesZ = aperyCoeff n := by simp [aperySeriesZ_def]
/-- Constant coefficient of `aperySeriesZ` is `1`. -/
@[simp, grind =] theorem constantCoeff_aperySeriesZ : constantCoeff aperySeriesZ = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]; simp
/-- `aperySeriesZ` is nonzero. -/
theorem aperySeriesZ_ne_zero : aperySeriesZ ≠ 0 := ps_nz constantCoeff_aperySeriesZ one_ne_zero

/-- Generating power series of the Domb numbers over `ℤ`. -/
noncomputable def dombSeriesZ : ℤ⟦X⟧ := PowerSeries.mk dombCoeff
/-- Definitional unfolding of `dombSeriesZ`. -/
theorem dombSeriesZ_def : dombSeriesZ = PowerSeries.mk dombCoeff := by rfl
/-- The `n`-th coefficient of `dombSeriesZ`. -/
@[simp, grind =] theorem coeff_dombSeriesZ (n : ℕ) :
    PowerSeries.coeff n dombSeriesZ = dombCoeff n := by simp [dombSeriesZ_def]
/-- Constant coefficient of `dombSeriesZ` is `1`. -/
@[simp, grind =] theorem constantCoeff_dombSeriesZ : constantCoeff dombSeriesZ = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]; simp
/-- `dombSeriesZ` is nonzero. -/
theorem dombSeriesZ_ne_zero : dombSeriesZ ≠ 0 := ps_nz constantCoeff_dombSeriesZ one_ne_zero

/-- Generating power series of the Almkvist–Zudilin numbers over `ℤ`. -/
noncomputable def azSeriesZ : ℤ⟦X⟧ := PowerSeries.mk azCoeff
/-- Definitional unfolding of `azSeriesZ`. -/
theorem azSeriesZ_def : azSeriesZ = PowerSeries.mk azCoeff := by rfl
/-- The `n`-th coefficient of `azSeriesZ`. -/
@[simp, grind =] theorem coeff_azSeriesZ (n : ℕ) :
    PowerSeries.coeff n azSeriesZ = azCoeff n := by simp [azSeriesZ_def]
/-- Constant coefficient of `azSeriesZ` is `1`. -/
@[simp, grind =] theorem constantCoeff_azSeriesZ : constantCoeff azSeriesZ = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]; simp
/-- `azSeriesZ` is nonzero. -/
theorem azSeriesZ_ne_zero : azSeriesZ ≠ 0 := ps_nz constantCoeff_azSeriesZ one_ne_zero

/-- Generating power series of `azMidCoeff` over `ℤ`. -/
noncomputable def azMidSeriesZ : ℤ⟦X⟧ := PowerSeries.mk fun k ↦ (azMidCoeff k : ℤ)
/-- Definitional unfolding of `azMidSeriesZ`. -/
theorem azMidSeriesZ_def : azMidSeriesZ = PowerSeries.mk fun k ↦ (azMidCoeff k : ℤ) := by rfl
/-- The `k`-th coefficient of `azMidSeriesZ`. -/
@[simp, grind =] theorem coeff_azMidSeriesZ (k : ℕ) :
    PowerSeries.coeff k azMidSeriesZ = (azMidCoeff k : ℤ) := by simp [azMidSeriesZ_def]
/-- Constant coefficient of `azMidSeriesZ` is `1`. -/
@[simp, grind =] theorem constantCoeff_azMidSeriesZ : constantCoeff azMidSeriesZ = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]; simp
/-- `azMidSeriesZ` is nonzero. -/
theorem azMidSeriesZ_ne_zero : azMidSeriesZ ≠ 0 := ps_nz constantCoeff_azMidSeriesZ one_ne_zero

/-- Generating power series of `genAperyCoeff r s` over `ℤ`. -/
noncomputable def genAperySeriesZ (r s : ℕ) : ℤ⟦X⟧ :=
  PowerSeries.mk fun n ↦ (genAperyCoeff r s n : ℤ)
/-- Definitional unfolding of `genAperySeriesZ`. -/
theorem genAperySeriesZ_def (r s : ℕ) :
    genAperySeriesZ r s = PowerSeries.mk fun n ↦ (genAperyCoeff r s n : ℤ) := by rfl
/-- The `n`-th coefficient of `genAperySeriesZ r s`. -/
@[simp, grind =] theorem coeff_genAperySeriesZ (r s n : ℕ) :
    PowerSeries.coeff n (genAperySeriesZ r s) = (genAperyCoeff r s n : ℤ) := by
  simp [genAperySeriesZ_def]
/-- Constant coefficient of `genAperySeriesZ r s` is `1`. -/
@[simp, grind =] theorem constantCoeff_genAperySeriesZ (r s : ℕ) :
    constantCoeff (genAperySeriesZ r s) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]; simp
/-- `genAperySeriesZ r s` is nonzero. -/
theorem genAperySeriesZ_ne_zero (r s : ℕ) : genAperySeriesZ r s ≠ 0 :=
  ps_nz (constantCoeff_genAperySeriesZ r s) one_ne_zero

/-- Reduction modulo `p` of the Franel generating power series. -/
noncomputable def franelSeries (p : ℕ) : (ZMod p)⟦X⟧ :=
  PowerSeries.map (Int.castRingHom (ZMod p)) franelSeriesZ
/-- Definitional unfolding of `franelSeries`. -/
theorem franelSeries_def (p : ℕ) :
    franelSeries p = PowerSeries.map (Int.castRingHom (ZMod p)) franelSeriesZ := by rfl
/-- The `n`-th coefficient of `franelSeries p`. -/
@[simp, grind =] theorem coeff_franelSeries (p n : ℕ) :
    PowerSeries.coeff n (franelSeries p) = (franelCoeff n : ZMod p) := by simp [franelSeries_def]
/-- Constant coefficient of `franelSeries p` is `1`. -/
@[simp, grind =] theorem constantCoeff_franelSeries (p : ℕ) :
    constantCoeff (franelSeries p) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]; simp
/-- `franelSeries p` is nonzero whenever `1 ≠ 0` in `ZMod p`. -/
theorem franelSeries_ne_zero {p : ℕ} [NeZero (1 : ZMod p)] : franelSeries p ≠ 0 :=
  ps_nz (constantCoeff_franelSeries p) (NeZero.ne (1 : ZMod p))

/-- Reduction modulo `p` of the Apéry generating power series. -/
noncomputable def aperySeries (p : ℕ) : (ZMod p)⟦X⟧ :=
  PowerSeries.map (Int.castRingHom (ZMod p)) aperySeriesZ
/-- Definitional unfolding of `aperySeries`. -/
theorem aperySeries_def (p : ℕ) :
    aperySeries p = PowerSeries.map (Int.castRingHom (ZMod p)) aperySeriesZ := by rfl
/-- The `n`-th coefficient of `aperySeries p`. -/
@[simp, grind =] theorem coeff_aperySeries (p n : ℕ) :
    PowerSeries.coeff n (aperySeries p) = (aperyCoeff n : ZMod p) := by simp [aperySeries_def]
/-- Constant coefficient of `aperySeries p` is `1`. -/
@[simp, grind =] theorem constantCoeff_aperySeries (p : ℕ) :
    constantCoeff (aperySeries p) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]; simp
/-- `aperySeries p` is nonzero whenever `1 ≠ 0` in `ZMod p`. -/
theorem aperySeries_ne_zero {p : ℕ} [NeZero (1 : ZMod p)] : aperySeries p ≠ 0 :=
  ps_nz (constantCoeff_aperySeries p) (NeZero.ne (1 : ZMod p))

/-- Reduction modulo `p` of the Domb generating power series. -/
noncomputable def dombSeries (p : ℕ) : (ZMod p)⟦X⟧ :=
  PowerSeries.map (Int.castRingHom (ZMod p)) dombSeriesZ
/-- Definitional unfolding of `dombSeries`. -/
theorem dombSeries_def (p : ℕ) :
    dombSeries p = PowerSeries.map (Int.castRingHom (ZMod p)) dombSeriesZ := by rfl
/-- The `n`-th coefficient of `dombSeries p`. -/
@[simp, grind =] theorem coeff_dombSeries (p n : ℕ) :
    PowerSeries.coeff n (dombSeries p) = (dombCoeff n : ZMod p) := by simp [dombSeries_def]
/-- Constant coefficient of `dombSeries p` is `1`. -/
@[simp, grind =] theorem constantCoeff_dombSeries (p : ℕ) :
    constantCoeff (dombSeries p) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]; simp
/-- `dombSeries p` is nonzero whenever `1 ≠ 0` in `ZMod p`. -/
theorem dombSeries_ne_zero {p : ℕ} [NeZero (1 : ZMod p)] : dombSeries p ≠ 0 :=
  ps_nz (constantCoeff_dombSeries p) (NeZero.ne (1 : ZMod p))

/-- Reduction modulo `p` of the Almkvist–Zudilin generating power series. -/
noncomputable def azSeries (p : ℕ) : (ZMod p)⟦X⟧ :=
  PowerSeries.map (Int.castRingHom (ZMod p)) azSeriesZ
/-- Definitional unfolding of `azSeries`. -/
theorem azSeries_def (p : ℕ) :
    azSeries p = PowerSeries.map (Int.castRingHom (ZMod p)) azSeriesZ := by rfl
/-- The `n`-th coefficient of `azSeries p`. -/
@[simp, grind =] theorem coeff_azSeries (p n : ℕ) :
    PowerSeries.coeff n (azSeries p) = (azCoeff n : ZMod p) := by simp [azSeries_def]
/-- Constant coefficient of `azSeries p` is `1`. -/
@[simp, grind =] theorem constantCoeff_azSeries (p : ℕ) : constantCoeff (azSeries p) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]; simp
/-- `azSeries p` is nonzero whenever `1 ≠ 0` in `ZMod p`. -/
theorem azSeries_ne_zero {p : ℕ} [NeZero (1 : ZMod p)] : azSeries p ≠ 0 :=
  ps_nz (constantCoeff_azSeries p) (NeZero.ne (1 : ZMod p))

/-- Reduction modulo `p` of the multinomial middle-factor power series. -/
noncomputable def azMidSeries (p : ℕ) : (ZMod p)⟦X⟧ :=
  PowerSeries.map (Int.castRingHom (ZMod p)) azMidSeriesZ
/-- Definitional unfolding of `azMidSeries`. -/
theorem azMidSeries_def (p : ℕ) :
    azMidSeries p = PowerSeries.map (Int.castRingHom (ZMod p)) azMidSeriesZ := by rfl
/-- The `k`-th coefficient of `azMidSeries p`. -/
@[simp, grind =] theorem coeff_azMidSeries (p k : ℕ) :
    PowerSeries.coeff k (azMidSeries p) = (azMidCoeff k : ZMod p) := by simp [azMidSeries_def]
/-- Constant coefficient of `azMidSeries p` is `1`. -/
@[simp, grind =] theorem constantCoeff_azMidSeries (p : ℕ) :
    constantCoeff (azMidSeries p) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]; simp
/-- `azMidSeries p` is nonzero whenever `1 ≠ 0` in `ZMod p`. -/
theorem azMidSeries_ne_zero {p : ℕ} [NeZero (1 : ZMod p)] : azMidSeries p ≠ 0 :=
  ps_nz (constantCoeff_azMidSeries p) (NeZero.ne (1 : ZMod p))

/-- Reduction modulo `p` of the generalized Apéry generating power series. -/
noncomputable def genAperySeries (r s p : ℕ) : (ZMod p)⟦X⟧ :=
  PowerSeries.map (Int.castRingHom (ZMod p)) (genAperySeriesZ r s)
/-- Definitional unfolding of `genAperySeries`. -/
theorem genAperySeries_def (r s p : ℕ) :
    genAperySeries r s p = PowerSeries.map (Int.castRingHom (ZMod p)) (genAperySeriesZ r s) := by
  rfl
/-- The `n`-th coefficient of `genAperySeries r s p`. -/
@[simp, grind =] theorem coeff_genAperySeries (r s p n : ℕ) :
    PowerSeries.coeff n (genAperySeries r s p) = (genAperyCoeff r s n : ZMod p) := by
  simp [genAperySeries_def]
/-- Constant coefficient of `genAperySeries r s p` is `1`. -/
@[simp, grind =] theorem constantCoeff_genAperySeries (r s p : ℕ) :
    constantCoeff (genAperySeries r s p) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]; simp
/-- `genAperySeries r s p` is nonzero whenever `1 ≠ 0` in `ZMod p`. -/
theorem genAperySeries_ne_zero (r s : ℕ) {p : ℕ} [NeZero (1 : ZMod p)] :
    genAperySeries r s p ≠ 0 := ps_nz (constantCoeff_genAperySeries r s p) (NeZero.ne (1 : ZMod p))

/-- The degree `< p` truncation `H_p ∈ (ZMod p)[X]` of `franelSeries p`. -/
noncomputable def HPoly (p : ℕ) : (ZMod p)[X] := (franelSeries p).trunc p
/-- Definitional unfolding of `HPoly`. -/
theorem HPoly_def (p : ℕ) : HPoly p = (franelSeries p).trunc p := by rfl
/-- The `k`-th coefficient of `HPoly p`. -/
@[simp, grind =] theorem coeff_HPoly (p k : ℕ) :
    (HPoly p).coeff k = if k < p then (franelCoeff k : ZMod p) else 0 := by
  rw [HPoly_def, PowerSeries.coeff_trunc, coeff_franelSeries]
/-- For `0 < p`, `(HPoly p).natDegree < p`. -/
theorem natDegree_HPoly_lt {p : ℕ} [NeZero p] : (HPoly p).natDegree < p := nd_trunc _
/-- For an odd prime `p`, `(HPoly p).natDegree = p - 1`. -/
theorem HPoly_natDegree_eq {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    (HPoly p).natDegree = p - 1 := by
  have hp_pos : 0 < p := Nat.Prime.pos Fact.out
  have hle : (HPoly p).natDegree ≤ p - 1 :=
    Nat.lt_succ_iff.mp (Nat.sub_add_cancel hp_pos ▸ natDegree_HPoly_lt)
  have hcoeff : (HPoly p).coeff (p - 1) = 1 := by
    rw [coeff_HPoly, ite_eq_left_iff.mpr fun h ↦ absurd (Nat.sub_lt hp_pos zero_lt_one) h,
      franelCoeff_p_sub_one_zmod hp2]
  exact le_antisymm hle (Polynomial.le_natDegree_of_ne_zero (hcoeff ▸ one_ne_zero))
/-- For an odd prime `p`, `HPoly p` is monic. -/
theorem HPoly_monic {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) : (HPoly p).Monic := by
  rw [Polynomial.Monic, Polynomial.leadingCoeff, HPoly_natDegree_eq hp2, coeff_HPoly,
    ite_eq_left_iff.mpr fun h ↦ absurd (Nat.sub_lt (Nat.Prime.pos Fact.out) zero_lt_one) h,
    franelCoeff_p_sub_one_zmod hp2]
/-- The constant coefficient `(HPoly p).coeff 0` is `1` for `0 < p`. -/
@[grind =] theorem HPoly_coeff_zero {p : ℕ} [NeZero p] : (HPoly p).coeff 0 = 1 := by
  simp [NeZero.pos p]
/-- Evaluation `(HPoly p).eval 0` equals `1` for `0 < p`. -/
@[simp, grind =] theorem HPoly_eval_zero {p : ℕ} [NeZero p] : (HPoly p).eval 0 = 1 := by
  rw [← Polynomial.coeff_zero_eq_eval_zero, HPoly_coeff_zero]
/-- The linear coefficient `(HPoly p).coeff 1` is `2` for `1 < p`. -/
theorem HPoly_coeff_one {p : ℕ} (hp : 1 < p) : (HPoly p).coeff 1 = 2 := by
  rw [coeff_HPoly, ite_eq_left_iff.mpr fun h ↦ absurd hp h, franelCoeff_one]; norm_num
/-- The quadratic coefficient `(HPoly p).coeff 2` is `10` for `2 < p`. -/
theorem HPoly_coeff_two {p : ℕ} (hp : 2 < p) : (HPoly p).coeff 2 = 10 := by
  rw [coeff_HPoly, ite_eq_left_iff.mpr fun h ↦ absurd hp h, franelCoeff_two]; norm_num
/-- `HPoly p` is nonzero when `0 < p` and `1 ≠ 0` in `ZMod p`. -/
theorem HPoly_ne_zero {p : ℕ} [NeZero p] [NeZero (1 : ZMod p)] : HPoly p ≠ 0 :=
  poly_nz HPoly_coeff_zero (NeZero.ne (1 : ZMod p))

/-- At `p = 3`, `HPoly 3 = (X + 1) ^ 2`, disproving the non-power lemma at `p = 3`. -/
theorem HPoly_three_eq : HPoly 3 = (Polynomial.X + 1) ^ 2 := by
  have hsq : ((Polynomial.X + 1 : (ZMod 3)[X]) ^ 2) =
      Polynomial.X ^ 2 + 2 * Polynomial.X + 1 := by ring
  rw [hsq]; ext k
  rcases lt_or_ge k 3 with hk | hk
  · interval_cases k <;>
      simp only [HPoly_coeff_zero, HPoly_coeff_one (by decide : 1 < 3),
        HPoly_coeff_two (by decide : 2 < 3), Polynomial.coeff_add, Polynomial.coeff_X_pow,
        Polynomial.coeff_ofNat_mul, Polynomial.coeff_X, Polynomial.coeff_one] <;> decide
  · rw [coeff_HPoly, ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hk)]
    have h21 : (Polynomial.X ^ 2 + 2 * Polynomial.X : (ZMod 3)[X]).natDegree ≤ 2 :=
      (Polynomial.natDegree_add_le _ _).trans
        (max_le (Polynomial.natDegree_X_pow_le 2) (Polynomial.natDegree_mul_le.trans (by simp)))
    have hdeg : (Polynomial.X ^ 2 + 2 * Polynomial.X + 1 : (ZMod 3)[X]).natDegree < k :=
      lt_of_le_of_lt ((Polynomial.natDegree_add_le _ _).trans (by simp [h21])) hk
    exact (Polynomial.coeff_eq_zero_of_natDegree_lt hdeg).symm

/-- The degree `< p` truncation `A_p ∈ (ZMod p)[X]` of `aperySeries p`. -/
noncomputable def aperyPoly (p : ℕ) : (ZMod p)[X] := (aperySeries p).trunc p
/-- Definitional unfolding of `aperyPoly`. -/
theorem aperyPoly_def (p : ℕ) : aperyPoly p = (aperySeries p).trunc p := by rfl
/-- The `k`-th coefficient of `aperyPoly p`. -/
@[simp, grind =] theorem coeff_aperyPoly (p k : ℕ) :
    (aperyPoly p).coeff k = if k < p then (aperyCoeff k : ZMod p) else 0 := by
  rw [aperyPoly_def, PowerSeries.coeff_trunc, coeff_aperySeries]
/-- For `0 < p`, `(aperyPoly p).natDegree < p`. -/
theorem natDegree_aperyPoly_lt {p : ℕ} [NeZero p] : (aperyPoly p).natDegree < p := nd_trunc _
/-- The constant coefficient `(aperyPoly p).coeff 0` is `1` for `0 < p`. -/
@[grind =] theorem aperyPoly_coeff_zero {p : ℕ} [NeZero p] : (aperyPoly p).coeff 0 = 1 := by
  simp [NeZero.pos p]
/-- Evaluation `(aperyPoly p).eval 0` equals `1` for `0 < p`. -/
@[simp, grind =] theorem aperyPoly_eval_zero {p : ℕ} [NeZero p] :
    (aperyPoly p).eval 0 = 1 := by rw [← Polynomial.coeff_zero_eq_eval_zero, aperyPoly_coeff_zero]
/-- `aperyPoly p` is nonzero when `0 < p` and `1 ≠ 0` in `ZMod p`. -/
theorem aperyPoly_ne_zero {p : ℕ} [NeZero p] [NeZero (1 : ZMod p)] : aperyPoly p ≠ 0 :=
  poly_nz aperyPoly_coeff_zero (NeZero.ne (1 : ZMod p))

/-- The degree `< p` truncation `A_{δ,p} ∈ (ZMod p)[X]` of `dombSeries p`. -/
noncomputable def dombPoly (p : ℕ) : (ZMod p)[X] := (dombSeries p).trunc p
/-- Definitional unfolding of `dombPoly`. -/
theorem dombPoly_def (p : ℕ) : dombPoly p = (dombSeries p).trunc p := by rfl
/-- The `k`-th coefficient of `dombPoly p`. -/
@[simp, grind =] theorem coeff_dombPoly (p k : ℕ) :
    (dombPoly p).coeff k = if k < p then (dombCoeff k : ZMod p) else 0 := by
  rw [dombPoly_def, PowerSeries.coeff_trunc, coeff_dombSeries]
/-- For `0 < p`, `(dombPoly p).natDegree < p`. -/
theorem natDegree_dombPoly_lt {p : ℕ} [NeZero p] : (dombPoly p).natDegree < p := nd_trunc _
/-- The constant coefficient `(dombPoly p).coeff 0` is `1` for `0 < p`. -/
@[grind =] theorem dombPoly_coeff_zero {p : ℕ} [NeZero p] : (dombPoly p).coeff 0 = 1 := by
  simp [NeZero.pos p]
/-- Evaluation `(dombPoly p).eval 0` equals `1` for `0 < p`. -/
@[simp, grind =] theorem dombPoly_eval_zero {p : ℕ} [NeZero p] :
    (dombPoly p).eval 0 = 1 := by rw [← Polynomial.coeff_zero_eq_eval_zero, dombPoly_coeff_zero]
/-- `dombPoly p` is nonzero when `0 < p` and `1 ≠ 0` in `ZMod p`. -/
theorem dombPoly_ne_zero {p : ℕ} [NeZero p] [NeZero (1 : ZMod p)] : dombPoly p ≠ 0 :=
  poly_nz dombPoly_coeff_zero (NeZero.ne (1 : ZMod p))

/-- The degree `< p` truncation `A_{ξ,p} ∈ (ZMod p)[X]` of `azSeries p`. -/
noncomputable def azPoly (p : ℕ) : (ZMod p)[X] := (azSeries p).trunc p
/-- Definitional unfolding of `azPoly`. -/
theorem azPoly_def (p : ℕ) : azPoly p = (azSeries p).trunc p := by rfl
/-- The `k`-th coefficient of `azPoly p`. -/
@[simp, grind =] theorem coeff_azPoly (p k : ℕ) :
    (azPoly p).coeff k = if k < p then (azCoeff k : ZMod p) else 0 := by
  rw [azPoly_def, PowerSeries.coeff_trunc, coeff_azSeries]
/-- For `0 < p`, `(azPoly p).natDegree < p`. -/
theorem natDegree_azPoly_lt {p : ℕ} [NeZero p] : (azPoly p).natDegree < p := nd_trunc _
/-- The constant coefficient `(azPoly p).coeff 0` is `1` for `0 < p`. -/
@[grind =] theorem azPoly_coeff_zero {p : ℕ} [NeZero p] : (azPoly p).coeff 0 = 1 := by
  simp [NeZero.pos p]
/-- Evaluation `(azPoly p).eval 0` equals `1` for `0 < p`. -/
@[simp, grind =] theorem azPoly_eval_zero {p : ℕ} [NeZero p] :
    (azPoly p).eval 0 = 1 := by rw [← Polynomial.coeff_zero_eq_eval_zero, azPoly_coeff_zero]
/-- `azPoly p` is nonzero when `0 < p` and `1 ≠ 0` in `ZMod p`. -/
theorem azPoly_ne_zero {p : ℕ} [NeZero p] [NeZero (1 : ZMod p)] : azPoly p ≠ 0 :=
  poly_nz azPoly_coeff_zero (NeZero.ne (1 : ZMod p))

/-- The degree `< p` truncation of `azMidSeries p`. -/
noncomputable def azMidPoly (p : ℕ) : (ZMod p)[X] := (azMidSeries p).trunc p
/-- Definitional unfolding of `azMidPoly`. -/
theorem azMidPoly_def (p : ℕ) : azMidPoly p = (azMidSeries p).trunc p := by rfl
/-- The `k`-th coefficient of `azMidPoly p`. -/
@[simp, grind =] theorem coeff_azMidPoly (p k : ℕ) :
    (azMidPoly p).coeff k = if k < p then (azMidCoeff k : ZMod p) else 0 := by
  rw [azMidPoly_def, PowerSeries.coeff_trunc, coeff_azMidSeries]
/-- For `0 < p`, `(azMidPoly p).natDegree < p`. -/
theorem natDegree_azMidPoly_lt {p : ℕ} [NeZero p] : (azMidPoly p).natDegree < p := nd_trunc _
/-- The constant coefficient `(azMidPoly p).coeff 0` is `1` for `0 < p`. -/
@[grind =] theorem azMidPoly_coeff_zero {p : ℕ} [NeZero p] : (azMidPoly p).coeff 0 = 1 := by
  simp [NeZero.pos p]
/-- Evaluation `(azMidPoly p).eval 0` equals `1` for `0 < p`. -/
@[simp, grind =] theorem azMidPoly_eval_zero {p : ℕ} [NeZero p] :
    (azMidPoly p).eval 0 = 1 := by rw [← Polynomial.coeff_zero_eq_eval_zero, azMidPoly_coeff_zero]
/-- `azMidPoly p` is nonzero when `0 < p` and `1 ≠ 0` in `ZMod p`. -/
theorem azMidPoly_ne_zero {p : ℕ} [NeZero p] [NeZero (1 : ZMod p)] : azMidPoly p ≠ 0 :=
  poly_nz azMidPoly_coeff_zero (NeZero.ne (1 : ZMod p))

/-- The degree `< p` truncation of `genAperyPoly r s p`. -/
noncomputable def genAperyPoly (r s p : ℕ) : (ZMod p)[X] := (genAperySeries r s p).trunc p
/-- Definitional unfolding of `genAperyPoly`. -/
theorem genAperyPoly_def (r s p : ℕ) :
    genAperyPoly r s p = (genAperySeries r s p).trunc p := by rfl
/-- The `k`-th coefficient of `genAperyPoly r s p`. -/
@[simp, grind =] theorem coeff_genAperyPoly (r s p k : ℕ) :
    (genAperyPoly r s p).coeff k = if k < p then (genAperyCoeff r s k : ZMod p) else 0 := by
  rw [genAperyPoly_def, PowerSeries.coeff_trunc, coeff_genAperySeries]
/-- For `0 < p`, `(genAperyPoly r s p).natDegree < p`. -/
theorem natDegree_genAperyPoly_lt (r s : ℕ) {p : ℕ} [NeZero p] :
    (genAperyPoly r s p).natDegree < p := nd_trunc _
/-- The constant coefficient `(genAperyPoly r s p).coeff 0` is `1` for `0 < p`. -/
@[grind =] theorem genAperyPoly_coeff_zero (r s : ℕ) {p : ℕ} [NeZero p] :
    (genAperyPoly r s p).coeff 0 = 1 := by simp [NeZero.pos p]
/-- Evaluation `(genAperyPoly r s p).eval 0` equals `1` for `0 < p`. -/
@[simp, grind =] theorem genAperyPoly_eval_zero (r s : ℕ) {p : ℕ} [NeZero p] :
    (genAperyPoly r s p).eval 0 = 1 := by
  rw [← Polynomial.coeff_zero_eq_eval_zero, genAperyPoly_coeff_zero]
/-- `genAperyPoly r s p` is nonzero when `0 < p` and `1 ≠ 0` in `ZMod p`. -/
theorem genAperyPoly_ne_zero (r s : ℕ) {p : ℕ} [NeZero p] [NeZero (1 : ZMod p)] :
    genAperyPoly r s p ≠ 0 := poly_nz (genAperyPoly_coeff_zero r s) (NeZero.ne (1 : ZMod p))

end GeneratingSeries

section PLucas

/-- A sequence `a : ℕ → ℤ` is `p`-Lucas if `a_{qp+r} ≡ a_q a_r (mod p)` for all `q` and
`0 ≤ r < p`. -/
def IsPLucasSeq (p : ℕ) (a : ℕ → ℤ) : Prop :=
  ∀ q r : ℕ, r < p → (a (q * p + r) : ZMod p) = (a q : ZMod p) * (a r : ZMod p)

/-- Definitional unfolding of `IsPLucasSeq`. -/
theorem isPLucasSeq_def (p : ℕ) (a : ℕ → ℤ) : IsPLucasSeq p a ↔
    ∀ q r : ℕ, r < p → (a (q * p + r) : ZMod p) = (a q : ZMod p) * (a r : ZMod p) := by rfl

private theorem mul_add_div_mod {p : ℕ} (hp : 0 < p) (a b : ℕ) (hb : b < p) :
    (a * p + b) / p = a ∧ (a * p + b) % p = b :=
  ⟨by rw [add_comm, mul_comm, Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt hb, zero_add],
   by rw [add_comm, mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hb]⟩

/-- Characterization of `IsPLucasSeq p a` as `f = trunc_p(f) * f^p` in `(ZMod p)⟦X⟧`. -/
theorem isPLucasSeq_iff_series_eq_trunc_mul_pow (p : ℕ) [Fact p.Prime] (a : ℕ → ℤ) :
    IsPLucasSeq p a ↔
      (PowerSeries.mk fun n ↦ (a n : ZMod p)) =
        ((PowerSeries.mk fun n ↦ (a n : ZMod p)).trunc p : (ZMod p)⟦X⟧) *
          (PowerSeries.mk fun n ↦ (a n : ZMod p)) ^ p := by
  set f : (ZMod p)⟦X⟧ := PowerSeries.mk fun n ↦ (a n : ZMod p)
  have hp_pos : 0 < p := Nat.Prime.pos Fact.out
  have hp_ne : p ≠ 0 := Nat.Prime.ne_zero Fact.out
  have hexp : f ^ p = f.expand p hp_ne := by
    simpa using (PowerSeries.map_frobenius_expand (p := p) (hp := hp_ne) (f := f)).symm
  have hcoeff : ∀ n : ℕ, PowerSeries.coeff n ((f.trunc p : (ZMod p)⟦X⟧) * f ^ p) =
      (a (n / p) : ZMod p) * (a (n % p) : ZMod p) := fun n ↦ by
    rw [hexp, PowerSeries.coeff_mul, Finset.sum_eq_single (n % p, p * (n / p))]
    · rw [Polynomial.coeff_coe, PowerSeries.coeff_trunc, PowerSeries.coeff_expand,
        ite_eq_left_iff.mpr (fun h ↦ absurd (Nat.mod_lt n hp_pos) h),
        ite_eq_left_iff.mpr (fun h ↦ absurd (dvd_mul_right p (n / p)) h),
        Nat.mul_div_cancel_left _ hp_pos, PowerSeries.coeff_mk, PowerSeries.coeff_mk, mul_comm]
    · rintro ⟨i, j⟩ hij hne
      rw [Finset.mem_antidiagonal] at hij
      rw [Polynomial.coeff_coe, PowerSeries.coeff_trunc, PowerSeries.coeff_expand]
      by_cases hi : i < p
      · by_cases hj : p ∣ j
        · exfalso; apply hne; obtain ⟨q, rfl⟩ := hj
          have hd := mul_add_div_mod hp_pos q i hi
          have hqp : q * p + i = n := by rw [← hij]; ring
          rw [hqp] at hd; exact Prod.ext hd.2.symm (by rw [hd.1])
        · simp [hj]
      · simp [hi]
    · intro hnot; exact absurd (Finset.mem_antidiagonal.mpr (Nat.mod_add_div n p)) hnot
  rw [PowerSeries.ext_iff]; constructor
  · intro h n; rw [hcoeff, PowerSeries.coeff_mk]
    simpa [Nat.div_add_mod' n p] using h (n / p) (n % p) (Nat.mod_lt n hp_pos)
  · intro h q r hr
    have hd := mul_add_div_mod hp_pos q r hr
    have h' := h (q * p + r)
    rw [PowerSeries.coeff_mk, hcoeff, hd.1, hd.2] at h'
    exact h'

private theorem map_mk_eq_mk_zmod (p : ℕ) (a : ℕ → ℤ) :
    PowerSeries.map (Int.castRingHom (ZMod p)) (PowerSeries.mk a) =
      PowerSeries.mk fun n ↦ (a n : ZMod p) := by
  ext n; simp [eq_intCast]

private theorem sum_range_mul_eq_sum_product {M : Type*} [AddCommMonoid M]
    (q p : ℕ) (f : ℕ → M) : ∑ k ∈ Finset.range ((q + 1) * p), f k =
      ∑ k₁ ∈ Finset.range (q + 1), ∑ k₀ ∈ Finset.range p, f (k₁ * p + k₀) := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [show (q + 1 + 1) * p = (q + 1) * p + p by ring, Finset.sum_range_add, ih]
    conv_rhs => rw [Finset.sum_range_succ]

private theorem choose_mul_add_zmod {p : ℕ} [Fact p.Prime] (a₁ a₀ b₁ b₀ : ℕ)
    (ha₀ : a₀ < p) (hb₀ : b₀ < p) : ((a₁ * p + a₀).choose (b₁ * p + b₀) : ZMod p) =
      (a₀.choose b₀ : ZMod p) * (a₁.choose b₁ : ZMod p) := by
  have hp_pos : 0 < p := Nat.Prime.pos Fact.out
  have h := Choose.choose_modEq_choose_mod_mul_choose_div
    (n := a₁ * p + a₀) (k := b₁ * p + b₀) (p := p)
  rw [← ZMod.intCast_eq_intCast_iff, (mul_add_div_mod hp_pos a₁ a₀ ha₀).1,
    (mul_add_div_mod hp_pos a₁ a₀ ha₀).2, (mul_add_div_mod hp_pos b₁ b₀ hb₀).1,
    (mul_add_div_mod hp_pos b₁ b₀ hb₀).2] at h
  push_cast at h; exact h

private theorem choose_add_lt_zero_zmod {p : ℕ} [Fact p.Prime] {a₁ a₀ b : ℕ}
    (ha₀ : a₀ < b) (hb : b < p) : ((a₁ * p + a₀).choose b : ZMod p) = 0 := by
  have h := choose_mul_add_zmod a₁ a₀ 0 b (ha₀.trans hb) hb
  simp only [zero_mul, zero_add, Nat.choose_eq_zero_of_lt ha₀, Nat.cast_zero] at h; exact h

private theorem choose_mul_add_self_zero {p : ℕ} [Fact p.Prime] (c q r : ℕ)
    (hr : r < p) (hle : p ≤ c * r) (hlt : c * r < p + r) :
    ((c * (q * p + r)).choose (q * p + r) : ZMod p) = 0 ∧ ((c * r).choose r : ZMod p) = 0 := by
  have hrem : c * r - p < r := by omega
  have h2 : c * r = 1 * p + (c * r - p) := by omega
  have h1 : c * (q * p + r) = (c * q + 1) * p + (c * r - p) := by
    have hmul : c * (q * p + r) = c * q * p + c * r := by ring
    have hmul2 : (c * q + 1) * p = c * q * p + p := by ring
    omega
  refine ⟨?_, by rw [h2]; exact choose_add_lt_zero_zmod hrem hr⟩
  rw [h1, choose_mul_add_zmod (c * q + 1) (c * r - p) q r (hrem.trans hr) hr,
    Nat.choose_eq_zero_of_lt hrem, Nat.cast_zero, zero_mul]

private theorem add_choose_mul_add_zmod {p : ℕ} [Fact p.Prime] (q l k₁ k₀ : ℕ)
    (hl : l < p) (hk₀ : k₀ < p) :
    (((q * p + l + (k₁ * p + k₀)).choose (q * p + l) : ZMod p)) =
      ((q + k₁).choose q : ZMod p) * ((l + k₀).choose l : ZMod p) := by
  by_cases hsum_lt : l + k₀ < p
  · rw [show q * p + l + (k₁ * p + k₀) = (q + k₁) * p + (l + k₀) by ring,
      choose_mul_add_zmod (q + k₁) (l + k₀) q l hsum_lt hl, mul_comm]
  · have hrem : l + k₀ - p < l := by omega
    have h2 : l + k₀ = 1 * p + (l + k₀ - p) := by omega
    have h1 : q * p + l + (k₁ * p + k₀) = (q + k₁ + 1) * p + (l + k₀ - p) := by
      have ha : q * p + l + (k₁ * p + k₀) = (q + k₁) * p + (l + k₀) := by ring
      have hb : (q + k₁ + 1) * p = (q + k₁) * p + p := by ring
      omega
    have hz1 : ((q * p + l + (k₁ * p + k₀)).choose (q * p + l) : ZMod p) = 0 := by
      rw [h1, choose_mul_add_zmod (q + k₁ + 1) (l + k₀ - p) q l (hrem.trans hl) hl,
        Nat.choose_eq_zero_of_lt hrem, Nat.cast_zero, zero_mul]
    have hz2 : ((l + k₀).choose l : ZMod p) = 0 := by
      rw [h2]; exact choose_add_lt_zero_zmod hrem hl
    rw [hz1, hz2, mul_zero]

/-- Direct proof under standard Lean axioms that `genAperyCoeff r s` is `p`-Lucas for `1 ≤ r`. -/
theorem genAperyCoeff_isPLucas {r : ℕ} (hr : 1 ≤ r) (s p : ℕ) [Fact p.Prime] :
    IsPLucasSeq p (fun n ↦ (genAperyCoeff r s n : ℤ)) := by
  intro q l hl
  let term : ℕ → ℕ → ZMod p := fun m k ↦
    (m.choose k : ZMod p) ^ r * ((m + k).choose m : ZMod p) ^ s
  have hsum : ∀ m : ℕ, ((genAperyCoeff r s m : ℤ) : ZMod p) =
      ∑ k ∈ Finset.range (m + 1), term m k := fun m ↦ by
    rw [Int.cast_natCast, genAperyCoeff_def, Nat.cast_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by push_cast; rfl
  have hr0 : r ≠ 0 := by omega
  have hlhs_ext : ∑ k ∈ Finset.range (q * p + l + 1), term (q * p + l) k =
      ∑ k ∈ Finset.range ((q + 1) * p), term (q * p + l) k := by
    refine Finset.sum_subset (Finset.range_mono (by nlinarith)) fun k _ h ↦ ?_
    have hlt : q * p + l < k := Nat.lt_of_succ_le (not_lt.mp (Finset.mem_range.not.mp h))
    simp [term, Nat.choose_eq_zero_of_lt hlt, zero_pow hr0]
  have hrhs_ext : ∑ k₀ ∈ Finset.range (l + 1), term l k₀ =
      ∑ k₀ ∈ Finset.range p, term l k₀ := by
    refine Finset.sum_subset (Finset.range_mono hl) fun k₀ _ h ↦ ?_
    have hlt : l < k₀ := Nat.lt_of_succ_le (not_lt.mp (Finset.mem_range.not.mp h))
    simp [term, Nat.choose_eq_zero_of_lt hlt, zero_pow hr0]
  rw [hsum (q * p + l), hsum q, hsum l, hlhs_ext, hrhs_ext, sum_range_mul_eq_sum_product,
    Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun k₁ _ ↦ Finset.sum_congr rfl fun k₀ hk₀ ↦ ?_
  have hk₀_lt : k₀ < p := Finset.mem_range.mp hk₀
  have hch1 : ((q * p + l).choose (k₁ * p + k₀) : ZMod p) =
      (q.choose k₁ : ZMod p) * (l.choose k₀ : ZMod p) := by
    rw [choose_mul_add_zmod q l k₁ k₀ hl hk₀_lt, mul_comm]
  have hch2 : (((q * p + l + (k₁ * p + k₀)).choose (q * p + l) : ZMod p)) ^ s =
      ((q + k₁).choose q : ZMod p) ^ s * ((l + k₀).choose l : ZMod p) ^ s := by
    rw [add_choose_mul_add_zmod q l k₁ k₀ hl hk₀_lt, mul_pow]
  simp only [term, hch1, mul_pow, hch2]; ring

/-- The Apéry numbers are `p`-Lucas for every prime `p`. -/
theorem aperyCoeff_isPLucas (p : ℕ) [Fact p.Prime] : IsPLucasSeq p aperyCoeff := fun q r hr ↦ by
  simpa only [← aperyCoeff_eq_genAperyCoeff] using
    genAperyCoeff_isPLucas (r := 2) (by decide) 2 p q r hr

/-- The Franel numbers are `p`-Lucas for every prime `p`. -/
theorem franelCoeff_isPLucas (p : ℕ) [Fact p.Prime] : IsPLucasSeq p franelCoeff := by
  have heq : ∀ n : ℕ, franelCoeff n = (genAperyCoeff 3 0 n : ℤ) := fun n ↦ by
    rw [franelCoeff_def, genAperyCoeff_def, Nat.cast_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by simp
  intro q r hr
  simpa only [← heq] using genAperyCoeff_isPLucas (r := 3) (by decide) 0 p q r hr

private theorem centralBinom_mul_add_zmod {p : ℕ} [Fact p.Prime] (a b : ℕ) (hb : b < p) :
    ((2 * (a * p + b)).choose (a * p + b) : ZMod p) =
      ((2 * a).choose a : ZMod p) * ((2 * b).choose b : ZMod p) := by
  by_cases h2b : 2 * b < p
  · rw [show 2 * (a * p + b) = (2 * a) * p + (2 * b) by ring,
      choose_mul_add_zmod (2 * a) (2 * b) a b h2b hb, mul_comm]
  · obtain ⟨h1, h2⟩ := choose_mul_add_self_zero 2 a b hb (not_lt.mp h2b) (by omega)
    rw [h1, h2, mul_zero]

/-- The Domb numbers are `p`-Lucas for every prime `p`. -/
theorem dombCoeff_isPLucas (p : ℕ) [Fact p.Prime] : IsPLucasSeq p dombCoeff := by
  by_cases hp2 : p = 2
  · subst hp2
    have hzero : ∀ m : ℕ, 1 ≤ m → (dombCoeff m : ZMod 2) = 0 := fun m hm ↦ by
      rw [dombCoeff_def, Int.cast_mul, Int.cast_sum, Finset.sum_eq_zero, mul_zero]
      intro k _; rcases eq_or_ne k 0 with rfl | hk_pos
      · have hcz : ((2 * m).choose m : ZMod 2) = 0 :=
          (ZMod.natCast_eq_zero_iff _ 2).mpr (Nat.two_dvd_centralBinom_of_one_le (by omega))
        simp [hcz]
      · have hcz : ((2 * k).choose k : ZMod 2) = 0 := (ZMod.natCast_eq_zero_iff _ 2).mpr
          (Nat.two_dvd_centralBinom_of_one_le (Nat.pos_of_ne_zero hk_pos))
        simp [hcz]
    intro q r hr; rcases Nat.eq_zero_or_pos q with rfl | hq
    · rcases (by omega : r = 0 ∨ r = 1) with rfl | rfl <;> simp [dombCoeff_zero, dombCoeff_one]
    · rw [hzero (q * 2 + r) (by omega), hzero q hq, zero_mul]
  · intro q r hr
    have hneg_pow : (-1 : ZMod p) ^ p = -1 :=
      neg_one_pow_of_odd ((Nat.Prime.mod_two_eq_one_iff_ne_two Fact.out).mpr hp2)
    let term : ℕ → ℕ → ZMod p := fun m k ↦
      ((2 * k).choose k : ZMod p) * ((2 * (m - k)).choose (m - k) : ZMod p) *
        (m.choose k : ZMod p) ^ 2
    have hd : ∀ m : ℕ, (dombCoeff m : ZMod p) =
        (-1 : ZMod p) ^ m * ∑ k ∈ Finset.range (m + 1), term m k := fun m ↦ by
      rw [dombCoeff_def, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, Int.cast_sum]
      exact congrArg _ (Finset.sum_congr rfl fun k _ ↦ by simp [term])
    have hlhs_ext : ∑ k ∈ Finset.range (q * p + r + 1), term (q * p + r) k =
        ∑ k ∈ Finset.range ((q + 1) * p), term (q * p + r) k := by
      refine Finset.sum_subset (Finset.range_mono (by nlinarith)) fun k _ h ↦ ?_
      have hlt : q * p + r < k := Nat.lt_of_succ_le (not_lt.mp (Finset.mem_range.not.mp h))
      simp [term, Nat.choose_eq_zero_of_lt hlt]
    have hrhs_ext : ∑ k₀ ∈ Finset.range (r + 1), term r k₀ =
        ∑ k₀ ∈ Finset.range p, term r k₀ := by
      refine Finset.sum_subset (Finset.range_mono hr) fun k₀ _ h ↦ ?_
      have hlt : r < k₀ := Nat.lt_of_succ_le (not_lt.mp (Finset.mem_range.not.mp h))
      simp [term, Nat.choose_eq_zero_of_lt hlt]
    have hsum_eq : ∑ k ∈ Finset.range (q * p + r + 1), term (q * p + r) k =
        (∑ k₁ ∈ Finset.range (q + 1), term q k₁) * (∑ k₀ ∈ Finset.range (r + 1), term r k₀) := by
      rw [hlhs_ext, hrhs_ext, sum_range_mul_eq_sum_product, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun k₁ hk₁ ↦ Finset.sum_congr rfl fun k₀ hk₀ ↦ ?_
      have hk₁_le : k₁ ≤ q := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk₁)
      have hk₀_lt : k₀ < p := Finset.mem_range.mp hk₀
      have hch_main : ((q * p + r).choose (k₁ * p + k₀) : ZMod p) =
          (q.choose k₁ : ZMod p) * (r.choose k₀ : ZMod p) := by
        rw [choose_mul_add_zmod q r k₁ k₀ hr hk₀_lt, mul_comm]
      by_cases hk₀_le : k₀ ≤ r
      · have hsub : q * p + r - (k₁ * p + k₀) = (q - k₁) * p + (r - k₀) := by
          have := Nat.mul_le_mul_right p hk₁_le; rw [Nat.sub_mul]; omega
        have hcb2 : ((2 * (q * p + r - (k₁ * p + k₀))).choose
            (q * p + r - (k₁ * p + k₀)) : ZMod p) =
            ((2 * (q - k₁)).choose (q - k₁) : ZMod p) *
              ((2 * (r - k₀)).choose (r - k₀) : ZMod p) := by
          rw [hsub]; exact centralBinom_mul_add_zmod (q - k₁) (r - k₀) (by omega)
        simp only [term, centralBinom_mul_add_zmod k₁ k₀ hk₀_lt, hcb2, hch_main]; ring
      · simp [term, hch_main, Nat.choose_eq_zero_of_lt (not_le.mp hk₀_le)]
    have hpow_qp : (-1 : ZMod p) ^ (q * p + r) = (-1 : ZMod p) ^ q * (-1 : ZMod p) ^ r := by
      rw [pow_add, mul_comm q p, pow_mul, hneg_pow]
    rw [hd (q * p + r), hd q, hd r, hpow_qp, hsum_eq]; ring

/-- The multinomial middle factors `azMidCoeff k` are `p`-Lucas for every prime `p`. -/
theorem azMidCoeff_isPLucas (p : ℕ) [Fact p.Prime] :
    IsPLucasSeq p (fun k ↦ (azMidCoeff k : ℤ)) := by
  intro q r hr; dsimp only; push_cast [azMidCoeff_def]
  by_cases h3 : 3 * r < p
  · rw [show 3 * (q * p + r) = (3 * q) * p + (3 * r) by ring,
      choose_mul_add_zmod (3 * q) (3 * r) q r h3 hr,
      show 2 * (q * p + r) = (2 * q) * p + (2 * r) by ring,
      choose_mul_add_zmod (2 * q) (2 * r) q r (by omega) hr]; ring
  · by_cases h2 : 2 * r < p
    · obtain ⟨h1, h0⟩ := choose_mul_add_self_zero 3 q r hr (not_lt.mp h3) (by omega)
      rw [h1, h0]; ring
    · obtain ⟨h1, h0⟩ := choose_mul_add_self_zero 2 q r hr (not_lt.mp h2) (by omega)
      rw [h1, h0]; ring

private theorem azMidCoeff_zero_zmod_of_le_three_mul {p : ℕ} [Fact p.Prime] {k : ℕ}
    (hk : k < p) (h3 : p ≤ 3 * k) : (azMidCoeff k : ZMod p) = 0 := by
  have hprod := congrArg (fun n : ℕ ↦ (n : ZMod p)) (azMidCoeff_mul_factorial_cube k)
  simp only [Nat.cast_mul, Nat.cast_pow] at hprod
  have hrhs : (((3 * k).factorial : ℕ) : ZMod p) = 0 :=
    (ZMod.natCast_eq_zero_iff _ p).mpr (Nat.dvd_factorial (Nat.Prime.pos Fact.out) h3)
  have hk_fac : ((k.factorial : ℕ) : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff, Nat.Prime.dvd_factorial Fact.out]
    omega
  rw [hrhs] at hprod
  exact (mul_eq_zero.mp hprod).resolve_right (pow_ne_zero 3 hk_fac)

private theorem azMidCoeff_zmod_three_of_pos : ∀ k : ℕ, 1 ≤ k → (azMidCoeff k : ZMod 3) = 0 := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro hk
    have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    have hdiv : k = (k / 3) * 3 + k % 3 := (Nat.div_add_mod' k 3).symm
    have hluc := azMidCoeff_isPLucas 3 (k / 3) (k % 3) (Nat.mod_lt k (by decide))
    dsimp only at hluc
    simp only [Int.cast_natCast, ← hdiv] at hluc
    rcases (by omega : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2) with hm0 | hm1 | hm2
    · rw [hluc, ih (k / 3) (by omega) (by omega), zero_mul]
    · rw [hluc, hm1, show azMidCoeff 1 = 6 by decide,
        (ZMod.natCast_eq_zero_iff 6 3).mpr (by decide), mul_zero]
    · rw [hluc, hm2, show azMidCoeff 2 = 90 by decide,
        (ZMod.natCast_eq_zero_iff 90 3).mpr (by decide), mul_zero]

/-- For every `m ≥ 1`, the Almkvist–Zudilin number `azCoeff m` vanishes modulo `3`. -/
theorem azCoeff_zmod_three_of_pos {m : ℕ} (hm : 1 ≤ m) : (azCoeff m : ZMod 3) = 0 := by
  rw [azCoeff_def, Int.cast_sum]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  rcases eq_or_ne k 0 with rfl | hk0
  · push_cast
    rw [Nat.sub_zero, show (3 : ZMod 3) = 0 from ZMod.natCast_self 3,
      zero_pow (by omega : m ≠ 0)]
    ring
  · push_cast
    rw [azMidCoeff_zmod_three_of_pos k (Nat.pos_of_ne_zero hk0)]
    ring

/-- At `p = 3`, `azSeries 3 = 1` in `(ZMod 3)⟦X⟧`. -/
theorem azSeries_three_eq_one : azSeries 3 = 1 := by
  ext n
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [coeff_azSeries, azCoeff_zmod_three_of_pos (Nat.pos_of_ne_zero hn),
      PowerSeries.coeff_one, ite_eq_right hn]

/-- At `p = 3`, `azPoly 3 = 1` in `(ZMod 3)[X]`. -/
theorem azPoly_three_eq_one : azPoly 3 = 1 := by
  ext k
  rcases eq_or_ne k 0 with rfl | hk
  · simp
  · rw [coeff_azPoly, Polynomial.coeff_one, ite_eq_right hk]
    split_ifs with hkp
    · exact azCoeff_zmod_three_of_pos (Nat.pos_of_ne_zero hk)
    · rfl

/-- The Almkvist–Zudilin numbers `azCoeff` are `p`-Lucas for every prime `p`. -/
theorem azCoeff_isPLucas (p : ℕ) [Fact p.Prime] : IsPLucasSeq p azCoeff := by
  by_cases hp3 : p = 3
  · subst hp3
    intro q r hr
    rcases eq_or_ne q 0 with rfl | hq
    · simp [azCoeff_zero]
    · rw [azCoeff_zmod_three_of_pos (by omega), azCoeff_zmod_three_of_pos (Nat.pos_of_ne_zero hq),
        zero_mul]
  · intro q r hr
    have h3_ne : (3 : ZMod p) ≠ 0 := by
      rw [show (3 : ZMod p) = ((3 : ℕ) : ZMod p) by norm_num, Ne, ZMod.natCast_eq_zero_iff]
      exact fun hdvd ↦ hp3 ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_three).mp hdvd)
    let c : ZMod p := (-27 : ZMod p)⁻¹
    let term : ℕ → ℕ → ZMod p := fun m k ↦
      c ^ k * (azMidCoeff k : ZMod p) * (m.choose (3 * k) : ZMod p) *
        ((m + k).choose m : ZMod p)
    have haz : ∀ m : ℕ, (azCoeff m : ZMod p) =
        (-3 : ZMod p) ^ m * ∑ k ∈ Finset.range (m + 1), term m k := fun m ↦ by
      rw [azCoeff_def, Int.cast_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      by_cases h3k : 3 * k ≤ m
      · have hkm : k ≤ m := by omega
        have h1 : (-1 : ZMod p) ^ (m - k) * (-1 : ZMod p) ^ k = (-1 : ZMod p) ^ m := by
          rw [← pow_add, Nat.sub_add_cancel hkm]
        have h3p : (3 : ZMod p) ^ (m - 3 * k) * (27 : ZMod p) ^ k = (3 : ZMod p) ^ m := by
          rw [show (27 : ZMod p) = (3 : ZMod p) ^ 3 by norm_num, ← pow_mul, ← pow_add,
            Nat.sub_add_cancel h3k]
        have hc_inv : (-1 : ZMod p) ^ k * (27 : ZMod p) ^ k * c ^ k = 1 := by
          dsimp [c]
          rw [← mul_pow, ← mul_pow, show (-1 : ZMod p) * 27 = -27 by norm_num,
            mul_inv_cancel₀ (by
              rw [show (-27 : ZMod p) = -(3 : ZMod p) ^ 3 by norm_num]
              exact neg_ne_zero.mpr (pow_ne_zero 3 h3_ne)),
            one_pow]
        push_cast
        dsimp [term]
        calc (-1 : ZMod p) ^ (m - k) * (3 : ZMod p) ^ (m - 3 * k) * (azMidCoeff k : ZMod p) *
              (m.choose (3 * k) : ZMod p) * ((m + k).choose m : ZMod p)
            = ((-1 : ZMod p) ^ (m - k) * (-1 : ZMod p) ^ k) *
                ((3 : ZMod p) ^ (m - 3 * k) * (27 : ZMod p) ^ k) * c ^ k *
                (azMidCoeff k : ZMod p) * (m.choose (3 * k) : ZMod p) *
                ((m + k).choose m : ZMod p) := by
              linear_combination (-1 : ZMod p) ^ (m - k) * (3 : ZMod p) ^ (m - 3 * k) *
                (azMidCoeff k : ZMod p) * (m.choose (3 * k) : ZMod p) *
                ((m + k).choose m : ZMod p) * (-hc_inv)
          _ = (-3 : ZMod p) ^ m * (c ^ k * (azMidCoeff k : ZMod p) *
                (m.choose (3 * k) : ZMod p) * ((m + k).choose m : ZMod p)) := by
              rw [h1, h3p, show (-1 : ZMod p) ^ m * (3 : ZMod p) ^ m = (-3 : ZMod p) ^ m by
                rw [← mul_pow]; norm_num]
              ring
      · simp [term, Nat.choose_eq_zero_of_lt (not_le.mp h3k)]
    have hlhs_ext : ∑ k ∈ Finset.range (q * p + r + 1), term (q * p + r) k =
        ∑ k ∈ Finset.range ((q + 1) * p), term (q * p + r) k := by
      refine Finset.sum_subset (Finset.range_mono (by nlinarith)) fun k _ h ↦ ?_
      have hlt : q * p + r < 3 * k := by
        have := not_lt.mp (Finset.mem_range.not.mp h); omega
      simp [term, Nat.choose_eq_zero_of_lt hlt]
    have hrhs_ext : ∑ k₀ ∈ Finset.range (r + 1), term r k₀ =
        ∑ k₀ ∈ Finset.range p, term r k₀ := by
      refine Finset.sum_subset (Finset.range_mono hr) fun k₀ _ h ↦ ?_
      have hlt : r < 3 * k₀ := by
        have := not_lt.mp (Finset.mem_range.not.mp h); omega
      simp [term, Nat.choose_eq_zero_of_lt hlt]
    have hsum_eq : ∑ k ∈ Finset.range (q * p + r + 1), term (q * p + r) k =
        (∑ k₁ ∈ Finset.range (q + 1), term q k₁) * (∑ k₀ ∈ Finset.range (r + 1), term r k₀) := by
      rw [hlhs_ext, hrhs_ext, sum_range_mul_eq_sum_product, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun k₁ _ ↦ Finset.sum_congr rfl fun k₀ hk₀ ↦ ?_
      have hk₀_lt : k₀ < p := Finset.mem_range.mp hk₀
      have hmid : (azMidCoeff (k₁ * p + k₀) : ZMod p) =
          (azMidCoeff k₁ : ZMod p) * (azMidCoeff k₀ : ZMod p) := by
        simpa using azMidCoeff_isPLucas p k₁ k₀ hk₀_lt
      have hc_pow : c ^ (k₁ * p + k₀) = c ^ k₁ * c ^ k₀ := by
        rw [pow_add, mul_comm k₁ p, pow_mul, ZMod.pow_card]
      by_cases h3k₀ : 3 * k₀ < p
      · have hch1 : ((q * p + r).choose (3 * (k₁ * p + k₀)) : ZMod p) =
            (q.choose (3 * k₁) : ZMod p) * (r.choose (3 * k₀) : ZMod p) := by
          rw [show 3 * (k₁ * p + k₀) = (3 * k₁) * p + (3 * k₀) by ring,
            choose_mul_add_zmod q r (3 * k₁) (3 * k₀) hr h3k₀, mul_comm]
        have hch2 := add_choose_mul_add_zmod q r k₁ k₀ hr hk₀_lt
        simp only [term, hc_pow, hmid, hch1, hch2]; ring
      · have hz0 := azMidCoeff_zero_zmod_of_le_three_mul hk₀_lt (not_lt.mp h3k₀)
        simp [term, hmid, hz0]
    have hpow_m3 : (-3 : ZMod p) ^ (q * p + r) = (-3 : ZMod p) ^ q * (-3 : ZMod p) ^ r := by
      rw [pow_add, mul_comm q p, pow_mul, ZMod.pow_card]
    rw [haz (q * p + r), haz q, haz r, hpow_m3, hsum_eq]; ring

private theorem series_eq_trunc_mul_pow_of_isPLucasSeq {p : ℕ} [Fact p.Prime] {a : ℕ → ℤ}
    (ha : IsPLucasSeq p a) : PowerSeries.map (Int.castRingHom (ZMod p)) (PowerSeries.mk a) =
      ((PowerSeries.map (Int.castRingHom (ZMod p)) (PowerSeries.mk a)).trunc p : (ZMod p)⟦X⟧) *
        (PowerSeries.map (Int.castRingHom (ZMod p)) (PowerSeries.mk a)) ^ p := by
  rw [map_mk_eq_mk_zmod]; exact (isPLucasSeq_iff_series_eq_trunc_mul_pow p a).mp ha

/-- `franelSeries p = HPoly p * (franelSeries p)^p` in `(ZMod p)⟦X⟧`. -/
theorem franelSeries_eq_HPoly_mul_pow (p : ℕ) [Fact p.Prime] :
    franelSeries p = (HPoly p : (ZMod p)⟦X⟧) * franelSeries p ^ p := by
  simpa [franelSeries_def, franelSeriesZ_def, HPoly_def] using
    series_eq_trunc_mul_pow_of_isPLucasSeq (franelCoeff_isPLucas p)
/-- `aperySeries p = aperyPoly p * (aperySeries p)^p` in `(ZMod p)⟦X⟧`. -/
theorem aperySeries_eq_aperyPoly_mul_pow (p : ℕ) [Fact p.Prime] :
    aperySeries p = (aperyPoly p : (ZMod p)⟦X⟧) * aperySeries p ^ p := by
  simpa [aperySeries_def, aperySeriesZ_def, aperyPoly_def] using
    series_eq_trunc_mul_pow_of_isPLucasSeq (aperyCoeff_isPLucas p)
/-- `dombSeries p = dombPoly p * (dombSeries p)^p` in `(ZMod p)⟦X⟧`. -/
theorem dombSeries_eq_dombPoly_mul_pow (p : ℕ) [Fact p.Prime] :
    dombSeries p = (dombPoly p : (ZMod p)⟦X⟧) * dombSeries p ^ p := by
  simpa [dombSeries_def, dombSeriesZ_def, dombPoly_def] using
    series_eq_trunc_mul_pow_of_isPLucasSeq (dombCoeff_isPLucas p)
/-- `azSeries p = azPoly p * (azSeries p)^p` in `(ZMod p)⟦X⟧`. -/
theorem azSeries_eq_azPoly_mul_pow (p : ℕ) [Fact p.Prime] :
    azSeries p = (azPoly p : (ZMod p)⟦X⟧) * azSeries p ^ p := by
  simpa [azSeries_def, azSeriesZ_def, azPoly_def] using
    series_eq_trunc_mul_pow_of_isPLucasSeq (azCoeff_isPLucas p)
/-- `azMidSeries p = azMidPoly p * (azMidSeries p)^p` in `(ZMod p)⟦X⟧`. -/
theorem azMidSeries_eq_azMidPoly_mul_pow (p : ℕ) [Fact p.Prime] :
    azMidSeries p = (azMidPoly p : (ZMod p)⟦X⟧) * azMidSeries p ^ p := by
  simpa [azMidSeries_def, azMidSeriesZ_def, azMidPoly_def] using
    series_eq_trunc_mul_pow_of_isPLucasSeq (azMidCoeff_isPLucas p)
/-- `genAperySeries r s p = genAperyPoly r s p * (genAperySeries r s p)^p` for `1 ≤ r`. -/
theorem genAperySeries_eq_poly_mul_pow {r : ℕ} (hr : 1 ≤ r) (s p : ℕ) [Fact p.Prime] :
    genAperySeries r s p = (genAperyPoly r s p : (ZMod p)⟦X⟧) * genAperySeries r s p ^ p := by
  simpa [genAperySeries_def, genAperySeriesZ_def, genAperyPoly_def] using
    series_eq_trunc_mul_pow_of_isPLucasSeq (genAperyCoeff_isPLucas hr s p)

/-- Counterexample showing `genAperyCoeff 0 0 n = n + 1` is not `p`-Lucas for any prime `p`. -/
theorem not_genAperyCoeff_zero_zero_isPLucas (p : ℕ) [Fact p.Prime] :
    ¬ IsPLucasSeq p (fun n ↦ (genAperyCoeff 0 0 n : ℤ)) := by
  intro h
  have h1 := h 1 0 (Nat.Prime.pos Fact.out)
  have heval : ∀ n : ℕ, genAperyCoeff 0 0 n = n + 1 := fun n ↦ by simp [genAperyCoeff_def]
  dsimp only at h1; rw [one_mul, add_zero, heval p, heval 1, heval 0] at h1
  push_cast at h1; rw [ZMod.natCast_self, zero_add] at h1
  exact one_ne_zero (by linear_combination -h1 : (1 : ZMod p) = 0)

/-- Counterexample showing `genAperyCoeff 0 1` is not `3`-Lucas (`a_3(0, 1) = 35 ≡ 2 ≠ 0`). -/
theorem not_genAperyCoeff_zero_one_isPLucas_three :
    ¬ IsPLucasSeq 3 (fun n ↦ (genAperyCoeff 0 1 n : ℤ)) := by
  intro h
  have h1 := h 1 0 (by decide)
  have hval : genAperyCoeff 0 1 3 = 35 ∧ genAperyCoeff 0 1 1 = 3 ∧ genAperyCoeff 0 1 0 = 1 := by
    simp only [genAperyCoeff_def, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
    decide
  dsimp only at h1; rw [one_mul, add_zero, hval.1, hval.2.1, hval.2.2] at h1
  revert h1; decide

end PLucas

end Papers.arxiv_2510_23298

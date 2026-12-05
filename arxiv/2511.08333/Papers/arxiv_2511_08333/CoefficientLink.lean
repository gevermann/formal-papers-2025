module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gary Greaves, Huu An Phan, "Characteristic
   polynomials of $\{\pm 1\}$-matrices modulo a power of $2$", arXiv:2511.08333 (v1),
   https://arxiv.org/abs/2511.08333. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Set.Card
public import Papers.arxiv_2511_08333.Basic
public import Papers.arxiv_2511_08333.PowerSums

import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import TauCeti.LinearAlgebra.Matrix.Charpoly.Neg

/-!
# Coefficient Link Formula and Basic Coefficient Divisibility

Section 2 (`lem:ptoe`, `lem:coefficient_link_formula`, `lem:first3coeffs`, `lem:TcoeffRel`) of
`arXiv:2511.08333v1` under standard Lean axioms, together with `Set.ncard` bridges for
$\mathcal{C}_e(\mathsf{M}_n)$ and the $n = 1$ counterexample to `lem:ptoe` without $n \ge 2$.

## Main declarations

- `Papers.«arxiv-2511.08333».ncard_charpolyModSet_unitDiag`,
  `Papers.«arxiv-2511.08333».ncard_charpolyModSet_symm`,
  `Papers.«arxiv-2511.08333».ncard_charpolyModSet_skew`: cardinality bridges from `Set.ncard`
  to `Finset.card`.
- `Papers.«arxiv-2511.08333».polyTopCoeff_mul_X_pow`: invariance of $\mathsf{c}_k(p)$ under
  multiplication by $X^d$.
- `Papers.«arxiv-2511.08333».monic_polyTopCoeff_dvd_and_powerSum_congr`,
  `Papers.«arxiv-2511.08333».polyTopCoeff_congr_of_powerSum_zero`,
  `Papers.«arxiv-2511.08333».monic_polyTopCoeff_congr_of_intPolyPowerSum_dvd`,
  `Papers.«arxiv-2511.08333».lem_ptoe_counterexample_n_eq_one`: Newton power-sum to
  coefficient divisibility (`lem:ptoe`) and its $n = 1$ boundary counterexample.
- `Papers.«arxiv-2511.08333».polyTopCoeff_charpoly_allOnes_sub_two_smul`,
  `Papers.«arxiv-2511.08333».polyTopCoeff_charpoly_allOnes_sub_two_smul_rat`,
  `Papers.«arxiv-2511.08333».polyTopCoeff_charpoly_pmOneMatrixOfDigraph`,
  `Papers.«arxiv-2511.08333».polyTopCoeff_charpoly_pmOneMatrixOfGraph`: coefficient link
  formula (`lem:coefficient_link_formula`).
- `Papers.«arxiv-2511.08333».polyTopCoeff_charpoly_unitDiag_zero`,
  `Papers.«arxiv-2511.08333».polyTopCoeff_charpoly_unitDiag_one`,
  `Papers.«arxiv-2511.08333».two_pow_dvd_polyTopCoeff_charpoly_unitDiag`,
  `Papers.«arxiv-2511.08333».polyTopCoeff_charpoly_symm_two`,
  `Papers.«arxiv-2511.08333».polyTopCoeff_charpoly_skew_two`: initial coefficients of
  $\mathrm{Char}_M$ (`lem:first3coeffs`).
- `Papers.«arxiv-2511.08333».polyTopCoeff_charpoly_skew_odd`,
  `Papers.«arxiv-2511.08333».polyTopCoeff_charpoly_skew_odd_modEq`: skew-symmetric coefficient
  relations (`lem:TcoeffRel`, `\label{eqn:akeq}`, `\label{eqn:akeq2}`).

## Source correspondence

- `paper.tex` (`arXiv:2511.08333v1`):
  - `L223-255`: Lemma 2.1 (`\label{lem:ptoe}`, repaired to $n \ge 2$).
  - `L264-271`: Lemma 2.2 (`\label{lem:coefficient_link_formula}`).
  - `L275-293`: Lemma 2.3 (`\label{lem:first3coeffs}`).
  - `L297-322`: Lemma 2.4 (`\label{lem:TcoeffRel}`, `\label{eqn:akeq}`, `\label{eqn:akeq2}`).

## Formalization notes

See `## Formalization Notes` in `Papers/arxiv-2511.08333/README.md` for the $n = 1$ boundary
counterexample to Lemma 2.1 (`lem_ptoe_counterexample_n_eq_one`).
-/

public section

namespace Papers.arxiv_2511_08333

open Polynomial Matrix Finset BigOperators

/-! ### Cardinality bridges and polynomial shifting -/

/-- Cardinality bridge from `Set.ncard` to `Finset.card` for `charpolyModSet` on `U_n`. -/
theorem ncard_charpolyModSet_unitDiag (e n : ℕ) :
    (charpolyModSet e (unitDiagPmOneMatrices n)).ncard =
      (charpolyModFinset e (unitDiagPmOneFinset n)).card := by
  rw [← coe_unitDiagPmOneFinset, ← coe_charpolyModFinset, Set.ncard_coe_finset]

/-- Cardinality bridge from `Set.ncard` to `Finset.card` for `charpolyModSet` on `S_n`. -/
theorem ncard_charpolyModSet_symm (e n : ℕ) :
    (charpolyModSet e (symmUnitDiagPmOneMatrices n)).ncard =
      (charpolyModFinset e (symmUnitDiagPmOneFinset n)).card := by
  rw [← coe_symmUnitDiagPmOneFinset, ← coe_charpolyModFinset, Set.ncard_coe_finset]

/-- Cardinality bridge from `Set.ncard` to `Finset.card` for `charpolyModSet` on `T_n`. -/
theorem ncard_charpolyModSet_skew (e n : ℕ) :
    (charpolyModSet e (skewUnitDiagPmOneMatrices n)).ncard =
      (charpolyModFinset e (skewUnitDiagPmOneFinset n)).card := by
  rw [← coe_skewUnitDiagPmOneFinset, ← coe_charpolyModFinset, Set.ncard_coe_finset]

/-- Descending coefficients are invariant under multiplying a nonzero polynomial by $X^d$. -/
theorem polyTopCoeff_mul_X_pow {R : Type*} [Semiring R] [Nontrivial R]
    {p : R[X]} (hp : p ≠ 0) (d k : ℕ) :
    polyTopCoeff (p * X ^ d) k = polyTopCoeff p k := by
  have hdeg : (p * X ^ d).natDegree = p.natDegree + d := natDegree_mul_X_pow d hp
  by_cases hk : k ≤ p.natDegree
  · have hle : k ≤ (p * X ^ d).natDegree := by omega
    rw [polyTopCoeff_of_le hle, polyTopCoeff_of_le hk, hdeg]
    have hsub : p.natDegree + d - k = (p.natDegree - k) + d := by omega
    rw [hsub, coeff_mul_X_pow]
  · have hgt : p.natDegree < k := Nat.lt_of_not_ge hk
    rw [polyTopCoeff_of_gt hgt]
    by_cases hle : k ≤ p.natDegree + d
    · rw [polyTopCoeff_of_le (hdeg ▸ hle), hdeg, coeff_mul_X_pow']
      split_ifs with hd
      · have hlt : p.natDegree < p.natDegree + d - k - d := by omega
        exact coeff_eq_zero_of_natDegree_lt hlt
      · rfl
    · rw [polyTopCoeff_of_gt (by omega)]

/-! ### Lemma 2.1 (`\label{lem:ptoe}`): Newton power sums to descending coefficients -/

private lemma algebraMap_int_rat_injective : Function.Injective (algebraMap ℤ ℚ) :=
  Int.cast_injective

private lemma padicValNat_two_factorial_le (r : ℕ) : padicValNat 2 r.factorial ≤ r := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [Nat.padicValNat_def]; exact multiplicity_factorial_le 2 r

private lemma padicValNat_two_factorial_le_pred {k : ℕ} (hk : 1 ≤ k) :
    padicValNat 2 k.factorial ≤ k - 1 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hlt := multiplicity_factorial_lt_of_ne_zero (p := 2) (by omega : k ≠ 0)
  rw [Nat.padicValNat_def]; omega

private lemma padicValNat_two_factorial_mono {a b : ℕ} (hab : a ≤ b) :
    padicValNat 2 a.factorial ≤ padicValNat 2 b.factorial := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [Nat.padicValNat_def, Nat.padicValNat_def]
  exact (multiplicity_dvd_iff_le (Nat.factorial_ne_zero b)).mp
    (dvd_trans (pow_multiplicity_dvd 2 a.factorial) (Nat.factorial_dvd_factorial hab))

private lemma padicValNat_two_factorial_succ (k : ℕ) :
    padicValNat 2 (k + 1).factorial = padicValNat 2 k.factorial + padicValNat 2 (k + 1) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [Nat.factorial_succ, Nat.padicValNat_def, Nat.padicValNat_def, Nat.padicValNat_def,
    Nat.multiplicity_mul (Nat.succ_ne_zero k) (Nat.factorial_ne_zero k), Nat.succ_eq_add_one]
  omega

private lemma twoAdicValRat_intCast_ge_iff (z : ℤ) (e : ℕ) :
    ((e : ℤ) : WithTop ℤ) ≤ twoAdicValRat (z : ℚ) ↔ (2 : ℤ) ^ e ∣ z := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  by_cases hz : z = 0
  · subst hz; simp
  · rw [twoAdicValRat_of_ne_zero (Int.cast_ne_zero.mpr hz), WithTop.coe_le_coe,
      padicValRat.of_int, Int.ofNat_le]
    simpa [hz] using (padicValInt_dvd_iff (p := 2) e z).symm

private lemma twoAdicValRat_intCast_nonneg (z : ℤ) :
    (0 : WithTop ℤ) ≤ twoAdicValRat (z : ℚ) := by
  simpa using (twoAdicValRat_intCast_ge_iff z 0).mpr (one_dvd z)

private lemma twoAdicValRat_natCast_eq (k : ℕ) (hk : k ≠ 0) :
    twoAdicValRat (k : ℚ) = ((padicValNat 2 k : ℤ) : WithTop ℤ) := by
  rw [twoAdicValRat_of_ne_zero (Nat.cast_ne_zero.mpr hk), padicValRat.of_nat, Nat.padicValNat_def]

private lemma twoAdicValRat_sum_ge {ι : Type*} (s : Finset ι) (f : ι → ℚ) (b : WithTop ℤ)
    (hf : ∀ i ∈ s, b ≤ twoAdicValRat (f i)) :
    b ≤ twoAdicValRat (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [sum_insert ha]
    exact (le_min (hf a (mem_insert_self a s))
      (ih fun i hi ↦ hf i (mem_insert_of_mem hi))).trans (min_le_twoAdicValRat_add _ _)

private lemma twoAdicValRat_div_natCast {c : ℚ} {k : ℕ} {M : ℤ} (hk : k ≠ 0)
    (h : (M : WithTop ℤ) ≤ twoAdicValRat ((k : ℚ) * c)) :
    ((M - (padicValNat 2 k : ℤ) : ℤ) : WithTop ℤ) ≤ twoAdicValRat c := by
  rw [twoAdicValRat_mul, twoAdicValRat_natCast_eq k hk] at h
  by_cases hc : c = 0
  · subst hc; simp
  · rw [twoAdicValRat_of_ne_zero hc] at h ⊢
    rw [← WithTop.coe_add, WithTop.coe_le_coe] at h
    rw [WithTop.coe_le_coe]; omega

private lemma polyTopCoeff_map_int_rat (p : ℤ[X]) (k : ℕ) :
    polyTopCoeff (p.map (algebraMap ℤ ℚ)) k = ((polyTopCoeff p k : ℤ) : ℚ) :=
  polyTopCoeff_map_of_natDegree_eq (algebraMap ℤ ℚ) p
    (natDegree_map_eq_of_injective Int.cast_injective p) k

private lemma polyTopCoeff_zero_ne_zero {q : ℚ[X]} (hq : q ≠ 0) : polyTopCoeff q 0 ≠ 0 := by
  rw [polyTopCoeff_zero_right]; exact leadingCoeff_ne_zero.mpr hq

private lemma newton_clear_denom {q : ℚ[X]} (hq : q ≠ 0) {k : ℕ} (hk : 1 ≤ k) :
    polyTopCoeff q 0 * polyPowerSum q k =
      -((∑ i ∈ Icc 1 (k - 1), polyTopCoeff q i * polyPowerSum q (k - i)) +
        (k : ℚ) * polyTopCoeff q k) := by
  have hc0 := polyTopCoeff_zero_ne_zero hq
  rw [polyPowerSum_newton hq hk, show polyTopCoeff q 0 * (-(1 / polyTopCoeff q 0) *
    ((∑ i ∈ Icc 1 (k - 1), polyTopCoeff q i * polyPowerSum q (k - i)) +
      (k : ℚ) * polyTopCoeff q k)) =
    -(polyTopCoeff q 0 * (1 / polyTopCoeff q 0)) *
      ((∑ i ∈ Icc 1 (k - 1), polyTopCoeff q i * polyPowerSum q (k - i)) +
        (k : ℚ) * polyTopCoeff q k) by ring, mul_one_div_cancel hc0]; ring

private lemma twoAdicValRat_polyTopCoeff_div_zero_ge (p : ℤ[X]) (hp : p ≠ 0) {m n : ℕ}
    (hmn : n < m)
    (hpow : ∀ k ∈ Icc 1 (n - 1),
      RatModTwoPow (polyPowerSum (p.map (algebraMap ℤ ℚ)) k) 0 m) :
    ∀ k ∈ Icc 1 (n - 1),
      ((m - (padicValNat 2 k.factorial : ℤ) : ℤ) : WithTop ℤ) ≤
        twoAdicValRat (polyTopCoeff (p.map (algebraMap ℤ ℚ)) k /
          polyTopCoeff (p.map (algebraMap ℤ ℚ)) 0) := by
  set q : ℚ[X] := p.map (algebraMap ℤ ℚ)
  have hq0 : q ≠ 0 := (Polynomial.map_ne_zero_iff Int.cast_injective).mpr hp
  have hc0 := polyTopCoeff_zero_ne_zero hq0
  intro k hk
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rw [mem_Icc] at hk; have hk0 : k ≠ 0 := by omega
    have hqpk : (m : WithTop ℤ) ≤ twoAdicValRat (polyPowerSum q k) := by
      simpa [ratModTwoPow_def] using hpow k (mem_Icc.mpr hk)
    have hdiv_sum :
        ∑ i ∈ Icc 1 (k - 1), (polyTopCoeff q i / polyTopCoeff q 0) * polyPowerSum q (k - i) =
          (∑ i ∈ Icc 1 (k - 1),
            polyTopCoeff q i * polyPowerSum q (k - i)) / polyTopCoeff q 0 := by
      rw [div_eq_mul_inv, Finset.sum_mul]; exact sum_congr rfl fun i _ ↦ by ring
    have hmul : (k : ℚ) * (polyTopCoeff q k / polyTopCoeff q 0) =
        -(polyPowerSum q k + ∑ i ∈ Icc 1 (k - 1),
          (polyTopCoeff q i / polyTopCoeff q 0) * polyPowerSum q (k - i)) := by
      rw [hdiv_sum]; field_simp [hc0]; linear_combination newton_clear_denom hq0 hk.1
    have hsum_ge : ((m : ℤ) : WithTop ℤ) ≤ twoAdicValRat (∑ i ∈ Icc 1 (k - 1),
        (polyTopCoeff q i / polyTopCoeff q 0) * polyPowerSum q (k - i)) := by
      refine twoAdicValRat_sum_ge _ _ _ fun i hi ↦ ?_; rw [mem_Icc] at hi
      have hc_i := ih i (by omega) (mem_Icc.mpr ⟨hi.1, by omega⟩)
      have hp_ki : (m : WithTop ℤ) ≤ twoAdicValRat (polyPowerSum q (k - i)) := by
        simpa [ratModTwoPow_def] using hpow (k - i) (mem_Icc.mpr ⟨by omega, by omega⟩)
      have hfac_le : padicValNat 2 i.factorial ≤ m :=
        (padicValNat_two_factorial_le_pred hi.1).trans (by omega)
      have hc_nonneg : (0 : WithTop ℤ) ≤ twoAdicValRat (polyTopCoeff q i / polyTopCoeff q 0) :=
        (WithTop.coe_le_coe.mpr (by omega)).trans hc_i
      rw [twoAdicValRat_mul]; simpa using add_le_add hc_nonneg hp_ki
    have hrhs : (m : WithTop ℤ) ≤ twoAdicValRat (-(polyPowerSum q k + ∑ i ∈ Icc 1 (k - 1),
        (polyTopCoeff q i / polyTopCoeff q 0) * polyPowerSum q (k - i))) := by
      rw [twoAdicValRat_neg]; exact (le_min hqpk hsum_ge).trans (min_le_twoAdicValRat_add _ _)
    rw [← hmul] at hrhs
    have hdiv := twoAdicValRat_div_natCast hk0 hrhs
    have hmon := padicValNat_two_factorial_mono (by omega : k - 1 ≤ k)
    have hfac_eq :
        padicValNat 2 k.factorial = padicValNat 2 (k - 1).factorial + padicValNat 2 k := by
      have hkk : k = (k - 1) + 1 := by omega
      conv_lhs => rw [hkk]
      rw [padicValNat_two_factorial_succ (k - 1), ← hkk]
    exact (WithTop.coe_le_coe.mpr (by omega :
      (m : ℤ) - padicValNat 2 k.factorial ≤ m - padicValNat 2 k)).trans hdiv

private lemma two_pow_dvd_polyTopCoeff_prefix (p : ℤ[X]) {m n : ℕ} (hmn : n < m)
    (hpow : ∀ k ∈ Icc 1 (n - 1),
      RatModTwoPow (polyPowerSum (p.map (algebraMap ℤ ℚ)) k) 0 m) :
    ∀ k ∈ Icc 1 (n - 1), (2 : ℤ) ^ (m - padicValNat 2 k.factorial) ∣ polyTopCoeff p k := by
  by_cases hp : p = 0
  · subst hp; intro k _; simp
  · intro k hk
    have hdiv := twoAdicValRat_polyTopCoeff_div_zero_ge p hp hmn hpow k hk
    set q : ℚ[X] := p.map (algebraMap ℤ ℚ)
    have hc0 := polyTopCoeff_zero_ne_zero
      ((Polynomial.map_ne_zero_iff algebraMap_int_rat_injective).mpr hp)
    have hc0_nonneg : (0 : WithTop ℤ) ≤ twoAdicValRat (polyTopCoeff q 0) := by
      rw [polyTopCoeff_map_int_rat]; exact twoAdicValRat_intCast_nonneg _
    have hle : ((m - (padicValNat 2 k.factorial : ℤ) : ℤ) : WithTop ℤ) ≤
        twoAdicValRat ((polyTopCoeff p k : ℤ) : ℚ) := by
      rw [← polyTopCoeff_map_int_rat p k, ← show polyTopCoeff q 0 * (polyTopCoeff q k /
          polyTopCoeff q 0) = polyTopCoeff q k by rw [← mul_div_assoc, mul_div_cancel_left₀ _ hc0],
        twoAdicValRat_mul]
      simpa using add_le_add hc0_nonneg hdiv
    rw [mem_Icc] at hk
    have hfac_le : padicValNat 2 k.factorial ≤ m :=
      (padicValNat_two_factorial_le_pred hk.1).trans (by omega)
    exact (twoAdicValRat_intCast_ge_iff (polyTopCoeff p k) (m - padicValNat 2 k.factorial)).mp
      (le_trans (WithTop.coe_le_coe.mpr (by omega)) hle)

private lemma powerSum_n_ratModTwoPow (p : ℤ[X]) {m n : ℕ} (hn : 1 ≤ n) (hmn : n < m)
    (hpow : ∀ k ∈ Icc 1 (n - 1),
      RatModTwoPow (polyPowerSum (p.map (algebraMap ℤ ℚ)) k) 0 m) :
    RatModTwoPow (((polyTopCoeff p 0 : ℤ) : ℚ) * polyPowerSum (p.map (algebraMap ℤ ℚ)) n)
      (-(n : ℚ) * ((polyTopCoeff p n : ℤ) : ℚ)) (m - padicValNat 2 (n - 1).factorial) := by
  by_cases hp : p = 0
  · subst hp; simp
  · set q : ℚ[X] := p.map (algebraMap ℤ ℚ)
    have hq0 : q ≠ 0 := (Polynomial.map_ne_zero_iff Int.cast_injective).mpr hp
    have hdiff : ((polyTopCoeff p 0 : ℤ) : ℚ) * polyPowerSum q n -
        (-(n : ℚ) * ((polyTopCoeff p n : ℤ) : ℚ)) =
        -(∑ i ∈ Icc 1 (n - 1), ((polyTopCoeff p i : ℤ) : ℚ) * polyPowerSum q (n - i)) := by
      rw [← polyTopCoeff_map_int_rat p 0, ← polyTopCoeff_map_int_rat p n,
        show ∑ i ∈ Icc 1 (n - 1), ((polyTopCoeff p i : ℤ) : ℚ) * polyPowerSum q (n - i) =
          ∑ i ∈ Icc 1 (n - 1), polyTopCoeff q i * polyPowerSum q (n - i) from
          sum_congr rfl fun i _ ↦ by rw [polyTopCoeff_map_int_rat]]
      linear_combination newton_clear_denom hq0 hn
    rw [ratModTwoPow_def, hdiff, twoAdicValRat_neg]
    refine twoAdicValRat_sum_ge _ _ _ fun i hi ↦ ?_; rw [mem_Icc] at hi
    have hpni : (m : WithTop ℤ) ≤ twoAdicValRat (polyPowerSum q (n - i)) := by
      simpa [ratModTwoPow_def] using hpow (n - i) (mem_Icc.mpr ⟨by omega, by omega⟩)
    have hfac_n : padicValNat 2 (n - 1).factorial ≤ m :=
      (padicValNat_two_factorial_le (n - 1)).trans (by omega)
    rw [twoAdicValRat_mul]; simpa using add_le_add (twoAdicValRat_intCast_nonneg _)
      ((WithTop.coe_le_coe.mpr (by omega :
        (m : ℤ) - padicValNat 2 (n - 1).factorial ≤ m)).trans hpni)

/-- First half of Lemma 2.1 (`\label{lem:ptoe}`) for monic integer polynomials `p`, requiring
only `2 ^ m ∣ intPolyPowerSum p k` for `1 ≤ k ≤ n - 1`. -/
theorem monic_polyTopCoeff_dvd_and_powerSum_congr {p : ℤ[X]} (hp : p.Monic) {m n : ℕ}
    (hn : 1 ≤ n) (hmn : n < m)
    (hpow : ∀ k ∈ Icc 1 (n - 1), (2 : ℤ) ^ m ∣ intPolyPowerSum p k) :
    (∀ k ∈ Icc 1 (n - 1), (2 : ℤ) ^ (m - padicValNat 2 k.factorial) ∣ polyTopCoeff p k) ∧
      intPolyPowerSum p n ≡ -(n : ℤ) * polyTopCoeff p n
        [ZMOD (2 : ℤ) ^ (m - padicValNat 2 (n - 1).factorial)] := by
  have hpowQ : ∀ k ∈ Icc 1 (n - 1),
      RatModTwoPow (polyPowerSum (p.map (algebraMap ℤ ℚ)) k) 0 m := fun k hk ↦ by
    rw [ratModTwoPow_def, sub_zero, ← cast_intPolyPowerSum_monic hp k]
    exact (twoAdicValRat_intCast_ge_iff (intPolyPowerSum p k) m).mpr (hpow k hk)
  refine ⟨two_pow_dvd_polyTopCoeff_prefix p hmn hpowQ, ?_⟩
  have hr := powerSum_n_ratModTwoPow p hn hmn hpowQ
  rw [polyTopCoeff_monic_zero hp, Int.cast_one, one_mul, ← cast_intPolyPowerSum_monic hp n,
    ratModTwoPow_def, show (intPolyPowerSum p n : ℚ) - -(n : ℚ) * ((polyTopCoeff p n : ℤ) : ℚ) =
      ((intPolyPowerSum p n - -(n : ℤ) * polyTopCoeff p n : ℤ) : ℚ) by push_cast; ring] at hr
  have hfac_le : padicValNat 2 (n - 1).factorial ≤ m :=
    (padicValNat_two_factorial_le (n - 1)).trans (by omega)
  exact (Int.modEq_iff_dvd.mpr ((twoAdicValRat_intCast_ge_iff _ _).mp
    (le_trans (WithTop.coe_le_coe.mpr (by omega)) hr))).symm

/-- Repaired Lemma 2.1 (`\label{lem:ptoe}`, `paper.tex:223-255`) for arbitrary `p : ℤ[X]` under
the necessary assumption `2 ≤ n` (see `lem_ptoe_counterexample_n_eq_one` for `n = 1`). -/
theorem polyTopCoeff_congr_of_powerSum_zero (p : ℤ[X]) {m n : ℕ} (hn : 2 ≤ n) (hmn : n < m)
    (hp : ∀ k ∈ Icc 1 (n - 1) ∪ ({n + 1} : Finset ℕ),
      RatModTwoPow (polyPowerSum (p.map (algebraMap ℤ ℚ)) k) 0 m) :
    RatModTwoPow (((polyTopCoeff p 0 : ℤ) : ℚ) * polyPowerSum (p.map (algebraMap ℤ ℚ)) n)
        (-(n : ℚ) * ((polyTopCoeff p n : ℤ) : ℚ)) (m - padicValNat 2 (n - 1).factorial) ∧
      ∀ k ∈ Icc 1 (n - 1) ∪ ({n + 1} : Finset ℕ),
        (2 : ℤ) ^ (m - padicValNat 2 k.factorial) ∣ polyTopCoeff p k := by
  have hpre : ∀ k ∈ Icc 1 (n - 1),
      RatModTwoPow (polyPowerSum (p.map (algebraMap ℤ ℚ)) k) 0 m :=
    fun k hk ↦ hp k (mem_union_left _ hk)
  refine ⟨powerSum_n_ratModTwoPow p (by omega) hmn hpre, fun k hk ↦ ?_⟩
  rcases mem_union.mp hk with hkpre | hkn1
  · exact two_pow_dvd_polyTopCoeff_prefix p hmn hpre k hkpre
  · rw [mem_singleton] at hkn1; subst hkn1
    by_cases hp0 : p = 0
    · subst hp0; simp
    · set q : ℚ[X] := p.map (algebraMap ℤ ℚ)
      have hq0 : q ≠ 0 := (Polynomial.map_ne_zero_iff Int.cast_injective).mpr hp0
      have hc0pn_nonneg :
          (0 : WithTop ℤ) ≤ twoAdicValRat (((polyTopCoeff p 0 : ℤ) : ℚ) * polyPowerSum q n) := by
        have hr := powerSum_n_ratModTwoPow p (by omega) hmn hpre
        rw [ratModTwoPow_def] at hr
        have hfac_n : padicValNat 2 (n - 1).factorial ≤ m :=
          (padicValNat_two_factorial_le (n - 1)).trans (by omega)
        have hterm_nonneg :
            (0 : WithTop ℤ) ≤ twoAdicValRat (-(n : ℚ) * ((polyTopCoeff p n : ℤ) : ℚ)) := by
          rw [neg_mul, twoAdicValRat_neg, ← Int.cast_natCast n, ← Int.cast_mul]
          exact twoAdicValRat_intCast_nonneg _
        have hq_eq : ((polyTopCoeff p 0 : ℤ) : ℚ) * polyPowerSum q n =
            ((polyTopCoeff p 0 : ℤ) : ℚ) * polyPowerSum (p.map (algebraMap ℤ ℚ)) n := rfl
        rw [hq_eq]; simpa [sub_add_cancel] using (le_min
          (le_trans (WithTop.coe_le_coe.mpr (by omega)) hr) hterm_nonneg).trans
          (min_le_twoAdicValRat_add _ _)
      have hc1_eq :
          ((polyTopCoeff p 1 : ℤ) : ℚ) = -((polyTopCoeff p 0 : ℤ) : ℚ) * polyPowerSum q 1 := by
        have hnew1 := newton_clear_denom hq0 (le_refl 1)
        rw [show Icc 1 (1 - 1) = ∅ by simp, sum_empty, zero_add, Nat.cast_one, one_mul] at hnew1
        rw [← polyTopCoeff_map_int_rat p 0, ← polyTopCoeff_map_int_rat p 1]
        linear_combination hnew1
      have hp1 : (m : WithTop ℤ) ≤ twoAdicValRat (polyPowerSum q 1) := by
        simpa [ratModTwoPow_def] using hpre 1 (mem_Icc.mpr ⟨le_refl 1, by omega⟩)
      have hc1pn :
          (m : WithTop ℤ) ≤ twoAdicValRat (((polyTopCoeff p 1 : ℤ) : ℚ) * polyPowerSum q n) := by
        rw [hc1_eq, show -((polyTopCoeff p 0 : ℤ) : ℚ) * polyPowerSum q 1 * polyPowerSum q n =
            -(polyPowerSum q 1 * (((polyTopCoeff p 0 : ℤ) : ℚ) * polyPowerSum q n)) by ring,
          twoAdicValRat_neg, twoAdicValRat_mul]
        simpa using add_le_add hp1 hc0pn_nonneg
      have hn1_mul :
          ((n + 1 : ℕ) : ℚ) * ((polyTopCoeff p (n + 1) : ℤ) : ℚ) =
            -(((polyTopCoeff p 0 : ℤ) : ℚ) * polyPowerSum q (n + 1) +
              ((polyTopCoeff p 1 : ℤ) : ℚ) * polyPowerSum q n +
              ∑ i ∈ Icc 2 n, ((polyTopCoeff p i : ℤ) : ℚ) * polyPowerSum q (n + 1 - i)) := by
        have hnew_succ := newton_clear_denom hq0 (by omega : 1 ≤ n + 1)
        have hsplit : ∑ i ∈ Icc 1 n, polyTopCoeff q i * polyPowerSum q (n + 1 - i) =
            polyTopCoeff q 1 * polyPowerSum q n +
              ∑ i ∈ Icc 2 n, polyTopCoeff q i * polyPowerSum q (n + 1 - i) := by
          rw [show Icc 1 n = insert 1 (Icc 2 n) by ext i; simp only [mem_Icc, mem_insert]; omega,
            sum_insert (by simp), show n + 1 - 1 = n by omega]
        rw [show (n + 1 : ℕ) - 1 = n by omega, hsplit] at hnew_succ
        rw [← polyTopCoeff_map_int_rat p 0, ← polyTopCoeff_map_int_rat p 1,
          ← polyTopCoeff_map_int_rat p (n + 1),
          show ∑ i ∈ Icc 2 n, ((polyTopCoeff p i : ℤ) : ℚ) * polyPowerSum q (n + 1 - i) =
            ∑ i ∈ Icc 2 n, polyTopCoeff q i * polyPowerSum q (n + 1 - i) from
            sum_congr rfl fun i _ ↦ by rw [polyTopCoeff_map_int_rat]]
        linear_combination hnew_succ
      have hpn1 : (m : WithTop ℤ) ≤ twoAdicValRat (polyPowerSum q (n + 1)) := by
        simpa [ratModTwoPow_def] using hp (n + 1) (mem_union_right _ (mem_singleton.mpr rfl))
      have hc0pn1 : (m : WithTop ℤ) ≤
          twoAdicValRat (((polyTopCoeff p 0 : ℤ) : ℚ) * polyPowerSum q (n + 1)) := by
        rw [twoAdicValRat_mul]; simpa using add_le_add (twoAdicValRat_intCast_nonneg _) hpn1
      have htail : (m : WithTop ℤ) ≤ twoAdicValRat (∑ i ∈ Icc 2 n,
          ((polyTopCoeff p i : ℤ) : ℚ) * polyPowerSum q (n + 1 - i)) := by
        refine twoAdicValRat_sum_ge _ _ _ fun i hi ↦ ?_; rw [mem_Icc] at hi
        have hki : (m : WithTop ℤ) ≤ twoAdicValRat (polyPowerSum q (n + 1 - i)) := by
          simpa [ratModTwoPow_def] using hpre (n + 1 - i) (mem_Icc.mpr ⟨by omega, by omega⟩)
        rw [twoAdicValRat_mul]; simpa using add_le_add (twoAdicValRat_intCast_nonneg _) hki
      have hrhs : (m : WithTop ℤ) ≤
          twoAdicValRat (((n + 1 : ℕ) : ℚ) * ((polyTopCoeff p (n + 1) : ℤ) : ℚ)) := by
        rw [hn1_mul, twoAdicValRat_neg]
        exact (le_min (le_min hc0pn1 hc1pn) htail).trans
          ((min_le_min (min_le_twoAdicValRat_add _ _) le_rfl).trans (min_le_twoAdicValRat_add _ _))
      have hdiv := twoAdicValRat_div_natCast (Nat.succ_ne_zero n) hrhs
      have hfac_mono : padicValNat 2 (n + 1) ≤ padicValNat 2 (n + 1).factorial := by
        rw [padicValNat_two_factorial_succ]; omega
      have hfac_le : padicValNat 2 (n + 1).factorial ≤ m :=
        (padicValNat_two_factorial_le_pred (by omega : 1 ≤ n + 1)).trans (by omega)
      exact (twoAdicValRat_intCast_ge_iff (polyTopCoeff p (n + 1))
        (m - padicValNat 2 (n + 1).factorial)).mp
        (le_trans (WithTop.coe_le_coe.mpr (by rw [Nat.succ_eq_add_one]; omega)) hdiv)

/-- Monic integer wrapper for Lemma 2.1 (`\label{lem:ptoe}`, `2 ≤ n < m`). -/
theorem monic_polyTopCoeff_congr_of_intPolyPowerSum_dvd {p : ℤ[X]} (hp : p.Monic) {m n : ℕ}
    (hn : 2 ≤ n) (hmn : n < m)
    (hpow : ∀ k ∈ Icc 1 (n - 1) ∪ ({n + 1} : Finset ℕ), (2 : ℤ) ^ m ∣ intPolyPowerSum p k) :
    intPolyPowerSum p n ≡ -(n : ℤ) * polyTopCoeff p n
        [ZMOD (2 : ℤ) ^ (m - padicValNat 2 (n - 1).factorial)] ∧
      ∀ k ∈ Icc 1 (n - 1) ∪ ({n + 1} : Finset ℕ),
        (2 : ℤ) ^ (m - padicValNat 2 k.factorial) ∣ polyTopCoeff p k := by
  have h1 := monic_polyTopCoeff_dvd_and_powerSum_congr hp (by omega : 1 ≤ n) hmn
    fun k hk ↦ hpow k (mem_union_left _ hk)
  have hpowQ : ∀ k ∈ Icc 1 (n - 1) ∪ ({n + 1} : Finset ℕ),
      RatModTwoPow (polyPowerSum (p.map (algebraMap ℤ ℚ)) k) 0 m := fun k hk ↦ by
    rw [ratModTwoPow_def, sub_zero, ← cast_intPolyPowerSum_monic hp k]
    exact (twoAdicValRat_intCast_ge_iff (intPolyPowerSum p k) m).mpr (hpow k hk)
  exact ⟨h1.2, (polyTopCoeff_congr_of_powerSum_zero p hn hmn hpowQ).2⟩

/-- Counterexample showing that Lemma 2.1 (`\label{lem:ptoe}`) fails at `n = 1` without `2 ≤ n`.
For `p = X^2 + 2*X + 2`, `m = 3`, `n = 1`: `Icc 1 (1 - 1) ∪ {2} = {2}`, `8 ∣ p_2(p) = 0`, yet
`2^(3 - ν_2(2!)) = 4 ∤ c_2(p) = 2`. -/
theorem lem_ptoe_counterexample_n_eq_one :
    let p : ℤ[X] := X ^ 2 + C 2 * X + C 2
    p.Monic ∧ (1 : ℕ) < 3 ∧
      (∀ k ∈ Icc 1 (1 - 1) ∪ ({1 + 1} : Finset ℕ), (2 : ℤ) ^ 3 ∣ intPolyPowerSum p k) ∧
      ¬ ((2 : ℤ) ^ (3 - padicValNat 2 (1 + 1).factorial) ∣ polyTopCoeff p (1 + 1)) := by
  intro p
  have hp_deg : p.natDegree = 2 := by dsimp [p]; compute_degree!
  have hp_mon : p.Monic := by dsimp [p]; monicity!
  have hc1 : polyTopCoeff p 1 = 2 := by
    rw [polyTopCoeff_of_le (by omega : 1 ≤ p.natDegree), hp_deg]; dsimp [p]; simp
  have hc2 : polyTopCoeff p 2 = 2 := by
    rw [polyTopCoeff_of_le (by omega : 2 ≤ p.natDegree), hp_deg]; dsimp [p]; simp
  have hp1 : intPolyPowerSum p 1 = -2 := by
    rw [intPolyPowerSum_monic_newton hp_mon (le_refl 1)]; simp [hc1]
  have hp2 : intPolyPowerSum p 2 = 0 := by
    rw [intPolyPowerSum_monic_newton hp_mon (by omega : 1 ≤ 2),
      show Icc 1 (2 - 1) = {1} by decide, sum_singleton, hc1, hp1, hc2]
    norm_num
  have hval : padicValNat 2 (1 + 1).factorial = 1 := by
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    rw [show (1 + 1 : ℕ).factorial = 2 by decide, Nat.padicValNat_def,
      Nat.multiplicity_self (by norm_num)]
  refine ⟨hp_mon, by decide, fun k hk ↦ ?_, ?_⟩
  · have hmem : k = 2 := by simp only [mem_union, mem_Icc, mem_singleton] at hk; omega
    subst hmem; rw [hp2]; exact dvd_zero _
  · rw [hval, hc2]; norm_num

/-! ### Lemma 2.2 (`\label{lem:coefficient_link_formula}`): Matrix determinant & charpoly link -/

private lemma det_sub_allOnes {R V : Type*} [CommRing R] [Fintype V] [DecidableEq V]
    (B : Matrix V V R) :
    (B - Matrix.of fun _ _ ↦ (1 : R)).det = B.det - ∑ u : V, ∑ v : V, B.adjugate u v := by
  let Jneg : Matrix V V R := Matrix.of fun _ _ ↦ (-1 : R)
  let f : Finset V → R := fun s ↦ (Matrix.of (s.piecewise Jneg B)).det
  have hsplit : B - Matrix.of (fun _ _ ↦ (1 : R)) = Jneg + B := by
    ext i j; simp [Jneg, sub_eq_add_neg, add_comm]
  have hsum : (B - Matrix.of fun _ _ ↦ (1 : R)).det = ∑ s : Finset V, f s := by
    rw [hsplit]; exact Matrix.detRowAlternating.map_add_univ Jneg B
  have hzero : ∀ s ∈ (Finset.univ : Finset (Finset V)),
      s ∉ insert (∅ : Finset V) ((Finset.univ : Finset V).image fun i ↦ ({i} : Finset V)) →
      f s = 0 := by
    intro s _ hs
    have hne : s ≠ ∅ := fun h ↦ hs (h ▸ mem_insert_self _ _)
    have hcard_ne : s.card ≠ 1 := fun h1 ↦ by
      rcases Finset.card_eq_one.mp h1 with ⟨i, rfl⟩
      exact hs (mem_insert_of_mem (mem_image.mpr ⟨i, mem_univ i, rfl⟩))
    have hpos : 0 < s.card := (Finset.nonempty_iff_ne_empty.mpr hne).card_pos
    rcases Finset.one_lt_card.mp (by omega : 1 < s.card) with ⟨u, hu, v, hv, huv⟩
    refine Matrix.det_zero_of_row_eq huv (funext fun c ↦ ?_)
    change s.piecewise (Jneg : V → V → R) B u c = s.piecewise (Jneg : V → V → R) B v c
    rw [Finset.piecewise_eq_of_mem s (Jneg : V → V → R) B hu,
      Finset.piecewise_eq_of_mem s (Jneg : V → V → R) B hv]; simp [Jneg]
  have hsing : ∀ i : V, f {i} = -∑ j : V, B.adjugate j i := fun i ↦ by
    have hrow : Matrix.of (({i} : Finset V).piecewise (Jneg : V → V → R) B) =
        B.updateRow i (fun _ ↦ (-1 : R)) := by
      ext r c; by_cases hri : r = i
      · subst hri; rw [Matrix.of_apply, Finset.piecewise_eq_of_mem _ (Jneg : V → V → R) B
          (mem_singleton_self r), Matrix.updateRow_self]; rfl
      · rw [Matrix.of_apply, Finset.piecewise_eq_of_notMem _ (Jneg : V → V → R) B
          (by simp [hri]), Matrix.updateRow_ne hri]
    change (Matrix.of (({i} : Finset V).piecewise (Jneg : V → V → R) B)).det = _
    rw [hrow, ← Matrix.cramer_transpose_apply, Matrix.cramer_eq_adjugate_mulVec, mulVec,
      dotProduct, ← Matrix.adjugate_transpose]; simp
  have hf0 : f ∅ = B.det :=
    congrArg Matrix.det (Matrix.ext fun i j ↦ by simp [Finset.piecewise])
  rw [hsum, (Finset.sum_subset (subset_univ _) hzero).symm, sum_insert (by simp),
    sum_image (fun i _ j _ hij ↦ Finset.singleton_injective hij), hf0,
    sum_congr rfl fun i _ ↦ hsing i, sum_neg_distrib, Finset.sum_comm, sub_eq_add_neg]

private noncomputable def charmatrixAdjugateTerm {V : Type*} [Fintype V] [DecidableEq V]
    (A : Matrix V V ℤ) (k : ℕ) : Matrix V V ℤ :=
  ∑ j ∈ range (k + 1), polyTopCoeff A.charpoly j • A ^ (k - j)

private lemma charmatrixAdjugateTerm_zero {V : Type*} [Fintype V] [DecidableEq V]
    (A : Matrix V V ℤ) : charmatrixAdjugateTerm A 0 = 1 := by
  simp [charmatrixAdjugateTerm, polyTopCoeff_monic_zero (Matrix.charpoly_monic A)]

private lemma charmatrixAdjugateTerm_succ {V : Type*} [Fintype V] [DecidableEq V]
    (A : Matrix V V ℤ) (k : ℕ) :
    charmatrixAdjugateTerm A (k + 1) =
      A * charmatrixAdjugateTerm A k + polyTopCoeff A.charpoly (k + 1) • (1 : Matrix V V ℤ) := by
  rw [charmatrixAdjugateTerm, sum_range_succ _ (k + 1), Nat.sub_self, pow_zero]
  congr 1; rw [charmatrixAdjugateTerm, Matrix.mul_sum]
  refine sum_congr rfl fun j hj ↦ ?_; rw [mem_range] at hj
  rw [Matrix.mul_smul, show k + 1 - j = (k - j) + 1 by omega, pow_succ']

private lemma charmatrixAdjugateTerm_card {V : Type*} [Fintype V] [DecidableEq V]
    (A : Matrix V V ℤ) : charmatrixAdjugateTerm A (Fintype.card V) = 0 := by
  set n := Fintype.card V
  have hdeg : A.charpoly.natDegree = n := Matrix.charpoly_natDegree_eq_dim A
  have hch := Matrix.aeval_self_charpoly A; rw [aeval_eq_sum_range, hdeg] at hch
  rw [charmatrixAdjugateTerm, ← Finset.sum_range_reflect]; convert hch using 2 with j hj
  rw [mem_range] at hj; have hle : n - j ≤ A.charpoly.natDegree := by rw [hdeg]; omega
  rw [show n + 1 - 1 - j = n - j by omega, polyTopCoeff_of_le hle, hdeg,
    show n - (n - j) = j by omega, Algebra.smul_def]

private lemma charmatrixAdjugateTerm_eq_zero_of_le {V : Type*} [Fintype V] [DecidableEq V]
    (A : Matrix V V ℤ) {k : ℕ} (hk : Fintype.card V ≤ k) :
    charmatrixAdjugateTerm A k = 0 := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hk
  induction r with
  | zero => simpa using charmatrixAdjugateTerm_card A
  | succ r ih =>
    rw [← add_assoc, charmatrixAdjugateTerm_succ, ih (by omega), Matrix.mul_zero, zero_add,
      polyTopCoeff_of_gt (by rw [Matrix.charpoly_natDegree_eq_dim A]; omega), zero_smul]

private lemma sum_charmatrixAdjugateTerm {V : Type*} [Fintype V] [DecidableEq V]
    (A : Matrix V V ℤ) (k : ℕ) :
    ∑ u : V, ∑ v : V, charmatrixAdjugateTerm A k u v =
      ∑ i ∈ Icc 1 (k + 1), polyTopCoeff A.charpoly (k + 1 - i) * walkSum A (i - 1) := by
  have hterm : (∑ u : V, ∑ v : V, charmatrixAdjugateTerm A k u v) =
      ∑ y ∈ range (k + 1), polyTopCoeff A.charpoly y * walkSum A (k - y) := by
    simp only [charmatrixAdjugateTerm, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    rw [sum_congr rfl fun u _ ↦ Finset.sum_comm, Finset.sum_comm]
    refine sum_congr rfl fun y _ ↦ ?_; rw [walkSum_eq_sum, Finset.mul_sum]
    exact sum_congr rfl fun u _ ↦ (Finset.mul_sum _ _ _).symm
  rw [hterm]; refine sum_bij (fun y _ ↦ k + 1 - y)
    (fun y hy ↦ by rw [mem_range] at hy; exact mem_Icc.mpr ⟨by omega, by omega⟩)
    (fun y₁ hy₁ y₂ hy₂ heq ↦ by rw [mem_range] at hy₁ hy₂; omega)
    (fun i hi ↦ by rw [mem_Icc] at hi; exact ⟨k + 1 - i, mem_range.mpr (by omega), by omega⟩)
    (fun y hy ↦ by
      rw [mem_range] at hy
      rw [show k + 1 - (k + 1 - y) = y by omega, show k + 1 - y - 1 = k - y by omega])

private lemma charmatrix_adjugate_eq {V : Type*} [Fintype V] [DecidableEq V]
    (A : Matrix V V ℤ) :
    (Matrix.charmatrix A).adjugate =
      ∑ k ∈ range (Fintype.card V),
        (X ^ (Fintype.card V - 1 - k) : ℤ[X]) •
          (charmatrixAdjugateTerm A k).map (C : ℤ →+* ℤ[X]) := by
  set n := Fintype.card V; set C_A : Matrix V V ℤ[X] := Matrix.charmatrix A
  set M_A : Matrix V V ℤ[X] :=
    ∑ k ∈ range n, (X ^ (n - 1 - k) : ℤ[X]) • (charmatrixAdjugateTerm A k).map (C : ℤ →+* ℤ[X])
  by_cases hn : n = 0
  · have : IsEmpty V := Fintype.card_eq_zero_iff.mp hn; ext i; exact isEmptyElim i
  · have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn; have hn_eq : n = (n - 1) + 1 := by omega
    let C' : ℤ →+* ℤ[X] := C
    have hCA_eq : C_A = (X : ℤ[X]) • (1 : Matrix V V ℤ[X]) - A.map C' := by
      refine Matrix.ext fun i j ↦ ?_; by_cases hij : i = j
      · subst hij; simp [C_A, Matrix.charmatrix_apply_eq, C']
      · simp [C_A, C', hij]
    have hmap_mul : ∀ M : Matrix V V ℤ, A.map C' * M.map C' = (A * M).map C' := fun M ↦ by
      rw [← C'.mapMatrix_apply, ← C'.mapMatrix_apply, ← C'.mapMatrix_apply, ← map_mul]
    have hmap_smul : ∀ (r : ℤ) (M : Matrix V V ℤ), (r • M).map C' = C r • M.map C' :=
      fun r M ↦ Matrix.ext fun i j ↦ by change C' (r * M i j) = C r * C' (M i j); simp [C']
    have h1_map : (1 : Matrix V V ℤ).map C' = 1 :=
      Matrix.ext fun i j ↦ by by_cases hij : i = j <;> simp [hij, C', Matrix.one_apply]
    have hmul_sum : C_A * M_A =
        (∑ k ∈ range n, (X ^ (n - k) : ℤ[X]) • (charmatrixAdjugateTerm A k).map C') -
        (∑ k ∈ range n, (X ^ (n - 1 - k) : ℤ[X]) • (A * charmatrixAdjugateTerm A k).map C') := by
      rw [hCA_eq, sub_mul]; dsimp only [M_A]; rw [Matrix.mul_sum, Matrix.mul_sum]; congr 1
      · refine sum_congr rfl fun k hk ↦ ?_; rw [mem_range] at hk
        rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, ← pow_succ',
          show (n - 1 - k) + 1 = n - k by omega]
      · exact sum_congr rfl fun k _ ↦ by rw [Matrix.mul_smul, hmap_mul]
    have hsum1 : ∑ k ∈ range n, (X ^ (n - k) : ℤ[X]) • (charmatrixAdjugateTerm A k).map C' =
        (X ^ n : ℤ[X]) • (1 : Matrix V V ℤ[X]) + ∑ k ∈ range (n - 1),
          (X ^ (n - 1 - k) : ℤ[X]) • (charmatrixAdjugateTerm A (k + 1)).map C' := by
      conv_lhs => rw [hn_eq, sum_range_succ']
      rw [add_comm, Nat.sub_zero, ← hn_eq, charmatrixAdjugateTerm_zero, h1_map]; congr 1
      exact sum_congr rfl fun k hk ↦ by
        rw [mem_range] at hk; rw [show n - (k + 1) = n - 1 - k by omega]
    have hsum2 : ∑ k ∈ range n,
        (X ^ (n - 1 - k) : ℤ[X]) • (A * charmatrixAdjugateTerm A k).map C' =
        (∑ k ∈ range (n - 1), (X ^ (n - 1 - k) : ℤ[X]) •
          (A * charmatrixAdjugateTerm A k).map C') +
          (A * charmatrixAdjugateTerm A (n - 1)).map C' := by
      have hsplit : ∑ k ∈ range n,
          (X ^ (n - 1 - k) : ℤ[X]) • (A * charmatrixAdjugateTerm A k).map C' =
          (∑ k ∈ range (n - 1), (X ^ (n - 1 - k) : ℤ[X]) •
            (A * charmatrixAdjugateTerm A k).map C') +
            (X ^ (n - 1 - (n - 1)) : ℤ[X]) • (A * charmatrixAdjugateTerm A (n - 1)).map C' := by
        conv_lhs => rw [hn_eq, sum_range_succ]; simp only [← hn_eq]
      rw [hsplit, Nat.sub_self, pow_zero, one_smul]
    have htail_eq : -(A * charmatrixAdjugateTerm A (n - 1)).map C' =
        (C (polyTopCoeff A.charpoly n) : ℤ[X]) • (1 : Matrix V V ℤ[X]) := by
      have hcard : charmatrixAdjugateTerm A n = 0 := charmatrixAdjugateTerm_card A
      conv_lhs at hcard => rw [hn_eq]; rw [charmatrixAdjugateTerm_succ, ← hn_eq]
      rw [← C'.mapMatrix_apply, ← map_neg, add_eq_zero_iff_neg_eq.mp hcard]
      change (polyTopCoeff A.charpoly n • (1 : Matrix V V ℤ)).map C' = _; rw [hmap_smul, h1_map]
    have hmid :
        (∑ k ∈ range (n - 1),
            (X ^ (n - 1 - k) : ℤ[X]) • (charmatrixAdjugateTerm A (k + 1)).map C') -
        (∑ k ∈ range (n - 1), (X ^ (n - 1 - k) : ℤ[X]) • (A * charmatrixAdjugateTerm A k).map C') =
        ∑ k ∈ range (n - 1),
          (C (polyTopCoeff A.charpoly (k + 1)) * X ^ (n - 1 - k)) • (1 : Matrix V V ℤ[X]) := by
      rw [← sum_sub_distrib]; refine sum_congr rfl fun k _ ↦ ?_
      rw [← smul_sub, ← C'.mapMatrix_apply, ← C'.mapMatrix_apply, ← map_sub]
      change (X ^ (n - 1 - k) : ℤ[X]) •
        (charmatrixAdjugateTerm A (k + 1) - A * charmatrixAdjugateTerm A k).map C' = _
      rw [charmatrixAdjugateTerm_succ, add_sub_cancel_left, hmap_smul, h1_map, smul_smul, mul_comm]
    have hpoly_eq : C_A * M_A = A.charpoly • (1 : Matrix V V ℤ[X]) := by
      rw [hmul_sum, hsum1, hsum2, show ∀ a b c d : Matrix V V ℤ[X], (a + b) - (c + d) =
        a + (b - c) + -d from fun _ _ _ _ ↦ by abel, hmid, htail_eq]
      have hsum_poly : A.charpoly = X ^ n +
          (∑ k ∈ range (n - 1), C (polyTopCoeff A.charpoly (k + 1)) * X ^ (n - 1 - k)) +
          C (polyTopCoeff A.charpoly n) := by
        have hdeg : A.charpoly.natDegree = n := Matrix.charpoly_natDegree_eq_dim A
        have has := Polynomial.as_sum_range_C_mul_X_pow A.charpoly
        rw [hdeg, ← Finset.sum_range_reflect] at has; conv_lhs => rw [has]
        rw [show ∑ j ∈ range (n + 1), C (A.charpoly.coeff (n + 1 - 1 - j)) *
            X ^ (n + 1 - 1 - j) = ∑ j ∈ range (n + 1), C (polyTopCoeff A.charpoly j) *
            X ^ (n - j) from sum_congr rfl fun j hj ↦ by
          rw [mem_range] at hj; rw [show n + 1 - 1 - j = n - j by omega,
            polyTopCoeff_of_le (by rw [hdeg]; omega), hdeg], sum_range_succ]
        conv_lhs => congr; · rw [hn_eq, sum_range_succ']
        simp only [Nat.sub_zero, polyTopCoeff_monic_zero (Matrix.charpoly_monic A), map_one,
          one_mul, Nat.sub_self, pow_zero, mul_one, ← hn_eq]
        rw [sum_congr rfl fun k _ ↦ by rw [show n - (k + 1) = n - 1 - k by omega]]; abel
      conv_rhs => rw [hsum_poly]; simp only [add_smul, sum_smul]
    have hleft : A.charpoly • M_A = A.charpoly • C_A.adjugate := by
      calc A.charpoly • M_A = (C_A.det • (1 : Matrix V V ℤ[X])) * M_A := by
              rw [Matrix.smul_mul, Matrix.one_mul]; rfl
        _ = (C_A.adjugate * C_A) * M_A := by rw [Matrix.adjugate_mul]
        _ = C_A.adjugate * (C_A * M_A) := Matrix.mul_assoc _ _ _
        _ = A.charpoly • C_A.adjugate := by rw [hpoly_eq, Matrix.mul_smul, Matrix.mul_one]
    ext1 i j; have hij := congrFun (congrFun hleft i) j
    change A.charpoly * M_A i j = A.charpoly * C_A.adjugate i j at hij
    exact (mul_left_cancel₀ (Matrix.charpoly_monic A).ne_zero hij).symm

private lemma sum_adjugate_charmatrix {V : Type*} [Fintype V] [DecidableEq V]
    (A : Matrix V V ℤ) :
    ∑ u : V, ∑ v : V, (Matrix.charmatrix A).adjugate u v =
      ∑ m ∈ Icc 1 (Fintype.card V),
        C (∑ i ∈ Icc 1 m, polyTopCoeff A.charpoly (m - i) * walkSum A (i - 1)) *
          X ^ (Fintype.card V - m) := by
  rw [charmatrix_adjugate_eq A]
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.map_apply]
  have hswap1 :
      (∑ u : V, ∑ v : V, ∑ k ∈ range (Fintype.card V),
          X ^ (Fintype.card V - 1 - k) * C (charmatrixAdjugateTerm A k u v)) =
        ∑ k ∈ range (Fintype.card V),
          X ^ (Fintype.card V - 1 - k) * C (∑ u : V, ∑ v : V, charmatrixAdjugateTerm A k u v) := by
    rw [sum_congr rfl fun u _ ↦ Finset.sum_comm, Finset.sum_comm]
    refine sum_congr rfl fun k _ ↦ ?_; rw [map_sum, Finset.mul_sum]
    exact sum_congr rfl fun u _ ↦ by rw [map_sum, Finset.mul_sum]
  rw [hswap1]; refine sum_bij (fun k _ ↦ k + 1)
    (fun k hk ↦ by rw [mem_range] at hk; exact mem_Icc.mpr ⟨by omega, hk⟩)
    (fun k₁ _ k₂ _ heq ↦ by omega)
    (fun m hm ↦ by rw [mem_Icc] at hm; exact ⟨m - 1, mem_range.mpr (by omega), by omega⟩)
    (fun k _ ↦ by rw [sum_charmatrixAdjugateTerm, mul_comm,
      show Fintype.card V - 1 - k = Fintype.card V - (k + 1) by omega])

/-- Polymorphic integer coefficient link formula (`\label{lem:coefficient_link_formula}`), valid
for all `1 ≤ k` without upper bound `k ≤ Fintype.card V`. -/
theorem polyTopCoeff_charpoly_allOnes_sub_two_smul {V : Type*} [Fintype V] [DecidableEq V]
    (A : Matrix V V ℤ) {k : ℕ} (hk : 1 ≤ k) :
    polyTopCoeff (allOnesMatrix V - (2 : ℤ) • A).charpoly k =
      (-2 : ℤ) ^ k * polyTopCoeff A.charpoly k +
        (-1 : ℤ) ^ k * (2 : ℤ) ^ (k - 1) *
          ∑ i ∈ Icc 1 k, polyTopCoeff A.charpoly (k - i) * walkSum A (i - 1) := by
  set n := Fintype.card V
  by_cases hk_le : k ≤ n
  · have hn1 : 1 ≤ n := hk.trans hk_le
    let f : ℤ[X] →+* ℤ[X] := Polynomial.compRingHom (C (-2 : ℤ) * X)
    have hmat_eq : f.mapMatrix (Matrix.charmatrix (allOnesMatrix V - (2 : ℤ) • A)) =
        C (-2 : ℤ) • Matrix.charmatrix A - Matrix.of fun _ _ ↦ (1 : ℤ[X]) := by
      ext i j; by_cases hij : i = j
      · subst hij
        simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.charmatrix_apply_eq,
          Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, allOnesMatrix_apply, Matrix.of_apply,
          f, Polynomial.coe_compRingHom]
        simp [sub_eq_add_neg, mul_add, add_assoc, add_comm, add_left_comm]
      · simp only [RingHom.mapMatrix_apply, Matrix.map_apply,
          Matrix.charmatrix_apply_ne _ i j hij, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
          Matrix.of_apply, f, Polynomial.coe_compRingHom]
        rw [allOnesMatrix_apply]; simp [sub_eq_add_neg, add_comm]
    have hpoly_eq : f (allOnesMatrix V - (2 : ℤ) • A).charpoly =
        C ((-2 : ℤ) ^ n) * A.charpoly -
          C ((-2 : ℤ) ^ (n - 1)) * ∑ u : V, ∑ v : V, (Matrix.charmatrix A).adjugate u v := by
      rw [Matrix.charpoly, RingHom.map_det f _, hmat_eq, det_sub_allOnes, Matrix.det_smul,
        Matrix.adjugate_smul]
      change C (-2 : ℤ) ^ n * A.charpoly -
          ∑ u : V, ∑ v : V, C (-2 : ℤ) ^ (n - 1) * (Matrix.charmatrix A).adjugate u v = _
      simp only [← Finset.mul_sum, ← map_pow C (-2 : ℤ)]
    have hlhs : (f (allOnesMatrix V - (2 : ℤ) • A).charpoly).coeff (n - k) =
        polyTopCoeff (allOnesMatrix V - (2 : ℤ) • A).charpoly k * (-2 : ℤ) ^ (n - k) := by
      simp only [f, Polynomial.coe_compRingHom, Polynomial.comp_C_mul_X_coeff]
      have hdeg := Matrix.charpoly_natDegree_eq_dim (allOnesMatrix V - (2 : ℤ) • A)
      rw [polyTopCoeff_of_le (hdeg ▸ hk_le), hdeg]
    have hrhs1 : (C ((-2 : ℤ) ^ n) * A.charpoly).coeff (n - k) =
        (-2 : ℤ) ^ n * polyTopCoeff A.charpoly k := by
      have hdeg := Matrix.charpoly_natDegree_eq_dim A
      rw [Polynomial.coeff_C_mul, polyTopCoeff_of_le (hdeg ▸ hk_le), hdeg]
    have hrhs2 :
        (C ((-2 : ℤ) ^ (n - 1)) * ∑ u : V, ∑ v : V, (Matrix.charmatrix A).adjugate u v).coeff
            (n - k) =
          (-2 : ℤ) ^ (n - 1) *
            ∑ i ∈ Icc 1 k, polyTopCoeff A.charpoly (k - i) * walkSum A (i - 1) := by
      rw [Polynomial.coeff_C_mul, sum_adjugate_charmatrix]; congr 1
      change (Polynomial.lcoeff ℤ (n - k)) (∑ m ∈ Icc 1 n, C (∑ i ∈ Icc 1 m,
        polyTopCoeff A.charpoly (m - i) * walkSum A (i - 1)) * X ^ (n - m)) = _
      rw [map_sum, sum_eq_single k]
      · simp only [Polynomial.lcoeff_apply]
        rw [Polynomial.coeff_C_mul_X_pow, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
      · intro m hm _; rw [mem_Icc] at hm; simp only [Polynomial.lcoeff_apply]
        rw [Polynomial.coeff_C_mul_X_pow, ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega))]
      · intro hnot; exact absurd (mem_Icc.mpr ⟨hk, hk_le⟩) hnot
    have hcoeff_eq := congrArg (fun p : ℤ[X] ↦ p.coeff (n - k)) hpoly_eq
    rw [Polynomial.coeff_sub, hlhs, hrhs1, hrhs2] at hcoeff_eq
    have hpow1 : (-2 : ℤ) ^ n = (-2 : ℤ) ^ (n - k) * (-2 : ℤ) ^ k := by
      rw [← pow_add]; congr 1; omega
    have hpow2 :
        -((-2 : ℤ) ^ (n - 1)) = (-2 : ℤ) ^ (n - k) * ((-1 : ℤ) ^ k * (2 : ℤ) ^ (k - 1)) := by
      have hneg : -((-2 : ℤ) ^ (k - 1)) = (-1 : ℤ) ^ k * (2 : ℤ) ^ (k - 1) := by
        rw [show (-2 : ℤ) = (-1 : ℤ) * 2 by norm_num, mul_pow,
          show (-1 : ℤ) ^ k = (-1 : ℤ) ^ ((k - 1) + 1) by congr 1; omega, pow_succ]; ring
      rw [show (-2 : ℤ) ^ (n - 1) = (-2 : ℤ) ^ (n - k) * (-2 : ℤ) ^ (k - 1) by
        rw [← pow_add]; congr 1; omega]; linear_combination ((-2 : ℤ) ^ (n - k)) * hneg
    refine mul_left_cancel₀ (pow_ne_zero (n - k) (by norm_num : (-2 : ℤ) ≠ 0)) ?_
    calc (-2 : ℤ) ^ (n - k) * polyTopCoeff (allOnesMatrix V - (2 : ℤ) • A).charpoly k
        = polyTopCoeff (allOnesMatrix V - (2 : ℤ) • A).charpoly k * (-2 : ℤ) ^ (n - k) := by ring
      _ = (-2 : ℤ) ^ n * polyTopCoeff A.charpoly k - (-2 : ℤ) ^ (n - 1) *
            ∑ i ∈ Icc 1 k, polyTopCoeff A.charpoly (k - i) * walkSum A (i - 1) := hcoeff_eq
      _ = _ := by rw [hpow1, sub_eq_add_neg, neg_mul_eq_neg_mul, hpow2]; ring
  · have hk_gt : n < k := Nat.lt_of_not_ge hk_le
    rw [polyTopCoeff_of_gt (by rw [Matrix.charpoly_natDegree_eq_dim]; exact hk_gt),
      polyTopCoeff_of_gt (by rw [Matrix.charpoly_natDegree_eq_dim]; exact hk_gt), mul_zero,
      zero_add, show ∑ i ∈ Icc 1 k, polyTopCoeff A.charpoly (k - i) * walkSum A (i - 1) = 0 by
      rw [← show (k - 1) + 1 = k by omega, ← sum_charmatrixAdjugateTerm A (k - 1),
        charmatrixAdjugateTerm_eq_zero_of_le A (by omega : n ≤ k - 1)]; simp, mul_zero]

/-- Exact rational statement of Lemma 2.2 (`\label{lem:coefficient_link_formula}`,
`paper.tex:264-271`) for `n × n` integer matrices and `k ∈ Icc 0 n`. -/
theorem polyTopCoeff_charpoly_allOnes_sub_two_smul_rat {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ)
    {k : ℕ} (_hk : k ∈ Icc 0 n) :
    ((polyTopCoeff (allOnesMatrix (Fin n) - (2 : ℤ) • A).charpoly k : ℤ) : ℚ) =
      (-2 : ℚ) ^ k *
        (((polyTopCoeff A.charpoly k : ℤ) : ℚ) +
          (1 / 2 : ℚ) * ∑ i ∈ Icc 1 k,
            ((polyTopCoeff A.charpoly (k - i) : ℤ) : ℚ) * (walkSum A (i - 1) : ℚ)) := by
  rcases eq_or_ne k 0 with rfl | hk0
  · rw [polyTopCoeff_monic_zero (Matrix.charpoly_monic _),
      polyTopCoeff_monic_zero (Matrix.charpoly_monic _)]; simp
  · have hZ := congrArg (Int.cast : ℤ → ℚ)
      (polyTopCoeff_charpoly_allOnes_sub_two_smul A (Nat.pos_of_ne_zero hk0))
    push_cast at hZ; rw [hZ]
    have hcoef : (-2 : ℚ) ^ k * (1 / 2 : ℚ) = (-1 : ℚ) ^ k * (2 : ℚ) ^ (k - 1) := by
      rw [show (-2 : ℚ) = (-1 : ℚ) * 2 by norm_num, mul_pow,
        show (2 : ℚ) ^ k = (2 : ℚ) ^ ((k - 1) + 1) by congr 1; omega, pow_succ]; ring
    rw [mul_add, ← mul_assoc, hcoef]

/-- Coefficient link formula specialized to `pmOneMatrixOfDigraph D`. -/
theorem polyTopCoeff_charpoly_pmOneMatrixOfDigraph {V : Type*} [Fintype V] [DecidableEq V]
    (D : Digraph V) {k : ℕ} (hk : 1 ≤ k) :
    polyTopCoeff (pmOneMatrixOfDigraph D).charpoly k =
      (-2 : ℤ) ^ k * polyTopCoeff (D.adjMatrix ℤ).charpoly k +
        (-1 : ℤ) ^ k * (2 : ℤ) ^ (k - 1) *
          ∑ i ∈ Icc 1 k, polyTopCoeff (D.adjMatrix ℤ).charpoly (k - i) *
            walkSum (D.adjMatrix ℤ) (i - 1) := by
  rw [pmOneMatrixOfDigraph_def]
  exact polyTopCoeff_charpoly_allOnes_sub_two_smul (D.adjMatrix ℤ) hk

/-- Coefficient link formula specialized to `pmOneMatrixOfGraph G`. -/
theorem polyTopCoeff_charpoly_pmOneMatrixOfGraph {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) {k : ℕ} (hk : 1 ≤ k) :
    polyTopCoeff (pmOneMatrixOfGraph G).charpoly k =
      (-2 : ℤ) ^ k * polyTopCoeff (G.toDigraph.adjMatrix ℤ).charpoly k +
        (-1 : ℤ) ^ k * (2 : ℤ) ^ (k - 1) *
          ∑ i ∈ Icc 1 k, polyTopCoeff (G.toDigraph.adjMatrix ℤ).charpoly (k - i) *
            walkSum (G.toDigraph.adjMatrix ℤ) (i - 1) := by
  rw [← pmOneMatrixOfDigraph_toDigraph]
  exact polyTopCoeff_charpoly_pmOneMatrixOfDigraph G.toDigraph hk

/-! ### Lemma 2.3 (`\label{lem:first3coeffs}`): Initial coefficients for `U_n`, `S_n`, `T_n` -/

/-- For `M ∈ U_n`, `c_0(Char_M) = 1`. -/
theorem polyTopCoeff_charpoly_unitDiag_zero {n : ℕ} {M : Matrix (Fin n) (Fin n) ℤ}
    (_hM : M ∈ unitDiagPmOneMatrices n) :
    polyTopCoeff M.charpoly 0 = 1 :=
  polyTopCoeff_monic_zero (Matrix.charpoly_monic M)

/-- For `M ∈ U_n`, `c_1(Char_M) = -n`. -/
theorem polyTopCoeff_charpoly_unitDiag_one {n : ℕ} {M : Matrix (Fin n) (Fin n) ℤ}
    (hM : M ∈ unitDiagPmOneMatrices n) :
    polyTopCoeff M.charpoly 1 = -(n : ℤ) := by
  rw [mem_unitDiagPmOneMatrices, isUnitDiagPmOneMatrix_iff] at hM
  rcases eq_or_ne n 0 with rfl | hn0
  · rw [polyTopCoeff_of_gt (by rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]; decide)]
    norm_num
  · have : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero hn0⟩⟩
    have hdeg : M.charpoly.natDegree = n := by
      rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
    have htr := Matrix.trace_eq_neg_charpoly_coeff M
    rw [Fintype.card_fin] at htr
    rw [polyTopCoeff_of_le (by omega : 1 ≤ M.charpoly.natDegree), hdeg]
    have htrace : M.trace = (n : ℤ) := by change ∑ i : Fin n, M i i = n; simp [hM.1]
    omega

/-- For `M ∈ U_n` and all `k ≥ 1`, `2^(k - 1) ∣ c_k(Char_M)` (`lem:first3coeffs`). -/
theorem two_pow_dvd_polyTopCoeff_charpoly_unitDiag {n : ℕ} {M : Matrix (Fin n) (Fin n) ℤ}
    (hM : M ∈ unitDiagPmOneMatrices n) {k : ℕ} (hk : 1 ≤ k) :
    (2 : ℤ) ^ (k - 1) ∣ polyTopCoeff M.charpoly k := by
  rcases exists_loopless_digraph_of_mem_unitDiagPmOneMatrices hM with ⟨D, _, rfl⟩
  rw [polyTopCoeff_charpoly_pmOneMatrixOfDigraph D hk]
  refine dvd_add ?_ ?_
  · have hpow : (-2 : ℤ) ^ k = (2 : ℤ) ^ (k - 1) * ((-1 : ℤ) ^ k * 2) := by
      rw [show (-2 : ℤ) = (-1 : ℤ) * 2 by norm_num, mul_pow,
        show (2 : ℤ) ^ k = (2 : ℤ) ^ ((k - 1) + 1) by congr 1; omega, pow_succ]; ring
    rw [hpow, mul_assoc]; exact dvd_mul_right _ _
  · rw [mul_comm ((-1 : ℤ) ^ k), mul_assoc]; exact dvd_mul_right _ _

/-- For `M ∈ S_n`, `c_2(Char_M) = 0` (`lem:first3coeffs`). -/
theorem polyTopCoeff_charpoly_symm_two {n : ℕ} {M : Matrix (Fin n) (Fin n) ℤ}
    (hM : M ∈ symmUnitDiagPmOneMatrices n) :
    polyTopCoeff M.charpoly 2 = 0 := by
  rw [mem_symmUnitDiagPmOneMatrices, isUnitDiagPmOneMatrix_iff] at hM
  have hU : M ∈ unitDiagPmOneMatrices n :=
    mem_unitDiagPmOneMatrices.mpr (isUnitDiagPmOneMatrix_iff.mpr hM.1)
  by_cases hn : n < 2
  · exact polyTopCoeff_of_gt (by rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]; exact hn)
  · have hnew := intPolyPowerSum_monic_newton (Matrix.charpoly_monic M) (by omega : 1 ≤ 2)
    have hp1 : intPolyPowerSum M.charpoly 1 = (n : ℤ) := by
      rw [intPolyPowerSum_charpoly_eq_trace_pow, pow_one]
      change ∑ i : Fin n, M i i = n; simp [hM.1.1]
    have hp2 : intPolyPowerSum M.charpoly 2 = (n : ℤ) ^ 2 := by
      rw [intPolyPowerSum_charpoly_eq_trace_pow, sq]
      change ∑ i : Fin n, (M * M) i i = (n : ℤ) ^ 2; simp_rw [Matrix.mul_apply]
      rw [show ∑ i : Fin n, ∑ j : Fin n, M i j * M j i =
          ∑ _i : Fin n, ∑ _j : Fin n, (1 : ℤ) from
        sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ by
          have hsym : M j i = M i j := congrFun (congrFun hM.2 i) j
          rw [hsym]
          rcases hM.1.2 i j with h | h <;> simp [h]]
      simp [sq]
    rw [show Icc 1 (2 - 1) = {1} by decide, sum_singleton, show (2 - 1 : ℕ) = 1 from rfl,
      hp2, polyTopCoeff_charpoly_unitDiag_one hU, hp1] at hnew
    norm_num at hnew; linarith

/-- For `M ∈ T_n`, `c_2(Char_M) = n * (n - 1)` (`lem:first3coeffs`). -/
theorem polyTopCoeff_charpoly_skew_two {n : ℕ} {M : Matrix (Fin n) (Fin n) ℤ}
    (hM : M ∈ skewUnitDiagPmOneMatrices n) :
    polyTopCoeff M.charpoly 2 = (n : ℤ) * ((n : ℤ) - 1) := by
  rw [mem_skewUnitDiagPmOneMatrices, isUnitDiagPmOneMatrix_iff] at hM
  have hU : M ∈ unitDiagPmOneMatrices n :=
    mem_unitDiagPmOneMatrices.mpr (isUnitDiagPmOneMatrix_iff.mpr hM.1)
  by_cases hn : n < 2
  · rw [polyTopCoeff_of_gt (by rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]; exact hn)]
    interval_cases n <;> simp
  · have hnew := intPolyPowerSum_monic_newton (Matrix.charpoly_monic M) (by omega : 1 ≤ 2)
    have hp1 : intPolyPowerSum M.charpoly 1 = (n : ℤ) := by
      rw [intPolyPowerSum_charpoly_eq_trace_pow, pow_one]
      change ∑ i : Fin n, M i i = n; simp [hM.1.1]
    have hp2 : intPolyPowerSum M.charpoly 2 = (n : ℤ) * (2 - (n : ℤ)) := by
      rw [intPolyPowerSum_charpoly_eq_trace_pow, sq]
      change ∑ i : Fin n, (M * M) i i = (n : ℤ) * (2 - (n : ℤ)); simp_rw [Matrix.mul_apply]
      have hrow : ∀ i : Fin n, ∑ j : Fin n, M i j * M j i = 2 - (n : ℤ) := fun i ↦ by
        rw [← Finset.add_sum_erase _ _ (mem_univ i)]
        have hoff : ∑ j ∈ univ.erase i, M i j * M j i = ∑ _j ∈ univ.erase i, (-1 : ℤ) := by
          refine sum_congr rfl fun j hj ↦ ?_; rw [mem_erase] at hj
          have hsk := congrFun (congrFun hM.2 j) i
          simp only [Matrix.transpose_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.one_apply,
            hj.1, hj.1.symm, ↓reduceIte, sub_zero] at hsk
          rw [show M j i = -M i j by linarith]
          rcases hM.1.2 i j with h | h <;> simp [h]
        rw [show M i i * M i i = 1 by simp [hM.1.1 i], hoff, sum_const,
          card_erase_of_mem (mem_univ i), card_fin, nsmul_eq_mul,
          show ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 by omega]; ring
      simp [hrow]; ring
    rw [show Icc 1 (2 - 1) = {1} by decide, sum_singleton, show (2 - 1 : ℕ) = 1 from rfl,
      hp2, polyTopCoeff_charpoly_unitDiag_one hU, hp1] at hnew
    norm_num at hnew
    exact mul_left_cancel₀ (by norm_num : (2 : ℤ) ≠ 0)
      (by linarith : 2 * polyTopCoeff M.charpoly 2 = 2 * ((n : ℤ) * ((n : ℤ) - 1)))

/-! ### Lemma 2.4 (`\label{lem:TcoeffRel}`): Skew-symmetric coefficient relations -/

/-- Linear relation (`\label{eqn:akeq}`, Lemma 2.4) for odd descending coefficients of
`M ∈ T_n`. -/
theorem polyTopCoeff_charpoly_skew_odd {n : ℕ} {M : Matrix (Fin n) (Fin n) ℤ}
    (hM : M ∈ skewUnitDiagPmOneMatrices n) {k : ℕ} (hk : k ∈ Icc 1 n) (hkodd : Odd k) :
    polyTopCoeff M.charpoly k =
      -∑ i ∈ range k, ((n - i).choose (n - k) : ℤ) * polyTopCoeff M.charpoly i := by
  rw [mem_Icc] at hk; rw [mem_skewUnitDiagPmOneMatrices] at hM
  set S : Matrix (Fin n) (Fin n) ℤ := M - 1
  have hS_char : S.charpoly = C ((-1 : ℤ) ^ n) * S.charpoly.comp (-X) := by
    have hneg : (-S).charpoly = (-1) ^ n * S.charpoly.comp (-X) := by
      rw [Matrix.charpoly_neg, Fintype.card_fin]
    rw [← show ((-1 : ℤ[X]) ^ n) = C ((-1 : ℤ) ^ n) by simp, ← hneg, ← hM.2,
      Matrix.charpoly_transpose]
  have hS_coeff_zero : S.charpoly.coeff (n - k) = 0 := by
    have hco := congrArg (fun p : ℤ[X] ↦ p.coeff (n - k)) hS_char
    have hcomp :
        (S.charpoly.comp (-X)).coeff (n - k) = (-1 : ℤ) ^ (n - k) * S.charpoly.coeff (n - k) := by
      rw [show (-X : ℤ[X]) = C (-1 : ℤ) * X by simp, Polynomial.comp_C_mul_X_coeff, mul_comm]
    rw [Polynomial.coeff_C_mul, hcomp, ← mul_assoc] at hco
    have hsign : (-1 : ℤ) ^ n * (-1 : ℤ) ^ (n - k) = -1 := by
      rw [← pow_add]; rcases hkodd with ⟨r, rfl⟩
      rw [show n + (n - (2 * r + 1)) = 2 * (n - r - 1) + 1 by omega, pow_succ, pow_mul,
        neg_one_sq, one_pow, one_mul]
    rw [hsign, neg_one_mul] at hco; omega
  have hS_comp : S.charpoly = M.charpoly.comp (X + 1) := by
    simpa [S, Matrix.scalar_apply] using Matrix.charpoly_sub_scalar M (1 : ℤ)
  have hS_expand :
      S.charpoly.coeff (n - k) =
        ∑ i ∈ range (k + 1), ((n - i).choose (n - k) : ℤ) * polyTopCoeff M.charpoly i := by
    rw [hS_comp]
    have hdeg : M.charpoly.natDegree = n := by
      rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
    conv_lhs =>
      rw [Polynomial.as_sum_range_C_mul_X_pow M.charpoly, hdeg, ← Finset.sum_range_reflect]
    rw [Polynomial.sum_comp]
    change (Polynomial.lcoeff ℤ (n - k))
      (∑ j ∈ range (n + 1), (C (M.charpoly.coeff (n + 1 - 1 - j)) * X ^ (n + 1 - 1 - j)).comp
        (X + 1)) = _
    rw [map_sum]
    have hrew :
        ∑ j ∈ range (n + 1), (Polynomial.lcoeff ℤ (n - k))
            ((C (M.charpoly.coeff (n + 1 - 1 - j)) * X ^ (n + 1 - 1 - j)).comp (X + 1)) =
          ∑ j ∈ range (n + 1), ((n - j).choose (n - k) : ℤ) * polyTopCoeff M.charpoly j := by
      refine sum_congr rfl fun j hj ↦ ?_; rw [mem_range] at hj
      rw [show n + 1 - 1 - j = n - j by omega, Polynomial.mul_comp, Polynomial.C_comp,
        Polynomial.pow_comp, Polynomial.X_comp, Polynomial.lcoeff_apply, Polynomial.coeff_C_mul,
        show (X + 1 : ℤ[X]) = X + C (1 : ℤ) by simp, Polynomial.coeff_X_add_C_pow, one_pow,
        one_mul, polyTopCoeff_of_le (by rw [hdeg]; omega), hdeg, mul_comm]
    rw [hrew, ← Finset.sum_subset (range_mono (by omega : k + 1 ≤ n + 1))]
    intro j hj hjn; rw [mem_range] at hj hjn
    rw [Nat.choose_eq_zero_of_lt (by omega : n - j < n - k)]; simp
  rw [hS_expand, sum_range_succ, Nat.choose_self, Nat.cast_one, one_mul] at hS_coeff_zero
  omega

/-- Congruence (`\label{eqn:akeq2}`, Lemma 2.4) modulo `2^(k - 1)` when `M ∈ T_n` and `n`, `k`
are both odd. -/
theorem polyTopCoeff_charpoly_skew_odd_modEq {n : ℕ} {M : Matrix (Fin n) (Fin n) ℤ}
    (hM : M ∈ skewUnitDiagPmOneMatrices n) {k : ℕ} (hk : k ∈ Icc 1 n) (hkodd : Odd k)
    (_hnodd : Odd n) :
    ((n - k + 1 : ℕ) : ℤ) * polyTopCoeff M.charpoly (k - 1) +
        ∑ i ∈ range (k - 1), ((n - i).choose (n - k) : ℤ) * polyTopCoeff M.charpoly i ≡
      0 [ZMOD (2 : ℤ) ^ (k - 1)] := by
  have hk_mem := hk; rw [mem_Icc] at hk
  have hdvd : (2 : ℤ) ^ (k - 1) ∣ polyTopCoeff M.charpoly k :=
    two_pow_dvd_polyTopCoeff_charpoly_unitDiag
      (mem_unitDiagPmOneMatrices.mpr (mem_skewUnitDiagPmOneMatrices.mp hM).1) hk.1
  have hsplit :
      ∑ i ∈ range k, ((n - i).choose (n - k) : ℤ) * polyTopCoeff M.charpoly i =
        (∑ i ∈ range (k - 1), ((n - i).choose (n - k) : ℤ) * polyTopCoeff M.charpoly i) +
          ((n - (k - 1)).choose (n - k) : ℤ) * polyTopCoeff M.charpoly (k - 1) := by
    have hk_eq : (k - 1) + 1 = k := by omega
    conv_lhs => rw [← hk_eq]; rw [sum_range_succ, hk_eq]
  have hchoose : (n - (k - 1)).choose (n - k) = n - k + 1 := by
    rw [show n - (k - 1) = (n - k) + 1 by omega, Nat.choose_succ_self_right]
  rw [show ((n - k + 1 : ℕ) : ℤ) * polyTopCoeff M.charpoly (k - 1) +
      ∑ i ∈ range (k - 1), ((n - i).choose (n - k) : ℤ) * polyTopCoeff M.charpoly i =
      -polyTopCoeff M.charpoly k by
    rw [polyTopCoeff_charpoly_skew_odd hM hk_mem hkodd, hsplit, hchoose]; ring]
  exact Int.modEq_zero_iff_dvd.mpr (dvd_neg.mpr hdvd)

end Papers.arxiv_2511_08333
